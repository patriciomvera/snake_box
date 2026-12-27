import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s26005 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035953267681312868) (lf 155653) (lf 155653)) (node (lf 3959775267) (lf 1135006070466347060) (lf 3959775267) (lf 3959775267)) (node (lf 103367511432038939215151126) (lf 124809066037336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139104664527069)) (node (node (lf 10403045515) (lf 1135024762163740700) (lf 10403045515) (lf 10403045515)) (node (lf 103916265447573) (lf 9371909871923351961676) (lf 103916265447573) (lf 103916265447573)) (node (lf 107598678076773038304280644) (lf 846764700808249364) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309863)) (node (node (lf 98966046916740) (lf 963864886311043116) (lf 98966046916740) (lf 98966046916740)) (node (lf 4228259873) (lf 1144046255204073556) (lf 4228259873) (lf 4228259873)) (node (lf 1941613) (lf 140750106132512) (lf 1941613) (lf 1941613)) (lf 3539291)) (node (node (lf 855771900466610318) (lf 119861129461846) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 14698504387) (lf 124809334865934) (lf 14698504387) (lf 14698504387)) (node (lf 2007219) (lf 140752253927494) (lf 2007219) (lf 2007219)) (lf 139647037456412))) (node (node (node (lf 1597579) (lf 14362001436) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 927843785873408058) (lf 97318390292621) (lf 97318390292621)) (node (lf 12691760790363645214744) (lf 6051198665889813790732) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 1153061709118619886)) (node (node (lf 918828891648401540) (lf 131949449314332) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819259543) (lf 1080977167783460942) (lf 12819259543) (lf 12819259543)) (node (lf 131407277777095) (lf 120958896734228) (lf 131407277777095) (lf 131407277777095)) (lf 3424565)) (node (node (lf 1677910037) (lf 113261777895476) (lf 1677910037) (lf 1677910037)) (node (lf 55531042086981) (lf 9371981935014948159574) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676941) (lf 990893084231794726) (lf 15906676941) (lf 15906676941)) (lf 3506535)) (node (node (lf 87650737709102135901454371) (lf 138553766936676) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 52232104501263) (lf 1022418280818081818) (lf 52232104501263) (lf 52232104501263)) (lf 8389566565) (lf 13825515598))) (node (node (node (lf 581639) (lf 963872580610506780) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 8412697184591615311930) (lf 1450033) (lf 1450033)) (node (lf 1126020317460381850) (lf 1153009474932572172) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3383707)) (node (node (lf 11879456911) (lf 11543707692) (lf 11879456911) (lf 11879456911)) (node (lf 34638576115739) (lf 1026933972792016974) (lf 34638576115739) (lf 34638576115739)) (node (lf 108807456308923179341512744) (lf 990879889018322966) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3547567)) (node (node (lf 14564139161) (lf 126456320278586) (lf 14564139161) (lf 14564139161)) (node (lf 127007486173379) (lf 1035953266674679908) (lf 127007486173379) (lf 127007486173379)) (node (lf 16040911055) (lf 8560262124484747264048) (lf 16040911055) (lf 16040911055)) (lf 3473779)) (node (node (lf 125906229502117) (lf 7600977391653600460852) (lf 125906229502117) (lf 125906229502117)) (node (lf 1974479) (lf 140752723410980) (lf 1974479) (lf 1974479)) (lf 17114783975) (lf 16912539772))) (node (node (node (lf 1646725) (lf 1080977167783411740) (lf 1646725) (lf 1646725)) (node (lf 1482931) (lf 8043708269816829296716) (lf 1482931) (lf 1482931)) (node (lf 1810593) (lf 1044956069225103372) (lf 1810593) (lf 1810593)) (lf 3227927)) (node (node (lf 14161207443) (lf 8486421102795223040044) (lf 14161207443) (lf 14161207443)) (node (lf 139100906021037) (lf 1144031961552699476) (lf 139100906021037) (lf 139100906021037)) (node (lf 811051) (lf 120956614590490) (lf 811051) (lf 811051)) (lf 3375445)) (node (node (lf 18143888236557) (lf 117661569302606) (lf 18143888236557) (lf 18143888236557)) (node (lf 1646789) (lf 1022408384273760268) (lf 1646789) (lf 1646789)) (node (lf 141303419314353) (lf 140752253812792) (lf 141303419314353) (lf 141303419314353)) (lf 3441021)) (node (node (lf 7046766631) (lf 1144013269855010868) (lf 7046766631) (lf 7046766631)) (node (lf 14698569875) (lf 16846127292) (lf 14698569875) (lf 14698569875)) (lf 1007675) (lf 1135019265209892940)))) (node (node (node (node (lf 286739) (lf 131950321795184) (lf 286739) (lf 286739)) (node (lf 12550774955) (lf 7896125300132025040954) (lf 12550774955) (lf 12550774955)) (node (lf 118211661586583) (lf 15235514462) (lf 118211661586583) (lf 118211661586583)) (lf 9445872513900345131228)) (node (node (lf 13624369291) (lf 1080983764853276700) (lf 13624369291) (lf 13624369291)) (node (lf 103915996881045) (lf 9298185946023162839116) (lf 103915996881045) (lf 103915996881045)) (node (lf 128108474179749) (lf 6493992585651732906004) (lf 128108474179749) (lf 128108474179749)) (lf 3391789)) (node (node (lf 1252013892092182534) (lf 981879284820557868) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 175926021586976) (lf 8412697199984778100822) (lf 175926021586976) (lf 175926021586976)) (node (lf 7584194605) (lf 1153029267484344352) (lf 7584194605) (lf 7584194605)) (lf 3342687)) (node (node (lf 104464343285902) (lf 14362280022) (lf 104464343285902) (lf 104464343285902)) (node (lf 1495254455082893380) (lf 124807187431444) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 2023603) (lf 1153049062452035672) (lf 2023603) (lf 2023603)) (lf 1035922481221517356))) (node (node (node (lf 7158066364012550996100) (lf 16107044892) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 981886979388637242) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794139) (lf 990873291277369356) (lf 1794139) (lf 1794139)) (lf 1148555360443678910)) (node (node (lf 13892722831) (lf 139646433427484) (lf 13892722831) (lf 13892722831)) (node (lf 1107989974287270038) (lf 8043744299713359953998) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076870068535266394310) (lf 7969849205141493235732) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359035)) (node (node (lf 2214797333) (lf 125356405981236) (lf 2214797333) (lf 2214797333)) (node (lf 1026930679425286276) (lf 1144031961552978006) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906480301) (lf 1153022671488221232) (lf 15906480301) (lf 15906480301)) (lf 3457387)) (node (node (lf 1351717) (lf 138553901154406) (lf 1351717) (lf 1351717)) (node (lf 100949364644899552838074382) (lf 124807187529760) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7852564533) (lf 14362402902))) (node (node (node (lf 1630343) (lf 1144016568389681180) (lf 1630343) (lf 1630343)) (node (lf 132503030833321) (lf 9371927876426256826426) (lf 132503030833321) (lf 132503030833321)) (node (lf 16980353229) (lf 1153018271025725452) (lf 16980353229) (lf 16980353229)) (lf 3260681)) (node (node (lf 1187981) (lf 8043591158634331406380) (lf 1187981) (lf 1187981)) (node (lf 11585104751532957909018) (lf 9371981930616901648462) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1080992019110461608) (lf 140752253534230) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3342661)) (node (node (lf 50029725442059) (lf 139650460008506) (lf 50029725442059) (lf 50029725442059)) (node (lf 8486430125394151096454) (lf 9372026978707803340900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856913457) (lf 140752253747248) (lf 62129856913457) (lf 62129856913457)) (lf 3375481)) (node (node (lf 8412526040113556504708) (lf 927840484922605620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679505) (lf 140752723427366) (lf 1679505) (lf 1679505)) (lf 2023655) (lf 1035926879268028468))) (node (node (node (lf 1384601) (lf 117653516222492) (lf 1384601) (lf 1384601)) (node (lf 1532083) (lf 927853681478058060) (lf 1532083) (lf 1532083)) (node (lf 17248755873) (lf 6493974567954688507918) (lf 17248755873) (lf 17248755873)) (lf 3195163)) (node (node (lf 1220629) (lf 8043708252224643252268) (lf 1220629) (lf 1220629)) (node (lf 138551150198964) (lf 1144034160575987796) (lf 138551150198964) (lf 138551150198964)) (node (lf 1941731) (lf 990883188224344096) (lf 1941731) (lf 1941731)) (lf 3490133)) (node (node (lf 1279039888305635340) (lf 131955220676686) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1908937) (lf 1022425976460066828) (lf 1908937) (lf 1908937)) (node (lf 974965) (lf 120960776110168) (lf 974965) (lf 974965)) (lf 3359103)) (node (node (lf 11342766245) (lf 9371909858729212428340) (lf 11342766245) (lf 11342766245)) (node (lf 48933972254741) (lf 124809335259198) (lf 48933972254741) (lf 48933972254741)) (lf 2056379) (lf 1144027563976278094)))) (node (node (node (node (lf 1204357) (lf 11543085084) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 918836586618650682) (lf 1417261) (lf 1417261)) (node (lf 1108004270019068054) (lf 127558583386206) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 9335178535360133824700)) (node (node (lf 80999653353768227677749252) (lf 1035953265466703900) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9002857884217955877012) (lf 1080976068808933452) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003056068993060733092) (lf 846773496901402644) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522861)) (node (node (lf 118207768879251) (lf 9371972904725949218860) (lf 118207768879251) (lf 118207768879251)) (node (lf 14161584323) (lf 9371927891819419615318) (lf 14161584323) (lf 14161584323)) (node (lf 8389501005) (lf 1044956070567280672) (lf 8389501005) (lf 8389501005)) (lf 3424613)) (node (node (lf 1297054836503805968) (lf 126458467762266) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1495254455082844172) (lf 1022425977131155478) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 1859763) (lf 1144008872278605868))) (node (node (node (lf 565253) (lf 927840484519739420) (lf 565253) (lf 565253)) (node (lf 130304812884133) (lf 1135009369000935482) (lf 130304812884133) (lf 130304812884133)) (node (lf 12765696389844702937114) (lf 846761401736445964) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 17249050865)) (node (node (lf 1140973581) (lf 112161729380396) (lf 1140973581) (lf 1140973581)) (node (lf 1515577) (lf 9371909873022863589454) (lf 1515577) (lf 1515577)) (node (lf 62129454243941) (lf 990899680093700116) (lf 62129454243941) (lf 62129454243941)) (lf 3506491)) (node (node (lf 5973155865) (lf 138550545711156) (lf 5973155865) (lf 5973155865)) (node (lf 56630687948871) (lf 8855473103149164445786) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584211023) (lf 140750106263600) (lf 7584211023) (lf 7584211023)) (lf 3441009)) (node (node (lf 99517145063587) (lf 139654083887216) (lf 99517145063587) (lf 99517145063587)) (node (lf 13893165199) (lf 1044959918857977888) (lf 13893165199) (lf 13893165199)) (lf 16443547829) (lf 14630838362))) (node (node (node (lf 79791760605869320014184452) (lf 1080976068271767580) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1080961228892078224) (lf 1080966173204283450) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 69825364451407) (lf 120958896668684) (lf 69825364451407) (lf 69825364451407)) (lf 3211535)) (node (node (lf 1812111379) (lf 8043618180232095678508) (lf 1812111379) (lf 1812111379)) (node (lf 103916399583387) (lf 1135020364117508174) (lf 103916399583387) (lf 103916399583387)) (node (lf 1080992018976014504) (lf 1153009475872096282) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3293511)) (node (node (lf 14698111123) (lf 119860458373196) (lf 14698111123) (lf 14698111123)) (node (lf 7047028807) (lf 9298240003512342544486) (lf 7047028807) (lf 7047028807)) (node (lf 1657386792527921200) (lf 120958897029176) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 3473785)) (node (node (lf 10847144904496058220550) (lf 8855364995867386429492) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1728595) (lf 140749300326448) (lf 1728595) (lf 1728595)) (lf 66527500640313) (lf 918836587625283642))) (node (node (node (lf 1006739467) (lf 131948912214044) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 981896874993287244) (lf 12550824083) (lf 12550824083)) (node (lf 843875) (lf 5903633724897170210836) (lf 843875) (lf 843875)) (lf 3457315)) (node (node (lf 46732801187861) (lf 963864884029325356) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341883) (lf 1135032458745249876) (lf 8523341883) (lf 8523341883)) (node (lf 1958115) (lf 8560081971703559094304) (lf 1958115) (lf 1958115)) (lf 3490135)) (node (node (lf 10805797007) (lf 14362001492) (lf 10805797007) (lf 10805797007)) (node (lf 6107537483) (lf 140754333827084) (lf 6107537483) (lf 6107537483)) (node (lf 974931) (lf 140753059151976) (lf 974931) (lf 974931)) (lf 3473791)) (node (node (lf 11879653541) (lf 9298140896832749518900) (lf 11879653541) (lf 11879653541)) (node (lf 12544308436063486509076) (lf 140752723673156) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 208915598884980) (lf 1080981565829988357)))) (node (node (node (node (lf 1204359) (lf 12482723868) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 7896134307331279798330) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777753) (lf 140754334580840) (lf 1777753) (lf 1777753)) (lf 14093884496544902529086)) (node (node (lf 112711552868493) (lf 1080990361923141660) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819308695) (lf 1144026463994839116) (lf 12819308695) (lf 12819308695)) (node (lf 108203214782563847118798918) (lf 7010591491709087449108) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277107)) (node (node (lf 14429642899) (lf 9372026947921477763116) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 9371972927815693402198) (lf 1613893) (lf 1613893)) (node (lf 16980517101) (lf 846773497975144484) (lf 16980517101) (lf 16980517101)) (lf 3359079)) (node (node (lf 2885984291) (lf 139652607492186) (lf 2885984291) (lf 2885984291)) (node (lf 15906480269) (lf 1044959918186889238) (lf 15906480269) (lf 15906480269)) (lf 8389599349) (lf 12483338298))) (node (node (node (lf 1613957) (lf 1080962874132037660) (lf 1613957) (lf 1613957)) (node (lf 8707655931444491223180) (lf 8855401027962940342330) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1126020867820241098) (lf 6493974566855176880140) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3416479)) (node (node (lf 3288473613) (lf 119858310889516) (lf 3288473613) (lf 3288473613)) (node (lf 12416622761) (lf 9298140911126400680014) (lf 12416622761) (lf 12416622761)) (node (lf 66527500738633) (lf 1044956069761974292) (lf 66527500738633) (lf 66527500738633)) (lf 3375425)) (node (node (lf 10805780629) (lf 12482936890) (lf 10805780629) (lf 10805780629)) (node (lf 118211393167559) (lf 9298239996915272777818) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194343) (lf 1153025970023153712) (lf 16175194343) (lf 16175194343)) (lf 3539313)) (node (node (lf 125906229436579) (lf 7600896326860307644468) (lf 125906229436579) (lf 125906229436579)) (node (lf 1071970524325265550) (lf 124807187562532) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8121147479) (lf 16107217008))) (node (node (node (lf 1646727) (lf 113255335444508) (lf 1646727) (lf 1646727)) (node (lf 1466419) (lf 1144016568390189114) (lf 1466419) (lf 1466419)) (node (lf 1810649) (lf 1153025967607234572) (lf 1810649) (lf 1810649)) (lf 3227925)) (node (node (lf 10403094675) (lf 7600977387255553949740) (lf 10403094675) (lf 10403094675)) (node (lf 9224218816401005428890) (lf 1035945568885194836) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 909411) (lf 990893083426488346) (lf 909411) (lf 909411)) (lf 3457357)) (node (node (lf 120409073868947) (lf 13691191372) (lf 120409073868947) (lf 120409073868947)) (node (lf 13490512069) (lf 1135039055815180400) (lf 13490512069) (lf 13490512069)) (node (lf 141303419347177) (lf 1153025970560024632) (lf 141303419347177) (lf 141303419347177)) (lf 3219847)) (node (node (lf 15503515811) (lf 981883680853753908) (lf 15503515811) (lf 15503515811)) (node (lf 14698602707) (lf 1044959920468590648) (lf 14698602707) (lf 14698602707)) (lf 13872496542763149099064) (lf 1080966174210916410))) (node (node (node (lf 9597722763) (lf 981902372551442460) (lf 9597722763) (lf 9597722763)) (node (lf 11363716797751741530148) (lf 1144026463994544204) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1892579) (lf 7010456383720266088468) (lf 1892579) (lf 1892579)) (lf 3309861)) (node (node (lf 99516071190675) (lf 1080958476085788716) (lf 99516071190675) (lf 99516071190675)) (node (lf 17114325179) (lf 1135033558256894036) (lf 17114325179) (lf 17114325179)) (node (lf 1859755) (lf 1153022670414479392) (lf 1859755) (lf 1859755)) (lf 3391835)) (node (node (lf 10403111055) (lf 16107044948) (lf 10403111055) (lf 10403111055)) (node (lf 14698520779) (lf 1022413881966198798) (lf 14698520779) (lf 14698520779)) (node (lf 111830139851395718072385586) (lf 990910678431367236) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1089564)) (node (node (lf 15637815465) (lf 9371981916323250487348) (lf 15637815465) (lf 15637815465)) (node (lf 52232775720983) (lf 124807858077766) (lf 52232775720983) (lf 52232775720983)) (lf 141304224719037) (lf 117656804851798))))) (node (node (node (node (node (lf 155659) (lf 1144039658604183652) (lf 155659) (lf 155659)) (node (lf 3959775243) (lf 1144013269855305780) (lf 3959775243) (lf 3959775243)) (node (lf 103367511405016791359471638) (lf 1044959922616074328) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 139104664527037)) (node (node (lf 11476787339) (lf 1144031961552699420) (lf 11476787339) (lf 11476787339)) (node (lf 134702859493557) (lf 8855419052257054507084) (lf 134702859493557) (lf 134702859493557)) (node (lf 107598678076773038304280612) (lf 7010483405318030360596) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162411)) (node (node (lf 98966248267908) (lf 9298122878036193493036) (lf 98966248267908) (lf 98966248267908)) (node (lf 3825606689) (lf 138546787582036) (lf 3825606689) (lf 3825606689)) (node (lf 7584194661) (lf 7969849211738563002400) (lf 7584194661) (lf 7584194661)) (lf 3162463)) (node (node (lf 87971266216078) (lf 125358687682646) (lf 87971266216078) (lf 87971266216078)) (node (lf 14698504331) (lf 124804099981326) (lf 14698504331) (lf 14698504331)) (node (lf 2056439) (lf 120960775340120) (lf 2056439) (lf 2056439)) (lf 11543814188))) (node (node (node (lf 1335443) (lf 14630469660) (lf 1335443) (lf 1335443)) (node (lf 103915460059301) (lf 9298086856935755857978) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564384969) (lf 846758103201513484) (lf 14564384969) (lf 14564384969)) (lf 9445881521099734106302)) (node (node (lf 1171471) (lf 1135039055815114780) (lf 1171471) (lf 1171471)) (node (lf 12819161239) (lf 113257751412814) (lf 12819161239) (lf 12819161239)) (node (lf 131407277777063) (lf 103364025892884) (lf 131407277777063) (lf 131407277777063)) (lf 3473717)) (node (node (lf 2214797335) (lf 12080283700) (lf 2214797335) (lf 2214797335)) (node (lf 97926681079912863791333380) (lf 1080981566367072342) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676909) (lf 7969822198936891752496) (lf 15906676909) (lf 15906676909)) (lf 3309929)) (node (node (lf 11208532131) (lf 139653278580836) (lf 11208532131) (lf 11208532131)) (node (lf 12322920488879339946054) (lf 124809334964250) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 8389566549) (lf 1089620))) (node (node (node (lf 1171591) (lf 981886979388424220) (lf 1171591) (lf 1171591)) (node (lf 7583703085) (lf 8855419042361449857082) (lf 7583703085) (lf 7583703085)) (node (lf 14832853197) (lf 990883186882166796) (lf 14832853197) (lf 14832853197)) (lf 3178761)) (node (node (lf 1187983) (lf 138550008840236) (lf 1187983) (lf 1187983)) (node (lf 34638576050203) (lf 9371972923417646891086) (lf 34638576050203) (lf 34638576050203)) (node (lf 132506789404901) (lf 1153018271696814102) (lf 132506789404901) (lf 132506789404901)) (lf 3178821)) (node (node (lf 1269787) (lf 131953878499386) (lf 1269787) (lf 1269787)) (node (lf 127008023044291) (lf 9298194966416557129828) (lf 127008023044291) (lf 127008023044291)) (node (lf 17114718415) (lf 1153040263674527792) (lf 17114718415) (lf 17114718415)) (lf 3506547)) (node (node (lf 6641602578041397330052) (lf 7896125296833490157620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1695889) (lf 140754334023716) (lf 1695889) (lf 1695889)) (lf 17114783959) (lf 17046741118))) (node (node (node (lf 1253521) (lf 113257751363612) (lf 1253521) (lf 1253521)) (node (lf 12550840499) (lf 8412643151291691417676) (lf 12550840499) (lf 12550840499)) (node (lf 17248788641) (lf 140752253452300) (lf 17248788641) (lf 17248788641)) (lf 3277079)) (node (node (lf 12013756563) (lf 9371864818334892130348) (lf 12013756563) (lf 12013756563)) (node (lf 139100905971885) (lf 1035947767908483156) (lf 139100905971885) (lf 139100905971885)) (node (lf 614443) (lf 140752253567002) (lf 614443) (lf 614443)) (lf 3391829)) (node (node (lf 15944730714125) (lf 119860592590926) (lf 15944730714125) (lf 15944730714125)) (node (lf 14564270277) (lf 1022413881831981068) (lf 14564270277) (lf 14564270277)) (node (lf 16175145137) (lf 140749837156408) (lf 16175145137) (lf 16175145137)) (lf 3473789)) (node (node (lf 3825541157) (lf 8043744285419708792884) (lf 3825541157) (lf 3825541157)) (node (lf 981902380672499858) (lf 127558584074344) (lf 981902380672499858) (lf 981902380672499858)) (lf 2072827) (lf 1135019265344110668)))) (node (node (node (node (lf 548899) (lf 131950456012912) (lf 548899) (lf 548899)) (node (lf 11611234443) (lf 8043699252721969889338) (lf 11611234443) (lf 11611234443)) (node (lf 135804116066455) (lf 127558584336488) (lf 135804116066455) (lf 135804116066455)) (lf 9445872513900345131196)) (node (node (lf 7453250302387237781643) (lf 119854821228572) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759972) (lf 9371972922318135263308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003074085041039229124) (lf 990882087907393556) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3440941)) (node (node (lf 10256777027746147745798) (lf 9298140892434703007788) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 175925618933792) (lf 8855419057754612645974) (lf 175925618933792) (lf 175925618933792)) (node (lf 8389501029) (lf 990910676015448096) (lf 8389501029) (lf 8389501029)) (lf 3514795)) (node (node (lf 104463940632718) (lf 138552827412566) (lf 104463940632718) (lf 104463940632718)) (node (lf 12249124496039062568972) (lf 124809334915092) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056419) (lf 17181671518) (lf 2056419) (lf 2056419)) (lf 94566926450732))) (node (node (node (lf 106501) (lf 983068) (lf 106501) (lf 106501)) (node (lf 103915728511117) (lf 1026922976333430842) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232909840411) (lf 8559955859918876213260) (lf 52232909840411) (lf 52232909840411)) (lf 141304359002353)) (node (node (lf 13892706443) (lf 1144052852273938460) (lf 13892706443) (lf 13892706443)) (node (lf 1107986675349635222) (lf 8855401038958056620110) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076870068535266394278) (lf 990896381558767636) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391803)) (node (node (lf 3825410069) (lf 126455917625396) (lf 3825410069) (lf 3825410069)) (node (lf 1026932878448541828) (lf 8855464095949909688410) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1957999) (lf 972880885416919088) (lf 1957999) (lf 1957999)) (lf 3285391)) (node (node (lf 55528894341157) (lf 139653412798566) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893198023) (lf 1022425977802244128) (lf 13893198023) (lf 13893198023)) (lf 7852433461) (lf 14630469637))) (node (node (node (lf 204817) (lf 927853678659469340) (lf 204817) (lf 204817)) (node (lf 132503030833297) (lf 1026922977675739194) (lf 132503030833297) (lf 132503030833297)) (node (lf 138553297944780) (lf 990893082486964236) (lf 138553297944780) (lf 138553297944780)) (lf 3293449)) (node (node (lf 1450129) (lf 9371756731943835041836) (lf 1450129) (lf 1450129)) (node (lf 11585104751532957843482) (lf 1080977168320561230) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8855486620552901755048) (lf 846764701210902554) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162439)) (node (node (lf 50031738724379) (lf 113263388508236) (lf 50031738724379) (lf 50031738724379)) (node (lf 8486466154191170060422) (lf 1135032458745413732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1657386792662171752) (lf 1044931877553291312) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3408249)) (node (node (lf 8412526040113757855876) (lf 7896134304032744914996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1974473) (lf 124807187660848) (lf 1974473) (lf 1974473)) (lf 2023639) (lf 1035926879402246196))) (node (node (node (lf 1646745) (lf 119852807913500) (lf 1646745) (lf 1646745)) (node (lf 1466531) (lf 9298086866831360507980) (lf 1466531) (lf 1466531)) (node (lf 2105505) (lf 990879888481452046) (lf 2105505) (lf 2105505)) (lf 3490077)) (node (node (lf 46731190509587) (lf 8855364991469339918380) (lf 46731190509587) (lf 46731190509587)) (node (lf 138551150198956) (lf 1035953265466703956) (lf 138551150198956) (lf 138551150198956)) (node (lf 2056429) (lf 846773497706709024) (lf 2056429) (lf 2056429)) (lf 3539285)) (node (node (lf 1279038238836817932) (lf 13825409102) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15638143177) (lf 124809334849548) (lf 15638143177) (lf 15638143177)) (node (lf 958547) (lf 14765490270) (lf 958547) (lf 958547)) (lf 3383707)) (node (node (lf 11879653543) (lf 8412697181293080428596) (lf 11879653543) (lf 11879653543)) (node (lf 12544308436063486623812) (lf 1022435875822960708) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2072701) (lf 125353251864660)))) (node (node (node (node (lf 1335429) (lf 981879282806915100) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 9298077849736501100602) (lf 26941055131685) (lf 26941055131685)) (node (lf 9076770979996205891734) (lf 17181728862) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2089087)) (node (node (lf 81000833945388945089052676) (lf 1080989262411497500) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819308723) (lf 9298239989218691383372) (lf 12819308723) (lf 12819308723)) (node (lf 9003074083391570215076) (lf 990888684977258516) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162419)) (node (node (lf 1253527) (lf 1035922480349102124) (lf 1253527) (lf 1253527)) (node (lf 13624729795) (lf 8486529212276024311894) (lf 13624729795) (lf 13624729795)) (node (lf 8389500973) (lf 140752253616160) (lf 8389500973) (lf 8389500973)) (lf 3457381)) (node (node (lf 1319065) (lf 131956025983066) (lf 1319065) (lf 1319065)) (node (lf 13758980237) (lf 1022435872735952918) (lf 13758980237) (lf 13758980237)) (lf 1728691) (lf 1144008872412823596))) (node (node (node (lf 1155205) (lf 981883680853491740) (lf 1155205) (lf 1155205)) (node (lf 130304812884109) (lf 1144016568389894202) (lf 130304812884109) (lf 130304812884109)) (node (lf 12765696388194831515674) (lf 7010456379322219577356) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 141304291885296)) (node (node (lf 2214731791) (lf 113261241024556) (lf 2214731791) (lf 2214731791)) (node (lf 8120639541) (lf 8412697195586731589710) (lf 8120639541) (lf 8120639541)) (node (lf 66527500755045) (lf 8560172037099036901396) (lf 66527500755045) (lf 66527500755045)) (lf 3522875)) (node (node (lf 10268893333) (lf 139650057355316) (lf 10268893333) (lf 10268893333)) (node (lf 98530627489893313900199942) (lf 9298194960918998990938) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523735143) (lf 7969849220534656024624) (lf 8523735143) (lf 8523735143)) (lf 3457393)) (node (node (lf 125905424130211) (lf 16912449656) (lf 125905424130211) (lf 125905424130211)) (node (lf 16040714383) (lf 140752723378208) (lf 16040714383) (lf 16040714383)) (lf 2023543) (lf 15301910628))) (node (node (node (lf 1187975) (lf 112158239719452) (lf 1187975) (lf 1187975)) (node (lf 131953275011216) (lf 9298239979323086733370) (lf 131953275011216) (lf 131953275011216)) (node (lf 69825364418639) (lf 103363489021964) (lf 69825364418639) (lf 69825364418639)) (lf 3244303)) (node (node (lf 3422773267) (lf 8855274919476792344620) (lf 3422773267) (lf 3422773267)) (node (lf 9224227824150620029098) (lf 1144027563506466894) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 909421) (lf 846773497304055834) (lf 909421) (lf 909421)) (lf 3342663)) (node (node (lf 12550627467) (lf 125358016593996) (lf 12550627467) (lf 12550627467)) (node (lf 5973286981) (lf 9372026979807314968678) (lf 5973286981) (lf 5973286981)) (node (lf 141303419363561) (lf 140750106329144) (lf 141303419363561) (lf 141303419363561)) (lf 3506553)) (node (node (lf 1324114368224616454) (lf 927840487338524724) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 5839167571) (lf 140752723509296) (lf 5839167571) (lf 5839167571)) (lf 13872496543863466164312) (lf 927843786880041018))) (node (node (node (lf 1812045835) (lf 8053751836) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 1080976068271833164) (lf 1482805) (lf 1482805)) (node (lf 811075) (lf 6789077440436839301140) (lf 811075) (lf 811075)) (lf 3178789)) (node (node (lf 83417800140907063963435012) (lf 981879282807242796) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 174830805049402) (lf 1144039658134208596) (lf 174830805049402) (lf 174830805049402)) (node (lf 1958091) (lf 1153018272367902752) (lf 1958091) (lf 1958091)) (lf 3178841)) (node (node (lf 12819112091) (lf 14630469716) (lf 12819112091) (lf 12819112091)) (node (lf 6107553867) (lf 1022398488803180558) (lf 6107553867) (lf 6107553867)) (node (lf 974899) (lf 1044956072580546622) (lf 974899) (lf 974899)) (lf 3506559)) (node (node (lf 12416524453) (lf 9371927873127721943092) (lf 12416524453) (lf 12416524453)) (node (lf 1761367) (lf 140754334285892) (lf 1761367) (lf 1761367)) (lf 208915598884972) (lf 1080981565829988359)))) (node (node (node (node (lf 1597575) (lf 13690830876) (lf 1597575) (lf 1597575)) (node (lf 11068532859376786292772) (lf 8043708259921224646714) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 66526426882133) (lf 5903597691702104670220) (lf 66526426882133) (lf 66526426882133)) (lf 14093884496544902398014)) (node (node (lf 774698310208405636) (lf 126451891093532) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16577454265) (lf 963883575726997582) (lf 16577454265) (lf 16577454265)) (node (lf 108203214782563847118798886) (lf 990893083023835156) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309875)) (node (node (lf 14429642899) (lf 1144008871808794668) (lf 14429642899) (lf 14429642899)) (node (lf 46734143692867) (lf 8855473100950141190230) (lf 46734143692867) (lf 46734143692867)) (node (lf 16175177933) (lf 990888686051000356) (lf 16175177933) (lf 16175177933)) (lf 3408231)) (node (node (lf 3422855203) (lf 126459138850916) (lf 3422855203) (lf 3422855203)) (node (lf 130306960629901) (lf 140754333909014) (lf 130306960629901) (lf 130306960629901)) (lf 8121131109) (lf 12482723847))) (node (node (node (lf 122887) (lf 1144013269854748700) (lf 122887) (lf 122887)) (node (lf 8707709976289488486540) (lf 963872582892437562) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1126020867820241050) (lf 846764700271378444) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3449251)) (node (node (lf 3288604689) (lf 125355869110316) (lf 3288604689) (lf 3288604689)) (node (lf 12416622745) (lf 9371927887421373104206) (lf 12416622745) (lf 12416622745)) (node (lf 66527500738601) (lf 140752253517844) (lf 66527500738601) (lf 66527500738601)) (lf 3408193)) (node (node (lf 12416393365) (lf 117660227125306) (lf 12416393365) (lf 12416393365)) (node (lf 127007486189767) (lf 9372026973210245202010) (lf 127007486189767) (lf 127007486189767)) (node (lf 17114734831) (lf 990899681972748336) (lf 17114734831) (lf 17114734831)) (lf 3359091)) (node (node (lf 99517413531813) (lf 7896044232040197341236) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695949) (lf 1022435873675477028) (lf 1695949) (lf 1695949)) (lf 8523800679) (lf 1089656))) (node (node (node (lf 1187973) (lf 963883575726948380) (lf 1187973) (lf 1187973)) (node (lf 3959857203) (lf 9372080998813587701818) (lf 3959857203) (lf 3959857203)) (node (lf 17248788697) (lf 990910674673270796) (lf 17248788697) (lf 17248788697)) (lf 3277077)) (node (node (lf 12013707411) (lf 918828887621337132) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 1080981565829988436) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 909387) (lf 1153022670011826202) (lf 909387) (lf 909387)) (lf 3490125)) (node (node (lf 120409073868939) (lf 138552156323916) (lf 120409073868939) (lf 120409073868939)) (node (lf 1646791) (lf 1144046255204139120) (lf 1646791) (lf 1646791)) (node (lf 16175177961) (lf 990910677626060856) (lf 16175177961) (lf 16175177961)) (lf 3375485)) (node (node (lf 1035920284480454790) (lf 1026919677798547508) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14430134467) (lf 140752723574840) (lf 14430134467) (lf 14430134467)) (lf 1024123) (lf 102263642062906))) (node (node (node (lf 10403029131) (lf 1026938369496236060) (lf 10403029131) (lf 10403029131)) (node (lf 11363716797751741530132) (lf 8043744298613848326220) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1859779) (lf 990876590349172756) (lf 1859779) (lf 1859779)) (lf 3162407)) (node (node (lf 810731505810817156) (lf 1135001672419541036) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 2089151) (lf 1144040757645852756) (lf 2089151) (lf 2089151)) (node (lf 2056363) (lf 855787294031331360) (lf 2056363) (lf 2056363)) (lf 3440987)) (node (node (lf 12819062935) (lf 983124) (lf 12819062935) (lf 12819062935)) (node (lf 13893198019) (lf 1022418280012775438) (lf 13893198019) (lf 13893198019)) (node (lf 2023669) (lf 120959433162820) (lf 2023669) (lf 2023669)) (lf 1105948)) (node (node (lf 15637881001) (lf 1080962874669400116) (lf 15637881001) (lf 15637881001)) (node (lf 48934106488855) (lf 1044959921408114758) (lf 48934106488855) (lf 48934106488855)) (lf 141304224653533) (lf 1144031961552699397))))) (node (node (node (node (node (lf 286731) (lf 1144039658738401380) (lf 286731) (lf 286731)) (node (lf 10994520700901422022666) (lf 7600977394952135344186) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 103367511432038389123694614) (lf 140751984681048) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 139104664395965)) (node (node (lf 13624270987) (lf 1026940568519524380) (lf 13624270987) (lf 13624270987)) (node (lf 101716973625493) (lf 981896877006602316) (lf 101716973625493) (lf 101716973625493)) (node (lf 107598678058756990325784612) (lf 990879888884105236) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3244331)) (node (node (lf 1237015) (lf 9371909854331165917228) (lf 1237015) (lf 1237015)) (node (lf 175926021652528) (lf 139646433427540) (lf 175926021652528) (lf 175926021652528)) (node (lf 8389533805) (lf 990896382364074016) (lf 8389533805) (lf 8389533805)) (lf 3244383)) (node (node (lf 104464343318678) (lf 126458199326806) (lf 104464343318678) (lf 104464343318678)) (node (lf 8043708269824413548682) (lf 1044959917650018318) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023651) (lf 140752254074968) (lf 2023651) (lf 2023651)) (lf 11543830572))) (node (node (node (lf 1597587) (lf 15301640220) (lf 1597587) (lf 1597587)) (node (lf 103915460059277) (lf 9371873833230728282170) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564384921) (lf 7010429357724455305228) (lf 14564384921) (lf 14564384921)) (lf 1153061709118619838)) (node (node (lf 1215980696489771014) (lf 1144046255204073500) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 855785096216887446) (lf 1135020364117213262) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 128108608413863) (lf 140750106034196) (lf 128108608413863) (lf 128108608413863)) (lf 3506485)) (node (node (lf 3825410071) (lf 117659824472116) (lf 3825410071) (lf 3825410071)) (node (lf 125907840311491) (lf 9298239994716249522262) (lf 125907840311491) (lf 125907840311491)) (node (lf 16980484301) (lf 990893084902883376) (lf 16980484301) (lf 16980484301)) (lf 3359083)) (node (node (lf 12013838499) (lf 131956831289446) (lf 12013838499) (lf 12013838499)) (node (lf 12322920480632667160590) (lf 140752723329050) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 8389566517) (lf 1106004))) (node (node (node (lf 1237127) (lf 102262634922012) (lf 1237127) (lf 1237127)) (node (lf 7583703081) (lf 981886981401952314) (lf 7583703081) (lf 7583703081)) (node (lf 16980353243) (lf 846773496364531724) (lf 16980353243) (lf 16980353243)) (lf 3211529)) (node (node (lf 10805715085) (lf 139649520484396) (lf 10805715085) (lf 10805715085)) (node (lf 32439015923739) (lf 8855473096552094679118) (lf 32439015923739) (lf 32439015923739)) (node (lf 132506789404841) (lf 990893083158052886) (lf 132506789404841) (lf 132506789404841)) (lf 3195205)) (node (node (lf 32437539397651) (lf 12483231802) (lf 32437539397651) (lf 32437539397651)) (node (lf 127008023109831) (lf 9371981942711529554020) (lf 127008023109831) (lf 127008023109831)) (node (lf 1144046262788341966) (lf 120958090985520) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3539315)) (node (node (lf 8412490009117514285188) (lf 8043699249423435006004) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679561) (lf 1022435873809694758) (lf 1679561) (lf 1679561)) (lf 2089207) (lf 17046683655))) (node (node (node (lf 1384593) (lf 1135020364117164060) (lf 1384593) (lf 1384593)) (node (lf 12148170915) (lf 8486430127586663841868) (lf 12148170915) (lf 12148170915)) (node (lf 2105561) (lf 140746884366348) (lf 2105561) (lf 2105561)) (lf 3293463)) (node (node (lf 14161240211) (lf 927836086876094508) (lf 14161240211) (lf 14161240211)) (node (lf 103916332548268) (lf 1080983764853276756) (lf 103916332548268) (lf 103916332548268)) (node (lf 109412288176133264657432618) (lf 140747823890458) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424597)) (node (node (lf 18143888187405) (lf 125358150811726) (lf 18143888187405) (lf 18143888187405)) (node (lf 15638012101) (lf 124807187365900) (lf 15638012101) (lf 15638012101)) (node (lf 17248952497) (lf 120959433932868) (lf 17248952497) (lf 17248952497)) (lf 3506557)) (node (node (lf 7046766629) (lf 8855401024664405458996) (lf 7046766629) (lf 7046766629)) (node (lf 48933972369429) (lf 17181409379) (lf 48933972369429) (lf 48933972369429)) (lf 2089211) (lf 1135020364721520718)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144046255808168048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758563) (lf 8412634134196832010298) (lf 12550758563) (lf 12550758563)) (node (lf 1108004270019068102) (lf 17181728988) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 9445872513900345000124)) (node (node (lf 1155085) (lf 1135026961187029020) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 9298194953222417596492) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003074085041039229092) (lf 1153011674492731412) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457325)) (node (node (lf 1252047977019793414) (lf 9371927868729675431980) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 4765294659) (lf 981902374564741206) (lf 4765294659) (lf 4765294659)) (node (lf 7315693645) (lf 1153040262600785952) (lf 7315693645) (lf 7315693645)) (lf 3375461)) (node (node (lf 1318945) (lf 139652339056726) (lf 1318945) (lf 1318945)) (node (lf 1495254455082893324) (lf 140752723279892) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2056403) (lf 140753058463838) (lf 2056403) (lf 2056403)) (lf 1135001673023848492))) (node (node (node (lf 172037) (lf 16912449564) (lf 172037) (lf 172037)) (node (lf 130304007577741) (lf 1080966172667183162) (lf 130304007577741) (lf 130304007577741)) (node (lf 12765696389844703002698) (lf 1153002877862707212) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 17249067261)) (node (node (lf 927820697673220230) (lf 98967589650476) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1107989974287171734) (lf 963883578008715342) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076870067985174806694) (lf 855765299369590804) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440955)) (node (node (lf 3825475609) (lf 131953475846196) (lf 3825475609) (lf 3825475609)) (node (lf 1630279) (lf 1026940569861783642) (lf 1630279) (lf 1630279)) (node (lf 7584211047) (lf 120958896963632) (lf 7584211047) (lf 7584211047)) (lf 3375473)) (node (node (lf 88253503491431971867082756) (lf 16107110512) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893197967) (lf 124809335013408) (lf 13893197967) (lf 13893197967)) (lf 16980549861) (lf 14630821978))) (node (node (node (lf 335889) (lf 963882476215304220) (lf 335889) (lf 335889)) (node (lf 97318323159184) (lf 9298185936127558189114) (lf 97318323159184) (lf 97318323159184)) (node (lf 52232909938767) (lf 1153022669072302092) (lf 52232909938767) (lf 52232909938767)) (lf 3326217)) (node (node (lf 1204243) (lf 7527109346167288709164) (lf 1204243) (lf 1204243)) (node (lf 11585104749883086422042) (lf 9298239990318203011150) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1049465172316979368) (lf 7010483408616565243930) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3211591)) (node (node (lf 10404224881745549475850) (lf 13690896460) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 8486466157489772093574) (lf 1144039658134372452) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13577312605488510992432) (lf 140749300285488) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3424633)) (node (node (lf 1368103) (lf 8043708256622689763380) (lf 1368103) (lf 1368103)) (node (lf 1974417) (lf 124809335144496) (lf 1974417) (lf 1974417)) (lf 66528440295481) (lf 1144013270325116980))) (node (node (node (lf 1646761) (lf 125351037141020) (lf 1646761) (lf 1646761)) (node (lf 1466515) (lf 9371873843126332932172) (lf 1466515) (lf 1466515)) (node (lf 140752254075040) (lf 990893082621181966) (lf 140752254075040) (lf 140752254075040)) (lf 3522845)) (node (node (lf 29139004497941) (lf 927836089292013612) (lf 29139004497941) (lf 29139004497941)) (node (lf 138551150149804) (lf 1080989262411497556) (lf 138551150149804) (lf 138551150149804)) (node (lf 1941707) (lf 7969786161343779700768) (lf 1941707) (lf 1941707)) (lf 3359063)) (node (node (lf 1279039888305586188) (lf 138552290541646) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1663051) (lf 1044959917515800588) (lf 1663051) (lf 1663051)) (node (lf 958515) (lf 17181671612) (lf 958515) (lf 958515)) (lf 3408255)) (node (node (lf 12416524455) (lf 8855419039062914973748) (lf 12416524455) (lf 12416524455)) (node (lf 12544308436063486623764) (lf 124809335308356) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1711436586065756268) (lf 139646903238740)))) (node (node (node (node (lf 1597573) (lf 1144008871808172060) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 9371864826031473524794) (lf 26941055131661) (lf 26941055131661)) (node (lf 1108004270018969750) (lf 140753058463843) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 69826438225983)) (node (node (lf 95117487743115) (lf 125352379449372) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416606359) (lf 9372026965513663807564) (lf 12416606359) (lf 12416606359)) (node (lf 1892455) (lf 8560081965106489327636) (lf 1892455) (lf 1892455)) (lf 3195187)) (node (node (lf 14429659287) (lf 9371981911925203976236) (lf 14429659287) (lf 14429659287)) (node (lf 14161600707) (lf 8855464093750886432854) (lf 14161600707) (lf 14161600707)) (node (lf 7315497005) (lf 140748226543648) (lf 7315497005) (lf 7315497005)) (lf 3506533)) (node (node (lf 1319057) (lf 14630715482) (lf 1319057) (lf 1319057)) (node (lf 14832738501) (lf 124809334931478) (lf 14832738501) (lf 14832738501)) (lf 9224480056518695862450) (lf 12080685108))) (node (node (node (lf 1220741) (lf 1026919677798285340) (lf 1220741) (lf 1220741)) (node (lf 6936768500368374268044) (lf 8043744288718243676218) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 104576584825607806998102042) (lf 990876589812301836) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195139)) (node (node (lf 3288473615) (lf 11543412780) (lf 3288473615) (lf 3288473615)) (node (lf 8120639529) (lf 8855419053356566134862) (lf 8120639529) (lf 8120639529)) (node (lf 66528037642343) (lf 990910675210141716) (lf 66528037642343) (lf 66528037642343)) (lf 3244351)) (node (node (lf 12416393367) (lf 112162668904506) (lf 12416393367) (lf 12416393367)) (node (lf 98531217785703672605851654) (lf 9371981937213971415130) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927759) (lf 990896383437815856) (lf 7449927759) (lf 7449927759)) (lf 3482023)) (node (node (lf 99517413499043) (lf 17046683768) (lf 99517413499043) (lf 99517413499043)) (node (lf 113813078204559) (lf 140754333990944) (lf 113813078204559) (lf 113813078204559)) (lf 8523817079) (lf 15301927012))) (node (node (node (lf 1253511) (lf 1135019264605519900) (lf 1253511) (lf 1253511)) (node (lf 131953274978448) (lf 9372026955618059157562) (lf 131953274978448) (lf 131953274978448)) (node (lf 1576329145188302934) (lf 140750105968652) (lf 1576329145188302934) (lf 1576329145188302934)) (lf 3424531)) (node (node (lf 82814444134824463330082835) (lf 837764096744439852) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9224227824150620029082) (lf 981902372551442516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 893003) (lf 990888685379911706) (lf 893003) (lf 893003)) (lf 3375437)) (node (node (lf 14698111115) (lf 126457528238156) (lf 14698111115) (lf 14698111115)) (node (lf 7047028805) (lf 1135033558257041510) (lf 7047028805) (lf 7047028805)) (node (lf 16175194345) (lf 7969849224932702535736) (lf 16175194345) (lf 16175194345)) (lf 3539321)) (node (node (lf 11342766243) (lf 9371873829932193398836) (lf 11342766243) (lf 11342766243)) (node (lf 6107603027) (lf 124807187726392) (lf 6107603027) (lf 6107603027)) (lf 13872496543863466164280) (lf 102263641767994))) (node (node (node (lf 2885787659) (lf 138546787287068) (lf 2885787659) (lf 2885787659)) (node (lf 31339638579221) (lf 112158239785036) (lf 31339638579221) (lf 31339638579221)) (node (lf 811043) (lf 990874391325884436) (lf 811043) (lf 811043)) (lf 3195173)) (node (node (lf 83418980732527781374738436) (lf 1026915279752036396) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564859) (lf 1080990361923141716) (lf 1564859) (lf 1564859)) (node (lf 1958059) (lf 7969822190140798730272) (lf 1958059) (lf 1958059)) (lf 3277145)) (node (node (lf 12819112087) (lf 15301640276) (lf 12819112087) (lf 12819112087)) (node (lf 6107521091) (lf 1022407284896333838) (lf 6107521091) (lf 6107521091)) (node (lf 811059) (lf 140752253861950) (lf 811059) (lf 811059)) (lf 3539327)) (node (node (lf 15637749925) (lf 9371972909123995729972) (lf 15637749925) (lf 15637749925)) (node (lf 52232775721031) (lf 1022435875957178438) (lf 52232775721031) (lf 52232775721031)) (lf 1711436586065756268) (lf 1080981567373705302)))) (node (node (node (node (lf 1204363) (lf 13825064988) (lf 1204363) (lf 1204363)) (node (lf 11068532859376786292748) (lf 8412643141396086767674) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 66526426865737) (lf 6493893502061884063756) (lf 66526426865737) (lf 66526426865737)) (lf 14093884496544365527102)) (node (node (lf 918813498284261508) (lf 1135033558256893980) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416508055) (lf 981897974504915022) (lf 12416508055) (lf 12416508055)) (node (lf 108202919607636519910162470) (lf 1153022669609173012) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3375413)) (node (node (lf 1761431) (lf 102266661453876) (lf 1761431) (lf 1761431)) (node (lf 55531042021443) (lf 1035945570093285462) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175177901) (lf 1153018272636338212) (lf 16175177901) (lf 16175177901)) (lf 3424615)) (node (node (lf 3422871587) (lf 131956697071716) (lf 3422871587) (lf 3422871587)) (node (lf 8707854107422429315212) (lf 1022405086678351898) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121131093) (lf 13691297868))) (node (node (node (lf 188423) (lf 927843783054671900) (lf 188423) (lf 188423)) (node (lf 8707709974640019669132) (lf 9298122885732774887482) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1126020867820175514) (lf 7010483400919983849484) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3514795)) (node (node (lf 9731956877) (lf 126455380754476) (lf 9731956877) (lf 9731956877)) (node (lf 101716906541208) (lf 8486529207877977800782) (lf 101716906541208) (lf 101716906541208)) (node (lf 66528037642313) (lf 140747421237268) (lf 66528037642313) (lf 66528037642313)) (lf 3440961)) (node (node (lf 14563877013) (lf 119859250413626) (lf 14563877013) (lf 14563877013)) (node (lf 127008023060679) (lf 1135026961187274842) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194319) (lf 891809489551409200) (lf 16175194319) (lf 16175194319)) (lf 3391859)) (node (node (lf 125905692598437) (lf 8043618184630142189620) (lf 125905692598437) (lf 125905692598437)) (node (lf 16174932173) (lf 124809335046180) (lf 16174932173) (lf 16174932173)) (lf 8523800663) (lf 1106040))) (node (node (node (lf 1253509) (lf 981897974504865820) (lf 1253509) (lf 1253509)) (node (lf 3959840787) (lf 927853679062138956) (lf 3959840787) (lf 3959840787)) (node (lf 14832836769) (lf 1153040261258608652) (lf 14832836769) (lf 14832836769)) (lf 3162391)) (node (node (lf 14161191059) (lf 7896125292435443646508) (lf 14161191059) (lf 14161191059)) (node (lf 103916399665325) (lf 117655797940308) (lf 103916399665325) (lf 103916399665325)) (node (lf 909355) (lf 140750106083354) (lf 909355) (lf 909355)) (lf 3457359)) (node (node (lf 981886983751221386) (lf 139651667968076) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14564270279) (lf 1022395190134030348) (lf 14564270279) (lf 14564270279)) (node (lf 17248952557) (lf 1153040264211398712) (lf 17248952557) (lf 17248952557)) (lf 3391869)) (node (node (lf 2751782949) (lf 1080962874132299828) (lf 2751782949) (lf 2751782949)) (node (lf 14430134419) (lf 140754334187576) (lf 14430134419) (lf 14430134419)) (lf 1040507) (lf 112159112495180))) (node (node (node (lf 11476770955) (lf 1080981565829988380) (lf 11476770955) (lf 11476770955)) (node (lf 11363716797751741415444) (lf 963882478497087564) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1859747) (lf 1153006176934510612) (lf 1859747) (lf 1859747)) (lf 3227943)) (node (node (lf 83572884127876) (lf 1144008871808499756) (lf 83572884127876) (lf 83572884127876)) (node (lf 4228325425) (lf 131949449314388) (lf 4228325425) (lf 4228325425)) (node (lf 1663147) (lf 120958896832544) (lf 1663147) (lf 1663147)) (lf 3473755)) (node (node (lf 12819062927) (lf 16912449620) (lf 12819062927) (lf 12819062927)) (node (lf 14698537163) (lf 1022425976594284558) (lf 14698537163) (lf 14698537163)) (node (lf 2007267) (lf 140752253911108) (lf 2007267) (lf 2007267)) (lf 117656804573212)) (node (node (lf 1400875) (lf 9298239976024551850036) (lf 1400875) (lf 1400875)) (node (lf 52232641372183) (lf 140752723689542) (lf 52232641372183) (lf 52232641372183)) (lf 141304224653501) (lf 1144031962022789206))))) (node (node (node (node (node (lf 548875) (lf 1144040758115811430) (lf 548875) (lf 548875)) (node (lf 11611234467) (lf 918836584202731578) (lf 11611234467) (lf 11611234467)) (node (lf 119311441649815) (lf 140752723837016) (lf 119311441649815) (lf 119311441649815)) (lf 139104127525053)) (node (node (lf 11476885643) (lf 1035947767908483100) (lf 11476885643) (lf 11476885643)) (node (lf 134702591025301) (lf 9371927886321861476428) (lf 134702591025301) (lf 134702591025301)) (node (lf 107598678076771388835266596) (lf 1153009475469443092) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375405)) (node (node (lf 47830433718291) (lf 8855419034664868462636) (lf 47830433718291) (lf 47830433718291)) (node (lf 175926021652512) (lf 1144052852273938516) (lf 175926021652512) (lf 175926021652512)) (node (lf 7584194637) (lf 1153025968949411872) (lf 7584194637) (lf 7584194637)) (lf 3318163)) (node (node (lf 104464343318670) (lf 131955757547606) (lf 104464343318670) (lf 104464343318670)) (node (lf 1679437) (lf 140752723230734) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 140751984640088) (lf 2023635) (lf 2023635)) (lf 1026915281966759980))) (node (node (node (lf 1597603) (lf 15435874332) (lf 1597603) (lf 1597603)) (node (lf 103915728511141) (lf 963872580610719802) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311374549144) (lf 7231790286609372577804) (lf 119311374549144) (lf 119311374549144)) (lf 1153061709118554302)) (node (node (lf 9961593089371192508422) (lf 138546787581980) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1107989974287270054) (lf 1144027563506171982) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 131407143297191) (lf 7305766418486741418004) (lf 131407143297191) (lf 131407143297191)) (lf 3522869)) (node (node (lf 5972893719) (lf 119858847760436) (lf 5972893719) (lf 5972893719)) (node (lf 918844288368394372) (lf 9372026971011221946454) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16980484269) (lf 8560118009296671146032) (lf 16980484269) (lf 16980484269)) (lf 3391851)) (node (node (lf 8338730055520019054755) (lf 15436021862) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12322920488879339945998) (lf 1022408385615937568) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 7852564565) (lf 14362386518))) (node (node (node (lf 1368199) (lf 1135009369000722460) (lf 1368199) (lf 1368199)) (node (lf 7583703057) (lf 9298140900131284402234) (lf 7583703057) (lf 7583703057)) (node (lf 139103053766861) (lf 990888684440387596) (lf 139103053766861) (lf 139103053766861)) (lf 3227913)) (node (node (lf 11879456909) (lf 7600869300864496861228) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957909034) (lf 9298194954321929224270) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1080992019110461640) (lf 8560145016600784257046) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3293509)) (node (node (lf 50029725442067) (lf 138550948364346) (lf 50029725442067) (lf 50029725442067)) (node (lf 7896134315035445444742) (lf 9298240002412830916708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974385) (lf 1044956071641022512) (lf 1974385) (lf 1974385)) (lf 3252619)) (node (node (lf 8412526037914533249156) (lf 9371864822732938641460) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1974477) (lf 1044959919260631078) (lf 1974477) (lf 1974477)) (lf 16577781975) (lf 17046757502))) (node (node (node (lf 1646737) (lf 1144027563506122780) (lf 1646737) (lf 1646737)) (node (lf 12148170899) (lf 8855365009061525962828) (lf 12148170899) (lf 12148170899)) (node (lf 1777825) (lf 990873291411587086) (lf 1777825) (lf 1777825)) (lf 3326231)) (node (node (lf 7748434236364146507923) (lf 7896134299634698403884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1135011022429913260) (lf 119854821228628) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1958125) (lf 846766900636844064) (lf 1958125) (lf 1958125)) (lf 3473749)) (node (node (lf 1279039888305635348) (lf 126457662455886) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1777865) (lf 1022424876948422668) (lf 1777865) (lf 1777865)) (node (lf 9445818464107210014896) (lf 120959568150598) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3539325)) (node (node (lf 7046832169) (lf 963869284357554228) (lf 7046832169) (lf 7046832169)) (node (lf 46734814781461) (lf 17181728956) (lf 46734814781461) (lf 46734814781461)) (lf 2056411) (lf 1135020364855738446)))) (node (node (node (node (lf 1138821) (lf 139646903238776) (lf 1138821) (lf 1138821)) (node (lf 12550758539) (lf 8855355991966666555450) (lf 12550758539) (lf 12550758539)) (node (lf 972895731106496662) (lf 17181925596) (lf 972895731106496662) (lf 972895731106496662)) (lf 9445872513899808129212)) (node (node (lf 42334217805837) (lf 1144034160575987740) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002839869819446395028) (lf 9371981929517390020684) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8707908163813707907236) (lf 990883187419037716) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3506477)) (node (node (lf 1252047976952643590) (lf 8855464070661142249516) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 13356277955) (lf 9298140915524447191126) (lf 13356277955) (lf 13356277955)) (node (lf 7315693613) (lf 120957017243680) (lf 7315693613) (lf 7315693613)) (lf 3391845)) (node (node (lf 2214830097) (lf 125358956118106) (lf 2214830097) (lf 2214830097)) (node (lf 12249124496039062568972) (lf 140754333892628) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1859795) (lf 1135001673158066220))) (node (node (node (lf 303109) (lf 17046683676) (lf 303109) (lf 303109)) (node (lf 103915460010125) (lf 102262635135034) (lf 103915460010125) (lf 103915460010125)) (node (lf 12765696389844703002650) (lf 990874390789013516) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 17249067249)) (node (node (lf 1187857) (lf 102266124582956) (lf 1187857) (lf 1187857)) (node (lf 1107989973884518550) (lf 9298122896727891165262) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1908841) (lf 1153025968144105492) (lf 1908841) (lf 1908841)) (lf 3473723)) (node (node (lf 5972959257) (lf 12080578612) (lf 5972959257) (lf 5972959257)) (node (lf 47834057990211) (lf 9371972930014716657754) (lf 47834057990211) (lf 47834057990211)) (node (lf 8523751535) (lf 103365904941104) (lf 8523751535) (lf 8523751535)) (lf 3408241)) (node (node (lf 88255274414894044227608580) (lf 138554572243056) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 16040714439) (lf 124805307940896) (lf 16040714439) (lf 16040714439)) (lf 16980549813) (lf 14630469639))) (node (node (node (lf 598033) (lf 981896874993221660) (lf 598033) (lf 598033)) (node (lf 131953275011240) (lf 9371972912422530613306) (lf 131953275011240) (lf 131953275011240)) (node (lf 69825364451415) (lf 855787292689154060) (lf 69825364451415) (lf 69825364451415)) (lf 3195149)) (node (node (lf 1543675923) (lf 837764094328520748) (lf 1543675923) (lf 1543675923)) (node (lf 105016045559963) (lf 9372026966613175435342) (lf 105016045559963) (lf 105016045559963)) (node (lf 1080992019110232232) (lf 990879889286758426) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3260743)) (node (node (lf 12550627475) (lf 117661435084876) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489704943750) (lf 1080990362460094566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1657386792662171696) (lf 1153049059767681072) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3449251)) (node (node (lf 1324080283297005574) (lf 8412643138097551884340) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 1080977173958426768) (lf 1044959919931719728) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 66528440164409) (lf 1144013270459334708))) (node (node (node (lf 7379454317793767374980) (lf 126450682986524) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550824099) (lf 963882476215369804) (lf 12550824099) (lf 12550824099)) (node (lf 827491) (lf 140752253468686) (lf 827491) (lf 827491)) (lf 3211553)) (node (node (lf 46731190542357) (lf 9371873825534146887724) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564735) (lf 125352379449428) (lf 1564735) (lf 1564735)) (node (lf 1941675) (lf 990888685782564896) (lf 1941675) (lf 1941675)) (lf 3424599)) (node (node (lf 10805797015) (lf 139651802185806) (lf 10805797015) (lf 10805797015)) (node (lf 5302231115) (lf 140752723214348) (lf 5302231115) (lf 5302231115)) (node (lf 974947) (lf 17181409374) (lf 974947) (lf 974947)) (lf 3441023)) (node (node (lf 15637749927) (lf 981883682867068980) (lf 15637749927) (lf 15637749927)) (node (lf 12544308434414017740820) (lf 1044959921273897028) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1711436586065756268) (lf 1035945571099918422)))) (node (node (node (node (lf 1138823) (lf 12080021532) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 927843783457488954) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108003719927611542) (lf 140753059471464) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 14093884496544902529118)) (node (node (lf 112711552835723) (lf 1144039658134208540) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819308711) (lf 1135019264605880396) (lf 12819308711) (lf 12819308711)) (node (lf 57731273252903) (lf 1153018271562596372) (lf 57731273252903) (lf 57731273252903)) (lf 3227955)) (node (node (lf 1237139) (lf 1080958476622889004) (lf 1237139) (lf 1237139)) (node (lf 14161633475) (lf 1026938370838528086) (lf 14161633475) (lf 14161633475)) (node (lf 16175177957) (lf 1153049058693939232) (lf 16175177957) (lf 16175177957)) (lf 3539301)) (node (node (lf 2617548835) (lf 138553095848026) (lf 2617548835) (lf 2617548835)) (node (lf 14832738445) (lf 124804636852246) (lf 14832738445) (lf 14832738445)) (lf 2007157) (lf 12080701492))) (node (node (node (lf 1351813) (lf 1035926877187244060) (lf 1351813) (lf 1351813)) (node (lf 8707709976289488486564) (lf 8412679170193105797178) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510733439131) (lf 1153006176397639692) (lf 121510733439131) (lf 121510733439131)) (lf 3227907)) (node (node (lf 2214731789) (lf 117659287601196) (lf 2214731789) (lf 2214731789)) (node (lf 8120639513) (lf 981897976518230094) (lf 8120639513) (lf 8120639513)) (node (lf 66528037642341) (lf 120956211937300) (lf 66528037642341) (lf 66528037642341)) (lf 3350935)) (node (node (lf 14563877015) (lf 113262180548666) (lf 14563877015) (lf 14563877015)) (node (lf 98531217821732469624815622) (lf 1080983765390327898) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523735119) (lf 8560145030894435418160) (lf 8523735119) (lf 8523735119)) (lf 3506545)) (node (node (lf 125905692565667) (lf 139654889193596) (lf 125905692565667) (lf 125905692565667)) (node (lf 131405532684431) (lf 1022408385884373028) (lf 131405532684431) (lf 131405532684431)) (lf 8121147495) (lf 15436128358))) (node (node (node (lf 1384583) (lf 1144026463994478620) (lf 1384583) (lf 1384583)) (node (lf 1080961228892078224) (lf 1135009369001230394) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1576329145188270158) (lf 990896381021896716) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3195157)) (node (node (lf 10134659219) (lf 9371783753541599313964) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 1026938369496236116) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 892971) (lf 1153018271965249562) (lf 892971) (lf 892971)) (lf 3440973)) (node (node (lf 14698373275) (lf 131955086458956) (lf 14698373275) (lf 14698373275)) (node (lf 7047159881) (lf 1144040757646000230) (lf 7047159881) (lf 7047159881)) (node (lf 17248952559) (lf 990896383974686776) (lf 17248952559) (lf 17248952559)) (lf 3187075)) (node (node (lf 15503532199) (lf 963869282075836468) (lf 15503532199) (lf 15503532199)) (node (lf 6107619411) (lf 124809335210040) (lf 6107619411) (lf 6107619411)) (lf 13872496543863466033208) (lf 1026922978682372154))) (node (node (node (lf 1812062219) (lf 139646433132572) (lf 1812062219) (lf 1812062219)) (node (lf 31339638464533) (lf 1135019264605585484) (lf 31339638464533) (lf 31339638464533)) (node (lf 1876195) (lf 846761402273316884) (lf 1876195) (lf 1876195)) (lf 3227941)) (node (node (lf 83418980840614172431630340) (lf 1035922479140995116) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 17114325179) (lf 126451891093588) (lf 17114325179) (lf 17114325179)) (node (lf 1859787) (lf 990893083829141536) (lf 1859787) (lf 1859787)) (lf 3359067)) (node (node (lf 12819112079) (lf 15435874388) (lf 12819112079) (lf 12819112079)) (node (lf 13893214411) (lf 1022408384407977998) (lf 13893214411) (lf 13893214411)) (node (lf 679987) (lf 140750239809598) (lf 679987) (lf 679987)) (lf 1089543)) (node (node (lf 12416589993) (lf 9298194940028278063156) (lf 12416589993) (lf 12416589993)) (node (lf 65427317923927) (lf 124809335324742) (lf 65427317923927) (lf 65427317923927)) (lf 208915598835820) (lf 117656670634070)))) (node (node (node (node (lf 1335435) (lf 688156) (lf 1335435) (lf 1335435)) (node (lf 11068532857727317475340) (lf 8855364999165921312826) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526426865689) (lf 990869992742436876) (lf 66526426865689) (lf 66526426865689)) (lf 115457101795695841518534718)) (node (node (lf 918828891447050372) (lf 1144040757645852700) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16577405079) (lf 1026933971449708622) (lf 16577405079) (lf 16577405079)) (node (lf 108203214782563297027211302) (lf 855787293226024980) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391797)) (node (node (lf 1253401) (lf 112162266251316) (lf 1253401) (lf 1253401)) (node (lf 55531042054213) (lf 9298194958719975735382) (lf 55531042054213) (lf 55531042054213)) (node (lf 16980484325) (lf 140752253648932) (lf 16980484325) (lf 16980484325)) (lf 3457383)) (node (node (lf 3422904355) (lf 15301804132) (lf 3422904355) (lf 3422904355)) (node (lf 1695823) (lf 1022413882771505178) (lf 1695823) (lf 1695823)) (lf 8121131061) (lf 13691314252))) (node (node (node (lf 319495) (lf 102260219002908) (lf 319495) (lf 319495)) (node (lf 8707709976289488437388) (lf 9371909862027747311674) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9224362949183415074970) (lf 990879888347234316) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3547567)) (node (node (lf 10805715087) (lf 131952938975276) (lf 10805715087) (lf 10805715087)) (node (lf 1531963) (lf 8855464089352839921742) (lf 1531963) (lf 1531963)) (node (lf 66528037642281) (lf 6789122477532624715798) (lf 66528037642281) (lf 66528037642281)) (lf 3522881)) (node (node (lf 12416458905) (lf 125356808634426) (lf 12416458905) (lf 12416458905)) (node (lf 118211393151171) (lf 1144034160576233562) (lf 118211393151171) (lf 118211393151171)) (node (lf 17114718439) (lf 990910677089189936) (lf 17114718439) (lf 17114718439)) (lf 3424627)) (node (node (lf 125906229469349) (lf 9371783757939645825076) (lf 125906229469349) (lf 125906229469349)) (node (lf 1695945) (lf 1044959919126413348) (lf 1695945) (lf 1695945)) (lf 7986798679) (lf 16912523388))) (node (node (node (lf 1384581) (lf 1026933971449659420) (lf 1384581) (lf 1384581)) (node (lf 11289668610479358230546) (lf 7896134317226884448332) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 2105565) (lf 120955675066380) (lf 2105565) (lf 2105565)) (lf 3211543)) (node (node (lf 10403111059) (lf 8043699245025388494892) (lf 10403111059) (lf 10403111059)) (node (lf 139100906021045) (lf 1135024762163740756) (lf 139100906021045) (lf 139100906021045)) (node (lf 811083) (lf 1153040262198132762) (lf 811083) (lf 811083)) (lf 3490127)) (node (node (lf 18143888236565) (lf 13825114190) (lf 18143888236565) (lf 18143888236565)) (node (lf 15638012103) (lf 1022407284762116108) (lf 15638012103) (lf 15638012103)) (node (lf 17248952553) (lf 120958627856440) (lf 17248952553) (lf 17248952553)) (lf 3416479)) (node (node (lf 3288670247) (lf 98964100251700) (lf 3288670247) (lf 3288670247)) (node (lf 14698569923) (lf 15235514556) (lf 14698569923) (lf 14698569923)) (lf 1007707) (lf 112159246712908))) (node (node (node (lf 13624254603) (lf 117655797940252) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447589) (lf 9298122895628379537484) (lf 103916265447589) (lf 103916265447589)) (node (lf 57731139018789) (lf 6789122476433113088020) (lf 57731139018789) (lf 57731139018789)) (lf 3260711)) (node (node (lf 810731505810817156) (lf 8043744281021662281772) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228325409) (lf 1135039055815114836) (lf 4228325409) (lf 4228325409)) (node (lf 9224444023323630321834) (lf 103364831199264) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3490139)) (node (node (lf 12819030159) (lf 17046683732) (lf 12819030159) (lf 12819030159)) (node (lf 13893197963) (lf 1022435872199081998) (lf 13893197963) (lf 13893197963)) (node (lf 2007251) (lf 140750642462788) (lf 2007251) (lf 2007251)) (lf 139646903238684)) (node (node (lf 3959791659) (lf 9372026952319524274228) (lf 3959791659) (lf 3959791659)) (node (lf 103367511432038939215151174) (lf 124809335472216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304224522429) (lf 1144031961552699399))))))
set_option maxRecDepth 524288 in
private def p26005 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x57c0b28c349d8f32dc0b28c5e8d53176c3544ec59b261c323b4c5db0ed13b0e2d0850b0bdf176c2f7468d8e6a1a326fbc3731b2917c62ed85f09883321c0b18c4099a3321c620816319a1375e1eb844f085d1da62f78df70ed11b7639a86dc99970bc43cc4c3b889e185a618cc311876058c6654c3182be059461846a99bae1aa2760c7670c7e0c1275fc25b04f11c4e13c87130e6a1a8a75ec2eb05213aee174823c9b97372c2bc4eb983ba2f1a615c05b00be0932613c035006600e4615847f184d3ade29c84aa9d6b1cd43894eb38a661262323c7470c8e0142758c7110e9e1d82379c6f30cbb1d5c32e473d8ebe1cf42bc46578eb2195a6f8c0cf0215193e6f8864e9d5f0f340374ead85e226da755c045008e0aba39fc74f0e7e15e234fc75f0d3d3a867558ea1161d3aae227845315713aa608e82aa9d4f011402382aa8deb1b841f6464980a2192437a46778e8e19da752c803100a01ba751c14100dd1bfe2de844f07ae10bc37f870b0d621dcc16584dd0c3d3a862288aae9d3f07fc1654131824a04c42004dd39b2a168c6e94e9d87b20c541a34e8d8bce10f421d84f31d193a6e28985f29d3317942e0853f0c453a5e0ff820103591bbe3a786ee9d2b1c2c36f47278a5e113c2de87269d27032c03746b38d821aca38fc7350e3d1da63b486a90c33177430c8573058d3a462ee82f10c313a3e6e3875a9d1b161c3144e8b89d6139c17d84c89d1317a4305858105a53a1e2848e129d0b16ec29986169d0713dc2c7843e9d030cc424c4e319baa38c273fc2571cfb07dc15e4e7b811e0c841c74e798c92014273bc76d0c2d39d61eb84008beb14bc2fa46418c82185a394c52f0c2d139639484e49ce714ec3104e71888a18342bf84389cdf170c3104e438bd2164c13782711c861102736c3df005139ae0ab875d8bd210ec2c982da8c7318e43ae4e0784d2383a320c5df0ed21db432086390eb61be470384d50be538ae0a18e628def082471545f58bbe375471886f70c2e19042b485f49cd31dac37b4e318bbe10c421784db1c61370e2f4815b0706370c734461d8bba1872734c5e9041e056c16c4e678a6e1872313c53b0c4d378629e8de09bab176c3b4876d0c8218e43ad86f91ba9399610781531c5b0bd47164e2b8bd20be47154e638bd209a417a82d49cc313d472f4253823a0612127c25300ca093a72fc5e905ee132272ec5e905ee18a272dc5e902ae366a72cc5cb023a0aba72bc5cb055d105608e840f882a161c207437b86fe0dec01445ed8bba17b47068e558bba16ec2998618893f11c424f4e5388f215041a285c70959394628885f78b4617da315c62b0c45393e0f781e90919393623c847d03b51c9e39386168e4b190439284e48d1f1b6c385868e8c7b18f437f4e4b8a22392622885dd1c8e17b43ad86410dee1da435f4e4788a20dcc29b85dd0ad215ac30b8dc5085939163af86f89c870e040144e41841238262f482691c1138fe30b8dc59b8a1be271ec089062e03940144e3b85c2149c11b4e39811a08e271bc2430a9938d6258849a9c671c743b74e318ae2185a717c47b08fa00a2716c5e91c5709a416d4e298b7a114c30b4e278ec61b6639a86d89c4b1124292860e9c4714241b78e21811e0e3270fc54d1c3b1d743af872e9c37364c3964e198a52378270bc52f1c2b177430c4e138486153a657c4770b5a147c2464c599a0e32bc0b28c589c2311dc2918de09c1f172c08e82a89c1b37dc3b44e0b8b26105a38ec74f0e39382617a82d29c0f177c216856b0be1380e27884e71c0538161ec85cb023a105a30bc5dd0c2d380e2d6848c9c0310b41c68dfd9bfa1bda6ffc7691bfb1dac36a4dfb82820af26fcc6f71bef1dac3ad46498e561922070c26d0b2a03841544df5808e128c0ed4df3806e07a40d181c69be31d643374def87b210ea06dc0dd01b616526f6c26305a537ae13082a89bd30d6c1d783ce9bcf16242c9840c9bcb11e425384fe9bc7068c0e24de18bd2082427f4ddf808e07b403740fb81b203ea6eec0d9027603ea6edc3690abe133a04dc033013519d63ac86748d971d5c3654dd9878a01ba6ebc6410beb1d6c2fa4dd5885e10c42b58dd389aa17d26e8c209047a08dc16c807b018e027231dc1ab0c75373e2f1851f0b5a182a6e6c36900dd372e39f874f0d5936be06b81008daf179c6d7463b8642169c047846f090e1c4431d868b0dae369c271838e9b9305440aa80289b3b0f642f38d9d08820e041a44dc78ed61aa26e2c6390ed9370e2c984409b1f363c2204dc1867e00a26d3c5151b4d36fe08e84109b7b098c148448b88ee122a6ddc6610e8e194a6dcc5cb0b2936de2f38379087d1afe2ee853706e6185c2b8842c8c7f18fc35f4db584d216526d9c5f309ae0b1a192c325005136c62f383d91b5f0df421c4da98bd209a416946ab8bba36a4320875b1b461aac31c876d0c3618742b484d30bdd368e164856d1b4536b63b68dab8ebe1aaa6d4c5dd0d521da416485730c35369e047821e9b4b11bc0d584869b470b2c26b85ee9b430d942674d9f8bba1bdc37c86410c721d6c3b685ed09a6185a6cec37d1b370f64220472789ca1db43af87269b33166428885ee9b2f167c15985d69b2b177c1ea842c9b271dac3b44d918c7a1dca6c7c3df07c200a2264c5c50c51095e031806904ad131e263806d0991) (q (ReplayFast.packedGroup 6 0x3dae2db85d6921f142c289890e9ed30f542174f678642121a7b2c2631da637b21bdc37b09fd3b8e2d88ee29ec717bc706861a9ec31b8c3b64f5f8b8e16527aec5211eb716c42454f5989be10b27abc07900511bfe0a586fe9eab16942f74f53883610027a8c41b07d53d3e289821a9e9b07042464dd59baa186a7a5c5a50be13d2638185d69e8f16642d18afc9e8b1a143ad4f4387ae0f5456d4f41895e1232118c23109fd3bf61e98efc9e7f070429184929e7b13542f74f3b85be184279cc4190562175a79bc3d307d53cd610482d29e67098c2ca42758dca1c0c39f83ed04ea175a798c5b50b323c7a797c6390bdd3cb61048dec9e5701f404d4f2987aa3c626dfc3791b7d3c9e33581689e4b1654791c311064d3c862e0853f0c413c7e6cf842d09aa136c78ec5ef1c1a185a78cc5a30e8a367c216876d1e313c6e6c9842d1e33136c30b4f178b4e0f4c1f586e70dc23ad4367848107fe3c56257832d09513c4e2578f118832174a787ce0d0bdd3c3607883ef0bde3c2e37487649e1317bc747ce8f05913c1e36c86e69e0b166c1eb841b1de13c0e2248ed89e030dac2544eff9c8a10b277ec41b07fd3bee28f85ad0c113be639d8ef78ba63bd637687489de71c7c39d4edb8a3e3b6a778c3211b453bbe31c874a9ddb166c25985d49dd707ec2674ee98e061bea773c13b01fd3b962598d8f8a1a363a6d1cda30ead3b8e0e0828a9dc31db472287569dbf144c2f74edd864235f23a2ce450c721d1276dc5ad09153b6629286089daf13b43044eb389023a7e1f58e9b8dd21c5274bc5110bdd3a066fc85f09ce337e42f74e0186fa111421c4df18a8639ba6ebc3d71ba70dc42164dd1865a0c8a6dfc4430871072e0f881ca899707e42654db386e610b26d1c3eb1b3b1b9437d4d9587b210e26c7c3210901358e0fc84ce8ed7150c310475f9ac617446c347598836174a3abc3711b291c9e2ee87268e9f177c700474d8bd237423a3c5db1b651bfe2f086fe8e8b176c6e947438bce363a3a0c5db1b451cee2df8e808e6b179c73847338092367235fc4510d7d1b7e23886de8e57172c6df4723807a37c238cc4711d651c462ee8dd68e1f00bc74b470b8bc23a7a315c5db1d3512762f2862a893311c424e42cb8bc20b2a240c46f090103ce01680f2864711c424c41ad805e06b20e8c031064502460158090812700ac049410b807a042a087c03d021d043601e810c821300f408440f7805a03da052c03b0149029e01d80a6807f00fc0e841cf807e073a0d7c02f035d074e01f81d281eb00b407a433580820cd219bc041066d0cce02083328c37177430d449b88e2126a344c75f0d111b8e3af86e28e131d7c38746858ed61a12376c76b0e311b3e3b586ec8cff1cac33f46c18e561b3a32ac7470ca900363a3800c8cfb1d1c33e46618e8e198232cc7470cb11a9e36086a68d231b04348466d8d8219b2378c70b0de11ba638586e88db71c2c36d466b8e1619aa272c73509c9068639a81a08e0f1cd439940d58e9e0352381c74f0e991a863a786a08dcb1d3c37246d38e9e1c4235bc6b70e111b2635b86c88d8b1adc36946718e0e19c234dc7070e451a0638386808cf31c1c33c464d8eb2193231ac7590c691a663ac86c48cd31d6433446838eae1a0a102c75704091a5e3ab87028cf71d5c33d45798e8a15e234ac7430af11a4e3a085788d0b1cec2bc425f8d32097a341c69304bd19c634d825e8cab1a5c12f464d8d2a097a102c6830409192e3428204834319c40d040d58caa0352028c64d00a1191632580508c87191402846378c860142006c637001918d631a800c9c6b14b42388e348df31db43af86f90869399e2ee8e66858f178416342c98bc20b22166c5e1059917ce2ed85f29b33176c6cc461f8bba187a218c5df086110d62ef8434885b177c216442f8bbe10ba219c5df0865120e2378482890b11bc242448788de121a31dc5150c753ade23c8eb69d3b012474e46278bca189a739c5e51ce539be2f28e6e9c9f11dc7274e3b841238ea712c5e31c4938a629b8e289b37179c6cd4def8bce37ba6f6c5e91bd9378e0f48de29bbb00d46ee40fb806a03ea6edc1fb1bb5076e02381da869701241a5434f80920d3a1a4c04906910d1e0248346869b01241a646258bca1892311c5e50c4518862f286208c53179431444c98bca13220e2c037038910f62f3843c8877179c21d42db8bd20b6a220c5e7088110e62f38438887f179c21f460d8bc6183204fc033013d0276019809c834f11f40d34101806a040207ec03501f902b602180ac895b11e42564daf806a36ba050c033014103fe01a80fe820700d4081448d88ee1232248c477092112ae23c84aa895311e425441c3806e070a0e5c0370395071e01b81c6839300dc0e4432780720c9a195c03906550ca601c832885a717a416942d58bd20b5216bc5e905ad0b662f482d8891f11dc247449388ee124a308c5e30c21183e2f1860e8c17178c30546098bc61822741c5e71d0539360238e4c9dab021427f48c3935e090c4614315869611ec18a85949da713e4107820d0b2a3b461ed83dd0051364627c84f7011638ba6a9cd011aa60c0c69846df8a66126a1d3c5dd0a6e0e9c30f8d910dbd339e68c830119cd3b3e13482f51cb13b36024840e9d97358c1818d149d9314cc4d44cab98ae32ac0b28d04986b) (ReplayFast.packedGroup 6 0x208c1b8881f0c1620ac60a8d8d10321d7c17188110a2a07fc3138f87104a12cc4138f21105e14dc7eb4f8786e20f5480a848b06323e1c37386fd07d610b420d845110423574417462785de0bc4313882e9f0f145464e475f895e206c1b8881f07aa177c4159015102e0acc12d8693104a122c246875f03521bac35382788d274054237850d064232743494d8d8a32182c7c382df1b1a2042792c1a90356369624688249b1b206c1b8881f07aa363437d842d086611440a18f83105d363640d8515102e12bc40f90150da61b943af848b104a0c846d2475f903e0f54415901506320fac20c841b104235742e5882f204e1144035806d057a1d7a36dcf03103608544148519103e182422288230db620941b883d51ffe10b431e87731e4a20846ae882f1b1a3a1426188269e4b3c0c40d821510521464304844510460dc440f83d510561b6c4128fff085a1bec3778c15202a106c6d183ff0632122c261882706623c927ffcfff105e17147394fff88a23c961e0881c8db70dc480a850d06421b6a6aec53b1cdd08564158f031036405428382151b9e18344128445096e207c411832106e21b6e24087150db60e2210ac2150a4e181c40885471a9f093c1218d48982b16dc7ff882686d720ac25b901505be0dac40b873103561b4c24142158a8e3c0c40d882b0bc61824222882306e2085460a84b7096a209441384770916123418c81a91a9e20446ae881905be205c12782b3048634a40f982bd0b9209a40358f249abb204425a8827205a206c1b885df0a0e07fc6ae50298ba20faa6aec8110a8e093c121821b17a21c943434d4f8352141c80a82e31f0e205c40c82b304b609e43518c9d8db20e2260ac2150c121114411881f07aa177c4159015182a35744138d4f10220b8c7c3881710320acc12d8c9d1fff16d48144d4f842a08446a74d5d905635746a7c8110a8e093c1218d4e842b3c0c40d8609088a208c1b8881f07aa20ac25782150dfa1d44216902b105e3c8441385b7202a174c20d8fff104140ae3b88751095e207c1ea85df202a16d42978451089e175440e85d31c2a2084158841905de40ac41384710d260964707502b868a105210ac4af1e06206c304844510460dc440f83d50bbe20ac80a8215104e40b4815881105c63e1c40b881905663c8441785b505e21754817cfad1c2940ae38383710a0e0dac8158818a05b14bc814502b83fe407c814cf21105d0dae121854d0a5614bc311882e842b1c1c36c84af0a0e20ac24a84710a5a13941b5838f1aba204410a854c9abb16dc238901505c63e1c40b88190566096c64ec73d0e9617521b5c547098e1c1c257881f10560c6424981f52052133c40c806b06d607fc40882e3102e040c15e82b3193a0fa46ae50298a0e3e1c71b8810a04f3c8c193830f0819409675a86fca0471b6c38a50218c623c0a80fc52f05e23f5a80ec3311c52114c3b886dd07451cde36d8736a037090c182501983fe0b1a80ad0151055405e0ff8810a02b167440f50138a7e404617d84c89fff170c7ff90130baa12d480850138b8616dc808c82705f63fe27ffc2b10566205c17d8ffe9c3714bc2da84b71c363852801d0030ee1403e1318dbd051604ec07e47098e121cba7e4cfc90edd403625b900b8906401c2ea5009896e1202803c7090e95401611f823b036a082c01450038e0e1532800c5050be53d362918f4c9fff09847074f658bd23d9270dce1b0a950446011801d02223eca7fec0db0ab704e407e40f5816e00ac01e80cf0c86195c07a45558ab6155427f40f582ca03d27fdc5b109251b1636286669ff314fc3144f8d80d23e32004c1090012073a7f8c5c51fe13fde1af834c9feb12c458e467b8cf6073a7f9c0d701f93fc617d86249fdf0d443234fed8a0a3d527f5c5c50c5a1892705c5cb023a382c72c43998a4e16bc30842ad87260e6427f42a5855a16241524f7b83f63dea7f4c3b101593f9e07185949fcb09842ca41a5834a071a244c48909a13f8e06c80fc9fc3172c2084fdf80f602727eec26d005118666c98dc70c313f6e35d86b91b56364c30c4fd98b2216141554fd78bc23f5427286af0ee218627eac56f0aea3f4e70a8fd19b5a0b1a7e7c37d088137067688fb3081a04646e04fcd83e2071a70fce1f0bdd3f2e0f981c48dc71b8c3a54fc98e0617527e3c44f132d3f162278f309f87169c2d4859b13bd3f062698e149f7f15cc1634fbd82760a0415e4fbb8b9212b25e2cbf5178a125c6014fb980ca018c15e4fb787ae0f4c5744fb59f6a280c2d58b049f6b16742cf89e09f673b442084f0d8b4a3c32719c5bb1caa38cc38c4fb18b2610427d7c20709fd3eb6381876e9f57065c0d64229845207127d2c2091f4a3e1a6dcc5e904d236e27d4c13d02053e9e5808a9513fe2d2431d89189f4b160416c4fa39c1a17ca7d0ce0d0be13e7e06280a09f3b15040ec84ac9f371a8413d4f998b5e0b7c131860b09de0b627cbc0f104f53e562cc85f09f27168c76f4f8384d20bdc7c186229f2314347b34f8f84b60b227c6c06304a93e2e1b8838e9f1316d430d4f878a4e0b843054f858a2217ca311c5c505ee188a7c1c4f505b53e060d4827c9eff018c07e4f7d8a82171c1a284a89ef70dac2684f7981e222927bbc1ab0b52120a7bac5a30be13dce2d7860a9ee30ac41544f6f9dca26727b6c5b10b29))) (q (ReplayFast.packedGroup 6 0x3bce2648215105a141480a853f104e11c425a8ef30bdd409e376875a9de73bcc3b15007a00e379c41785c30a5639721f2c3e50ec5401e6f3882f042a20b428285c3202a17bc3b187070a9620ac25a8c15104d3afe2a18e5c9c8711041c18e429bcf14bc10a882d0a0a379c75f882306fa347c8138593200d40ae1ec840ca04f0df410a882d202a17bc3ad8d931c2a0bbc80387790ef60f7c1f0815705b608341078028a03f3c3c70a500782ae110275fc215105a405428285ef0a5e1d8c3ad871f1b2630ec41090071d7e209a803c52f042a20b43ad8d93187620846f387630e0e14147be84af0a953afe2dd8ebf200d405e1a285c7081930ee2de8c3a9bcf08544168505103a379c80b8e491045405e10a882d202a0f64410900b9e1e38a2792c1d90555379e10a882d0a0a379c40e8e6b202a3c3c7428e29104e208423c8db89cd7085441690150ef21dec2f4845308a2208441183d91cb6055c27e84f70706390c16d859505de171c2f688269bcf347c6f3857f0af608544168505202a17bc3b187610e3e1c0c7358823089e3924410881d1e4a401c413834510563c4420650078dbe3ffe0e68ece9cd70854416852f202a14142bf85ef0eb6364c70a82ef0b0239ac71588209e4b12bc7be88271d7f12d44154e6b9c521b6c40e4e2b9cb6055c27e82da9bcf085441685050a5e405468f8f1c9bc712dc2e94db59e52207a68fc5b51055305617b8ff8902317a46da475f8ede1c0c2e9474d8d661dd470a46db82ae3f3a34fc1db054d127629d82fb09391a4e28782b30356402a301c4b10a5a38da300c2151059121e0ab8e62890b401c2e943e78ba63bd4191436b8d3e1d2a10ad015042a16b42d78825102e20ac1b5862d0c6220bc41485b50a5e0acc25b85030baa1d441f2c7070a950dae1b583e50c1e149c28c88291022093c1218d3087cb0f9440c82150b5a209440f836b1c4a206c190850d0b5e205c2c090150c02111441183d506e20f9c243870d1cd238aa1f3c779035206ac3a6881087cb0f9410a85af102e096c2f085ad104a207c1b58e25103620ac60a844510460f541b8869287cb08542d7881704b616b4412881f06d6389440d832110563054237857f202a183c2938519102220a40ff81ab096e0f94386848487cb178480a8dc70d0a0b341ea81430876208a1b5c215105617e460a86030c0a16b441285af102e207c2bd82b307ca206417088110a1e0dac4148825102206ac28790150ef20f9c3a88eb5090612bc25988271a3e378c75b43e7a02a175477684af104e3adc29c81d70ace032c12643e5982a405412d83e50d5a1dbc1f388291ce620bc17886279c2a137416343e784b61784159846f096e140c2ea87510e963ad434f873d09020f9c13d43e584b617841598c1508de4054162c6a10e061cfc13d83e50bad08562f19015105608543168631105e20a42da852f058a208c22286270c221b6c40c82df05c2205c40882b30ebe3c942578e370baa369638187308ebf090c28482b30b6a1d7c34586bd04360c140fe82ef1cd51d7e15990150d421c0c13c85d50bae096425b84b5104a209c23b85c90b2a0f6440f841b10411b6e29785b5202a0bc470a87710ede1db434686a11b561b6c25784b7104a12340d48da5102e0b8c3af881109c61354121821a9b4b0acc75f46db8ede1c0c3b88707202a38dc2ea881105661b6a313c52f0a02149c28f86271022209440c824303fe12dc17886190e5a1532162cda5095e20ac10a862d105e18c441482c51032189c25b8825091611dc7ff82690bc612d441385c90b2a0c441778de71022090c284848d035214bc80b872f0a9d405e1e882690ef21dec7228689043607f427182db0286054c07284350052113c0ec8ecf10413ffe10a86311052379c40882430a1220ac316882f0a5e16d470a8f878ee21c1c2a74de79056085431888291b4a12d4413862d105e0b1440c86270a5e16d417082090c223e1c224845b1c2a207c40d876d07aa0dc4722842d086611442278143103a208416c83451bcd369641582150c5a20bc3188829058a2064313852f0b6a369471b881105c208243088f870892385440f881b0eda0f541b88e451c5738ac2194f8785de36a271bc5091c6d36962da90150ef21dec398872d0e06364c2ea86171c2a0acc22782ef102e208416f85cb1ec9189e29785b5202a13bc28085270a3e17f44088825048612dc2a687310e5a1b4c6c984831c2a06ac1778ded102d0b1610a8631105218b4417852f105616d41788e150ee21c1c16285010a4e147c4088825048612dc2a642c5842a18b4417882b0b6a18c4414852f05e238543b68dab1c8a1dbc38187710e0e177480a8627095e175415988171b4a1d7c3088449103e206c1ea850708660b147ea84e48ebf1d7c17190169b4b085431888290c5a20bc29784d506e2153440d82430892204417186108c4f189c1b98371103a0eec40d4d8d849e3512313c2150c5a20bc41585b50c6220a429782f11c2a1db46d5876f0e061a8480a86270c221d7c0ff881105c6205c159825b04f217540d484b71b491d7e178901f058e142412d88110db70b8c40b4627842a18b4417882b0b6a18c4414852f05e238543b68e450bba4054224881f10360f542838433203e0b1627082c50e79085610a88290a321b6c25783c1103a3c0c40d8609088a) (q (ReplayFast.packedGroup 6 0x8d611a84ef047d06463378190838f070c82781c6818b031404d430f84c23db2053c30f06b20c9a038c0710162029a773c079017a0272149c29b052616525dbc0d9176d3ae60208fee9c37004400c806e9b9b003c00b806e980f036c07e4beb8a8212aa5f4c2811dcd01fe1408ddc80fb01f403f84fe97b707a48244bd7817a026a1d9c3ad076613fa5e5c5430c512f162dc83d30b3a175c3a486cf08051a062cc85ee8c330bc40ff861887330b8c1cc43b786220caa1dac3b5076e13fa244c365091100fe340803e977700840564bb7827a03f25d9c1fb03e612325d7c08301592eae0658dcc974f01dc0524287850e20da5d2c237047a031c04e4aeb896a2baa5d1c121019e04220f0c1e11d722efa5ccc3971fbd2e265ea830317952dbe23b847d1f992dae07e828c962f11dc23c8b231fea2c5a58ec1331fe509de5c4827717712c6e1cb809c83c307940f08bb695df04ec7f1402f8a4e15f4017860b112b117c308489196ca05945c4486d80f202b241ac06d00ce095207ac0c104a9024605e807908920272017c02f08ca00bc2be852708b21822017c02f15de2ecc171809110f641a4293802f106e11dc23d857d1e060cac5fc84f108f211f441a83c120ce159c1a482bd0456047c09a81db171a03d45b5847708f221b48378bbb17d62f1423f889090db11dc23c886f10da12cc43940f598062efc5cc8bef16da2f1c1a983e903ba03d241ac2e301223ee4834802f106e15f47818b8d112a20d460b489582ca41e47ef8b6e805f0244171858f08f211ec017887b0e560d2a43dc06b112900be17086310c5a0b8c048906915de17fc5ff85850b1e103443d847908fa00bc5d88bab175e0fd40868497174e2c4e0f681da821b11dc23c8b13163a12dc58d402f81220b8c83485ff15de2fe40978c0b20c630245de8bf706ae08ac01781e500820fd45e680bb0c6e19740868301172a0a645f4487b88ee20d46088bfb07ea21fc43d8841110621f41788af78a06386a41ac47708f220d2577c57d0a4e224a44ac06d05790246293857d0122224e23584610c1120e609c81028de72bbc2588af68843042c3798420812302445eb8bda906b20e444984b5096e2242048c2e30a4e41f482a907b112a2e9441a80910bfe417c603409185c6225482a852720fa2e9483d809117452e962be86310c12116444c4895a0f6024483e84f108ee149c5d286310ace416c5c6822b16d622525d2d07b012241541718ba30bfe2e9482f906097472e345e98ba504562dae0b28b6e812341ec1719055025a02442ff8631174a2dac5d1907f81b204025b5c16120be2daa5d2c83510710246171857d04223c0c081810100c6007406c809d174a2dbc0b08090a0ab41f460b907d20a9024605b80730122193e3278190a0fb11dc23c907d0c62131a83ec36908ee11e426681f917a541ee83d8bb297af17fc5eb506b86c241aa83dc5ff175941a623b847903f6133403582bc97f311dc23e8bf8a0b715f429390690c11301e0c6905b180d20d61598834a0f3057c5d25077826a41d62c2858f0821301e5ff85d117ad226660b8c070ba22f6a449c47708f222642598892a0e70b342718432a0e311dc23e81f5038d3ace28683211d6541be1f48bf0a0db2fc41f48c06a0d711dc23d83288ef71de43bd806ea0d313c423b847b0ace305c1138bc108fe2fc41ca832aa0cf09240fd8566a0af07bc1534ea78b0a1644753489b806a415a41cc47708f2225445084b1113520de09d8102906b11dc23c8839106e12c441a50658eda36ac1645063975a2dac0b28161171637745d1506196d605945c54bd997b20c0c5e7505f845641765d68bd706062f3282dcbad16d605940b08b8b20862e8a600c14100de07dc0f9823897f307cc0e34bd397662f6c1818bd2972f2fe460083fb172d41660f581daa0af036403d8e2ea0ab17fc60550538b5a1842828c52f0b6a38527a6c5b11e9919263248420a09f148c245504d861e0ca2825c137080e102e1ae84268813102420585948cdf19bc32b80f2a093068c0e1504784d2172415442d384de08341695045892607d42455043827a03ea804c59b201140fe02280430315379e0ab8e43207d36d66f38db5105d41060ab8e5d86f2110c21e4db5842a20b472e88210b7a1de43bd826905ea40fc411844f1b6940fe0ab903d05b5390e2c98e42a07b13f4106820f0e853d267a4876e9bcf379c4148f318a76397a72ece5d103a379c735c3c11051397672e882f1e62209c2dd8215105a39ac4118f19103d40d60fd813f057939ae10a882d1cba20bc79888270b7640d480a8dbf103614442f785ed0eb60bbc6c98e85207a39aa78cc3d51e3140d61e883d91046207c78cc4511e313cc672e882f042a20b481a83d107b2208c2288f31105540d62e384791cba20bc10a882d0ef21dec2f4903f0b2a40d43ad8e691b261afc41181571c8540fe72e882f042a20b42c090350eb639a46c986bf10460bd4715503d8b0238aa72ecde7105214ec2e18e5ca077146481cc2df1ee540de21a863d0ee638a281acf75103d1cee238873aa067141480a85eea06317bc6fc8db2a00f3b7c70e8e369df317bc77785d2982b170460a4ef38a6211c425a8ef89bcf379c41782f71bce20bc8038ef31055401e295852d0c5217044134ef3a00e20846f3882f1de62074816c5430991) (ReplayFast.packedGroup 6 0x16a2676c24f131a106c0dec1bd05fa0bfc6764cf5a11e10e20decd23060233d208ac1bd022a117c8244e0387aa10ca3aec045008606221afc0a709160d7c0e1411585de17fc14f8114862f0c5c1f1429f82ae1d7427e843c83673de44ff411585c20b7c2ff862d0a3e16b423b82ef0bd2380c7168143022a16cc2e585c903663ed44da85c90b9616cc23583b3214e0a7c0c4505796a6227c48a89f901e2090c64941b39f6a11dc2a284ff06da06cc82290a520ae427e59f8ad3089a2ca282bcda5131906ce7da909f20ae3edc8508da5140622a40d98b3ea14327fc4528acf167642846fb505793d22c4482b8882a13f2cd444f89f920af0f540d9d0a1086904567168153029e09a417082df0a3e16b423b85e91d56204408a802707c639640ec81b29c073ed423b820d05a2427c82b8e030b66172c2e4846b030a0a7c4da90a7849e429c4d890a9896a14b485487310e0617542e982b3083627a2854ce371189429e5a9891513f2090c1598d24a14b2b3c59d844d164d369629684b508363bcc2e98da511dd411659a8b21089a2b2271ec5090e9f023c3a74e03807209a42f48eab10223b4c18883e3022e03841578fb91bbe37d60c9818483874114267848a822b147c2d6909f007211dc2ca80e51c7a0c4427f83e3022a0a9c5ed8df51c0504562d6851f1766070c15e8e03022a37d41575057a13e01b41b290569c9f393c0ed5057838612320dec1bd1dd70bbc3198ee99b5213d42644b1f8b6e14b425a849b1dea17524fec509043906ce1348eab08ee204450083db006e2f6c01482a7055e06cc85341bd8c660bbc8528209037a055c3ae903f05b6118c6f38589030e003c02d8ebf015906f685282dd037927de2ef83d50e7922767278835891a368424941bd8412148c31982ef1ff209a42e28e5f205a38b40a181bd140215fc2cb889d08e220d459c8b59159a27f42ef83d506e616dc21986fb04ea106420d872b164922765aa889d16662b1c4fb83d506e603c421986fb0dca0fb420c841b0e562c7a41ac2ef0a4609a431985c5037a28042cb82091c5a050c295902d12da20d425a8d639ac616dc4f882b30baa1d4438f849b0a6a07347678b0e9ac716dc0a1837307aa24c41598ee89403123424983651b423bac82b48358a462cf450088a707aa0dcc2d580f108661bec38086e50cda0fbc0b58319011a123c11c88351ac506f60db81bd03b60a9c15790a782260af2852c63305de3fe48528157207e0bb46f385b100c2017c01c8037099e1242852c63305de1a7a774c4331dd21752851c06903da03f41474ef38b3a3bca6d2cda51c6d1a7e7fc85e904d2171472f8e8b09ea38b40a782ed0b620c3c34f83e31c1e09fc246849306ca3baa34fc5b1004e0c447fd904504fe1a7a850c0f10b561bec38086e50d4219b41f7816706320bfc7c08492864b06e4192509f892641140e1509d87d234ea84dc5b50b7a2b7277fcc3b07ae113c77f876c9f9701ec04f4ed588923b5206cc26301b12dae2d782d304c63cb416a80d996d603646de8fcb05192dae131900f038a01a40f98b6a9e133b0c3ad8dc71b2616842858f09059615cc26e8e14a133142c2d08482a12f058418446bb8b6a166435d86b91f8318e46c98fc10bdd425621d843d07c20e0c01441a783b2069a849c3df070210e2848c1b5034d423e2c784fe9bb30f246ec508d896e41e67e49050a0cf07ec26850038a5e140c82884b72005188e31184f520cd41be3ad84dd2119417e1ec872aa09f08246d44de18a3a0df46f0473587b236fa307c60f09da1cd2744c52704123a2280ccfad20a13abe1e58eae95d7096c80c4693896e2baa2d4c5a90d253b4e2f48ed2862b012418a474f86e21d3a79bc5a31e6d4136282905e9fd316d47f44bc588362f12088c05d0221407629b901c9fab13647ea4da387aa368a778c5a71de14026223904e861f11dc1874df583de37d2776c5b71dd9068623a81a09feb0d7c83c4fab86d241ba7d2c2df1fe912260fa848883bb07747d5473b8a06402229ac5350e753e761708fa497af17247ce422983e208a2487c505121d1b7e2dd86de8e47048439147198b761c6240ccdb5103121b603c8bd6827304e47f1435986b2413205ec0bd10d940b617d902c9ff317047fc4f3f8b623cfa833c2f71b51099e1339066a11b371c163508b8a7640427b9c2e31ee5422605384a89f433e8470a4e4185c23902843c45108611d36178814b0e9a0b2a7e9c4d309ae3f4a751c1f71d450a1e09d8286a10b0c9c7b68328a1070324050508186ce109a76ac5250c210a1e1438c06975f070c7ad81c4818303040568baf1da941f60638fee973303245cc4bab818602b20fcc1f9175541ee044808709fd41e625083af069141be2b18d62a0cf099401443778a7a0ddc28d84fe82b31d0c0ac8028a0c714441b883889e6717a4799506186de0e2282fc2431dbe387670e854ea0b711ec23c858f0b0a103482ac35b0691150e2a1853f12cd414e238852d0e49413e1bc8525087215fc30850498a3e414a7facded0b5e3fce2778610887f06dc0d340dd827203f47f180dd087d3fbe03d809a9de716fc20d8ef29fd3166478e408b8416022a7f3cd931c513f360b9843c868f0d1c5f5834a81cb03947f34f6d8a42123258dc2ad0139193e1ae806e8127193c049466f81863fa211fc0c91635)))) (q (q (ReplayFast.packedGroup 6 0x3a6c6858547049e231441790b3188e023c4ae50b381423e7c04f8063003a01ec07e81ca8d2309842a384b70d221b4c0d4828e8d2312dc3484e9b9ba2151c6d08d0b0391339e7fd828f063203a41f7471591c6151c824891106421c2439d88ef0e2a1ba474d890d19ce052c40a4e9b8b3a38046d883d11ea22412685c5470c6616bc130852705c60e6422484450a8e178c6858e9b0352268c2ce8503096e120c3868e69042a25744cc90b18296358a74dc29101d225744d1899907aa3a6a857c379073a03247f78e5c8eb316e43ac50ad8ae609ea398c59d0916351c18c90288e2f03940ae46d3979a351c26385c9180e01ac03484d08d23142424187170da61a44398821b09ba15326adce5d21263722389c509035612dc6ad84830ae61c4a14dc29b050d3a6e2ce83210e763a6c1f747098a6212dc28183210e761c242a54ee39aa220dc6504da19ba204544a44d0b84c23cfc7a68e391dc62ecc2e48da08d5f11942358d0a8273090c0ff85090a8e0f540a590ad05fe42c410d81a902720b3435786b10e0e18f4857413984b20a3c09c846b199d42c634386911cd21ce4857c43304af136c2a741399fc604e412b8ceea15b052c1ea824303fe1c2c35786ad0d62371c34686e50c7a1ae44fe8433061202341b68165073a0c641f74cd999b241fc64d4ba5838233c40108ba4a143058c1f74dd18c5a26cc316862f135e18b485082fb205a13247fc852b1352167425a85b7126225b41598ef3163e17544c581cd0ea2382c38f8dd0a14318b44d9862f0c5a42844d750ab84c216c40e08a00a1430bec7fc8261205a1674316896d13523bcc850898aa153073415882a69cdb39746df815502a239b282bc26520ad429e29f85c10955428672c8e0f039a0ac458f509188360fb2162c59d05890d8e1b18326a11f0f541b98432a0af081c8484f53806e00cc11a4cad9ff632b42464e399e7e3d341878311862232b269bc5b91ea50ca61e2832899e33cfc7a68cad86ca0c9a654cdab0e15329e1908cf0822b04543178631136d05ae13e816b035238e210ec08f0a2a087264cc2f51e592d5e6508c5102ca33f21a6c51509c904d60fb824c822b04545ab82f71a6e3cb4104862d126209a42e282db105a41fc0788ff9179604d464c82b3136504d67dc887b195a09a40a980ad026a0624157819303da0af209ac135023a109c1a68ca9194e0fd44c550458412098c16e82d89e5b0b74796503d86e610d2812c5310a9d34de17b8d371dd1403681e8e4305b13fce21d843d0b2613f416c4f79895e39862d883249a6f34dc0ab8e609a6f18b412788c30c5a39841678ff90d3e131c69b8f019e022d645a384b316a13c0682b89a09cc318b47304eeb85b613d427e86290b0e1102730c2ed1b53098c6d2c2f71cc20b6a6b1c3d51a812d5e5ab8e410c65356e281900c9a830dc42194d2780fa0272691cba500f608f2678c503096e1cec384854c96af2d5c3194ced818e02825abc115049e117c5ab4ce79222246448d890d11c612062d38503096e0f54190837119ce12025abcb571789339e8128432992b090c6964bc5839234b25b5cff305b12d5e2ff824f05ea072469a43258a42122c192848c969b06e40144b4399d631140b08cd2912b023c62346cf95320acc4e345a993e60acc59f440b8b72106c2eb41cb99de324c0af8cd483933de44624115839604543168eea822b072c177904f039604540e48eea853f01241a1802883930bbc6d4820f09fa13d4277826905aa2dac1698157029e07242d4840b16b62d3448d8b57053e280a2d4c2691c1e2c4c767440b881615ec44a440b931a16e42d48fb7192a3ed4177840b0562175c6918749039a1b3c157810502f22f14200832d07723694822440b85de0aa4153811302de076c676806d084d072627a824f03920bbc2e48eab16860aa4707840b02de32545a6891b140606ac6734c95883626325a1c5c910f63ee483384a90956075c14e82bd00ba064c0148189068202b2205c5c905de0aa4089816f037a109c2058f00839704540e58d5b16860b7410482ef1ff240b471684c90a5626bc4d981570b3a268425b89a91ac625b25a1c24f11860bbc7fc84c9098e14ac4d782ed1686116c23189a120ae140c2d3854d1a8233c439882ff0da6349c240828107d232525a1cb431a8e415e25b84b116a92d2e0648fee96872d2c5a184b51a8d356e0e586328c072c74147429f8a0612c430187091eed072e08a82ef0bfe0a7c0e546ed8dda1cb2691cd23163e16e459041cb85c20b7c2ff862d1ab6280c5ad891b169a22a412181ab01e2415c12b81030396322a82bcc931a36040401181c89ab718b416f82e10bfe17f42fc826905de356c43d905702820af421381ed1cb1415e73f8fb910f609a47da85e920ae172c72c811d0e563aac0f6858f057a01740c98ed3030a06240a983b30159415e41b82b1211e26342dc841b0bae1d5431f9057031a0c2c12188c4a0af20dc84790a920ae11e42e48811214e0b440a78fef21420c5c1f183cf06220e72853ce2d030e061427a820f015a0ec414e8fba9ab711946ad50a585fe33ba850c5e908f217242a08811062e13fa6adc26905de383c6ad508f93fe229459380f1083632d26adc24f131a106c6ad82fd1a7d3de612189b08b5327fc48c8b4916a612cc2d44d23963e27e448a8b45096e) (q (ReplayFast.packedGroup 6 0x1c0c74d8d4680170bf41818d04800f1bdc060825f007619742d185050bde1d8c383879b000e15442d183d50a0a17bc3ad87630e3e1c1c3b08703033a0adc15986e50dde17442e683eb07da03444a0853f0b8212bc254832d097a12dc1c385050bb6153c26c85310d0a1b0c20181090cca197c338869900160742003c2b7056a0acc2d183d50a0a17bc3ad87630e3e1c1c3b08703033a08441c38e690dca091c003814d0b4614142f787610e061a2c1ea86e517461d8c3838051083a174c1f583ed0ae60c7c18d854b09ba14c4077870508ad03be06886590cee19f407981af03a605240d0800c80a310ac2d185050bde1d84381868b07aa1b945d187631d6a1d6c2ed863700a239e432386450c861a5c364865b0cf203bc2e787310a6206441ba847308ea07441f780d101e6052431a43758d0a1c94069819f0d0506462ed846f21321a140cd81ac81df10ac2d185050bde1d84381868b0dca1d8c75a875b07aa176c2e983eb07da15bc06880f30292115c29887250c96002c0cc909903a1001e2d183d5174614142ed84b7097a17442a4863700a20fac36481d108e6001c0058375040a1c9201dc0c10b460f5428285ef0eb61d8c38387610e061974734840b0076176420e841f01de053621684db0a9503be06085a307aa14142f787610dca2e8c3b1870701de14c42a540ef8a0a15443cd8245048e1cc431b403b8b4614142f787610e06102c1ea875b0ec61c7c0ce8e69007637dc361403b895e168c28285ef0ec21c0c20583d50eb61d8c38f819d0dca1d9c31f86dd08561b0c4a0853f0b823fe425482ef065a00ec182407781a204a40c8403b8a6212fc25e8ba3048e0e9401d8ba700ee194c32886470cd2107c1f680d101de05325d1c02d00620fba361c4af1c2119762d185050bde1d6c73487630e0e0f54219836d09b60dcc7bd865d0b9a152a32ec3d50b4614142f7875b1cd210cc26d837506e6408c1b687610dde1b943b187070a960e1c1ea84b7097a17446e883eb07da074436186cb0cba0cd45d184029ef7168c81185050bde1d8438187630e0e102c6e8854a84bf32547bd419d8bb611c429684b50b6e126c74d8685033a0acc15a80d3039e19fc12f4f7b8182168c28285ef0eb639a41ea843309b60dcc7bd90238a0a406e2f787630e0e3e6e25a854a9ef7150c72f4dd1895e12dc6e84e9b896a16dc2ea4d47915e25046a3901a9c3314842474dd19ba2384649b893b1efa25026e8c5431c323844532c47913351bde06086f714ca374464ac1431b49299621485eb0896168c28285ef0eb639a43b1870707aa358c21984db06e617ac53288cd05d6093c64a46f7885217ac2258e9b1ef61bdc2f582e9123a0acc77180f110311bde0a186f69ef7050c2d185050bde1d8c75a9045126a179424485c51ea338e449f4e9b8b4614142f7875b1cd20f546b1843306e6171417d8bcb129536961348da494cb0bdc2e28ff91796236453284b51c6d37462d188af05f61324295904c9b430bdc77448e191b223747be88e09a8f0bbc7fc416785fe059a06dc0db020134ee1be843c8183374406089b49a170c841b88507193912360af830681833744060848d19cf18c44d84cd9856616ca3e3c1ff043a023c385830102d11d6608e81828eab408c7c547318d2e115a38ac3eb0dd21a52369c0f11dc51af620c872a891b37444db413987b21652060c59d1ba2151c3198da102720304224844512660acc12d895d1332085485880f11f361bea060cdd11b42123406085470c66167436982b304b60854078827b0d3a1a843538e691b8e1af43aa83050616102c177818d131a1cd4129899902860f5483946d39ba204e4499468b8b3a1d6208ac41920bd030624681391b4237442a386330bc6167408a89330566096c4ae821501e209ec771869d0d421a9c2fe82e51cd21af43aa802f21620c14185840b13320bbc0c6898d1bde36c46ca811d20fe062427980c11925123609c8da11ba2151c319868b09191a967228dab0d4710cc348c4e305951a2e2ce8933042a0acc12d80f104f61a7435286a71b8e19ac3aa840b131a1cd44cc814b05920c040b3440b8b3a102a343c3d31ea1123612181391b4237442a38633022a12341728714891b37446d08139091916ce12d8f96891b151c319802f0a4e178c2ce8933042a2574159825b01e23b8c13d85f90d461a743538eb50db239a43aa90b1133212244d1848d0bb2175420c841b0b6626346f783d902861654208829519b112364ae8507095e12d424589ab0632029c2e49061095215044b7448986421cea09cc45f02710d9603d815c827337442a386330b5e42cc76a85251b423a6c685824f216e14241b2848d1a8e04e41448489192634ec1f484651a7d04e674d85471ba23684685824f0b3a42cc85b83650c6616bc29286871a4a20bc130828f027226641bc80dd19de0bfc6df843d07a2050c67390b50e151a1e2a386330a4a16bc3e38ed4891b07fc257848d035209fc10d8d250d161a1c2e886e51b8e34fc39884690aee33bc17f82c686cb42dc2a38dd11b423a6c685824f0c6616bc859852504c2178c2ce90b90da6351c649882f06ca3494348828f091204e48578b2e86cb419c7bd8365213a34fa85ccdd1096e268a85bcdd11b42342c46250b59b8e1b823e3c2b9057609fc7fd80390f8e3762859cdd11b42) (ReplayFast.packedGroup 6 0x13bc106820f013e15d440c808f1b4e3e2c0d4831906423fec4d1457585de050c003862f0182168c40a891b0f261e442ba89050836102c1f682ff02c630fc2348c5a8aeb172c129811d1da211a4208456f8b4617c43ad8e691ac6231440c8143011e0bd47168c57041e027a2a8d0a11f15152618c8321149e150e28b8f5a85831474104904505ba348c5d281430352358c160432986520e7226cc4f70b29132617a8de6897f398c23ac20905d9001e06085eb000e18ca00dcf3f19e200e400d8474897b0f540a58432895b1504254449b84ce165223ac021004e0e043a1447389c215d4163442b99fe118c6b542d785b60b5c13182ec883f034469241d188fe074220ec163187d0e961909060869f055c71642c38f9e0bd43e68de713e50b067b38b2e833b12bc18c848a8293050c71640078182001c0a4819d135a0bbc2d185db1ff217c43b187610eb61d9475a868d0dca1a843818e691b8e19ac16089930b8a13245e589a512d2139c29584711052336449683a512ae14441b7834f058613921d2c7351b7e261c2bf83d108361a2c1f584af09660c64245899c869f26943e388bf21563dba160c2ef1ff20f542e28bcb134a25a423885b7211e0b0439f419d935a168c2ed819d13260d3c45f81ff0a263b7c3b1875b1b8e1c2c16381430aea39744ab82fb205a13244b4852b06eb0dbc272434f833a264c2d188290be21d8c3b08eb50d42336449682fb0b8a3fe426489a509ce42ac4ce84c7096635cc6c7844312ad0c967a682ea833b168c2f8875b061220a20a4c0c1000e05240ce82ef0b4614142f787630e0e1c7c36c875b057e17942f58ff90b8a13245e5896b134e13d429583a5132a20ac192895906ea388c4604325934e25ac3de87bb08861cd46df8e6d212626242bf834f066214d46b384af09620ba44cf83e1003e0c921bac38706de152c2a7838d096209040468375133d0e9673485050bb6423c1b982c320a506762d185050bde1d9c31f875b1b8e1d8c383868d10560c6c184899511820bec0ce814308be3a320cec4c90a56139c7fc89a70b8a3e3c49790ab133e12c42a541498182168c00385050bde1d8438187630e0e0524177819d0b8a168c28285ef0eb639a43b087030d421d8c3468eb509923fe42738543104e3364495826104be26441d2899b215616c445e8a0103fe090c0d4821a874b12dc244868b12aa1cd44c2425f8296423a0d0c1c105d50676296825e8293030400385a30a0a17bc3b3863f0eb6371c3b087030d421d8c383871f0d1a3ad41d2831b0612336417d8ff9029222e40ce88bc8293132429584e71ff2171438185a30342107425a85b71d3603cc191868b0ba60ac40e6832d08320a9c0a482611249107649590ab1336131c25b84891ae6110c4aa41a1834226421d2c5a30a0a17bc3b1871f05f640b42648ff9103a14ac41384b50b6e03cc1918ef3039a0cb4705882086eb148c71c82e904750c6e0ff82430e16425c4fe43099b8e39a41ea814b0d450ad61ec8db108b6405a12fc4b51d360bf42a641d3808e012425641cf839e19fc33141a18a0a14b47cd4051896a1a2a003c0c10b46001c0288a511012202c2e282f717962b2c0e989171dbe1d6c73481a1192a423a0e9c269101620241048f2d05b627ec0a18f4b0eb639a484781a19bce2cda028c00700a2250a0c8c06d03b5014600380c100a205342f5819105da36820c8c2f71ff2098c7ba87610e0617ac0c88b311dd21a7c5958eed09660ac43458e0f1615064617b8ff904c63dd43ad8e690ec21c0c2f583d5205a369477481430d3e10cc1b98ac5157e3bb425982b10d16383c555416b8566102a028c00701820bdc0a68f2d0412168c2f887610eb61d9435087031cd219ac0288f2d081605ac2e282691b4a2f2c0a18f8d1cfa0aa408e8b0b211e2aaa028c2b30b8a09a45e582db028601420b5cf2d041217141348bcb05b6050c72f84e700a205ac444908f10c105ae078816a80a327b484789d0800f03040038051128903468528d34812714142fb4051829a265417b85a30a0a17bc3ad8e6907aa17146d28bcb028610cc1b9896a800f0304282800700a20ac404980d103221c7c49e8dbf0b0e164c17d8ff9054e0734079894081a3141406881918ec61a02068c09320820342077c1a303b5034615980ef01a103ce29684b50b6e126a077d04101dd024e15985050b4603cc0c885f70ec61d8438f87070e0606840ce8092834303cc49e41918a0a168c0c887630bdd06462f28eb50b8a24d448e84891ea103ce28280f30bee06443b1419d8a5a12d42db83231c6e174c345832d0832052445b419181a205360ab8da481a31c1c068852d096a38dc45c40f38566141434087630ec21c7c38180f3029a0bdc7968ff90f961f246f3414d8b4614b425a85b70646174c345832d08320bdc79689250293170c81540f3856603be49382f71e59034660a899080e714143404051800e030403985a300a23a6c049d013128101ce28286810b461d843818e9b182a36940ab899080a314142d18f2f0e9500ee22f846b1a1d001e06086f7070e001c12f803b056e168c1ea85050bde1d843b3863f0eb639a438187630e3e1a34457824300a210cc0ce89411ff20bbc184807313fa1374826407380e602dc0b0809280a3136c826403b84be001c06085a30a0a17bc3b3863f0ec2))) (q (q (ReplayFast.packedGroup 6 0xd1420b49d18a6e274271fc43b087a15fc76b4e398a6e114c30f4e0b9ba205042364ded9e4e1ac26e8d08108d9372e29b896c8e2b11bc19087149b4f2c742084d9d865a103a6bcc453144535ce2d8819d8b3a0672404c8091cdd0b062d882c09acf3f4c80f4d3588f234d2223c4471a4b34943044d619c1a3b0a69fc0191a7d12162ce83210909355629c892a818316740604d478a0a17ba69fc05501fd34de01c8033073934d61ec8f5e9a4b15fc21c4d239c1a38a2242c4b7090a1cea682d07f020209c416a4cd985be37b42779038995b17840ff834d86de0d32646c59d1dc9316e0ab8e431c55315e25a83228e5316d43944c518e22371461d4c3f8b5e0b7c7b24c158a5e30ea5e5d07b02b91c962ef86170ede1c943b64ba788f2131c60b46f5994a41fc66e44ad8b9212b20cec3d30339104e76884128723023c190850f0db20e42342c5b90b3a0f4c20d86850de92e966e2842e97471bec216462987da367421645cf8c5213cc6ca44df87aa03c42ce825b0296173c21984e309be372c166448b8a2e122a5a6c51d04712cc63b086e507d9189e6c98dc70c4d2b1625986de957f3df4789901694a314cc24f49fd9c8a18e479e8e0293f70b4c0ed46958eca3d2a2e7c25b0b3a1bec380863d0dca1a8435983ed04f60b342e784e10d2924ae2dc841b07a61bbc38183ff1e2a1a2a48bc25b1e8a3d52424c7611d85205628184e4901709ac7ee469f85e21a7a355c2f10d5520262798d9a8f9f3f2c63147cd837a3552160c2d705811f2e01b803505211f2629b836f1fad18a62e186288a7714ec31447bd9dc2186a3cdc09f1f96083c71647538a721d4a3c9ce3f0ead1e068288ec509111dfe2278f048ea7130c844848a8e7b0c842a8473188a237da392c73f1c8a3d622bcc5dd0af119c62f08dab0ce11c5e2278f288e271dbc71447058b923ada37bc52f0a0a407a374cc8d0bfe322a162c2f10b6a1774159825b0da60b1435686e88af31b4c2bc873f0d661ba63b786268da713847ea46cf89663bb477a86de8d93144c80f46c38822103c1ed83488d5f02f40c1469f8a6e407a34cc5c30c491a5e15980f10d07358441b8cba8cff344c65d816518c511d623a82da8cef0be40ab8eea8c970f4c20d864a8ce311cc39e466982863da232dc1050cb5192e2ce82b301e20fb437586e90d4e1d4c325465d8bfe34fa32dc2b11bd50a1e14582870521196683d87168ca30c6479f464ba15a175a323c2e11e6915261a4840e861f0acc38942d7807200dc24942c1969a32b215ac59d06423a7c244401b87aa3bc2003c007003618bc4da401b800e0f1c00d40c187a6424200dc0070c5e257422f80070c5e0b5c060801b057e17ac1758647058237bc4c6841b08ca35a203bc15f00ed006e32382b50182001c3178f750ec21b943b18eb50582168c00d854908b60b04003862f061d1526003864701820ad43178f750ec21b943b18eb50582168c6f7898d00370f4c2ba85490036268a323c2b50182001c31782d71eea1d94335875b1b8e1d8438186e50ec61a3475a82c10b46050c32385490c96116c21b872b131a0f4c3458575095e3d344d1464b8562424c67889a3065615d41908d8f096615dc1e984af0ba226ac164898d1af214e42e384a905de412c6f542b5800e18bc15a895c8c8f20bc2fbc7c711890c3e82f898c856b030428880070c5e0b5c7ba87610e06102c35087630db20b042f385a3105e263466c83d90b9624cc18789a31dda0c844d582b520c225ba28dc3d31a6d0b5e003862f12920b04003862f0182168c32382d70a36110c39a90af063217c43b086e50d0e263216bc0070c5e0b5c2a4864705ae194415882c104c6192c2fb8463069e0bd427e820d041e061481f8441163a1d0c2bf8037051d17de06085a3000e18bc2fb87610dca0b046f7898d07a6106c1f6843d0706027c61a86ae8ca3001c317865105810b5e06085a3000e18bc32385f70ec21c0c16085eb081626341ec8157088213f417a82d68ca31dfc3c084c88c97055c1604647858208241a746358e06102a2fbcedf1b32238a160c007078e0b022e6c11b07ba039a160c0070c5e0b044cc45759b1e0c8481442c185820304003862f0ae9067620d868b033a0faa2d4c5cb1d5115d64ae85a30be21d6c73490b1105d15be2598a8e8293052484745598b0a09a417a8e2d02a63aac0a78e2e85830b041e380068aa7172c7694549926612fe15989b48583001c31780c10b4617ac16084bf15322a1c4e386cf07aa17c43b086e50d421c0c225885701e209f413d8ee307de06a42b982ed0632175428e84af08fe123c54544bf85820304003862f0b4617ac28885ef0ec21a8438184bf167e16a44f9844b111e03c413e827b1dc606a42bb857305da3c342ea851d06320c84257848f165d12fe06080070c5e0b042f584bf14b226fc159844b10920ba436944bf8182168c28885ef0eb639a46b18143058217ac25f875b1cd205246b142c1800e18bc4ae80070c5e266406085110b46001c31785f10bd6112c16088490aa20c842a4856f149e15642a988d705d611dc0478be118a201f404f45518eb639a46b183d50ec21b943b186d90aa115be18c83211e7e293a160c0c10b46001c31785f10eb639a46b1814307aa14443b087030dca1d8c34686d91d6a17ac2258261058215bc17782db03fa) (ReplayFast.packedGroup 6 0x12246468b3916a23bc42a0892b164938861dd896c9bc335847424db79d0a2b143b74b598a6e24da562c7030e3a04541f885810af62b148548eec8803045420d83d308012c8e761875b1b262c8a5aac52f12f12d3e2da87291f5a378a59bc539135d2c8e178861a95230bc45484ad18b7a21fa4bace0d0c391fe62718f5a822b25d44a28ad11bc21fe41f8850b1c9225ac1f88de10a1604542cb83bd1d8625ec6da873d12b12b464ca8975128a15fc0ab844109fa0d3a3fcc7f9136925d63fc8975136a37841f8850b0b2e15fc17885ed1d861d6c6c98dc7152226544d3897b0e2e11444c48fe712d52a4630e861b09ba3efa4bac7f912ea0bc44da49759bc21fe41f889b51e1225ec1f8857f028636dc4ac8de11d861d8c36c844106da142c19083888ff3422c08a47f78c5e39ca3dac57f0af6105a2a8c4511ccd04564bd85510afe36fc08a896b1bc21ed477889ad07e2269c76187631d6a12c46c789588f6b26b44ac89890f6a14bc08a857f0fee3f3c4b547f79bc239443da85bd0eb6364c70a815705e2251208acde1022a1ed41f8857f08a61fdc5918dbf15a229f23fbc7b5022a114c1f88de10a1615fc3fb8ec30ec61b643fc8dbf074a2a423fcc57f0882050c1f88ad107e2396c3fc895385e23c223fbc37912b20fc46f087df8a16254a08ac1150aa11f7631c8ec28aa315444ca41158f6a25d429783f1022a37843fb8ad11d861d6c6c9861d05de389c53e87dd0fbe316c17887f895a3140c4a94acb864235ea3fcca3b0e6a28423fbc1151c521db431c8d0a822b14bc1f885b10b5e15fc2bd81150ee21db475a86390fee1b5c6df8ec3152e0c846c784af09622d542a084a906b2117c6bf47f787e216bc7618ad0822b0fc42d785970c3a185c2b885bd0fee2b44556873514d20c8472887610dca04541f547f79d0a0bc43fb8ef1134d1fde3fc87f7099228ea4bac7b50c260fc42d885af0af638843b1875b1d6a364c7428b4f1d622a441908d8f095e25d4565854109520d643198d7e92eb154459b85af16b20fc42bf89749d63154459b8e278afe36fa710c5af16b2342e76183f092eb142c6df8a9112a70c844ba8e5091431b6483045518b5e26cc1f885970a1625ec7618d0b0aa2254c4ac455195220c842a888a09a170eec68547178b7a1c5a685c7b507e2342c6f0c5af1365342e2858e4912d527ee1ea903092eb389c83049539a161d8a49fceb11b1d1ed64da8ff1000e25ea1f8c3f10b62267a1f8c3f10b6225d21f8cfdd0ec21c0c1f885b51f1627ec2d887b50f66254c17782f1127e379c811898e92a73e2c2d88de11176144c4128fdd0eb6364c3b186d907e216d470a905109b614dc4ce8965077a38844a94de19fba1d8438183f10b6a3e2c4fd85b11bc2408e7948f19089e25944c18abf8b2e15fc55f4de19fba1d6c6e38d9307e216c44c785b50b6215fc2be9023127e3cb41778e1520a214dc4ce8de112c9408e1788e1509ba14dc1658ed312c93f9e08e8e429fbb3e2c2cb85f087e327ec80983f09faf358c6fc8e5087e316c44d1402d805a00c41f84fd5867e105a7d0ceef1ca127ee2d889fb1ee6268a6dbc4431b6d3ce67078f390e5527ee2da8f8b0b62266c7d082ef13f53e8629985971f4127ee2d8857f1f16266c7eb8fd5131e113c4c185b10b02383c72c82b9050627ec178893e9fab15fc2d88f8b1faa106420d872b13053f562bf8fd71b7e254c72887610e06165c28885ed05de16d42c0865b0bae26741588fd5078225927eac4531fa93f5e2da8f291d0a263c3b686391ca236fc4a94fd59c1e260a7e4c2f11f8338547c8ce0d1ee93be62db8ef70dbd196e2db8505096a3be2200c5970af61bbc38184010cb6175a7c5c5b10b5e26827bdc53708a2185a7a8c3731ea13dde3098f73800e3fc27b7cfe70e913da62da8fc90e512bd6298896e8de72bb457e84b315e91a4e34986f295e32bfc58184b715e13d9e2d7897c9ebf184c003401b948e28c4526801b14253d6e10b838e9eb30acc2cf85d49ea314dc77f474f8a2a1d3a79ec2431dc908162da8616835b06b410286728e8b18743a2876c9c0338347284d09a0be112a33ec01f004605721afc34506bd19861ec8e008013198433e8008990f342468683e9190d35661808d588eab363c190875497b7001c78142d9813e3f2c10782d8891b0f5c2268db2824f123413d4001824e00043244ba7995e2f6c255435588ee2e9a0e8c35503a1044602a81109c7316f471c4d358bce34d279ac5a71f2129462dd8a508ab313e42ac4d8f8b4e363a0d3c26b034d3cbe2878f769d130b847444f158c5a3c5213ac59f04e93c9e4c589a9066225b278ac4451e2a1824692857b09e6188278ac4e709da18842c38438888f0de4292844689c31bec380873f0d6613841664ed98b5e3b62775c06b1dd53c4e2d78f02807b010401e84029e1b0f541e98b1085af147c16b4a89952612dc5444ef187b236c422c90169dd7018c1e74ee9863212bc76d4d5d8c5e3572772c50720493a3e74785f09c87171c7214eb19d6217ba771c52f0a950d3629b834c88431d2c7e0874886f714f41bd4127824e10821bac51106e93b86279839c9daf16bc3064ed382863f3a6f1c59b1bc53a7e2938f728c1f1114307461f8d661dd4358863d07ae113c30f8e8d89b610d229ac4b50a69397e0a58d409c87)) (q (ReplayFast.packedGroup 6 0x36fc2d7834d078229aa1a6c11505060f4c20d85b507e2165c286832107d61b9c37086d91b26086e70a84db071106b61a68e54833335e451e40758db23ad4285846f06420dbc1ba8d8f1e6a0e3c0cc87f9097601d40d640d3822a0fc425985b50b2e15fc2bd8400807b106c10f402d805a086c1f8850b022a00f406985970afe1af42bd811d082e0cb41f384030b6a0bc480f853712c5100e2bf811d1c862642069c03d043600b41f8811505060f5476187610e0616d42cb857f08062afc06986bd1bc6174c25989a488070fc41418ec30eb6006c22882f106122072069c11507e23b0c3b087030dca0a0c2da85970afe2afc35e83eb0ba60c8425983bd12a900f600d80d3007a100c25cc45112c1100e069803d022a086c1f8850b005a16d42cb869f15510c76178901e807b006c227803c843f0c847288f0b1e6d03e680c8de281a7045410d8283003616d41f8821f0836113c06989931bc61f743a540d38a7a0454141801b07a6113c20d821b07e2142c01685b50b2e16042bf857b0f5e1eb43d587b105e23c242bc8ec30bda050c069876113221bbc381868b081612bc25c84bb056e12a475b832d06760d040ec81d70806041408486631cf202bc0378193030602ac01480f901cd087e08a821b005a0a0c1f882f11302087c76184db0eb639a4701814b1041086e00d85af0436113c4c5821b063a006c22886378b5e25b21f3c5b50f1d0c7608a811d0f6a0cb42bf86bd07e216bc2cb8e430b6a3b244d484b307cd086e2d78996805b16bc0168997005a006c2d78451043638844ad421b805a006c22885af12da18dc141831d005a0f541f885af043626a231bc02d0036113c2d7898a863b00b46cf801b089e16bc4c5831d07e2045425985971ffe3be218ec57f0d79086e2cb857f1efa405c25784191d65067e4c0803d88a6258a016c02d007a04541f882831d861d84381801b089e11442cb87bd0a1616d4334882112c2261c39e83bd129d00f608a83f11d861d84381801b089e11442da85970afe24dc49d8abf128212cc35e85d2805b24f42cb83f1022a0a0c285801b0b6a177423782730af60bd479685f10ec61d8434686e50dde1c0c562878d0836114c1e9803d0d16102c39f84b909760ac415b8deb020a100c41180c1005a0fac075831d08fe0cd436686cb0c9a18dc0cf821b11711ef628584b71d861e9629785b50ec61d843ad87070e06364c2a685d505fa41423c7c4b31dee1c622d8c4b70a950a0e2d8828307e23d9c2858115003616d42cb8ec30ec21c0c4b9844f12e22afc4bb85ed05de2b122d8c28307e23d9c2bf8fcf0286055c4a9893885070a0c4af83f11ece142c08a85b50b2e14dc80f82ef05e224e43d187a51bcd0a0e00d828312bd10067198e55065a1dbc20687031e210a0e2288972843f16d46b08e14803704542da83f10b2e006c141850b0802087c78e8537077a257a10fc40107e20a0c08a8b550a163fa210dc21f0172086a200c01b022a16d414185b10c360bbc79483f1109215fc6df81150e0610043c6c489130119a617a84888b630fc46b082839ece04541f885af0af60a0c1788f890ede16c4334898b083624ac5a78b368cd304542da828305e23e243b787030ee21b7400d83f10b5e165c2c0857f0af6047435e8b4f0ba6175c25782b11efa0aac6e5804703b21efc59b896d09520cb41a18669132e0dcc1d1466986f237246cd45b18b5e26a408a828305e23e243b787031ece16d41f885af0b2e15fc25985d30d161af44c542839ece04542da85af05063e243b787031b3e0bd4200898b0913165c2c0857f1e710a0e2d789470af616041778eab1ece045400d85b50b5e1efc244876f0eda1004722898b1c1e316c14189970cd2398a244c5b50e52185c4d783bd1b950d667348f1a869b3b14646401b964604541f885af0afe006c1ac81571f9e12241a687e30fc213221a6c5b51b96185c3b885dd08de25b41a781fd069912260ab90450f1a1e3c2644359964616bc4be8b230b5e256c2d7801b0896045417a8db71e5a2c8c2da83f10af6143419083590912106c3bf8b4f16662ce429c8f1689131434587890311021d5c1b88dfd1cf50d6608e85b10f6a0d646bd401b964604541f885b10b5e15fc2448e310f7a284c523801b0efe10643958a3c8f7b16bc5918115091238c4178895b0b6a1ef44cb4489964616bc6f0897d022a0bc424485b50c3610a459183f10b5e15ec45083c11cb52abe2d7895a89131224450c5af1646256a244c1150b6a186c3b8876f1c623ad459183f10b6216bc2bd83211b1e122464684af11422b1c56685391aaa12a4557835920be35fc22d8d7a914304542da861b07e214343b88321114138c65918f669bc32c8c6cfc5af128d2c8e1f88ec31b3e37841f88115164616d42bd87610eb6364c7428617128214ac5ac8ef1127224ac49d4de1822a16d42c0857f0af6055c7e78d0b0ec21d6c6c98e850c2e186c295853705de259c4af8e2b125625826cfce731bc2399c08a85b50b2e160417a8d9f1e3e38c41eb81431cc60a0c70789709ce725cc6f0c1150b6a3ca44a881150b6a3ca42cb83f11bc2142c7288f630ec61d843ad82ef1d6a364c6c78617095e14dc200899113023df44b14e6787e20454591850b0b6a165c7338f2912792c8e2da8b229ccf16d47b182f11271396e3b88eb50ede) (ReplayFast.packedGroup 6 0x1e8c00d87cb05be050c715878b0f861eb43df85131fae39243ce83bb0f411e2e367878a801f004c76782f51c0e07b408e800f03b51e1e12187b8801f061402d800f031602b41a28467081d1b3e17a8e0705623b3c0e686cf1b7213c42ac90110f0e1e42367c6cf05ea381c1588ecf039a1e3c2e588fd1ff21fdc7f588f711f223ec2cc8b1e8f1f0bd4003869911891e266fc908e8d9f1e0c3c485b507a20bd470382b11d9e07342e582691d5604742a98e2d0286054c76881d903461b3c7bd88b5116622f42ce8b1f078222fa367c7710eda1c7c722878f11ee350436786df11b623d42578f6c8f1f1dbc38187710e3e16d42ce85d70832103c1968a5111791e2617a82691c5622e23c3c47908ee15643c386cf0f111e361eb8fc48ed714442cc84b507ca3a5a32dc5990cb5081629b82048ed3015402c84268ea30dcc77f473d8a0a16643d286808e1f424c6e490948e1b055c71f46db808a012420b46cd84c2006c175828c8cd30c8433446cb800e2bfa362c613000e2a821d5c35b1bd20f3c1d584fe8c9f012432744fd89fa13bc69b46a9811e37b4385469f9aca32841f48d688d230bc4575463785f618da33ac5ab1f2d19a60788cb08cbb0b3c154464d854e05ec15546378c26171431b464382ca313a31bcb5b0c4a001c57e461f87ae40f22d7c35b0695126e00d85e709ee0e0c24d44d98bce1364220456b87a616f42bc454d83b23eea29ec37f01560ee2285c2f1089e16f41eb814b086a187c34844e588de205226ec2fb0d310b3635482cc899b11e423b84cc89771da425d856d1fa112ee70a85690ed112a626b82c6880718f43b987010d662a42137c1f503890836137820d05b510066c98e6907ae113c7468c3a87ff17f47a0854c87e30f5c22785bd1e3d0f9e1b990868793364c70b439d80f600a209cc5e702710dd62bb85710ad60d3617883439fa6359c83785ee866b06140408188863f006c01b8035051d0a1e00d8286856f07a4851421f8cba34aa109c143059504561ff8e75066a1b14084401b822a3ddc00d4115843e04547b383f1003615ec109850b0d021d8c3838198843f006c816895e843715dc21a42138fee25e200dc01b043d066629885b081a7110c1bc839d07923fba03ac4830426153200dc19904360f1c1f8850b01a6006c08a85970afe24fc03a8a8f0d0216dc3b087030d16174c35e8a808437086c00d898d003626c408e857f022a1af41f881990a16034c00d82730b2e15ec1a687630ec21d6c75a87070e06371c39d84830ba60d0c2ec8031063e15cc1588deb05de078c4a487c5056e0b1c26e870f0a9a19d41238642869b342c0cc43438b2e16042bf857b0d7a047417a8f710bb1086e2d781150036034c345874b0c72342c4db40d3822a0fc425b801b0686066410d8a9509662d4c58084af007a2c9c7be80d3159d0d0e1a1819904360fc408a801b06ea01d41a6821e86eb12cc5478afb069b0c8472887630db2418a1a1c3f1022a12cc00d8343069a0f04564434d83320fc408a84b30036086c1a18a8f01a62bea1a1c21f0686086c03a8199095e006c08a83f1069a3df401e8b10869b087c1a18199043601d400d80d315750d0e1a6857b0a7212bc25481d31d6e066410d807507e212bc00d811501a600f41a18f7d06821ff41ba43438fd22ac41a1837583b237221a6c199043601d41f883210a1615fc220836d1ca232743b1421b878e086a141c00712fd087e00d897e8437006c08a83f1096e26c20d6c5b91df906662d7801b136d034e3ef83f080eb006c809895c805b001c3b5401b822a00b4141801b0b6a17741f882730b2e15fc0cc853708a636fc069850b063a3b0c3b187610eb61c0c6c98e1505de01d4244894e81a7006c22980d3005a15fc21d85af1316116482f40d3805a16bc0ab89470036114c2d7898b022a16d429b82f11c2a1dc475a802d0afe0a0c6df85dd07e211bc2d780d3155e1434384836f1b1e3cd427284af035207f44d4802d02aa05442d7857b166e12a42d781a70f7e0a7a0ccc02d0b5e15fc0cc81ad0436087c0ab834d14fe29ac5098ef105e2034c546434d9c4e00b210fcfcf08820de4535421b805a086c2bf8dbf07cd086e1f8802d0afe0bc478481431f9e11041bc894a835b045414185b507e2165c2868321043e06b472887630eb61b646c9821b05060fc408a8597043e06b472887631d6a363c2578c8d033200b42c082ef05e20d347088e2b12c10d36016857f1f9e055c708421f864216d429784b70e76329c3868eb51b261d4470a82fd0ba906b60cc802d0b5e15fc1a681ad05de087c7e78157128d087e3f287e71bce288a0d6c3f1005a0a0c08a85af035a087c1e0896c869b0a0c1f88199022a00b42d782f1035a087c1e08636843f2c945668ef116a1066610f82f1069a0fc408a82830836087c17880f9033200b42bf8dbf0b5e0dd454940f98b6a03e21bac21f05e20664016857f022a36fc1f885970f7a299c7698f08843f0664016857f022a0a0c6df85b507e216bc2cb821f06ea055c7e78a6b0f7a299a1baca130f7a283a10fc41b043e121456686db14a50666016857f022a0a0c00d8dbf08360fcc1f885af06ea0f9c10f83c10fca1f9c264819887cf252c2bf8fcf02ae24d21bac02d0afe04541418dbf08360fc41788375043e3c240a18fcf12950dd6178802d0afe))))) (q (q (q (ReplayFast.packedGroup 6 0x7747de820f17c507760ee817503e216442be8ebc82db2bcc57d8b0502da3b0a0eec29f09f213a411c856303b907868368b8c83bb0a7c0ba81f10cce08441398133177e2f1c0f081dd032e19ec33941f181ae04cc27c84e917f241a475d82e717c505d606b82b108ee11e40f889a30a1e26dc4d58175136907c606b84f909d2156401b805d0f2208f411c82dd1cf905d6340816d9dde3bb206bc4f90b2213a406b817503e211540b6823905da0bac18f855882db05d40f880d708aa05b40198ea70b0a164423e847b0afa226c03d828f00520ba406f865c82db05d40f8834b02da16442be85850b1e13620b6c03301ae05d40f884550b2215f40b6828f093d05b60748277105e0234019817503e204cc23b814b06ee05b433687670ab2296c7618a4e86ef2f4c14f855f17b10d2e5cf8ba106062e7213bc17503e22f4c137c00715d107c6099829f04de035c14f85850b2207c41158667054e0bd42c8829f03e2035c13b831f05d10c560f58e4c83e311d406b85910afa180c176417588f211f40f8905902e909be5f1856117cd05d60f884750b0a16440ba41f1853e11e423e8377062a07be0f781da81af04cc14f80d716de41c420340d7806e16142c8826f03e2393406b82a684df09bc0998be303ea0f9c22a426f82660a7c23b847d08260d2c137840797b20c545d8434b882604cc0dd83e70c6e06ec107431589e213a42358566841b11e423d84070695035e23c847d20b211d475385850b2211dc2be8b6f082608a414680d702fe19346c84133826611dc4d14133862a195c23a84790f123a9c14f85910afa08345b7841303e20a340998eae841b08345dc83150cae11e43c4829f08ae11e43c48558841b11e43c4855903520c5432b847908ea1e2414f820d08af0bac13bcea70b0a1644124822b1c9a115c153420d835211e42c884770afa0a2c5ea820d1b5e09da32bc657053d1e2640384b3101d15be2b78a988caf12bc27484f10f16159a18ac4af053e13c42748479062a159c3c486568cbf246c25989148caf12bc274829f09e20c5432f8566862b195c18a8be708262f0423f906b17e10c5632b81f708ee11e423e8b45062a2ff424b81db17910c5623b88051006032c0fb85850b22162c23c857d06b63a9475190770629195e23b86570f1711e43c4c0070dbf2bec2598b048d9f3b04761447588f211f482c8fd888af161427c859109d208e433382490556115c08b84748ccf13e427482390492393224fc55905d1126626c844a853f11dc23c84c7053d12460038b06853f0a7c248849906a9124614f849f08f2197c2488667179e001c35bc24311f9199e24f824e8cbf11dc32bc00715e505d60ba82a68c6f2f645d8455395c22a9c2268ae8893f00bc14f8633182e126623b84791346124625889aa88eb05fc6c844578b0a164423c847d03b6193222acb891751104e23b847d044e07c40e243e79c9a0dde2c2859107cd0a7e209837708ee2d2423c829f16a5104e23b8479098d0f9e153817505550dde0038b0085b72ef423f8bec853f26b42598c16836706cc580420f86d21332106ca0313ea12cc4fc41ed9152225c259889e82a70da4267413f8a0a3922067cecf05ea381c08e85cb04d23aac00780cf028207b40a9814f053e04fc0358189081e0ec436141ed85ea381c09d8141001e3b3c0f685cb04d23aac08e82db041a1734107829f8b96076414f8412819f003c76782f51c0e07b42e582691d560af461f8377019e03dc34c89b681ef001c4be40cf8b960bd41348e2b1d9e073470381ed057a003c755855900363ccc7b285531c5a054c76881d906ee0f9c0a183d104fe3cb4158811d019e404434c8e8b0fee14ac0038a01121e37642f987630ec21d6c38f87031cd203dc196840f083211542cc8f6a88ab2b9c6a08a7481ef126424f86930b6e18da067c2f5023a09a47158ecf1c0e07b415e85cb1d56003c00d8f65187e0a042ac85531c5a0ddc79981531da207641f3814307ba0f4479682b107e603dc3ad8e690ec21c0c13980cf000e2c1457485990b6e3bb46a085d515e63de453c40cf819e376422540f79eea18ac47e40cf997633246c580cf02421c8c32f86670cae1adc07b845708aa1e247ba43e7935625dc003869886ef3b3c00782f51c0e07b415e801b0ab2172c79982691d56154c71681531da207640a183dd0bd23cb415881cd1c56047423a849106ee166436785b51dbe1d8c3b0871f0e06175c20c83e712ee26447eb8dd912a90f9e6ce8a5086ef26544d3897b1fae0f9c2dd85a312b225ac4fe83770e3626b436f8e35095e39844cf44919d9e003c00d85590b963ccc13482f51d56154c71681531da207640a18c3f1c0e0ac40e68e2b135217a44be89b3132e167458f83e71ac626bc4b6837712b511d608e82f50b9609a47558ecf039a381c0f6800f057a30fc796855900363d9479985531c5a054c76881d908ea062431e87730eca1bf438f83db04fe38ac3c58a510dbe3a1419684af081e108c0379085015212443c7896d08a2265a3c7c62b1d8622ea3c5cecf001e006c2ac85cb1e6609a417a8eab0aa638b40a98ed103b23cb461f89a90c561b3c48944758c7a1d9437e871f032a01bc211840f065a294445e89a91f2625da106c20d03b5004e23a82d4801f0bd4703800f00263b3c0f681db1ff209a402e82bd1e5a) (q (ReplayFast.packedGroup 6 0x13c3e18f150f5a166c1e38d5d0f3a1e8c3d3849d07aa106c2e08eb309661eda0cbc52700b600cc01b805f089213f41c3418d809e18b400387ec80ef058c66b404f809e1efc03b819705c61e0c12a818d0a6e0f043d0418d80ee1eec2da8261063e0ac402787bf05be1e640ff82551996016c030805f00ba1dec00d81cf0f6618647ed874d0e920c1c3d68eed031a1edc69a8631088a382a12ac077009e1efc0e787b30f7209543c182e705be1e64178878720061eea173c19700ed095602d805f05c609547a9407786d21ee43ca804f0f7e00d403b87a30c62122465240778f2a013c3df805d00b6017c03080770f061dec3d181cf0f6606ac01a803705cd01de02787bf05c201dc3d143698f46151c3ca804f0f7e073c3d9805b006e017c12a83690f0606ac1218d1d1a3217fc68d436980b6017c2a38255009e1efc01b8e3b00ef01dc3dd404f809e151c2978369080e10741f78474891303c43bc4475a09a1e0a22ac0370072386211ac505006600dc11a82411c3a351a20ec45506d2101c02785050a5e00dc01c87a30f0614a423a87b3066e3cfc24787bb0f2a12bc2da8fed203e1d841778703083911d61b48407009e1ef43dd4455809e1414297879903fe332c25d441d89121a2c3d344078b2e168c2d083370fd50fbe02d8033006e017c2948209070f095411c4369870e013c3ce87a31ca21d6c6c983ef1c2e16f41b443ef809e1e741c385470bd6184c02e805b0066017c03082ef07de3cb412a87830ef6090c047863318910fbe3dd85b50f2a1e743d18e510ec21c0c1c38d9708360da21c3c79d1996013c3d18e510eb6364c1c3439d81e203021c3d0510f75013e3d187b9070e1eec66585a30b6a01dc130831f009e0ac43c185131dbe1b242f687610a6e1edc38187a10baa102c2578f7d0f4d01de3cc82c50f29013e2da8ccb0b4600d4019803700721aec3cc82c506ea15e43ca8259063e3cfc15887790f660c1c784818f00ee013c0b084af184e30821c3c26907de0c7c1588f750eb6364c3dd839d070e1e821f7c7bb0f2a0acc1ce87a11f220e1a1cec3bd0f3a39443b0870308160da21c3ce2906d3003c3d34337806e00e42908492866714bc71b43158a2a39ea173c0f10dd10b5e1b88efe8453145c24942198b4614144fd420d990a107466741f1806a00cc01b8c290432322a0f6cc231902058463b41eb84c20c7a0e8cfa10d1504e62e5801b04c204e20e7c5ad05ad065e00d82610f95030e0618196832302b4010801f010602146f281910691065e1ad83b1079d05fe061835b07622eec1a441379f52006c60340af8bc617a4174404f8b6a168c21085d4809b00cc23e847b05cd012e2358461181900fe01f80b716ca00fc05b81ed01662d7418a8b6102162db40bf8b69092e0d2c2098b5f08fe11dc532403f88fa07b423c90590166012c01f81f116fa0d2c0f6810b170a11f423b822916ea11fc0578b77092e01340fb8b870aca0952026cb7f170a11dc23c8b7b0ba22d0201fc0b3009607c45be834b03da042c5c2847d08ee08a45ba847f006602bc23c8367007e08345bb84971002073a01fc36706660d2c059804b03e22df418681ed02162e1423e847704522dd423f8033009e02bc2c28479008a04dc03781eb16ee125c55e803f0d8e07441c383cf0fee1b445c180d708a60cda01fc197009a00fa199c04b03e213c427b83b8841b011c0e741f18166012c2c2858f041e2e040f88459082107c605981ed00960d2c0858b8508fa11dc1148b7508fe0d6c03c820d16fe2e141a581f107d22c745b941f188ee11e41e0869315d9073e751847482ff0ec403c404b809616140f881ed0b220c54203407988f211ec82a404b80f2012c199817f039d0cce11f8b94839f01e402180331c5e063408b818482170da41f7404b80f2010c0198e2f019a08fc057804b015904260e7810880970414025804f06960e7c1d8839d17ee042c18686630d820cca0f6c0bb03da115403c823f179908ae23b84790455115e434886f0662216222ac0bb016e2d8a086cb17021a12d42598b14880f05f4157416d82da1fba1f7c47708f2158c26543e787a60fba1cecc0917ee0ff45ca434ba0d60d2a1bbcb9706ee0fd41fc8b9086ef2fd41fe8b9283e3011406f81f086972fb422f8bf085cf010c7ab429f84720bb213bc4e90afa04cc305422b8abe131a107c47908f616ba0f8c47d08f600cc1ce41ed816602ec5bc41dd896612c44d6416d982e2f2424b8bfc82670a0441b40d78266035c14f847709d211e423d857d0c624084304832b088a05b42b183c1079611645f7834920b630446018bfb07ea154c58c8321150105d658e847482db18c4274857d112604d627884e90ace07745e94133826605d406b802f02da11e423b81ed053e11ec2be90210dbe33b419581350642023c5b3417589d2035c2be829f02661594304802f02da11e423b81ed0b0a163c23d8b4520420f041e5845919da04d41a48ac3081a023c5b48331163105b623b84790cbe244209ac47708f215bc545413381ae0a7c25784e909e218c42b340d781ae12440f88133182d035e0f8827702ea035c158829f02da031c115813482db13c4274856708ee11e4003816c83e3035c0eec1fb041d05d606b817503e20ae410780d702ea07c40ee827f04ef04cc5f141dd81ae05d40f882b90266) (ReplayFast.packedGroup 6 0x1c3e0b28c4881cb00bc072470582be337217fc529044a13fa05dccf305fe34a205ac0bb01691ba60b18c548dc3059461b458989ce3b82073c58901cd08b604e823300f90836116820c8dbf32ec689815f19c51b3e67586cf19211b461818d2c8d9f059462246c984c60b622caccb902ca3182213c42719dd06960d28c66884f311c0b28c9287cb0984146436980da0da2033c06700c6109a1b4c069084d08c61808d568347068c1b4422d986a31ec0b08c288387148c0e14223985e059463a422181ca0b3c5e541c7844208b427f40b785f20622059c0b7016506c61118230834b059460f412d84c204da095c243118104a612188ac824b14141f28fec8243071c0d28120816702cc638812518fd02de09480b6824311f42ca40b3825604a40908cbe816302cc63480b11871048e0d88136816f04b40918c72816702dc0598c1c8d8f14142cc8e1e8d83090c45c46bb848622ca343c243117502d605a80b9183519ee121878483db30c40f6467782c2057c616407780ee3122255c4ab17ad19d6339877089570cec0ec806f095607ec15346738a0e1c1c36c83891dd2152a333c01b08f217247f2466385c2389232fc5db122d065e12d85a5032d0d6600d8f3a80130d643ad80088cbb2c6431d8a808caf31e466681651865193e22787568c8713a4304464182c605846414637866a057230cc52f13a1180e62f8ce102c632da05fd03f0316061405f806e8bbf14c429689668bb30f0c1df806e8bab13b4273804300920ee22d3c5a70b5627d22e6c44f08a2216a2bac57519f517066298ca302ca33fa2d9c14b18a116be6e68e1b02b9168600d826305be2daa2bac643193d15be1ac86e080030e04000456d850e006c03481f3180e0a322b5c631207509c6138814f05a915a6297856384861864396854e8ac316ac12d856a8abf07d40fd81368ab3145470944c38986122a29fc2f11c2a36b47c7443f8a6614bc4d2428b840e10fa0efc07d1635059e1218956821319d40788166801317cc2f884d30ad21902002c2610515000e0ef80090ca602940018005021114f60a5870a859315dc1644521800e2be2287c2fb1fd514368098ff10c26001c4bb4501800e2a92077c1e901dd13f62f185390a3213fa272c335096501c66dd8070898b075c2628704868b17242a081d31ca60d1408e81d90a7a0f8c20b44df813e028400e8f7e87170bc470a876d1b5618e42f8856d0e8d00ae015803106de141c1c544d983260654037449b8be637e424644918a52179c1bc84431f5e1242000c0010935132e000864e89930004387437b80020dea25dc001201912ce000880a896300046e444a9800239b224fc001099112760008558892f000473044918002356a247c0011bcd12260008dd888eb000475742678002099a0acc00102b107e600081f888ab0004600441d80024012203c0011b810fbe0008fb287c7000476843a580021d0a1d1c0011bbd00a6000802880df00040374387859e0ba21c2c08907090da629f81da86cf00041b38e92869b14341d241998a06066215bc01b056d0cde2c6805c863f1674343430f8b5616ca10bc59b042d0c1e2978af4860b09b42e6428b80360a2a148c01b05210a3600d828c85c7169c38a42dd8b3615d206cc01b01b10b1e2ef84de853b145c3a9428f8b3e0c3a068c5e719e9002e00580d0846b16d483c42178b6a42320f8c01b201d07ae12d8e8e839f18e46d5825b09523d520cbc5bd069906366df835b1d3904de00d828e812f420c04e822d00f901862cc85a315cd017e72e8ee680bb04f409b405b88a62d3a027c36f0a620e8a01ccca502ca315201bc021004a057201ac0351a0e0bf467c403586063562019c5290416025c11c40159a9233b463140118d621acc31e8767086613542f9400f8b4639c4701400186d206340f88261063e0ac43dd8015001e1ecc3678ec30ece18fc18380bb0ec21c0c77687b70ec63ad42cc8777032e013c02f80610f72134412284b70e7607ac85385d50bb2001c14b829d0b7204bc1a98001198d003e0c68015001e1e640f8803700723fec79f85010a2e0b8c0e780110d0100560cb81f1006e00e400a87b31d163fea00ac18d03e21eec130831f0562065c1778ec30ec21c0c7768ff90f6d00460f8875b0ece371c31f82c7060a0964158831e801f013c3e1805d00b6017c030877b001e07c413186770b8a3afc7988235042d003e00781f104c619dc11a85c5003600d401b8dbd05ba30ac0198011002a2d8c1f18f32846b0bdc0f885c5003600d401b8dbd05ba14ec171421783e2006c01a80371b7a0b746158263063e0ac40c685db0f721e843c187ad0a620dcc047879d0c560cdc3b187670f6618fc272830b042e0594644418d831a1efa0f8c3870f3a07c4257845506d21ee43d984b70f7507c61b4838703e21e540c687bf0f721e843ce85a50a62401c3c183ef05d208d21c3c1f10f42065c80983690f7214c43db818d0f7e1dac3dd4369809e422c3e142e787ae10ca171c7870f0507ae74c90a7052e07aa12ac6090a4e0b920f8d02d032d073e0ff8782832f013c3e1418d831a073c3d9418d831a073c02e805b006a017c03087bb0ef6095426882e30f3a112478981970f461e54128878301e207c464942e384aa1ee402787c31e2a1eb43d184b70a0600d401c84810eaa0c840b18cb284ab))) (q (q (ReplayFast.packedGroup 6 0x114c07b402b805624ec4a483c7031908b67008e28831b24d43d1893681ef08147068f94805700ac4c68961131214dc2da82f11f8225c2015c18d01ee26d44b7897f0b72106c7ca802b0ec225743728703007a365c4d189330a2e35ca07bc0eb048e08b429c80f6848f25ac4af894b07a6106c2888f75007a02ec3b0896501e21b9438185171ae62482100c25b09a906360c68201045903ae2de80ea845b25bc4b385bd05e214cc7e0895e831b14e42e480f7031a080610085b901d60a0a100c9b5057a25ea0c6c96f12d6257c4a58197007a24844b2801b053903de2e481d3031a1534254400d801a080407b40a3866214d438d87211c8a3a543788435075210140a180a3020a062a07bcff10c2603da100c00d045a3fc43098201000e2b6a100c6132026177c0038add04022b62122c4b50cb60fd4191422d801a3fc4006822d0c26001c4bc422da0263fc42828613000e257c4bb843112f5084e29a90271a8d080e7e6846c840314142cc901a8333084c72e4179891a18f43b28f94828b3dd46a385991609041e6e2872881d714dc1c5404f8b7a0bc4116400d801a013c4c6409383b21932027c98b009e2aac29b8a39135a16d41c5404f92761414297804f01261d6c6c980d585e241444c4404f95ba426c18e400d801a26dc0278a550a0a29642dc86810ec21b943818a3308360304205868b1bc6365c07482b1095e293c4df80a5864a0f92027c04f12de0294282849b1331029659d89ad089a1664166404f936225bc319804f12ba00ae221818d00563972027c5310a0a3e143b187610be61c1c381854b095e26d44bf81c90b72066420d89a31b2e3d34499402b9b02362c1fe83a1199205e4637400d879218cc0068a2308a6294c52b87290ede1c0c0158a310d16106c25784b71b0e29341b480671e9a09344618d4c80570ba46b7400d801a3a84201850b132d0036178863312da114c7148d771ade1dc43b782e905d63ad4372870300561a8c00689ad15fe102c1e9868b05ba12bc7a68b4680570de42218fcd1c1637447c6855e801b38a43b887070dba1b643b7845305e216f41b785070056013c77287c91dc60e9c020832f048a091c1018201095e02947a6865315e2003475c83d3020e03ac0a2825d01a91a8e54b8a770d1612bc7a68a88879316f41e486a30a0a14bc49b84531fd23c742d18a2e8d47287c15e8a2c87930f2417885bd0d46018437b87aa87930bc42de83c91e8e25a429b8453203e3f0435585110286397453947ab95ca2ad429b8fc08d4716f40a5844f1ba91a16226861e845b08b470b44d581e21a12218c535204e1a02166ce8105990b2616486a2859b052c16684d508611a561eb844d0d2a36ca166c5ef0eb639a40a58431085e138c2bb82cc8d2b18f434a47a7848600523d2cf3d0e6e388a3d1cd231f091e8617a872e8f3b2c4c1574739896e3cba397c157207e123a344c72f0e7236ac344863f0635148e1e9852289c3096c2cf85e109c1187e0a5861e8e330f5c72f43c9a00216f41e4875a8cef12d439e46718a0a16642978d471e3a1d8c3b0871f0e0612d438c83f50ba50c762cc831c8cbf169432f46578bb6168c1e98f451ee912c65f584ad03b20d0425846418cee3102291c5ab0ce113f665287051a0113ce10685ff03d9042612d81091f1d139617890650c3910f65db867e8877195c3208c3d02be3092156c43b1d0607a4741820d055a10f2249c4fd19e50e6e3ae84e4857b3e44714422d8a0a3e8a03ec07d045a028203ec39b00f90ab62f384ed09e60de4693406d80da01a41564285850a0af21b0c3611e450d1e7278df2855b0e8c1a3409b8b0e164c04d41bd8f9a06f468183031a65071e2918492812f032c04b81c71e560ab21fdcd8519920fec6c0479987ae0dcc81b479581923f7a3c8c01b1fc909ae13582aa8f1f14bc3c9467184b619c23c5c9e3058a2c323c4ca7b07fe23fa3c3c52f18a1002e7f78fb900150f9e78383e68f07081c0144727836a0a1a237c46f0a061c9a3bcc59f04b60bc42bc441f8aae107a132ccbd18ca059468a412384ca048a111c2231981058e6728c6502c632f2391c779060631b46908003198906960d28c6a8463310c647816519d1002e005823119ed107e2ae84fe8463002c118841e8c530764014424b87aa18a2124c2eb0492092c03744e589ca0aa2387c189059e060a35fce470be21d6c7348d930d7d190e17889428beb14142fa45f38a0a387480045698b3227ba03bc077192d13f63878c96805b184c01643ff8a0e15a219bc47909f907a62c38336834707a40d141158aee04520f5c5a503d507ee2d683fe82a707ec0a9455f9d963532133c3031f0d075603782670abd026e0ea82aa80fb01f404d42ff8afa190a05dc5f30b462cc2038cc63197631bc66480710e4500d601a80bb1a7103962f182e101ca057204dc2ff01351dee17889348ef33304635800319d117363bc85cd10ba114c43c47799106223c22688668eef427c3bb8451089e2ab23bbcab708a62c323b5cdaf03091d5e12188b68543061c150818286ff317c67081611a1d022e1bf808a8eab140c28488ba8ea7344c631816119c51d1e7f68eef1b2d1d0e17582e9045e04da249c1b709251cb67ef81828b2b1654688403980723402370ccd10cee1b8463e425584aa0ba238ac5050a0e2152058c0b50161) (ReplayFast.packedGroup 6 0x1f64af8973031a25c2033c05f088a019c2238e5d0c62050c673864312f225a44c38e290ac21db44968dab07321c2c45f4067888a017c2f08067136226344ae897f0a3218c41e986091df626d400d89a30b72106c499825b05c5019e222805f00ce424c71f8efb02860cac03e85370152034c0748d8b1afa114c190898281d3255c28c82c50c12006c48f40d392b226244cf8453159502a64bc909b0a3214fc304801b124501f64a5895f1dba2592033c4450c6225e44d68969130e03a420d84530286360c23480670559017e02f80d300fa26344da899912fe16e4163893300362f6a03ec4490a4a07e40a5830700fa16d405483990e9a138c0ff821b08a222ca0fcc973132a26044b18453083638a45a7876f131e07d63728703038716b40ce40d380be034c4b7898d12ba26d44cc897f0b723edc226859d08361d3c1638f051b46231449986511345034e18380d3038607d41b890b10dfa18f436c877303f211441a687290ce6267a0fccc1512c107d64ca898112c61c24229836f040a19d44c741c392be25cc4b8836f1dfd054e3478e2281a725442d9894e81a3258437f896280bf017c0689009088e17e45ed897e81a3017c222896f12ba26d44bf80070e123bec4d1405f8a8e1114183805f0a4a36fc72e83790b26161c1f0814302aa0bc40a985b520a214fc3b8876f0eda1dd475a868d0e0636ac31f831b059607f4068854503860e6406988b5116e1e1418c868b0e7612bc24b88ba838724943cb892308161324049c2b10125054e4b58989028a38a41cc876d1952230202fc44505e2017c0a98399034241443b8876d0eea1a346d5863f063622d4458878106de19cc45d41a192b20ffc460415385e2051482887710ede1dd4350863f012e247c491836f0e1219cc4944145925e26242b0897a80bf25ac4af805f058a0e644904127929e0ffc45b405f80be252a074c6430b6a1b4c4b4898712ae14dc714853f0ee224b46568399117d02a617890510ede1db43ba86a11c8a18fc04b89250a16249a04bc2f10b6a096c2cf82b3024e14fa03ec77712d626244ca84030c3d017e1ff88b28057113c3c9400d8056251c006902d00bd01a66808c5502c2337202fc02b028a0034015837d00be11ac23084671d5a080c6ba405f801a0eec015825d00be34ec23687950879017e1e08ead04ba179c1df83bb08b201f404b805f01523eac0a984c7099e354c100806903ea0ba47918261026e3f8c7e740a9815200e46808c551ae22f9c07481611e020a6c37a8f4d049d02a617582e91e9a3c046c4898b12fa106c4d9405f80be31645778fe31f1a00d204bc3c104ba0efc1dd879521063b9c7e7805f0542060c2bf836105322c740e18743194a131c78087051a2d01f61e08ead04ba179c1df83bb078611e42a085c903a601f404b80a903420a6c7c681f88537354c14d80388343179c17582e90cce0f841ef843719e21b84268806901f902a62a085c903a62fac25684b105460ec40c140978bce017c21b8667034101f62a0847906fa179c3ca8ee7012e01f405481830532354a12ec3c10c6508061758f3f05d1068617481a080bf061c0c28b1d00be10ea0d0cfdf20fe15d20a2c9b71316265c05dc2f10dfd00ae006902d005502960898df4805700ac1e0800c805700ac05280bb14aa28fc52c8a330a0a16e420d85ef0ec21b9438180c1063e102c6f180e901e20c641588a4f137e3cfc36640bb8056250c015800d0c6602ec4a08677128902ee2978505014a02ec78780508177035405280ba81ab16d42de8a3a8177351c3b187070b9215040e9852f0a0a407c17780bb04c203540ca81930956118426440d58b9215040e980a9096212bc77140bb927214bc174891d0b9203c40928ca5068236bc41c8837073502962d18599145d00262de844f07ae0022028c93b187624f2015c5db005609740288b53164e2c044d684710b7e3dd410086570ec227fc12c86e50e060304205868b01d20ac40ee813707ca06845a44051828a1d843818051131900ae0068633005626344d88145136a1d842dc86e50e060b244bf841b0d16102c0608de3095e0ac407480a5134500ae2a0847901aa3d1c3218987135a0fc42de83430aee096412d8979132624b420d8fc10bce0df421085d709a60ac405d80e9026e00ac1f240d5a0021d6c6c9804f01a901464d589b500a225fa141c5bd132219c44ca40a9830a044c7e783df0a8217243ae8fcf030e164c1f080ab015212ac0144125895a12bc092425d850609742dd8984859326341748be51ade26c4282897f12660f4c078865f07ee02ea141c5bd04bb10fc1c5402b83620baa006c00d211600aa10dc403043613920bcc007154d00460a5837505e200443a08df9059100ae0bc894702f2003401589b7132e262c4b6818d8d0a18f43b982f11c7105e6006802b050606345248a3f144a05e452c418d831a09745ac878d0ea228820c6ca3514360634522428385060b344c6896f091a18f43b28f9513690b36141802b13310a0e14182bd8d7e25843c6896a850700ac4b180eb1301097635f8a18848f0c841c886e7063d00ae0158947005626dc4c5824712da38a43b8876f1d6a1b94381897d13660f4c162840b0d160c7c49882dd095e0c6400d848b1341091e4c5896d08a638a43b786ef12b636fc2c3897d136606b46aa8f26831b)) (q (ReplayFast.packedGroup 6 0x28622783d70eda39146e983bb1269017e02f8097800e28ca02fc05f0732111449e405f81aa24e44a2891d083603c46cb86e3018100ee2de844f0f1d005600f902d0076263401d800d003e00540a580a1012e017c05d90b10dfa1c04346866d0d6617da05dc05f00b6257202fc0151d3e02ec1dd805e8177052c85886fb0e021a8433686b3021224ca02fc9c700be2a62050c03b000e025e01d897e80bf16e41eb814b09c21c644ae403b803e0f0402f800d003e00ec00a83d5029626242da82f10d4a1db470b898680bf003400f8015017625c202dcf1305ca389201dc0bb002b0f0401d8015132500ee01d8015088a1b5c2bf820100b6339c5ed8efb152a0edc76e8b4880b7111436b857f040226b469d814300b60eec4ab8fcb049e190c10d8987117e0b2c0478c470d521ab4181863480b70e64162892c807700544b984450dae15fc1008978802b025c01d83bb01f2151c069805b024e017c20d890d150e001c121808f002a093c050405f81a6025c01d80f900be016a050c1a10786350c050845d189233cc2498161176e335a0d0c45b043d034e04b803b01f20e6474f8449000e149c4c0852f003616f41788e150ede1b943818995033a034a093c789162103e62228399077603e42a3824f024e068207cc4451a760eec0aa86d70a8e11141cc824f07c2424c07c81a18392001c6a440f9873203e40d081ad8a3e0b020d0c78507fe1e7a07cc2f10342414420d87710eda1dd407c868d1b5618fc18d88ba81bb163c06e81e908d900ee04b803b035a1e2c58841ad8262001c4c482c51249051631d8b2e8077025c0a283d30075051622286d70afe051412a860e828b111436b8d3b20fe05440a2800682a341fc22282e5201241247e583b716ae11a434f4145888a34ec36b85bd02860f4c0a2841b077614bc2bf8151056a06b40dc8cb501e21e5c26481c7036e0c4465741b9a1261da41b181c7099106b629f892882a314fc48f414585e20512069c99512a2034c4c74115a0fe3f7c01c4097812e2b8456a852f088a34ec0a1811513ae426c29f4131888a1b5c307857f04a9025e04b8973022b11141cc897f077625341ff88b4812f045457485bd012d04562228d3b12fe050c29785bd0a7e248a03fc67f20861d4a02fc2f120a21dc43b687750d1a36ac31f831b1171016e5428b3f07fe242201dc9950b7226643bc8926803f0034287805f001a00ec00f8a2514aa28fc5198ce700b629242268df70df61b943778a5901820c7c0d680f106320cc44df894100363c4c2618a151e0a293a02dca33088a424c2238e3f04023bec1958a1502a2006c52781010cd226fa00fc03b00be003400f805b00fe286451d810788a2024e398863d0ee60812046c5ad1f0208a203fc00d00be00ec00f805b1ea2287c51083c70a32113c1ea8a050efe374c50e81f50df5016e00f8a271ea2285a00fc01f1472289c51a8631088a424c2238e3f04023bec1958a0902a2006c51b81010cd226ea00fc05b01aa114c046801f078e0f4c229807f148a282c2ce841b1c521dbc372870307d6174c18c8321095e3b6c520401f88a61f6452189ad088a424c264801f096638a43b786ef0e06146c0d6840b020a0cc415889410b923c92046ca2d145201fe31884451b15016e50b8a1f143618c422290931c7e111c1008efb06560544502801b143a040433489b88077017c006803b144a296451f8a3307a6016c524844d1b661bec3728703063e0c6420d85b90d16378c2578edb149d016e5198a25088a001c2238efb142a1c24527403b80be00ec02d8a19144e28ec22881070e61016e1eb844f01aa14bc61d876d1c8a36cc2978c3b0eda39143b787030dde1b941eb844f142e28842ce841b081606b43458711063e1c940988351061a12d40a381148077017c006803b127624dc2928e290ede1b94381807f1452291420d805b0386290203fce290ede1c0c37287710e0e1c7c292852f088e40242fc808d0372067480484470a8e1f54254807f05ca024c46741b9a012111c2a387db095201fc17288d5012706e4284824303f502366df85870b263974381808d149628ac3eb8535081612a40498940811b140c2d8894480ff36fc2c98447201217e4254847d0a4a12440db828b195e128c44e403b801a017c12f893b08a614bc71487710ede1b64383825b0dde1c0c1358ee506de141c1c68d8b011a00ec23583031d8e35ac1bf807f1abd09ae3e88a0b140e2844779840b0a3613244a082b1020a17240ec826a84bf285c50c87d3140a288450d83d30836111484982b50992287400f80230a3e16b482482c102020b944dc81c701e20d8c65a425b8db211145148a0b06de19cc1a68a4080eb14242cd84b700ea11ba02fc00d0a1e017a10dc1ff117d017e02f800c8407154c5748ae111fa29e41eb8e3c84031464318860882a7054c10e41f98a6e019a0c6c32107ce0d32074c2b30d05025e2978ae713b20bc412d86270d3a1ae404b40d388361212068c9e9051e2c62054c9f3121a0a3c597407d9dea3a6a033c14b06e6114410d405f80be019c03e896f133225fc673825f02961bf437d87010d1a1a8433686b3021224cc74f8f13118a1f1c4ae407d80fa02a4068873108a2100a068c2f101a102a64c9898112c60bc431885bd0a6e38e43b8876d1b56148c23989271e263a7c4a88cad1171) (ReplayFast.packedGroup 6 0x34e2e482f50bd20eec8418479012e17e42fe85ff1022034c16880a5180e11ac10640d38a8211e42f48e2d09fe053c18b40bba0fe2d5a05cc1671161025e22281571a75017e222870c80270024816805e8013017c00a800f00120f0417a872f136e18cc79688c3049e35347e3898a8013003c02f8015002600241e0805e80130bd439780b900121ea44c489870e7a12bc25a8097130902e617a8f2d01da264c4ca87b1012e14bc36084af0d8d004e00a805f001e0f0400940978b92399424e82f5003617a405180b905760382009c63305ea1cbc79685db04e60afc0e4824f012e2f444cc80d30ec61d8434689b1131a26d446282f307ae02ec2cc85b90d6a050c0a3873f1c5a19540fe819b1e9d003e00a805f001e03544c582f50e5e0f042de826905ea004c0a781431cca265c2008749135e1f044d989310566167c7ac8e9b095e028c4d440d5801e26da05fc1b3018101ce22c807e801f017c00783c1002a017c039800905ea09a4009814f130e39944c4873d095e12d44c287a90145028613482f50b92411c153811303ae1762039c3c105ea09a400980d505ea1cbc4c9814f05ea1cbc73289950e7a12bc14187b10145003e02f83c100e61d84381800f164e27fc4d682b308162c02007c933002a0bd413480130286141402f80bf022e01cc3b3863f0eca19ac3ad8e690ec21c0c35085a502462ca43ff87fb05663a6c59080f9001e0282091c2f504d2004c0a180730eb639a417380f9097e1d8438185a5136a102c74d8afa81f3136c1b682f504d2004c0a78e6501ae17a42a085c9024a03e40e983410412413c01481b1034d045e09183c1022d048e16185a51fda048c3b082f50e061cbc59a8b3f05663a6a091c2f504d21724755849f1331045e406849f167503e6176824f039234c2076c9930506260205fc25d00bd02e62e48e65095a2fac051833b03ae053c08b80be814717242568beb068218a202fc01500be02e40518ff1131618bc30986cb05f23fe479680ed024612d40a682f91ff218bc07c824f1186049c22683311a963fdc69e41278c261402091c6130a4103e65998ab91672242c29684b50a6a1bb471b40ed8c26001c58140a380be3fc405c805f002a0be47fc814d0c2618bc07680a3000e2b7a051c62f136626bc2dc83d705f23fe430985df000e2a941b9844d01462be2076cb3d16662ae458789f1167216e425a85351dea3d6206ec5311f3502e602f801505f202e40768f2d1fe20be47fc86130c5e03744c385df1312001c3ab86c7096a2b62076c05f1fe2005402f80b905f23fe4309862f01ba03b455589e5135a1fc43f983730b4a3d2c00387610eb61d943b386a10e0639a4335863f192a0282076c0ed0b32351c3b08703000e2b642db84b51eb22492076c00715b9037631780dd135a16640768e81091903b631786c481bb0be47fc85050bbe03742cc85ef0ec61d6c38f8e690b720f5c6d28143085e091428640dd8a0a126c3098007154502e60a6898101f23fc40a686130c5e02e40a682f91e5a048c7fc86130a621b0406e86c7096a03b206ec14d0c260372091c14d12c503e60a689631fe20be47fc814d0c2618bc05c850501f21d8c2f78fed0ad103e638f80dd0a6a03b60038ae281bb001c57340b9800e2b9202fc0b900be03e44db402b81e200aa069d0010c56246205dc513048618ac3b1875b0e0e39a412b82e680e73d2c4ff8073140502e602f80bb057a02e44c680ed12dd02ee02f80bb131a034c4ea848d0c7a1d947ca8a0281a71a544b740bb857a017e00a805f01b9025e796824f1a71017e00a805f0f42266202fc015012e1e8405d8c9901a61d6c6c9805e821338a41028b0c812f025c00a87a113e62c445748f7501e21d8437280c1167d025e00a87a1130204243d08e290eda18e404b8f7513b1025e04b8e2882130424176848712c50426104834f12c503e64b68f51131503b6246849b0c7a144c3b28f95123503763d0899681ab1e844c040d38c563e5448440bb8f42258a05ccc990029028615984330ae215dc7ac8d9704f209ec1ab81e501da19240c7816901720c2a04bc76d0c723d2a036c1572082370c7f984bb013e118c69f81ec80bf38a44c04051800e29e2015c41b0495007e530808f11d1005600f902d001b00544a4801512760144006801f002a017c02d806d0782093c04b89430a5e00ac12180d51a99025e1278a0b119a059c2278d4c80db016c222837d0dae34ec849813102aa34942c380dd1f96139c2ea84c9078619fc1df819302e213640ea83b900da048a028c0151276005404b800d003e005402f83bb0c6202840288a431e8602ea028c6310a5e01443b8868d01a603e40158243043a24f42718efe81f3093c50588cd02ce113c6a240d38a5e18c412785ff01a600ac1218d2f01ab113c49e402b8b7a234401588ce81a718c41278a07142223340b3841b0341028605083bb0c62017c2228d3b1f96250c2228d3b02aa1b5c1f090930c62093c1dd80d3115e090c44a40d38ef61f4450888cd02ce400c0d68a0c8177113c4a1852f00a21db47228dd31269028602f82e50b7a18c412789390176034c22780a1085634bc180861a8177111436b81511a75017e49d805f1d3e04c406980bb14b226fc3258a3281770f0405d40d3937a28a43258a4480bf017c31880970177250c214852f00a2)))) (q (q (ReplayFast.packedGroup 6 0xacc078840b06d609f2031c8c9121223a447988ff0b5616d420d82b308a63d24084402b802a004c038800b00763bec02f8e41015201dc01583c700c6023459380d116510236046848d0df61b9438180a3015a280c4fa85b90836378a056c0f1018226d2046cb01160a27841478af2805700ac4774077811a02b44bf80c500ed02b648288fd1236238c45d844d1e0902a659f811701520f1c59d408d9586275453688ef0c762a9a01dc013002a002c02f80711c82112430386050076420c056808d01a611447a88989040a1db4722873112e1027e22885371ea2027a069c0d301c226042de8995083638a43b8876f0db21b94381819d1b2e27144f5836f0629038656a8a7108a6023c63240d391922424479864b11fd0236056808d12fe2634062c48d0df61b944da80c101e224ca015c3731f6a241447e891b11961134015408d9f6a243459f89f316222a1c5748117083603c41598fb706de023c28a83ed0dce1bac36c86a7071e0c6404640ad92de01b4050895f015a2ab452f89cb011e03c41598c4d106e30b2056c3d50b7a113c05689c114d202fe078856f018102b62de83710c9e1bf437d86d90dca1c0c18a896b083606746cb89ce8143236447688e5118e239c1b8859f083603c4227824a80db273454e8aa90c962ada01dc01308920054005805f00e2390400f803b06e601b429b84511dfe027c05087310c7a1dcc10289ad0f4a29f2050cadb0f4a29ba04fc90111ba23c404bc5b50f2501b604b806d014202b4593809f150102b624686fb0dca1c0c051809f153205ac4e340a3817e26b2050c373120a238c48c848d0a6219cc37e403b802a004c0388e410016017c224801f00c600ec775810280c72b4c4ea8ab10c962a9a00fc01f00c6028405180bd0f4a2a144e280ad14f502f64d689ed161602b62da841b1ede365a050cb3b0f4a2a1a031c90d015a018a00fc8e9156a2a745548ab7003e090c20d8fa9049e350a01dc0bd12d214bc062803b14be270422780f1197900ee121803b011e272c07880a0818b2a6c16b8a5c817b23ac46c88e50076239a056c537120e237c47f836f0cea38a2051cae515aa29c47118dff1c51018e46488df117623cc47f85ab00c5007e4e688e9156a007c54e80f10486028664b8ced1859027e1218e2302a61b540fe8e690291025e1018b0080db3e9c1018f0d00da01dc2268e3d12b901de32e89e880db169c465890511c622ec031c0f10319002e00a801300e239040058e6300c601b403b8195032605bc0b982691c12049c277857b0c2101de83f8b4b16ad01b67318e4100da01dc04b4063802601c400a8e41001601b400380630c62093c5e240978892118c7e5907f0b81018e22480968017004c318801500e239042ff87a1013e002c0508e410c621e8405e87a10bfe18c47208063014301dc6c640639c82018c73280c480c7064c0ca86311c82028430180a300c502866d780ff003a02b417a818a8017027c00a801300e21e84720800a80c7018c228844f1555018e55a84531615002e00985ff0c620054127806301420b3c00580130c62093c2ff907f084d028603180130c62093c2ff80150142072c4368daf05ea0602031c0130c62018c05ec143017a01dc06a80e10f3225a205ec6bb0eae1b04095807706e608141eb86f880c7004c00a806310da0bd40c3406389e636bc17a8e65030202b40318102814704a412186bb0eae1b04095859f00ee0dcc1598f69203a12bc25b8e2d117a1a1c27a85c9174d02866778cd502c2311a04fc015002601c43d0800705ea09a4050809f032a064c0b781270b92339c0bc826f0aa62c145708afb06e63edc29a871d1745027e00a801300e2028417a8e410bfe027c83e800a813f005400980710142390483f82f50c6217fc65580a3013e0bf41278426814718c473f8427000e1adc67340a188d618c472081c9049e0bd42ff81cb1b5e060405e80f8813f326c67b81651895025e1018ce680ef067c22784b880e3004c00a803505ea336422f8fa4806b004c00a80a1077600d417a82691c12398c277860b0af60f0c08a819302de049a01ac0150026028c05083c101a60f041dd8e65013e09a417a809700ee00d40ca819302e205bc07d81270af60e7c449851f0c0e03b403880a5889e362a01ac07702860f0412783bb1cca027c17a8097006a3774249826518b2185406a8c5101c101de1e0824f0776399404f82f5012e0294081807702c6035422780e081a709a417a80a3077602840698123032a064c0b781270af6093c0e481251125049e15782a910f60e8a092c6071a91048e05080a30776034c83f80a101460eec12781c91cca027c2494117921a27cc543814515d1034e12781c91cca027c17a80a5020601da051c0a105c23a247ce866302e60f0c08a40a19c820eec17a8e65013e0284235845f1a0a2d5a050ce4101420eec732809f05ea034c05182d108d603e60c28daf09e5028e31885ff0bfa0eec732809f093a025c23580a281db22e44c98927132a0a3c4c740a3887e093c05180d501c20b5c05c40e18eae261a06ac6c11325034e3188e41049e17fc1dd8e65013e0bd40e480d305a211ac3b5842681a717fc2fe8e410776399404f849d08d6028e2f484271b5e0ecc38740a19c8215041dd908305ea39942e481d301a6398c13880a10146377481a845f16ad) (q (ReplayFast.packedGroup 6 0x14ac0a084230746160472c82ef00f626544b58067128901ee2da902f0bad01ce773872c80e3000c00580cf05d235b4035c459009b01340078003001621ec7dc811d0b96033c20784110b1a163c057846d00d60ec4361866f0102020c04281ed05d2181c2248337075501ae001800b001e172c08e8411015e02a47dc887b009a060c0c4806b08da417c22580cf0cfa172c08e8039010e181c36183cf0a7201c2035cf03070e00e2026c00b009a018e03d811d0b96033c82f806a809b018c005811d0b9600ec1828183081e1044026804310da3b9c2c68529014101ae33e80aa80c7002c6d780af1fc1003e03180030016033c035800f02e6017c707845d0b020954306400f80d6119c005800300c6172c08e801300d601cc0488305019e105402f841100920ce4007817709b20b94045809b0159024623380bb0a4e0474054889280e701ac233800b0b960474035840f0822164c1ed8ea901264152035c00b0b96004c0018063019e01ac048867d017e0eec043879500e5021e1dd85cb023a178c2368415078602ac83a8795078200e40438607075502fe00180910016172c03580cf006e004c03185e3017e00e433f82e50c0e1814017865900e6172c08e840f08220d6c1a48593094e3aa205fc00b00d6033c048867d006e172c08e800300c6178c03d8b4b06ca02ac01780e307ba108c2128ea9082e0d2425381d71c36031c04c8385017a354a048c00b0b96047400980630006060c04880030016004c37040bb87763e7a048c0910dbd01ae03180030016111c222806b1c7e1e5433f406b9b5e41fc7d4810300d6030204bccf919b605846264063812e018a05ac4611ad9023605f803880c7023405d8461016a002c0318003007235b405fcb9909f902d605a800a8177000c6b640b5815e3ea47f040b3875e1512057c57f0b1a161c2c780da8147337c0b08c5c80e3172c054905f082216342c780be8007000c2b280030016117c2e5807107b2417c7028db11b2a37bc84986db06ba0d241c184c9098a12cc0ec8dfb0c9901c623580b30016033c2e5811d08be000c05a867d00e202ec05782e505d2028c28e85f9005e005c00e80871f7221ec062837b08aa1b0a038c0cf006e172c08e836500f600641ee8071082e37ec1ae8fb9098a0d241de8fde816b002c2e5845f016a004c10640b5801604740c1800300760ef477340b38016033c2e5811d0166061401b839a8167002c06785cb023a117c00180d1015e0b94174851d0bf20324009820d084e02cc33e817d0146031405a808704720d1c39140c9819e0ba4172802f044a0322069c4a503dd034622f80d0819314642f180c881a333f43688d508193155c06481de818b11e429c80be81830f6420784110b8e1cca05fc5cb019e1962001c4650006417c00540bd844a08cc27f40b1825626b2056c02907c63f52055c40f00920fba050c33f01560ed410380a0815315ec2bf8410800711ac001409380920cf40eb84d8800711940058003012636bc0098183081e171c0bf40938016000c22f820d01263b9c1dd803a81271d64005408d80c6002a001d07f0006119422f800b16ae02341b280190125000e83f80af08ca002c054838702f617e42fe9075081e000c1d785cb0441000e22f800b08ca02a4167817b081e012404982e506b600dc83a83870bfa17e40be80af0692171c0388659082202247fa84a70b260aac7dc83cf0b120ca48428bb3044e122421380b1023e088c0d28003046102a6232800b011a027a049c0370f2a0d9404983bb078a171c08c8548814b149c2928fca814717e407282e4813f1d7408e85cb013d02861f1840701ce00a204fc33500e1017e2e5805e812f047400540758b9601d2049c07b00e10236067800a80ef299c531900314d101d603d80cf00e319f41f7811902b901b64488ba880c7033c174405f823a3ec4707403b823a1aba01ac4a10a8900ae25a84b71335004e08181011f520442005c00b00263fc200fcf830029004e005862d0025003e66e86e91949002e007800b00563894006805f006a39046e7801f00ee045a00fc00b005638946e7800d00be00d4720806d003e1464305858105b200ec03189cb1386279c4eb853708a2025a031cf51089e274c4e089c91e0a273a01dc03b18a9007e0068035001600ac720806d1c4a017c30c801f00c601c44f289cb0f4a270a038ceff05ae0dcc4e0406d801600ac7128dcf001a017c01a8e4100ea1464305858105b2018c036807118aa0234047845114bd023662a808f14be29bc0498a7c80e329ec054897280db16f40368f51089e0f5c03880bf12bd01b62de897300da265429b8453073a3d8430b4063813e018a03ac00b005638946e7800d00be00d4720801f013e01d40788ca5106e093c41c8d5280e32b04551863b14d100ee4e2808f119100ae009800b007600540388e410056023405080a308a21cc431e87731ea208144c440a3814a2ab434b89ca8143257c7a8897080eb426c05083730a6e11447bd87710eda3ad43838e450146277c4ed89dd00ea275a051c42d07ae3d0c56e873915ad02865508aa313920a3c54f409f813e0282046cefb00be018c4b9808d01460f1c6a780bc8147018c4b980a314f6278c054c63b1611028e05189c513de091c4f540a381e203a4596863b150902364b98ab3156e273455481ab1f86) (ReplayFast.packedGroup 6 0xc009856b08be00fe16f8e9f20723e6401f804b849e2bbc6a940478a0e023c2ac8737071900fe27e80a50071009e03484fd210608fc74f804c8027117c7f88012804302045d5401388be00fc0098021111a22ac43a802710ca229c82f804f1101009e0108013007e223443a84431156117c1e088a30a5e1c54453859d20be127c440884708360bc4686905104ce01ea010c013007e009c22189968027004c01083c71a11008600983c707820f2c22f8047001201840368021064e01ac03e8453109a012c434407d90b2012c425406b80d6361c03e804b0836213203ec0f710b101b6035814302ae022c036807d109a114c425407d811601ac2cc8e9700961d6c18c8d93012101b66c3841b0d562102035c87f10a621cc116886280c3176c44188771152215c2dc841b07a600f47288c05112e1d8428b86e50e0609d40ce801b1075013e20d84531b0d011e00983c7078200fc0048879111e21742e685bd0a6e01b473b4013807e117c023804f072a110c030888910d6223c44585050a5e40cc3b1875b0e0e364c2a78ee320a212bc25a84b7110e22142e38f5d0026025a030c03f008e013c2218395000601841dd806b019e027c4ca82ef0b6a1bdc4c9406b96762aec59f85050a62351c3b187070a9612bc25b80a0809f3424023c03f008e110c1dd8009111221e4435888f10ba14142d1900a808f0024035844b105201f4043875b1b261d8438187630e0e011c2978e170a9e0bbc120848f009e01fc1c5884080ff385c177852f071601fc422406b801220ba01fc06b007e22ac06083bb10ea219408388a6807f10a401f83c7089500fe03580ad01820eec417803f017a02bc22888630b6a3f24067883c815f10a406780ae817b21c409f8858815b01ac214844b07761734076803f015a1d4405e40ed90ee229410c8866815b216438b885a80d710a422f806b01820eec1cb80ad001226dc395809f07a2372c17780eb08a225b2075cd1518ca18740b08ba4805f00bc2aa40e9805e1c9a073c02f083d0396017879081c700bc11040e1805e196206dc02f0ad9035e01781e881a300bc09c405d805e0172065c02f050d03260178c06817700bc14940a3805e102204dc02f1ff901e601784fe80d703041dd83c700d602b4004807908a202ea04bc301190d01ae0608397078e0eec22f80ad0012026c2f887630e0e028c0a1814b0c8201a40358a2514aa296409985310a0a025c2e8854a8147026c2f8875b1cd2028c847896e81472a9c1b980a2818310a422540bfa0aa103a057c0af0e8902f643e813f10b502ae08d80aa8177004449b40af85de027e04f825280f301e435f80af0776287a057c14b0d5501e62fa814300f20bbc12940ad819e0022051c43307a21caa050cf5d165d026e2cc85a31609024602380911082216c29b8e90812338a404888630dca1d847ca4091863e38a4431404f90e221a4027883e811721a442c80eb107d021e2f790331e8d01f6282851110a101b631c8e45010e366403e402780da112a010c021004e0e041d2404b904239443ad8d930ec21c0c0238e2910c6012c20d803d1b2e12bc42f8543106101f603e884e810f214c4458dd710fd01fe20d840b056206f203ec8570f1a2132038c07d00e101e62978975200101c62db852d18ad01b682f80088097216c432886310b2074442540478b6a2b42020c007103d00fe297853710c100c640c88171042065c416402f809600bc2be803105fe080423285850b1e01fc0364031806211940234031808e01c431780d70a8e00bc1a58031063213dc2c78bad17fe00fc1a9812f04560f042b284391812302c03c905b179a1ddc7508bf720ba0c040f38f9500822f7c322875b01161a6c6c982db1caa130203fc07f1b4e083a03fc02f181211e423b84c718162ffc2c2858f081a2fdc1fa810c80e3011c017847908ee131c605809b1ebe18ca036c47908ee131c017834b17fe302c5c583e90135011e606802f805e01c40248047008a16142c784790db6116422f837702d900be22f8be7005e0244043402f88be00bc22c80a10782416c03c846100fe01b41a5831908f2078422b8bfc80ff117c274857d005e182c05083c70b0a163c2c88b99093100be043845f021602841e0845920b613c42c2862100fe11140178899015d00be04380a100fe00bc1e580cb03ee01bc15d849d05c901fe043841301420f1c1e584f70b1e1644225844100fe0ba412482bb026d021e051845f17ce118422f80ad010d02be3bb8c12810f021c13b8bd2810f021c5e940ad97ce08fc00e8be917a5028e22f8461026a028622c845f06960c640f08355013711dc23c8693013502460488174813711dc23c86f2812307dc7de40878502021a045c34b063216142c7858b08ee15f40f9827f0241021e27c84e917f20a7a03fc4f708fa11ec0ad815880e7006402a80fc80e3016402b84cc80d7028c68640678f3a0aa202dc2a5208e076a026c01d0201003e6758c9102be334a005c5cb0555000e0058003001e047402680cf1ada095423380a8809b1184007c06b0006013403f800b001e013400180711f720474039814108460e8c78185811cb20bbc067873509ba0ac402d897f129224cc4cc830f06121a7202dc00f0562013420c800b000601c40678fb9023a01cc39a83bb1e06165c712806b05fe0e4c2f1805b017a))) (q (q (ReplayFast.packedGroup 6 0x37202bc059126a35744a483c1126e392c02b893c80b325146ae89490e6a24f449c8107077624da02bc3d90bce00c4022800280030f646ca80310002000a02ac0410099014e1cc800280930ae40dd8004808b172c07240438c5a1372020c0610731007e82b801e8027004c02040278026009a007c013001d00fe00984d8805f004c1b3400180260002014c01308e9007e00983e28033004c014401780de004e00f8017003200c402a805300ae0164001875d207e11ac03e85af1e5a094433d8012803f006400b8049008a1d74233846108d6103c03b87f4802f00bc00f801900620154029805700b2000c00d807d0b5e010c1678017079e3b54004803f00f201ce22c8d6c802f00c4001801b009201142ea801708be1164305807a802f005c018805307760274039407d803200c4029805902ae005401f873507b2116436b83ce805f05cc00fc0310092011403e846708c211ac207802e80330064845801f0bd600c4024804508ce01ee2078008803301f4845801f0bd600c400480310006006400b80cf01a20572039c07316ad010e02a80530086011402b8059016e16ba00fc7c1003e111401880030036080200fc0310006006c100805300aa015c03d80590b5e007c03ec0450086060a00fc0310092011400f407b806215ac001407988ca00fa03bc049008a0fea03ac5b50ebe4142036c637030901ae058805080b714bc284856280a3093c009404f8146395a026c0030061004e6a4801308b2350a009c04d1986011420c846100250136082804d1a9211640288013008600fc0274051809a352422c8d431a9a0fe4009803f0ef9013e698870f002901362308d488097034400a4047852a104200fc00308c611742078015003e3e64004402f803e00ba020c01308d900fe0228ecc805f00bc004403d848622c2018c031104200f441180d1007d00f6018882100960102018c60110324054023882f0b7a0dd417885790096208c01e8827006220aa01ec60110320bc480a85ed1caa135c288876d103636ac0cc4031808e20bc2de881905e2405430086f7105208541f98031003617241e3881f10360a7401e8824808f180480a82fb205a17147fc853b103a209c414821310550106020882f0c02206480a837505e2347c2bc40418c02184c6ae85c31052141402382ef00821892025c573103e012c7b9882e8097207c40c8601202a0bc478c86f71cd62072023c829202a18042f7875b1b26207c7bb882f20a220aa01fc8171032207c01f88230096011c417404b8c02206430985c3000e189440482ef028607aa01fc81f042a36d41748429009620bc00385c30c4a0bbc01f844b1ad9012e40f88171032011e162882a807f180440c8817039e1db439a8823103e3ddc417855107762072006c003001a09842d440378296338a01ac2f51f4900be00185a1001900ae01581dd134a12dc4d3402b933e00ac4ce402784161e0a009c0130a1e003e01780130892111400786310782009c447884f10d6217429b80351086222c2da82c505e220cc70a8e9f0ee2204c3698cac806b177431883c110ba21ac2b580cf106621e41e985bd1116106c60282750e25009e009800f0782146422285e30006006c2b5800d079a0f2c130811d0b96103c36180c5098a060c23a8191057616a2007c013042a00bc0098449088a178c01b800d0e56027c01385fb0bfe09bc4c9800307b6047420782ef0b96098406580db07ba006c00781c101d20f8c105804b030601d420e8241132a400c4c7400f849e00d4360800f09be2d0a013c003001a04742078445013e172c130801b0892178c74f824f2106030c0c180d5004e124c30380e3026602cc25385a8806f000c13082f505be191c3cd827105a60b540f880d9049e06fc06a86cf163a2bbc02d402f805e0854009402f8026112422285e30006006c017862d1d3e3c84841803f002a35742e186991be23bac06486e1006e05ec05f403f85be188a017c0030026018401780030036004c22484450bc600fc00680470bf618c42ff811d0b96098420780db0196093c01a81831dce0132023c03f001a000c00d8013088a178c023851907960f0408e85cb081e1b0c29c80c50306013c33740478026112401f9083001a0fcc0178003003611142f1804707aa2574395811d013e172c1b083db081e0bbc06180270306181c071852b075e3fd405980eb1db61254228807702ce2382023ca79140e29cc46d852f0a120bc412186890a9d00fe0178003002611242b582df0d9200fc028824f008e013605c8b42808f050c02380cf129d011e3c38956807f000c009856b007d00be001801b002611142f1804d001a011c31885191d3e0f341e583c1023a172c20786c30a7203142628183049a19bc0428567010600ba023c0030026011c030c45f1d3d012e77380f50475011e023804d00260034001801b08921114395811d013e172c1b083db081e0bbc06181830286012c6b184d70a0e145438088d30d660b2a01ac0a70cfa03840e28baf06be00d2025c3710bc6050c6b186fd0db2012c28f8edb1fea0382025c389071a0c8404788ba808f01340068013088a178c023851907960f04025811d0b96103c0c186c30cde14e4027c085010601e2025c003003604742e580c50d85011e22f801300063a7c4bf8b5512f20dc402388b4804f02340258026809b) (ReplayFast.packedGroup 6 0x4b400f8095002200cc02c401180ca1094017400f8042001c001800d008a0f7408e804f04c2108c01a800500860024117800e801b000c0028021000e013c0218009023a0984030800d026e012c0dd803d001f003c33f400d8042001c08e80610846000c002804f00860024028802d008e2e3c5da8165181e00345b84009842204742e583f304c2006c13982890502016c2d4800900c204f421180fd004a008c06680d3210a2fcc5cd8bc317ba306408781e308fe199433c81ae8013017404d8012800b000c1308005051a0aec0108007009e0024211804700060a4414681f300a200b40148019007235b400b800d813200da004c021000e04740018261000a0a4414681f3081e002400c801306b600fa004c00304c20014148828d03e60aec01440058006006c0288021000e013c2e5811d000a002400e80610ab6004c0008053009a015407087588013008400385cb00ba11645f040058042001c2e5811d00b6013c00182610032005c024800d000a032c15d84eb09f60184004823d018e132a006c0190042001c2e5811d00b6004400680ef068a024c0098bb7007601a202dc40f01ae105a028c02100a1015602d8bab0106015202dc085075a2eaa028c0510061016601b867e80030f040004057969a000202ac0e7000100a6014800080a71574000404d8aae0002020c51d000100ae2b28000801b013c006401182760042000c02b1fe226c4020803100a2000200acde501120052016c021005a00c401ec03f0846001a016c2b9009900460f982848003184c00380cf0002004402985b512e63dd43ad8d93007a395470a85370059014e30980068023014c4ca800180220002029c613009d014600180d1000d013e0678006803f006c05d8297003d00860108ff0801313ac27d8236800f001c004404b800e1d0a015c0070055010e00382ea8083001c4d74037800e112a00cc0070a8e00aa00bc007008500561898018800f001c7f880148017002c00b4035832a00fc005c2b7001500b64c8834512c50056003804d001e00da003c015000e00844bf4015802a00d40278000802b18c400a89ad00b600b400a88c0806b00b4318801508be093c0588d2c805b00c422f8052802b015400a8631005a22fa00ac45f002a4124016805105e241443b88eb500aa22ec3aa859b096e085c2418057056206a400288ac802b013422f85fd06b200040268631008200b445f804d008200b445a8021009a0104178845f0bfa0d6401a8031005a22f400a80d1068a22e40fc88b2806b1674828876f0e061dc438f80f31d360734158800d006100b610885b50c6200b401a864300a2086c01880591c2a1d343b68dab0d22264c025892c80b310fc29b8969068a0052028c001006b117c01a804c809f0b7c026403d85e20002016c03d009a14bc01690510ee21c1c743402d8bc60bbc0188015008a03441ee802c807b18c422f804d0486084412782df1a5900b608e846b00d900ae3198021804200b42e28e8b05f63fe4816802108be17942e7811d005611a40ca840f00be02a401e804f00ce064433e818a805704740288252804311ac0268da904c6008480880591b4100866d482f71e5a00840c48b4b1ff23a2c6d0811300563f8c096402b803618bc22f82b91f7a376c41a80310056165202cc5c504fe068c32640219b5240b4010405180de01b2005c00b008f0ae415d801680870bac02c403d8b26011a00ec01d0046172c0554037873200f400d86090a323b5c16f803711a600c476c8a0f011e420c6314037807a00c400d86090a323b641cc804300a20bc403581ff0a7a1ac431e89ad0b6a1d3426d84bd129a023c3e7803680d70e6401e801b0c12146445f4051807a00c400d86090a32139c76b82df07320144038891880a3010c01e80310036182428c84e71dae0b7c76c8efb0bc600547378a95169201141b883d116020c546fe8e5e808700f4018801b0c1214642768ed705be3b640218a831b2a0052021c03d0036182428c84ed1db23bec2f180431b2a2cac02283b71dba25ca021ced705be00b201ecefb07323b5c16f8031007a005400d860909ce39bc2768d9500a201ac76c804280d7246c48688bb11ae052c24088fc80a300f41cc8efb00a201ac17883ff15ee22ea035ced705be0002028c01b0c1214641cc806a807b3b641cc803d0036182428c805080e339bc00a400f88b2003a037c26d0046037c03340618b0616342084059816a01cc00940578b3e0bc41598234801f11840074043811e1e9a000c001005b00540184001805a251c00080431291000600089370782015a000c057005a251c02c82010af601bc000893c80b3251449c8445020e24f202bc057005a251c02c87710b96018202cc9451286250425a870706660154457405780ae016449e806f80de24e202cc5c7005a01644a3406f820e2512030c057128a16d401689471ef624f402cc4450001015e49b8057068a250202bc937128624e401689470cc224f44a2859d00ae106425a8415065a38cc03882ef0562017a02bc9450b3a12d423885b50ba601d477c874b05de07344fb82591cb100b64a2802d0b6a015c4a183f30e7a12bc25a89411c2224e478c893d0bce0f6402b8943128a199c35e8747123900b649c89490b8600b449b8007128a015c4a185991e4225046a3894500ae250c28287630e0e)) (q (ReplayFast.packedGroup 2 0x15a001c0050042013c0218007003a172c08e841107b6009c207806100120064020845f0006098413f8289045e06d42d480ef0126005410640098042001c08e800304c2003402283dd0012103c009835b006900260028021009e010c0038003001a01141ee8009023a01441308423084a00d4005806d001e) (ReplayFast.packedGroup 1 0x31000211940044001800a008402780430012006400380030016018c23580010075002e00e85cb023a10441ed80270056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26005 : (runProg 6 (evenMask 217) (s26005,get4 s26005 0) p26005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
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
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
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
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h23 h30 h32 h46 h64 h78 h79 h87 h91 h96 h104 h106 h111 h112 h124
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26005 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4676,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u53 Z1041 53),(R Z5415 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2212,(R Z6678 u111 111),Z2212,Z2212⟩,Z3201⟩,⟨⟨(R u65 Z212 65),(R Z4874 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1326,Z5679,Z1326,Z1326⟩,⟨Z2581,(R Z7072 u30 30),Z2581,Z2581⟩,Z3505⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5162 u124 124),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u32 Z1614 32),(R Z5785 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2753,(R (R Z7452 u30 30) u64 64),Z2753,Z2753⟩,Z3741⟩,⟨⟨(R u79 Z752 79),(R (R Z5277 u23 23) u87 87),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u117 Z1914 117),(R Z6086 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2934 121),(R (R Z7829 u46 46) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4775 u23 23) u78 78) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,(R Z5539 u124 124),Z1105,Z1105⟩,⟨(R Z2264 u48 48),Z6734,(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R Z3258 u111 111)⟩,⟨⟨(R Z280 u78 78),(R (R Z4898 u78 78) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u91 Z1379 91),(R Z5713 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2645,(R (R Z7133 u30 30) u46 46),Z2645,Z2645⟩,Z3566⟩,⟨⟨(R u4 Z548 4),(R (R Z5197 u23 23) u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1729,Z5810,Z1729,Z1729⟩,⟨(R u117 Z2785 117),(R Z7584 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3791⟩,⟨⟨Z833,(R (R Z5301 u23 23) u87 87),Z833,Z833⟩,⟨Z1995,Z6250,Z1995,Z1995⟩,(R u57 Z2951 57),(R (R Z4210 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4817 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1182,Z5560,Z1182,Z1182⟩,⟨(R Z2347 u111 111),(R Z6792 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3341⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5070 u23 23) u87 87) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1459,(R Z5740 u124 124),Z1459,Z1459⟩,⟨Z2689,(R Z7198 u46 46),Z2689,Z2689⟩,Z3620⟩,⟨⟨(R u68 Z592 68),(R (R Z5230 u23 23) u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1803,(R Z5854 u124 124),Z1803,Z1803⟩,⟨(R u117 Z2844 117),Z7680,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3839⟩,⟨⟨Z908,Z5352,Z908,Z908⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z6398 u64 64),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,(R u121 Z3036 121),(R (R Z4248 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4855 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5655,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z6879 u46 46),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3425⟩,⟨⟨(R u65 Z428 65),Z5133,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1535,(R Z5760 u106 106),Z1535,Z1535⟩,⟨(R u53 Z2732 53),(R (R Z7392 u46 46) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3707⟩,⟨⟨Z654,(R (R Z5259 u23 23) u87 87),Z654,Z654⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5978,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2903,(R (R Z7729 u46 46) u64 64),Z2903,Z2903⟩,Z3876⟩,⟨⟨(R u4 Z980 4),(R Z5381 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 Z2128 121),(R (R Z6556 u30 30) u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 (R u53 Z3123 53) 57),Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4710 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1058 117),Z5523,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2230,(R (R Z6690 u46 46) u111 111),Z2230,Z2230⟩,Z3205⟩,⟨⟨(R u65 Z219 65),(R Z4879 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1331,Z5696,Z1331,Z1331⟩,⟨Z2602,Z7083,Z2602,Z2602⟩,Z3528⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z5169 u124 124),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5790,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u53 Z2757 53),(R Z7467 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3757⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R (R (R Z5282 u23 23) u87 87) u124 124),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z6130 u30 30),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u121 Z2938 121),(R Z7848 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4780 u23 23) u78 78) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,(R Z5543 u106 106),Z1114,Z1114⟩,⟨Z2295,(R Z6744 u46 46),Z2295,Z2295⟩,(R Z3263 u111 111)⟩,⟨⟨(R u79 Z316 79),(R (R Z4902 u78 78) u124 124),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u91 Z1390 91),Z5717,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2660,Z7140,Z2660,Z2660⟩,Z3589⟩,⟨⟨(R u4 Z557 4),(R (R Z5202 u23 23) u87 87),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1762 u106 106),(R Z5815 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2789 117),(R Z7642 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3806⟩,⟨⟨Z864,(R (R Z5305 u23 23) u87 87),Z864,Z864⟩,⟨Z2003,(R Z6310 u30 30),Z2003,Z2003⟩,(R u57 Z2955 57),(R (R Z4220 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4825 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1221,Z5565,Z1221,Z1221⟩,⟨(R u112 Z2388 112),(R Z6828 u64 64),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3355⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z5080,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R Z1470 u30 30),Z5746,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2714 u124 124),(R (R Z7289 u46 46) u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3641⟩,⟨⟨Z608,(R (R Z5234 u23 23) u87 87),Z608,Z608⟩,⟨Z1814,Z5859,Z1814,Z1814⟩,⟨Z2866,(R (R Z7684 u46 46) u64 64),Z2866,Z2866⟩,Z3858⟩,⟨⟨Z915,(R Z5363 u106 106),Z915,Z915⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z6446 u64 64),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,(R u121 (R u91 Z3040 91) 121),Z4294⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4859 u78 78) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5660 u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u112 Z2499 112),Z6934,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3443⟩,⟨⟨Z440,Z5140,Z440,Z440⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5767 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u117 Z2738 117),(R Z7419 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3713⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5264 u23 23) u87 87),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6002,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u57 Z2914 57),(R (R Z7759 u30 30) u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3880⟩,⟨⟨(R u68 Z999 68),Z5389,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2151,(R Z6586 u46 46),Z2151,Z2151⟩,(R u121 (R u117 Z3149 117) 121),Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4751 u23 23) u78 78) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R Z5529 u124 124),Z1076,Z1076⟩,⟨(R Z2238 u111 111),(R Z6702 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3209⟩,⟨⟨Z249,(R Z4889 u78 78),Z249,Z249⟩,⟨Z1339,(R Z5702 u124 124),Z1339,Z1339⟩,⟨Z2610,(R Z7108 u30 30),Z2610,Z2610⟩,Z3534⟩,⟨⟨Z523,Z5182,Z523,Z523⟩,⟨(R u65 Z1694 65),Z5795,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2761 53),(R Z7484 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3778⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R (R Z5287 u23 23) u87 87),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R (R Z1950 u40 40) u46 46),Z6206,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,(R u121 Z2943 121),Z4186⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4788 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1120,(R Z5549 u106 106),Z1120,Z1120⟩,⟨(R Z2319 u46 46),(R Z6769 u30 30),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u112 Z3304 112)⟩,⟨⟨(R u4 Z335 4),(R (R Z5061 u23 23) u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1394,Z5724,Z1394,Z1394⟩,⟨Z2667,(R Z7148 u46 46),Z2667,Z2667⟩,Z3595⟩,⟨⟨(R u4 Z566 4),(R (R Z5206 u23 23) u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1782,Z5828,Z1782,Z1782⟩,⟨(R u53 Z2809 53),(R (R Z7651 u30 30) u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3828⟩,⟨⟨Z892,(R (R Z5309 u23 23) u87 87),Z892,Z892⟩,⟨(R u104 Z2010 104),Z6342,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u121 Z2981 121),(R (R Z4224 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4845 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1231 u87 87),(R Z5581 u124 124),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2415,(R (R Z6844 u30 30) u46 46),Z2415,Z2415⟩,Z3384⟩,⟨⟨(R u1 Z392 1),Z5107,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1481,(R Z5750 u124 124),Z1481,Z1481⟩,⟨(R Z2718 u124 124),(R Z7306 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3649⟩,⟨⟨(R u79 Z638 79),(R (R Z5250 u23 23) u87 87),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u4 Z1828 4),Z5864,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2885 u40 40) u64 64),(R (R Z7693 u30 30) u46 46),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩,Z3862⟩,⟨⟨(R Z941 u27 27),Z5369,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2083,(R Z6489 u64 64),Z2083,Z2083⟩,Z3072,Z4376⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4864 u78 78) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1280 121),(R Z5664 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7038,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3483⟩,⟨⟨Z459,(R Z5148 u106 106),Z459,Z459⟩,⟨(R u32 Z1557 32),(R Z5777 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u117 Z2742 117),Z7432,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3722⟩,⟨⟨(R u79 Z733 79),(R (R (R Z5268 u23 23) u87 87) u106 106),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u53 Z1879 53),(R Z6028 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2921 57),(R (R Z7768 u30 30) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3884⟩,⟨⟨(R u68 Z1008 68),Z5395,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2162 u46 46),(R Z6626 u64 64),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),Z4605⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4770 u23 23) u78 78) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,Z5533,Z1088,Z1088⟩,⟨Z2242,(R Z6712 u64 64),Z2242,Z2242⟩,(R Z3233 u64 64)⟩,⟨⟨Z270,(R Z4894 u78 78),Z270,Z270⟩,⟨(R u91 Z1373 91),(R Z5706 u124 124),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2634,Z7119,Z2634,Z2634⟩,Z3559⟩,⟨⟨(R u79 Z532 79),Z5189,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1712,Z5806,Z1712,Z1712⟩,⟨(R u117 Z2781 117),(R Z7502 u30 30),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3784⟩,⟨⟨(R u1 Z817 1),(R (R Z5291 u23 23) u87 87),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1966 104),Z6226,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u57 Z2947 57),(R (R Z4198 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4795 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1125,Z5555,Z1125,Z1125⟩,⟨(R Z2342 u111 111),Z6781,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3331⟩,⟨⟨(R u4 Z346 4),(R (R Z5065 u23 23) u87 87),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1422 91),Z5730,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2680,(R Z7168 u46 46),Z2680,Z2680⟩,Z3614⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5225 u23 23) u87 87) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1796,Z5833,Z1796,Z1796⟩,⟨(R u117 Z2833 117),(R Z7659 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3832⟩,⟨⟨Z899,Z5329,Z899,Z899⟩,⟨(R Z2029 u111 111),(R Z6362 u30 30),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z3002 57),(R (R Z4238 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4849 u78 78) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1235,(R Z5585 u124 124),Z1235,Z1235⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z6855 u64 64),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3415⟩,⟨⟨(R u65 Z418 65),Z5127,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1498,(R Z5756 u106 106),Z1498,Z1498⟩,⟨(R u53 Z2726 53),(R Z7349 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3675⟩,⟨⟨Z644,(R (R (R Z5255 u23 23) u87 87) u124 124),Z644,Z644⟩,⟨(R u68 Z1848 68),(R Z5869 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2896,(R Z7704 u64 64),Z2896,Z2896⟩,Z3868⟩,⟨⟨(R u91 Z958 91),(R Z5374 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u121 Z2121 121),Z6526,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3078 u64 64),Z4408⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4868 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1310 u30 30),(R Z5671 u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7059,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3495⟩,⟨⟨Z469,(R Z5153 u106 106),Z469,Z469⟩,⟨(R u79 Z1595 79),(R Z5781 u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u117 Z2748 117),(R Z7443 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3735⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5273 u23 23) u87 87) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u117 Z1905 117),Z6054,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2929 57),(R Z7808 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R (R Z3982 u23 23) u78 78) u87 87)⟩,⟨⟨(R u68 Z1015 68),Z5411,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2196,(R Z6642 u111 111),Z2196,Z2196⟩,Z3197,(R Z4612 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4690,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1043 53),(R Z5416 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2213,Z6682,Z2213,Z2213⟩,Z3202⟩,⟨⟨(R u65 Z213 65),(R Z4875 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1327,Z5683,Z1327,Z1327⟩,⟨Z2582,Z7073,Z2582,Z2582⟩,Z3517⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5163,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u32 Z1623 32),(R (R Z5786 u106 106) u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2754 53),Z7456,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3750⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R Z5279 u23 23) u87 87),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u117 Z1917 117),(R Z6090 u111 111),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2935 121),(R (R Z7843 u46 46) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4122 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4776 u23 23) u78 78) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,Z5540,Z1107,Z1107⟩,⟨(R u112 Z2273 112),(R Z6738 u30 30),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3259⟩,⟨⟨Z281,(R Z4899 u78 78),Z281,Z281⟩,⟨(R u91 Z1384 91),(R (R Z5714 u106 106) u124 124),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2646,(R (R Z7134 u30 30) u111 111),Z2646,Z2646⟩,Z3568⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5198 u23 23) u87 87) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1735,(R Z5811 u124 124),Z1735,Z1735⟩,⟨(R u117 Z2786 117),Z7638,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3799⟩,⟨⟨(R u65 Z840 65),(R (R Z5302 u23 23) u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1998 u40 40),(R Z6278 u46 46),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u57 Z2952 57),(R (R (R Z4214 u23 23) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4818 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1197 32),Z5562,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u112 Z2376 112),(R Z6814 u46 46),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3351⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R Z5071 u23 23) u87 87),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1461,Z5742,Z1461,Z1461⟩,⟨Z2693,(R Z7237 u64 64),Z2693,Z2693⟩,Z3632⟩,⟨⟨Z599,(R (R Z5231 u23 23) u87 87),Z599,Z599⟩,⟨Z1805,Z5855,Z1805,Z1805⟩,⟨(R u117 Z2846 117),(R Z7681 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3840⟩,⟨⟨Z911,Z5354,Z911,Z911⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z6400 u64 64),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,(R u121 Z3037 121),(R (R Z4250 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4856 u78 78) u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1268 121),Z5657,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2496 112),(R (R Z6880 u46 46) u64 64),(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3427⟩,⟨⟨(R u65 Z430 65),Z5137,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1544,(R Z5763 u106 106),Z1544,Z1544⟩,⟨(R u53 Z2735 53),(R (R Z7394 u46 46) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3708⟩,⟨⟨Z657,(R (R Z5260 u23 23) u87 87),Z657,Z657⟩,⟨(R u68 Z1859 68),Z5982,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u104 Z2904 104),(R (R Z7731 u64 64) u111 111),(R u104 Z2904 104),(R u104 Z2904 104)⟩,Z3877⟩,⟨⟨(R u4 Z984 4),Z5382,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2131 u106 106),(R Z6562 u30 30),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 (R u117 Z3136 117) 121),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4712 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1059 117),Z5524,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2235,(R Z6694 u46 46),Z2235,Z2235⟩,Z3206⟩,⟨⟨Z225,(R (R Z4880 u78 78) u124 124),Z225,Z225⟩,⟨Z1336,Z5697,Z1336,Z1336⟩,⟨Z2607,(R Z7091 u46 46),Z2607,Z2607⟩,Z3530⟩,⟨⟨(R Z515 u15 15),Z5170,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5792,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u53 Z2758 53),(R Z7479 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3763⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5283 u23 23) u87 87),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1947 u40 40),(R Z6154 u46 46),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u121 Z2939 121),(R (R (R Z7850 u46 46) u64 64) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R (R Z4781 u23 23) u78 78) u87 87) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1116,(R Z5545 u106 106),Z1116,Z1116⟩,⟨Z2310,Z6746,Z2310,Z2310⟩,Z3292⟩,⟨⟨(R u79 Z322 79),(R Z4903 u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u91 Z1391 91),Z5721,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2661,(R Z7141 u46 46),Z2661,Z2661⟩,Z3591⟩,⟨⟨(R u4 Z560 4),(R (R Z5203 u23 23) u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1763 u106 106),Z5824,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2806,(R Z7647 u30 30),Z2806,Z2806⟩,Z3823⟩,⟨⟨Z882,(R (R Z5306 u23 23) u87 87),Z882,Z882⟩,⟨(R u104 Z2004 104),Z6322,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u57 Z2956 57),(R (R Z4221 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4838 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1224,(R Z5574 u124 124),Z1224,Z1224⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6835 u46 46),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3357⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z5087,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R Z1471 u30 30),(R Z5747 u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2715,(R Z7297 u30 30),Z2715,Z2715⟩,Z3642⟩,⟨⟨Z609,(R (R Z5247 u23 23) u87 87),Z609,Z609⟩,⟨Z1815,(R Z5860 u124 124),Z1815,Z1815⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7685 u111 111),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩,Z3859⟩,⟨⟨Z916,Z5364,Z916,Z916⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z6454 u30 30),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,(R u121 (R u91 Z3041 91) 121),Z4296⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4860 u78 78) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5661,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u112 (R u104 Z2500 104) 112),(R Z6942 u46 46),(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,Z3456⟩,⟨⟨Z447,Z5144,Z447,Z447⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5774 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u117 Z2739 117),(R Z7424 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3715⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5265 u23 23) u87 87) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u68 Z1864 68),(R Z6014 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2917 57),(R (R (R Z7763 u30 30) u46 46) u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3881⟩,⟨⟨(R u68 Z1002 68),Z5391,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2157 u46 46),Z6610,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3158,(R Z4566 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4760 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,Z5530,Z1077,Z1077⟩,⟨Z2239,(R (R Z6706 u64 64) u111 111),Z2239,Z2239⟩,Z3211⟩,⟨⟨Z250,(R Z4890 u78 78),Z250,Z250⟩,⟨(R u91 Z1368 91),Z5703,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2611,(R Z7114 u46 46),Z2611,Z2611⟩,Z3553⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z5184 u124 124),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u65 Z1698 65),Z5802,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2762 53),(R (R Z7485 u46 46) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3780⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R (R Z5288 u23 23) u87 87),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R u104 Z1954 104),Z6214,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 Z2944 121),Z4188⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4791 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1122,(R Z5550 u106 106),Z1122,Z1122⟩,⟨(R Z2320 u46 46),Z6770,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u4 Z339 4),(R (R Z5062 u23 23) u87 87),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1407 32),Z5726,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2668,Z7150,Z2668,Z2668⟩,Z3596⟩,⟨⟨(R u68 Z574 68),(R (R Z5207 u23 23) u87 87),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1787,Z5830,Z1787,Z1787⟩,⟨(R u53 Z2817 53),Z7655,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3829⟩,⟨⟨Z894,(R (R (R Z5310 u23 23) u87 87) u124 124),Z894,Z894⟩,⟨(R u104 Z2013 104),(R Z6346 u64 64),(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z2999,(R (R Z4230 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4846 u78 78) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5582,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2418,(R (R Z6845 u30 30) u111 111),Z2418,Z2418⟩,Z3385⟩,⟨⟨(R u1 Z404 1),Z5111,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1495,(R Z5751 u124 124),Z1495,Z1495⟩,⟨(R u53 Z2721 53),(R Z7333 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3651⟩,⟨⟨(R u79 Z639 79),(R (R Z5252 u23 23) u87 87),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u4 Z1833 4),Z5865,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2890,(R (R Z7696 u30 30) u64 64),Z2890,Z2890⟩,Z3863⟩,⟨⟨(R (R Z942 u23 23) u27 27),(R Z5370 u124 124),(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R u57 Z2086 57),(R Z6490 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3073 u64 64),Z4380⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1288,(R Z5668 u106 106),Z1288,Z1288⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7042,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3488⟩,⟨⟨Z461,(R Z5149 u106 106),Z461,Z461⟩,⟨(R (R (R Z1579 u15 15) u23 23) u27 27),(R Z5778 u106 106),(R (R (R Z1579 u15 15) u23 23) u27 27),(R (R (R Z1579 u15 15) u23 23) u27 27)⟩,⟨(R u117 Z2744 117),(R Z7433 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3725⟩,⟨⟨(R u79 Z734 79),(R (R (R Z5269 u23 23) u87 87) u106 106),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u53 Z1885 53),Z6030,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2922 57),(R Z7792 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3885⟩,⟨⟨(R u68 Z1010 68),Z5396,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2189,(R Z6628 u64 64),Z2189,Z2189⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),Z4607⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4772 u23 23) u78 78) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1098 u30 30),Z5534,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2245,Z6716,Z2245,Z2245⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z275 u78 78),(R (R Z4895 u78 78) u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u91 Z1374 91),(R Z5708 u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2635,(R Z7124 u46 46),Z2635,Z2635⟩,Z3560⟩,⟨⟨(R u91 Z535 91),(R Z5191 u124 124),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1714,Z5807,Z1714,Z1714⟩,⟨(R u117 Z2782 117),(R Z7508 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3786⟩,⟨⟨(R u1 Z819 1),(R (R Z5298 u23 23) u87 87),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1970,(R Z6232 u64 64),Z1970,Z1970⟩,(R u57 Z2948 57),(R (R Z4199 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4798 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1126,(R Z5556 u124 124),Z1126,Z1126⟩,⟨(R Z2344 u111 111),(R Z6783 u30 30),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3333⟩,⟨⟨(R u4 Z351 4),(R (R Z5067 u23 23) u87 87),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1423 91),Z5731,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2681,(R (R Z7169 u46 46) u64 64),Z2681,Z2681⟩,Z3615⟩,⟨⟨(R u68 Z586 68),(R (R Z5226 u23 23) u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1797,Z5834,Z1797,Z1797⟩,⟨(R u117 Z2834 117),(R Z7663 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3833⟩,⟨⟨Z901,Z5331,Z901,Z901⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6382,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,(R u57 Z3010 57),(R (R (R Z4242 u23 23) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4850 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1242 57),Z5586,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2492 112),(R Z6874 u46 46),(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3417⟩,⟨⟨(R u65 Z421 65),(R Z5128 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1499,(R Z5757 u106 106),Z1499,Z1499⟩,⟨(R u53 Z2728 53),(R Z7352 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3677⟩,⟨⟨Z645,(R (R Z5256 u23 23) u87 87),Z645,Z645⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5870 u124 124),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u104 Z2897 104),(R Z7723 u46 46),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3873⟩,⟨⟨(R Z966 u87 87),(R Z5376 u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u121 Z2123 121),(R Z6530 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4412 u124 124)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4870 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1311 u30 30),Z5672,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7064 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3498⟩,⟨⟨(R Z487 u78 78),(R Z5155 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z5782 u106 106),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u117 Z2750 117),(R Z7444 u30 30),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3737⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z5274 u23 23) u87 87) u106 106) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u117 Z1909 117),Z6058,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2930 121),(R (R Z7812 u46 46) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R (R Z3984 u23 23) u78 78) u87 87)⟩,⟨⟨(R u68 Z1016 68),(R Z5412 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2198,Z6646,Z2198,Z2198⟩,Z3198,Z4617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4692,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1044 u23 23),Z5521,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2215,(R Z6685 u64 64),Z2215,Z2215⟩,Z3203⟩,⟨⟨(R u65 Z214 65),(R Z4877 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1328,(R Z5684 u124 124),Z1328,Z1328⟩,⟨Z2584,(R Z7078 u46 46),Z2584,Z2584⟩,Z3521⟩,⟨⟨Z493,Z5164,Z493,Z493⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5787 u106 106) u124 124),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u53 Z2755 53),(R Z7457 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3753⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R (R Z5280 u23 23) u87 87),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1919,Z6094,Z1919,Z1919⟩,⟨(R u121 Z2936 121),(R (R Z7845 u46 46) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4124 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4778 u23 23) u78 78) u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1110,Z5541,Z1110,Z1110⟩,⟨(R u112 Z2275 112),Z6739,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3260 u111 111)⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z4900 u78 78),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u91 Z1388 91),(R Z5715 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2649,(R (R Z7136 u30 30) u64 64),Z2649,Z2649⟩,Z3569⟩,⟨⟨(R u4 Z554 4),(R (R Z5199 u23 23) u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1744,Z5812,Z1744,Z1744⟩,⟨(R u117 Z2787 117),(R Z7639 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3801⟩,⟨⟨(R u65 Z845 65),(R (R Z5303 u23 23) u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2000 u40 40),(R Z6290 u64 64),(R Z2000 u40 40),(R Z2000 u40 40)⟩,(R u57 Z2953 57),(R (R (R Z4216 u23 23) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4823 u78 78) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 Z1200 32),(R Z5563 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u112 Z2377 112),(R Z6819 u30 30),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3352⟩,⟨⟨(R u68 Z371 68),(R (R Z5072 u23 23) u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1464,Z5743,Z1464,Z1464⟩,⟨Z2699,(R Z7244 u46 46),Z2699,Z2699⟩,Z3633⟩,⟨⟨Z605,(R (R (R Z5232 u23 23) u87 87) u124 124),Z605,Z605⟩,⟨Z1808,Z5856,Z1808,Z1808⟩,⟨(R Z2857 u87 87),(R (R Z7682 u46 46) u111 111),(R Z2857 u87 87),(R Z2857 u87 87)⟩,Z3841⟩,⟨⟨Z913,Z5355,Z913,Z913⟩,⟨(R u112 (R u104 Z2067 104) 112),Z6430,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4251 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4857 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1270 121),Z5658,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 (R u104 Z2497 104) 112),(R (R Z6882 u64 64) u111 111),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,Z3428⟩,⟨⟨(R u65 Z431 65),(R Z5138 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5764 u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u53 Z2736 53),(R (R Z7396 u64 64) u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3710⟩,⟨⟨Z663,(R (R Z5262 u23 23) u87 87),Z663,Z663⟩,⟨(R u68 Z1860 68),(R Z5990 u30 30),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u104 Z2905 104),(R (R Z7744 u30 30) u46 46),(R u104 Z2905 104),(R u104 Z2905 104)⟩,Z3878⟩,⟨⟨(R u4 Z986 4),Z5386,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2140,(R (R Z6565 u30 30) u64 64),Z2140,Z2140⟩,(R u121 (R u117 Z3142 117) 121),Z4546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4720,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1067 117),Z5526,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2236 u111 111),(R (R Z6698 u46 46) u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3207⟩,⟨⟨Z228,(R Z4881 u78 78),Z228,Z228⟩,⟨Z1337,Z5700,Z1337,Z1337⟩,⟨Z2608,(R Z7094 u64 64),Z2608,Z2608⟩,Z3531⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z5171,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u1 Z1663 1),(R Z5793 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2759 53),(R Z7482 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3775⟩,⟨⟨Z758,(R (R Z5284 u23 23) u87 87),Z758,Z758⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z6166 u64 64),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u121 Z2940 121),(R (R Z7852 u64 64) u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4182⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4782 u23 23) u78 78) u87 87),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1118,(R Z5547 u106 106),Z1118,Z1118⟩,⟨(R Z2316 u46 46),(R Z6747 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u112 Z3293 112)⟩,⟨⟨(R Z330 u87 87),(R (R Z5057 u23 23) u87 87),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u91 Z1392 91),(R Z5722 u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2665,(R Z7142 u111 111),Z2665,Z2665⟩,Z3593⟩,⟨⟨(R u4 Z563 4),(R (R Z5204 u23 23) u87 87),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1765,(R Z5825 u124 124),Z1765,Z1765⟩,⟨(R u53 Z2807 53),(R (R Z7648 u30 30) u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3826⟩,⟨⟨Z885,(R (R (R Z5307 u23 23) u87 87) u124 124),Z885,Z885⟩,⟨(R u104 Z2007 104),(R Z6334 u46 46),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u121 Z2977 121),(R (R Z4222 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4840 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5575,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2412,(R Z6838 u64 64),Z2412,Z2412⟩,Z3359⟩,⟨⟨Z387,Z5103,Z387,Z387⟩,⟨(R Z1472 u30 30),Z5748,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2716 u124 124),Z7298,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3644⟩,⟨⟨(R Z620 u15 15),(R (R (R Z5248 u23 23) u87 87) u106 106),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1816,(R Z5861 u124 124),Z1816,Z1816⟩,⟨(R Z2881 u64 64),(R (R Z7686 u64 64) u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3860⟩,⟨⟨Z917,Z5365,Z917,Z917⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z6478 u46 46),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,Z3061,Z4310⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4862 u78 78) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5662,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6988 u46 46),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3458⟩,⟨⟨Z452,(R Z5145 u124 124),Z452,Z452⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5775 u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u117 Z2740 117),Z7429,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3716⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5266 u23 23) u87 87),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1871,Z6022,Z1871,Z1871⟩,⟨(R u57 Z2918 57),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3882⟩,⟨⟨(R u68 Z1004 68),Z5393,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2159 u46 46),(R Z6614 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R Z3179 u46 46) u64 64),(R Z4586 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4767 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,Z5531,Z1079,Z1079⟩,⟨(R Z2240 u111 111),(R Z6709 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3231⟩,⟨⟨Z257,(R (R Z4891 u78 78) u124 124),Z257,Z257⟩,⟨(R u91 Z1370 91),Z5704,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2613,Z7116,Z2613,Z2613⟩,Z3555⟩,⟨⟨(R u91 Z529 91),Z5186,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u65 Z1700 65),Z5803,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2763 53),(R (R Z7487 u64 64) u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3782⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R (R Z5289 u23 23) u87 87) u124 124),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u104 Z1961 104),(R Z6218 u46 46),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u121 Z2945 121),(R (R Z4190 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4793 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1123,Z5551,Z1123,Z1123⟩,⟨Z2321,(R Z6775 u46 46),Z2321,Z2321⟩,Z3319⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5063 u23 23) u87 87) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1412 32),Z5728,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2671,(R Z7163 u46 46),Z2671,Z2671⟩,Z3609⟩,⟨⟨(R u68 Z580 68),(R (R Z5223 u23 23) u87 87),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1788,Z5831,Z1788,Z1788⟩,⟨(R u53 Z2818 53),(R Z7656 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3830⟩,⟨⟨Z895,(R (R (R Z5311 u23 23) u87 87) u124 124),Z895,Z895⟩,⟨Z2016,(R Z6348 u64 64),Z2016,Z2016⟩,(R u57 Z3000 57),(R (R Z4232 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4847 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5583,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R (R Z2424 u15 15) u48 48),(R (R Z6847 u30 30) u64 64),(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,Z3405⟩,⟨⟨Z410,(R Z5112 u124 124),Z410,Z410⟩,⟨Z1496,(R Z5753 u106 106),Z1496,Z1496⟩,⟨(R u53 Z2724 53),(R Z7339 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3671⟩,⟨⟨(R u79 Z640 79),(R (R Z5253 u23 23) u87 87),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u4 Z1834 4),(R Z5866 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u104 Z2891 104),Z7700,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3864⟩,⟨⟨(R u91 Z945 91),Z5372,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u57 Z2089 57),(R Z6494 u30 30),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3074 u64 64),(R Z4384 u106 106)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4866 u78 78) u106 106),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1291,(R (R Z5669 u106 106) u124 124),Z1291,Z1291⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7049 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3489⟩,⟨⟨Z462,(R Z5151 u106 106),Z462,Z462⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5779 u106 106),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u117 Z2745 117),Z7439,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3729⟩,⟨⟨(R u79 Z737 79),(R (R (R Z5271 u23 23) u87 87) u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u53 Z1888 53),Z6046,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2927 57),(R (R Z7793 u46 46) u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3886⟩,⟨⟨(R u68 Z1012 68),Z5407,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2194,Z6634,Z2194,Z2194⟩,(R (R Z3183 u30 30) u46 46),Z4608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4773 u23 23) u78 78) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1100 u30 30),Z5536,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2256,Z6719,Z2256,Z2256⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z276 u78 78),(R Z4896 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u91 Z1375 91),(R Z5709 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2636,(R Z7127 u64 64),Z2636,Z2636⟩,Z3563⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R (R Z5194 u23 23) u87 87),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1720,(R Z5808 u124 124),Z1720,Z1720⟩,⟨(R u117 Z2783 117),(R Z7511 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3787⟩,⟨⟨(R u1 Z825 1),(R (R Z5299 u23 23) u87 87),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1975,Z6234,Z1975,Z1975⟩,(R u57 Z2949 57),(R (R Z4206 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4815 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1127,Z5557,Z1127,Z1127⟩,⟨(R Z2345 u111 111),Z6784,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3337⟩,⟨⟨(R u68 Z361 68),(R (R Z5068 u23 23) u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5738,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2683,(R (R Z7171 u64 64) u111 111),Z2683,Z2683⟩,Z3616⟩,⟨⟨(R u68 Z587 68),(R (R Z5227 u23 23) u87 87),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1799,(R Z5835 u124 124),Z1799,Z1799⟩,⟨(R u117 Z2835 117),(R Z7670 u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3835⟩,⟨⟨Z903,Z5332,Z903,Z903⟩,⟨(R u104 Z2059 104),(R Z6386 u46 46),(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u57 Z3011 57),(R (R (R Z4244 u23 23) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4851 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1254 57),(R Z5653 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 Z2493 112),(R Z6877 u64 64),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3422⟩,⟨⟨(R u65 Z422 65),Z5129,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1531,(R (R Z5758 u106 106) u124 124),Z1531,Z1531⟩,⟨(R u53 Z2729 53),(R (R Z7361 u30 30) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3684⟩,⟨⟨(R Z650 u78 78),(R (R Z5257 u23 23) u87 87),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u68 Z1853 68),Z5954,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u104 Z2899 104),(R Z7726 u64 64),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3874⟩,⟨⟨(R u4 Z973 4),(R Z5378 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2125 121),(R Z6532 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4502 u124 124)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4872 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1314 u30 30),(R Z5677 u124 124),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7067 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3501⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5156 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u32 Z1611 32),(R (R Z5783 u106 106) u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2751 117),(R (R Z7449 u30 30) u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3738⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5275 u23 23) u87 87) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u117 Z1911 117),Z6074,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2932 121),(R (R Z7814 u46 46) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4016 u78 78)⟩,⟨⟨Z1023,Z5413,Z1023,Z1023⟩,⟨Z2207,(R Z6650 u64 64),Z2207,Z2207⟩,Z3199,Z4618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4706,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1056 117),(R Z5522 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2224,(R Z6686 u64 64),Z2224,Z2224⟩,Z3204⟩,⟨⟨(R u65 Z218 65),(R Z4878 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1330,Z5686,Z1330,Z1330⟩,⟨Z2585,(R Z7081 u64 64),Z2585,Z2585⟩,Z3527⟩,⟨⟨Z497,Z5168,Z497,Z497⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5788 u106 106),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u53 Z2756 53),(R Z7460 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3756⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R Z5281 u23 23) u87 87),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1924,(R Z6098 u64 64),Z1924,Z1924⟩,⟨(R u121 Z2937 121),(R (R Z7847 u64 64) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4779 u23 23) u78 78) u87 87),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1113,(R Z5542 u106 106),Z1113,Z1113⟩,⟨(R (R Z2292 u106 106) u124 124),Z6740,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R Z3261 u111 111)⟩,⟨⟨(R Z303 u15 15),(R (R Z4901 u78 78) u124 124),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u91 Z1389 91),(R Z5716 u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2658,Z7138,Z2658,Z2658⟩,Z3570⟩,⟨⟨(R u4 Z555 4),(R (R Z5200 u23 23) u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1760 u106 106),Z5813,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2788 117),Z7641,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3803⟩,⟨⟨Z859,(R (R (R Z5304 u23 23) u87 87) u124 124),Z859,Z859⟩,⟨(R Z2001 u40 40),Z6298,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u57 Z2954 57),(R (R Z4218 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4824 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1202 32),Z5564,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2382,(R Z6825 u46 46),Z2382,Z2382⟩,Z3353⟩,⟨⟨(R u68 Z372 68),Z5077,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1469 u30 30),Z5745,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2713 u124 124),Z7263,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3639⟩,⟨⟨Z606,(R (R Z5233 u23 23) u87 87),Z606,Z606⟩,⟨Z1813,Z5858,Z1813,Z1813⟩,⟨Z2859,(R Z7683 u46 46),Z2859,Z2859⟩,Z3854⟩,⟨⟨Z914,Z5362,Z914,Z914⟩,⟨(R u112 (R u104 Z2070 104) 112),Z6442,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,(R u121 Z3039 121),(R (R Z4252 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4858 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1271 121),Z5659,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z6897 u46 46),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3430⟩,⟨⟨Z436,Z5139,Z436,Z436⟩,⟨(R Z1548 u96 96),(R (R Z5765 u106 106) u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u117 Z2737 117),(R Z7401 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3712⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5263 u23 23) u87 87),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5998,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2907,(R (R Z7750 u30 30) u46 46),Z2907,Z2907⟩,Z3879⟩,⟨⟨(R u4 Z989 4),(R Z5387 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2145,(R (R Z6566 u30 30) u64 64),Z2145,Z2145⟩,(R u121 (R u117 Z3148 117) 121),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4726 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1069 117),Z5528,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2237 u111 111),(R (R Z6700 u46 46) u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3208⟩,⟨⟨Z248,(R Z4882 u78 78),Z248,Z248⟩,⟨Z1338,Z5701,Z1338,Z1338⟩,⟨Z2609,(R Z7103 u46 46),Z2609,Z2609⟩,Z3533⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z5179,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u65 Z1689 65),Z5794,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2760 53),(R (R Z7483 u46 46) u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3776⟩,⟨⟨(R u32 Z772 32),(R (R Z5286 u23 23) u87 87),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R Z1949 u46 46),(R Z6168 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z2942 121),Z4184⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4783 u23 23) u78 78) u87 87),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1119,(R (R Z5548 u106 106) u124 124),Z1119,Z1119⟩,⟨(R Z2318 u46 46),(R Z6760 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u112 Z3298 112)⟩,⟨⟨Z334,(R (R Z5059 u23 23) u87 87),Z334,Z334⟩,⟨(R u91 Z1393 91),Z5723,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2666,(R Z7144 u64 64),Z2666,Z2666⟩,Z3594⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5205 u23 23) u87 87) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1776,Z5827,Z1776,Z1776⟩,⟨(R u53 Z2808 53),(R (R Z7649 u30 30) u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3827⟩,⟨⟨Z890,(R (R Z5308 u23 23) u87 87),Z890,Z890⟩,⟨(R u104 Z2009 104),(R Z6338 u111 111),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u121 Z2979 121),(R (R Z4223 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4841 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1230 u87 87) u96 96),Z5576,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2413,(R Z6839 u30 30),Z2413,Z2413⟩,Z3373⟩,⟨⟨(R u1 Z389 1),(R Z5105 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1476,Z5749,Z1476,Z1476⟩,⟨(R Z2717 u124 124),(R Z7303 u46 46),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3647⟩,⟨⟨(R u79 Z637 79),(R (R Z5249 u23 23) u87 87),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1817,(R Z5863 u124 124),Z1817,Z1817⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7687 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩,Z3861⟩,⟨⟨(R (R Z938 u23 23) u27 27),Z5367,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u104 Z2079 104),Z6486,(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z3062,Z4312⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4863 u78 78) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1279 121),(R Z5663 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7033 u46 46) u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3470⟩,⟨⟨Z453,Z5147,Z453,Z453⟩,⟨Z1553,(R (R Z5776 u106 106) u124 124),Z1553,Z1553⟩,⟨(R u117 Z2741 117),(R Z7430 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3719⟩,⟨⟨(R u79 Z732 79),(R (R Z5267 u23 23) u87 87),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u53 Z1874 53),(R Z6026 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2920 57),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3883⟩,⟨⟨(R u68 Z1006 68),(R Z5394 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2161 u46 46),Z6622,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R Z3180 u30 30) u64 64),Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4768 u23 23) u78 78) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1082,(R Z5532 u106 106),Z1082,Z1082⟩,⟨(R Z2241 u111 111),(R Z6710 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3232 u64 64)⟩,⟨⟨Z264,(R Z4893 u78 78),Z264,Z264⟩,⟨(R u91 Z1372 91),(R Z5705 u124 124),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2623,(R Z7117 u64 64),Z2623,Z2623⟩,Z3557⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z5187 u124 124),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u65 Z1703 65),(R Z5804 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2780 117),(R Z7488 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3783⟩,⟨⟨(R u1 Z814 1),(R (R Z5290 u23 23) u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1965 104),(R Z6222 u111 111),(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z2946,(R (R Z4192 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4794 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1124,Z5553,Z1124,Z1124⟩,⟨Z2328,(R Z6778 u64 64),Z2328,Z2328⟩,Z3321⟩,⟨⟨(R u4 Z345 4),(R (R Z5064 u23 23) u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1413 32),(R Z5729 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2677,(R (R Z7167 u46 46) u111 111),Z2677,Z2677⟩,Z3613⟩,⟨⟨(R u68 Z581 68),(R (R Z5224 u23 23) u87 87),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1789,(R Z5832 u124 124),Z1789,Z1789⟩,⟨(R u53 Z2820 53),Z7658,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3831⟩,⟨⟨Z897,(R (R Z5312 u23 23) u87 87),Z897,Z897⟩,⟨Z2022,Z6350,Z2022,Z2022⟩,(R u57 Z3001 57),(R (R Z4234 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4848 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1234 u96 96),(R Z5584 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z6852 u46 46),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3413⟩,⟨⟨(R u65 Z415 65),Z5114,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1497,(R Z5755 u106 106),Z1497,Z1497⟩,⟨(R u53 Z2725 53),(R Z7342 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3674⟩,⟨⟨(R u79 Z641 79),(R (R Z5254 u23 23) u87 87),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u4 Z1838 4),(R Z5867 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u104 Z2893 104),(R Z7701 u46 46),(R u104 Z2893 104),(R u104 Z2893 104)⟩,Z3866⟩,⟨⟨(R u91 Z952 91),(R Z5373 u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u57 Z2095 57),(R Z6518 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3075 u64 64),Z4400⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4867 u78 78) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1302,(R Z5670 u106 106),Z1302,Z1302⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7058 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3491⟩,⟨⟨Z464,(R Z5152 u106 106),Z464,Z464⟩,⟨(R u91 Z1592 91),(R (R Z5780 u106 106) u124 124),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u117 Z2747 117),(R Z7440 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3733⟩,⟨⟨(R u79 Z739 79),(R (R (R Z5272 u23 23) u87 87) u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u117 Z1900 117),Z6050,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2928 57),(R (R Z7795 u64 64) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z3907 u23 23) u87 87)⟩,⟨⟨(R u68 Z1013 68),Z5410,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2195,(R Z6638 u46 46),Z2195,Z2195⟩,(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z4610 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z4774 u23 23) u78 78) u87 87) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1101 u30 30),Z5538,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2258,(R Z6727 u46 46),Z2258,Z2258⟩,Z3237⟩,⟨⟨(R Z279 u78 78),(R Z4897 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u91 Z1377 91),(R Z5711 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2639,(R Z7128 u30 30),Z2639,Z2639⟩,Z3564⟩,⟨⟨Z546,(R (R Z5196 u23 23) u87 87),Z546,Z546⟩,⟨Z1726,Z5809,Z1726,Z1726⟩,⟨(R u117 Z2784 117),(R (R Z7563 u46 46) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3789⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5300 u23 23) u87 87) u124 124),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1977,Z6246,Z1977,Z1977⟩,(R u57 Z2950 57),(R (R Z4208 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4816 u78 78) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1128,Z5558,Z1128,Z1128⟩,⟨Z2346,(R Z6789 u46 46),Z2346,Z2346⟩,Z3339⟩,⟨⟨(R u68 Z365 68),(R (R Z5069 u23 23) u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1447,Z5739,Z1447,Z1447⟩,⟨Z2684,Z7191,Z2684,Z2684⟩,Z3619⟩,⟨⟨(R u68 Z589 68),(R (R Z5229 u23 23) u87 87),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1802,(R Z5836 u124 124),Z1802,Z1802⟩,⟨(R u117 Z2843 117),(R Z7678 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3837⟩,⟨⟨Z905,Z5339,Z905,Z905⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6394,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,(R u57 Z3013 57),(R (R Z4246 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4853 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1256 u27 27),Z5654,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u112 (R u104 Z2494 104) 112),(R (R Z6878 u46 46) u111 111),(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,Z3424⟩,⟨⟨(R u65 Z424 65),Z5130,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1533,(R Z5759 u106 106),Z1533,Z1533⟩,⟨(R u53 Z2731 53),(R Z7391 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3686⟩,⟨⟨Z653,(R (R (R Z5258 u23 23) u87 87) u106 106),Z653,Z653⟩,⟨(R u68 Z1854 68),Z5974,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u104 Z2902 104),(R (R Z7727 u46 46) u111 111),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3875⟩,⟨⟨(R u4 Z976 4),(R (R Z5379 u106 106) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2126 121),(R (R Z6554 u30 30) u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 (R u53 Z3122 53) 57),(R Z4504 u124 124)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4873 u78 78) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1325,Z5678,Z1325,Z1325⟩,⟨Z2576,Z7071,Z2576,Z2576⟩,Z3503⟩,⟨⟨(R Z490 u106 106),Z5157,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1612 32),(R Z5784 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u117 Z2752 117),(R (R Z7450 u30 30) u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3739⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5276 u23 23) u87 87) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u117 Z1913 117),Z6082,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2933 121),(R (R Z7816 u64 64) u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4046 u78 78)⟩,⟨⟨(R u53 Z1032 53),Z5414,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2210,(R Z6674 u46 46),Z2210,Z2210⟩,Z3200,Z4619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26005 ok26005)
