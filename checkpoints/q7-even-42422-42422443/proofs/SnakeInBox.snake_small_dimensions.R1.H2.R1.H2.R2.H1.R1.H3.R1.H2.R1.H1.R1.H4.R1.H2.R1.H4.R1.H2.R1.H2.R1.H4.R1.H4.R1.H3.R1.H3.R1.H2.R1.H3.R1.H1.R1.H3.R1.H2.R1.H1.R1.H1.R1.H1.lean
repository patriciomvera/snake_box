import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s24543 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112159112134700) (lf 90117) (lf 90117)) (node (lf 3825541159) (lf 139651667574860) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140421) (lf 108861046964236) (lf 51132727140421) (lf 51132727140421)) (node (lf 974947) (lf 8191345275000580702288) (lf 974947) (lf 974947))) (node (node (lf 1253509) (lf 112159112200268) (lf 1253509) (lf 1253509)) (node (lf 16174686377) (lf 9150612001129799385178) (lf 16174686377) (lf 16174686377)) (node (lf 12544200348022960848916) (lf 8117396136133673811988) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 208915598770236)) (node (node (lf 12013723795) (lf 139653278654564) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813353) (lf 16845537300) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605909) (lf 891820483057057824) (lf 68725718605909) (lf 68725718605909)) (lf 3162407)) (node (node (lf 990895282450497676) (lf 9298122879135705120814) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 13356277955) (lf 1022439173821022268) (lf 13356277955) (lf 13356277955)) (node (lf 893027) (lf 122057602613296) (lf 893027) (lf 893027)) (lf 3178841))) (node (node (node (lf 1204359) (lf 819750798618968110) (lf 1204359) (lf 1204359)) (node (lf 385067) (lf 688206) (lf 385067) (lf 385067)) (node (lf 8117504253868195217548) (lf 9529720846) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1859795)) (node (node (lf 11476770955) (lf 131950321729614) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286613) (lf 17047715964) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881991) (lf 828744798566613014) (lf 122610110881991) (lf 122610110881991)) (lf 3227907)) (node (node (lf 84023517546404981246148614) (lf 139654889177095) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16711622839) (lf 124805710135328) (lf 16711622839) (lf 16711622839)) (node (lf 139652943790294) (lf 6936804524210208047140) (lf 139652943790294) (lf 139652943790294)) (lf 3473717)) (node (node (lf 122058542596238) (lf 1144014372990271540) (lf 122058542596238) (lf 122058542596238)) (node (lf 8412634141899923931268) (lf 16845930564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859787) (lf 120958627840056) (lf 1859787) (lf 1859787)) (lf 3457381))) (node (node (node (lf 1220741) (lf 819754097153851444) (lf 1220741) (lf 1220741)) (node (lf 34637904994343) (lf 15435874388) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 828740403741523982) (lf 1712209) (lf 1712209)) (lf 7986667575)) (node (node (lf 11745239183) (lf 17046741076) (lf 11745239183) (lf 11745239183)) (node (lf 134702322458773) (lf 1022395190134030348) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 8117423158830949711894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326221)) (node (node (lf 5972959257) (lf 17046290476) (lf 5972959257) (lf 5972959257)) (node (lf 1548349) (lf 936838889090973732) (lf 1548349) (lf 1548349)) (node (lf 1099008066820260036) (lf 6936768496512700645414) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3350935)) (node (node (lf 55528357437477) (lf 8855464075059188760628) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035945575395639430) (lf 2056296) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177957) (lf 8117540273311982485564) (lf 16175177957) (lf 16175177957)) (lf 3539307))) (node (node (node (lf 598023) (lf 139650057429044) (lf 598023) (lf 598023)) (node (lf 131404458745999) (lf 125358687682646) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 120955809267726) (lf 1728595) (lf 1728595)) (lf 1693419988264353848)) (node (node (lf 14026940559) (lf 16107217008) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407855654) (lf 1022420479036063758) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52233044189211) (lf 104463939911706) (lf 52233044189211) (lf 52233044189211)) (lf 3326231)) (node (node (lf 14698111123) (lf 139654620708908) (lf 14698111123) (lf 14698111123)) (node (lf 2089151) (lf 1022420481317765168) (lf 2089151) (lf 2089151)) (node (lf 1108012517094375590) (lf 114360350015526) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359055)) (node (node (lf 88858040197222780681601030) (lf 8486484158687564480566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 9395503116) (lf 14564270277) (lf 14564270277)) (node (lf 17114718439) (lf 108864805060676) (lf 17114718439) (lf 17114718439)) (lf 3473785)))) (node (node (node (node (lf 548871) (lf 117656804573228) (lf 548871) (lf 548871)) (node (lf 3825606697) (lf 119860458373196) (lf 3825606697) (lf 3825606697)) (node (lf 59928551661581) (lf 8191345237617185357836) (lf 59928551661581) (lf 59928551661581)) (node (lf 1666396739890462770) (lf 8191345279398627213400) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1384593) (lf 1035940073407561804) (lf 1384593) (lf 1384593)) (node (lf 3691421747) (lf 136354743648356) (lf 3691421747) (lf 3691421747)) (node (lf 48934106587159) (lf 7674728321559367811092) (lf 48934106587159) (lf 48934106587159)) (lf 1139548161054703836)) (node (node (lf 46732801122323) (lf 1117019160485757030) (lf 46732801122323) (lf 46732801122323)) (node (lf 66524279119913) (lf 1022408384944848918) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853197) (lf 13288128544) (lf 14832853197) (lf 14832853197)) (lf 3309863)) (node (node (lf 14966546583) (lf 131953073193006) (lf 14966546583) (lf 14966546583)) (node (lf 14161633475) (lf 16845865020) (lf 14161633475) (lf 14161633475)) (node (lf 811051) (lf 103366441533496) (lf 811051) (lf 811051)) (lf 3342681))) (node (node (node (lf 1335435) (lf 11678048302) (lf 1335435) (lf 1335435)) (node (lf 33538393350181) (lf 15435874382) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898083468) (lf 90169483231246) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16980582645)) (node (node (lf 13624270987) (lf 17046741070) (lf 13624270987) (lf 13624270987)) (node (lf 11363464596172608782356) (lf 1144040764490956900) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 119311441649815) (lf 7674593214670058078230) (lf 119311441649815) (lf 119311441649815)) (lf 3514795)) (node (node (lf 14429642899) (lf 139649654046764) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 124807857881120) (lf 12416622745) (lf 12416622745)) (node (lf 811075) (lf 103365099356196) (lf 811075) (lf 811075)) (lf 3522871)) (node (node (lf 19327623184) (lf 139650056962100) (lf 19327623184) (lf 19327623184)) (node (lf 56630151028807) (lf 972891875365814352) (lf 56630151028807) (lf 56630151028807)) (node (lf 9224444023323630321834) (lf 7969849227131725791292) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3408231))) (node (node (node (lf 122887) (lf 98961684070407) (lf 122887) (lf 122887)) (node (lf 91277957943850287122169894) (lf 2080852) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434513) (lf 103363622961166) (lf 62127843434513) (lf 62127843434513)) (lf 16712130743)) (node (node (lf 1140973581) (lf 1080981567373705302) (lf 1140973581) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 124803965255692) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426865689) (lf 8117504223624242528278) (lf 66526426865689) (lf 66526426865689)) (lf 3260687)) (node (node (lf 14563877015) (lf 14630469676) (lf 14563877015) (lf 14563877015)) (node (lf 68723570810925) (lf 15235055652) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074083391570215076) (lf 8117396146029278461990) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195205)) (node (node (lf 88255274414891845003001860) (lf 1144040761269731380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 78074720927756) (lf 5973286983) (lf 5973286983)) (node (lf 15906676941) (lf 122058407919676) (lf 15906676941) (lf 15906676941)) (lf 3482023))) (node (node (node (lf 204817) (lf 981884783251111990) (lf 204817) (lf 204817)) (node (lf 8781505959783715618958) (lf 138552827412566) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839151171) (lf 6789077440436839301140) (lf 5839151171) (lf 5839151171)) (lf 136905641107641)) (node (node (lf 936845489248256140) (lf 16912539772) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 105015777091735) (lf 15234875406) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955625000986) (lf 10335617050) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3178785)) (node (node (lf 14832328853) (lf 7896026214343152943150) (lf 14832328853) (lf 14832328853)) (node (lf 12819341489) (lf 15235153968) (lf 12819341489) (lf 12819341489)) (node (lf 57731273498697) (lf 101166881374256) (lf 57731273498697) (lf 57731273498697)) (lf 3244369)) (node (node (lf 127005338443943) (lf 136351656640566) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107537483) (lf 6936723446222775697420) (lf 6107537483) (lf 6107537483)) (node (lf 62129856913489) (lf 118760409858116) (lf 62129856913489) (lf 62129856913489)) (lf 3391869)))) (node (node (node (node (lf 286739) (lf 126452897726508) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 136353133035596) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 8191020979543525720078) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 14764802140) (lf 2007251) (lf 2007251))) (node (node (lf 1646761) (lf 139651667558405) (lf 1646761) (lf 1646761)) (node (lf 12282405043) (lf 136354877866086) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 114359142055956) (lf 48934106488855) (lf 48934106488855)) (lf 9335178535360133824700)) (node (node (lf 83418980840614172431630340) (lf 1135039056419192944) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94300641405253634983526424) (lf 1022431474689376278) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1826911) (lf 14764703776) (lf 1826911) (lf 1826911)) (lf 3522861)) (node (node (lf 12819030159) (lf 9150611976940543574062) (lf 12819030159) (lf 12819030159)) (node (lf 55531042054213) (lf 972881979761164350) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941731) (lf 107764488110136) (lf 1941731) (lf 1941731)) (lf 3473755))) (node (node (node (lf 1597603) (lf 1080959577006932014) (lf 1597603) (lf 1597603)) (node (lf 90671650296583557193433100) (lf 2080846) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 61029271347279) (lf 747675610448707598) (lf 61029271347279) (lf 61029271347279)) (lf 16980549813)) (node (node (lf 9887797105876965343236) (lf 688135) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103915996995749) (lf 1144050660095754340) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609976533143) (lf 96767089967126) (lf 122609976533143) (lf 122609976533143)) (lf 3211529)) (node (node (lf 1677910037) (lf 1026919677798285356) (lf 1677910037) (lf 1677910037)) (node (lf 9150418326558640242840) (lf 15234564128) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1859779) (lf 108862657576996) (lf 1859779) (lf 1859779)) (lf 3277113)) (node (node (lf 87650737709102135901454371) (lf 9298140896832749518900) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98531217821732469624815622) (lf 124809066119256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194637) (lf 8117450201319434911804) (lf 7584194637) (lf 7584194637)) (lf 3211625))) (node (node (node (lf 1171591) (lf 1026919677798285319) (lf 1171591) (lf 1171591)) (node (lf 105015240155303) (lf 1135032458745249876) (lf 105015240155303) (lf 105015240155303)) (node (lf 132505178579145) (lf 7674728318260832927758) (lf 132505178579145) (lf 132505178579145)) (lf 16577781975)) (node (node (lf 2214731789) (lf 1117012563415990362) (lf 2214731789) (lf 2214731789)) (node (lf 34638441930803) (lf 1022420478901846028) (lf 34638441930803) (lf 34638441930803)) (node (lf 136903762043033) (lf 792718200034033690) (lf 136903762043033) (lf 136903762043033)) (lf 3277077)) (node (node (lf 1269787) (lf 16107044908) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 1022421580158320678) (lf 16980091061) (lf 16980091061)) (node (lf 108203214782563847118798918) (lf 8117414160427787976742) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342661)) (node (node (lf 8412526037914533249156) (lf 112162400469046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 8191020978444014092300) (lf 7047028805) (lf 7047028805)) (node (lf 7584211023) (lf 114361960628286) (lf 7584211023) (lf 7584211023)) (lf 3424627))) (node (node (node (lf 598057) (lf 1035927978913873974) (lf 598057) (lf 598057)) (node (lf 62125695688749) (lf 8855473100950141190230) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972369429) (lf 792714901499150356) (lf 48933972369429) (lf 48933972369429)) (lf 1121531563521802424)) (node (node (lf 3422724115) (lf 2080903) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 1022407285298987028) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610379350171) (lf 936845484885409824) (lf 122610379350171) (lf 122610379350171)) (lf 3326241)) (node (node (lf 12684796045) (lf 11677581358) (lf 12684796045) (lf 12684796045)) (node (lf 104466222612656) (lf 936849884207251512) (lf 104466222612656) (lf 104466222612656)) (node (lf 62129454227529) (lf 7674728336952530599984) (lf 62129454227529) (lf 62129454227529)) (lf 3375445)) (node (node (lf 6715398561535624495238) (lf 9298185933928534933558) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14698520779) (lf 96766418878476) (lf 14698520779) (lf 14698520779)) (node (lf 13577312605488510795824) (lf 8117504250012521594950) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 138547391594540) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 1144040762880344140) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301325) (lf 82472901722126) (lf 121510062301325) (lf 121510062301325)) (lf 2023635)) (node (node (lf 1812045835) (lf 1089614) (lf 1812045835) (lf 1812045835)) (node (lf 819754100241744018) (lf 138554572243056) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 103367511405016791359471638) (lf 122055723565076) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1148555359906676926)) (node (node (lf 810731505810817156) (lf 1135043454599921784) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107974313) (lf 1022431474957811738) (lf 101717107974313) (lf 101717107974313)) (node (lf 140202699612375) (lf 7231871364596804927524) (lf 140202699612375) (lf 140202699612375)) (lf 3211569)) (node (node (lf 104463940632718) (lf 1144050656471875630) (lf 104463940632718) (lf 104463940632718)) (node (lf 97926681115941660810297348) (lf 15235268670) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958115) (lf 114361557975096) (lf 1958115) (lf 1958115)) (lf 3514795))) (node (node (node (lf 172037) (lf 1135002772535476270) (lf 172037) (lf 172037)) (node (lf 90673421238059478307602444) (lf 139654620708942) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644900102929465414) (lf 8117360104038119899150) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8121147479)) (node (node (lf 918813498284261508) (lf 126452763508820) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973625493) (lf 1144052859253260390) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 101165136543766) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326217)) (node (node (lf 2214797333) (lf 1135007169977434156) (lf 2214797333) (lf 2214797333)) (node (lf 4228210715) (lf 1022413883442593828) (lf 4228210715) (lf 4228210715)) (node (lf 13134568226422340206660) (lf 990882084955062308) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3440955)) (node (node (lf 12013854883) (lf 136351522422836) (lf 12013854883) (lf 12013854883)) (node (lf 963880284776317062) (lf 15235514460) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693613) (lf 8191246184813662093372) (lf 7315693613) (lf 7315693613)) (lf 3391851))) (node (node (node (lf 57349) (lf 1116991671687872519) (lf 57349) (lf 57349)) (node (lf 96218744414351) (lf 139653412601940) (lf 96218744414351) (lf 96218744414351)) (node (lf 1080978823225868432) (lf 8117504219226196017166) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 66528440295481)) (node (node (lf 5436088337) (lf 15301927012) (lf 5436088337) (lf 5436088337)) (node (lf 65425170178103) (lf 1022439170599796748) (lf 65425170178103) (lf 65425170178103)) (node (lf 1117012018962432152) (lf 96767358402586) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3211543)) (node (node (lf 1269907) (lf 1080989262411497516) (lf 1269907) (lf 1269907)) (node (lf 1564855) (lf 1022435873809694758) (lf 1564855) (lf 1564855)) (node (lf 135805189808295) (lf 8117423167627042734118) (lf 135805189808295) (lf 135805189808295)) (lf 3342663)) (node (node (lf 30239321546787) (lf 117659958689846) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490512069) (lf 7674539165976971395084) (lf 13490512069) (lf 13490512069)) (node (lf 7449731119) (lf 122058542137406) (lf 7449731119) (lf 7449731119)) (lf 3375481))) (node (node (node (lf 1253511) (lf 1135007170581987382) (lf 1253511) (lf 1253511)) (node (lf 11216124826914795094032) (lf 136354072559706) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51132995510293) (lf 90169885884436) (lf 51132995510293) (lf 51132995510293)) (lf 2089211)) (node (node (lf 10403094675) (lf 1117018060839911524) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 1022431474555158548) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224362949183415074970) (lf 855787287454646304) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195173)) (node (node (lf 103364428988556) (lf 8043744282121173909550) (lf 103364428988556) (lf 103364428988556)) (node (lf 12617973936) (lf 1022424880169648188) (lf 12617973936) (lf 12617973936)) (node (lf 108807456308923179341512744) (lf 8117504237917893689392) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408215)) (node (node (lf 8486322024707295297670) (lf 1144050657008746550) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 103363488743436) (lf 1679437) (lf 1679437)) (node (lf 132507124990128) (lf 8191345269503022563398) (lf 132507124990128) (lf 132507124990128)) (lf 136348368306183))))) (node (node (node (node (node (lf 155653) (lf 9060335660) (lf 155653) (lf 155653)) (node (lf 7046766631) (lf 13690896460) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 8191291194421656813580) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 120960238452816) (lf 974931) (lf 974931))) (node (node (lf 1384581) (lf 13690830853) (lf 1384581) (lf 1384581)) (node (lf 16174686353) (lf 1144050659424665690) (lf 16174686353) (lf 16174686353)) (node (lf 12544200349672429617172) (lf 101165002326036) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 208915598639164)) (node (node (lf 14161207443) (lf 1080990363332509798) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813337) (lf 1022401787874983958) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605901) (lf 107759119400992) (lf 68725718605901) (lf 68725718605901)) (lf 3211559)) (node (node (lf 120958896734348) (lf 119858445107246) (lf 120958896734348) (lf 120958896734348)) (node (lf 14161584323) (lf 124807187071036) (lf 14161584323) (lf 14161584323)) (node (lf 893003) (lf 11812012080) (lf 893003) (lf 893003)) (lf 3211609))) (node (node (node (lf 1335431) (lf 918829990421299246) (lf 1335431) (lf 1335431)) (node (lf 352291) (lf 14362001486) (lf 352291) (lf 352291)) (node (lf 8707800064226900869260) (lf 7674584203072756809742) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1859763)) (node (node (lf 13624254603) (lf 131950455947342) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 8855473108646722584676) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653084887) (lf 10066591766) (lf 135804653084887) (lf 135804653084887)) (lf 3260675)) (node (node (lf 10256777044238889312262) (lf 139654889267324) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 136901614297257) (lf 124806918242336) (lf 136901614297257) (lf 136901614297257)) (node (lf 1859683) (lf 8117396144929766834212) (lf 1859683) (lf 1859683)) (lf 3408183)) (node (node (lf 158331889188880) (lf 112162266251316) (lf 158331889188880) (lf 158331889188880)) (node (lf 1026930679425286276) (lf 124807858159686) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859755) (lf 122058139484216) (lf 1859755) (lf 1859755)) (lf 3506533))) (node (node (node (lf 1351813) (lf 918833288956182580) (lf 1351813) (lf 1351813)) (node (lf 26941189316623) (lf 16107044948) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523156041) (lf 101164599672846) (lf 44535523156041) (lf 44535523156041)) (lf 17114800375)) (node (node (lf 11745222795) (lf 14362001413) (lf 11745222795) (lf 11745222795)) (node (lf 6936804533563976614036) (lf 1022398488668962828) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 104463671476246) (lf 1777753) (lf 1777753)) (lf 3162383)) (node (node (lf 5973155865) (lf 688172) (lf 5973155865) (lf 5973155865)) (node (lf 4094074925) (lf 1022431475628900388) (lf 4094074925) (lf 4094074925)) (node (lf 1099008066820260004) (lf 8117360117232259432486) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3547567)) (node (node (lf 55528894341157) (lf 9150611980239078457396) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 639588115048153100) (lf 1646665) (lf 1646665)) (node (lf 16980517101) (lf 118759872987196) (lf 16980517101) (lf 16980517101)) (lf 3285391))) (node (node (node (lf 139269) (lf 918834388467810358) (lf 139269) (lf 139269)) (node (lf 7010555477762724118670) (lf 126458199326806) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 122055320911886) (lf 5839167571) (lf 5839167571)) (lf 13872496543862660726840)) (node (node (lf 11879456909) (lf 16912449541) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855638) (lf 1022425976594284558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278171) (lf 108861986488346) (lf 51133398278171) (lf 51133398278171)) (lf 3162395)) (node (node (lf 14698111115) (lf 139654889177132) (lf 14698111115) (lf 14698111115)) (node (lf 140200551833775) (lf 1022421580829409328) (lf 140200551833775) (lf 140200551833775)) (node (lf 9076870067985174806694) (lf 118758396592166) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408207)) (node (node (lf 88859811084653856798556166) (lf 125356540198966) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564335817) (lf 7674584201973245181964) (lf 14564335817) (lf 14564335817)) (node (lf 16040911023) (lf 8191291225207982391364) (lf 16040911023) (lf 16040911023)) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 360453) (lf 155659) (lf 155659)) (node (lf 7046832169) (lf 125358016593996) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939109294114947140) (lf 120955675049996) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023669) (lf 120960775323736) (lf 2023669) (lf 2023669))) (node (node (lf 1646737) (lf 1080976069681348684) (lf 1646737) (lf 1646737)) (node (lf 434227) (lf 138553766936676) (lf 434227) (lf 434227)) (node (lf 52232775721031) (lf 107762072190996) (lf 52232775721031) (lf 52232775721031)) (lf 1139548161054703804)) (node (node (lf 46732801155093) (lf 1135033558861054054) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279119897) (lf 1022418280549646358) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980353243) (lf 13959299104) (lf 16980353243) (lf 16980353243)) (lf 3375405)) (node (node (lf 12819062927) (lf 136351119769646) (lf 12819062927) (lf 12819062927)) (node (lf 1613893) (lf 1022425979815510078) (lf 1613893) (lf 1613893)) (node (lf 614443) (lf 7674701319752812838968) (lf 614443) (lf 614443)) (lf 3359067))) (node (node (node (lf 1597579) (lf 1026916381478387758) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 16107044942) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523139655) (lf 6936723447322287325198) (lf 44535523139655) (lf 44535523139655)) (lf 16712114405)) (node (node (lf 7453250302387237781643) (lf 17046757454) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11363464594523139899412) (lf 9150666049822886068324) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804250415255) (lf 8117315072439892623382) (lf 135804250415255) (lf 135804250415255)) (lf 3547567)) (node (node (lf 14429905047) (lf 819754091852234796) (lf 14429905047) (lf 14429905047)) (node (lf 16711622837) (lf 114355853721632) (lf 16711622837) (lf 16711622837)) (node (lf 811043) (lf 7674701308757696561188) (lf 811043) (lf 811043)) (lf 3178809)) (node (node (lf 158331889188880) (lf 12080283700) (lf 158331889188880) (lf 158331889188880)) (node (lf 56630687948871) (lf 124808529248336) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 8117423179721670639676) (lf 1941613) (lf 1941613)) (lf 3424615))) (node (node (node (lf 188423) (lf 12080021509) (lf 188423) (lf 188423)) (node (lf 91277957943849737030778894) (lf 1035953265466703956) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396576851988690042896) (lf 8117423154432903200782) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17114783975)) (node (node (lf 2214731791) (lf 1135024762902249558) (lf 2214731791) (lf 2214731791)) (node (lf 9002857884217955877012) (lf 1022407284762116108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691760790363645214744) (lf 114359276273686) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3178773)) (node (node (lf 12416393365) (lf 1135026961187029036) (lf 12416393365) (lf 12416393365)) (node (lf 1548469) (lf 16845668388) (lf 1548469) (lf 1548469)) (node (lf 1892455) (lf 101166210285606) (lf 1892455) (lf 1892455)) (lf 3227973)) (node (node (lf 125906229436579) (lf 1144046258827952180) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028807) (lf 666609712812425228) (lf 7047028807) (lf 7047028807)) (node (lf 16980484301) (lf 12617318460) (lf 16980484301) (lf 16980484301)) (lf 3539313))) (node (node (node (lf 335889) (lf 12214919222) (lf 335889) (lf 335889)) (node (lf 8781505959233624260750) (lf 17047404630) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698602707) (lf 82473304375316) (lf 14698602707) (lf 14698602707)) (lf 136905708437720)) (node (node (lf 1204243) (lf 2080773) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 16845488142) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765561280206010400794) (lf 999889283538255904) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3211553)) (node (node (lf 12684845197) (lf 112161863598126) (lf 12684845197) (lf 12684845197)) (node (lf 12819308721) (lf 16845766704) (lf 12819308721) (lf 12819308721)) (node (lf 66528037642343) (lf 103365904662576) (lf 66528037642343) (lf 66528037642343)) (lf 3260753)) (node (node (lf 100617059360931) (lf 138550679928886) (lf 100617059360931) (lf 100617059360931)) (node (lf 6107553867) (lf 7674593209172499939340) (lf 6107553867) (lf 6107553867)) (node (lf 62129454063665) (lf 8191345268403510935620) (lf 62129454063665) (lf 62129454063665)) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 131950321729580) (lf 548883) (lf 548883)) (node (lf 12416524455) (lf 138552156323916) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301381) (lf 666610817155891214) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007219) (lf 14899019870) (lf 2007219) (lf 2007219))) (node (node (lf 7379454317793767374980) (lf 139651668025420) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12148170915) (lf 138553901154406) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 118757188632596) (lf 52232641372183) (lf 52232641372183)) (lf 1148555360443678942)) (node (node (lf 10182981059645284720644) (lf 1135039056553410672) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11511308765289750265880) (lf 124804636934166) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 52232909938767) (lf 14898937888) (lf 52232909938767) (lf 52232909938767)) (lf 3408175)) (node (node (lf 14966513807) (lf 1144039661355434030) (lf 14966513807) (lf 14966513807)) (node (lf 55531042086981) (lf 1022435875420307518) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056429) (lf 108863999754296) (lf 2056429) (lf 2056429)) (lf 3490139))) (node (node (node (lf 7158066364012550996100) (lf 1080959577141149742) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 1117018059967332430) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232238784527) (lf 91268994875406) (lf 52232238784527) (lf 52232238784527)) (lf 16443547829)) (node (node (lf 9887797121270329483268) (lf 1106004) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 99517816152213) (lf 1144052859119042660) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068439) (lf 7674674279463350894614) (lf 135804653068439) (lf 135804653068439)) (lf 3227913)) (node (node (lf 2214797335) (lf 139650056749100) (lf 2214797335) (lf 2214797335)) (node (lf 4228358195) (lf 811040) (lf 4228358195) (lf 4228358195)) (node (lf 1859747) (lf 8191291207615796346916) (lf 1859747) (lf 1859747)) (lf 3309881)) (node (node (lf 11208532131) (lf 125356405981236) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 14496325720) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584194605) (lf 8191237177614407335996) (lf 7584194605) (lf 7584194605)) (lf 3228009))) (node (node (node (lf 1237127) (lf 1035926879268028468) (lf 1237127) (lf 1237127)) (node (lf 97318524477583) (lf 139653278367828) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178579089) (lf 107761669537806) (lf 132505178579089) (lf 132505178579089)) (lf 16577781943)) (node (node (lf 3288473613) (lf 139652607549530) (lf 3288473613) (lf 3288473613)) (node (lf 31339772796967) (lf 1022425976460066828) (lf 31339772796967) (lf 31339772796967)) (node (lf 136354006221000) (lf 10335027226) (lf 136354006221000) (lf 136354006221000)) (lf 3293461)) (node (node (lf 6107127827) (lf 16643981356) (lf 6107127827) (lf 6107127827)) (node (lf 1564735) (lf 1022425978204897318) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 8191201136722760400934) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162439)) (node (node (lf 1026919682161262724) (lf 1144026467752575030) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973352521) (lf 81373255860236) (lf 5973352521) (lf 5973352521)) (node (lf 7584210991) (lf 972881980096708670) (lf 7584210991) (lf 7584210991)) (lf 3473779))) (node (node (node (lf 79791760605869320014184452) (lf 1080963975053443126) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 62125695688745) (lf 125358956118106) (lf 62125695688745) (lf 62125695688745)) (node (lf 51133264076869) (lf 828743699054985236) (lf 51133264076869) (lf 51133264076869)) (lf 136905708208312)) (node (node (lf 5570207763) (lf 1035953267547095140) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 1022418280415428628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 11811553312) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359011)) (node (node (lf 14832279693) (lf 139649654308910) (lf 14832279693) (lf 14832279693)) (node (lf 12752224440) (lf 124806918635576) (lf 12752224440) (lf 12752224440)) (node (lf 62129454227497) (lf 107763951239216) (lf 62129454227497) (lf 62129454227497)) (lf 3424597)) (node (node (lf 8486285992611741450374) (lf 1144039661892304950) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 7674674273965792755724) (lf 13758980235) (lf 13758980235)) (node (lf 132507191877809) (lf 936857581124190278) (lf 132507191877809) (lf 132507191877809)) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 17046741036) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 1144046260438564940) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323533) (lf 84671925010446) (lf 130306155323533) (lf 130306155323533)) (lf 2023603)) (node (node (lf 1812062219) (lf 1105998) (lf 1812062219) (lf 1812062219)) (node (lf 1482805) (lf 17047617648) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 9932963860) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9408965512754617893054)) (node (node (lf 1237015) (lf 139654620815480) (lf 1237015) (lf 1237015)) (node (lf 136901614297269) (lf 972862188551864346) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967070935) (lf 91270471270436) (lf 14967070935) (lf 14967070935)) (lf 3309873)) (node (node (lf 122056126677134) (lf 100067638165556) (lf 122056126677134) (lf 122056126677134)) (node (lf 97926681115943860034904068) (lf 1022431477776384068) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 2056431) (lf 118759604551736) (lf 2056431) (lf 2056431)) (lf 3375461))) (node (node (node (lf 303109) (lf 1135002772669693998) (lf 303109) (lf 303109)) (node (lf 1433647) (lf 14362001492) (lf 1433647) (lf 1433647)) (node (lf 100949364581849158054887438) (lf 792711606722494478) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 8121147447)) (node (node (lf 1171471) (lf 136347495596039) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 1144050660901060720) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 8117414151631694954518) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195149)) (node (node (lf 3825410069) (lf 13690830892) (lf 3825410069) (lf 3825410069)) (node (lf 1414164371881738282) (lf 1022418281489170468) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 13134568226422340206628) (lf 120957285662756) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3473723)) (node (node (lf 1351717) (lf 138550545711156) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 124809468772446) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389501005) (lf 108864268189756) (lf 8389501005) (lf 8389501005)) (lf 3441003))) (node (node (node (lf 139271) (lf 1135006071070359604) (lf 139271) (lf 139271)) (node (lf 105015105904783) (lf 1117024657037197396) (lf 105015105904783) (lf 105015105904783)) (node (lf 131955422757008) (lf 114358739402766) (lf 131955422757008) (lf 131955422757008)) (lf 66527500640313)) (node (node (lf 5436219409) (lf 15435874309) (lf 5436219409) (lf 5436219409)) (node (lf 31339772698647) (lf 124803965845516) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117012018962432152) (lf 101165404979226) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3227927)) (node (node (lf 1269899) (lf 139653278367788) (lf 1269899) (lf 1269899)) (node (lf 17114325175) (lf 124805710676006) (lf 17114325175) (lf 17114325175)) (node (lf 1108016365720846534) (lf 104464745218086) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3375437)) (node (node (lf 30239724216359) (lf 8855401025763917086774) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399367) (lf 84671790792716) (lf 14027399367) (lf 14027399367)) (node (lf 16175194343) (lf 12751536190) (lf 16175194343) (lf 16175194343)) (lf 3408249))) (node (node (node (lf 1384583) (lf 1135007170716205110) (lf 1384583) (lf 1384583)) (node (lf 11879702697) (lf 138553095848026) (lf 11879702697) (lf 11879702697)) (node (lf 12544200349672429731908) (lf 91269397528596) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 2056411)) (node (node (lf 12013707411) (lf 1117018059967332359) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 972858890016981012) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 990895278289027104) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227941)) (node (node (lf 120956615032972) (lf 117659421818926) (lf 120956615032972) (lf 120956615032972)) (node (lf 1597507) (lf 1022431477239513148) (lf 1597507) (lf 1597507)) (node (lf 108807751456828358694338600) (lf 114361021104176) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424599)) (node (node (lf 1384489) (lf 1144052856032034870) (lf 1384489) (lf 1384489)) (node (lf 51132458688581) (lf 7674701295563557027852) (lf 51132458688581) (lf 51132458688581)) (node (lf 1085498367919390896) (lf 120959567364166) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 95666437472300))))) (node (node (node (node (node (lf 548869) (lf 8926167084) (lf 548869) (lf 548869)) (node (lf 3825541157) (lf 139651667624012) (lf 3825541157) (lf 3825541157)) (node (lf 51132727140365) (lf 114358605185036) (lf 51132727140365) (lf 51132727140365)) (node (lf 974899) (lf 122059750096976) (lf 974899) (lf 974899))) (node (node (lf 1646725) (lf 1026932874152804428) (lf 1646725) (lf 1646725)) (node (lf 1080961229026295952) (lf 126459138850916) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1761367) (lf 8191201126827155750932) (lf 1761367) (lf 1761367)) (lf 1711436585126035516)) (node (node (lf 7748434236364146507923) (lf 1080990363466727526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 124804636344342) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718556749) (lf 13153894432) (lf 68725718556749) (lf 68725718556749)) (lf 3227943)) (node (node (lf 10403111055) (lf 125356003328046) (lf 10403111055) (lf 10403111055)) (node (lf 13624729795) (lf 12617277500) (lf 13624729795) (lf 13624729795)) (node (lf 892971) (lf 8117414170323392626744) (lf 892971) (lf 892971)) (lf 3227993))) (node (node (node (lf 1597575) (lf 95666571952174) (lf 1597575) (lf 1597575)) (node (lf 11745452195) (lf 14630469710) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132620) (lf 8191093037137563779086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1728691)) (node (node (lf 10403045515) (lf 136348502523982) (lf 10403045515) (lf 10403045515)) (node (lf 33538661720085) (lf 9150621013826612281444) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881943) (lf 6936714444521079078934) (lf 122610110881943) (lf 122610110881943)) (lf 3416479)) (node (node (lf 12282175639) (lf 963865983540641836) (lf 12282175639) (lf 12282175639)) (node (lf 136901614297241) (lf 124807186710560) (lf 136901614297241) (lf 136901614297241)) (node (lf 827491) (lf 101166076067876) (lf 827491) (lf 827491)) (lf 3424567)) (node (node (lf 158331889188880) (lf 1144026467618357300) (lf 158331889188880) (lf 158331889188880)) (node (lf 1630279) (lf 15235334214) (lf 1630279) (lf 1630279)) (node (lf 2056395) (lf 12348883000) (lf 2056395) (lf 2056395)) (lf 3539301))) (node (node (node (lf 1613957) (lf 98964972617780) (lf 1613957) (lf 1613957)) (node (lf 34637904994319) (lf 16643981396) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434573) (lf 8117414147233648443406) (lf 62127843434573) (lf 62127843434573)) (lf 16712130791)) (node (node (lf 783705509597364358) (lf 14362402902) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424759972) (lf 1022399588180606988) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106603593) (lf 107762206408726) (lf 48934106603593) (lf 48934106603593)) (lf 3211535)) (node (node (lf 10268893333) (lf 14362001452) (lf 10268893333) (lf 10268893333)) (node (lf 8389107765) (lf 1022439172210409508) (lf 8389107765) (lf 8389107765)) (node (lf 1062975421309026468) (lf 96768163708966) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3490115)) (node (node (lf 88253503491431971867082756) (lf 9298185932829023305780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899528773) (lf 6493893502061884063756) (lf 4899528773) (lf 4899528773)) (node (lf 16175177933) (lf 8191345264005464424508) (lf 16175177933) (lf 16175177933)) (lf 3408241))) (node (node (node (lf 204805) (lf 100064484245558) (lf 204805) (lf 204805)) (node (lf 8781505959783715651750) (lf 131955757547606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 9530310670) (lf 6107603027) (lf 6107603027)) (lf 1693419987324829752)) (node (node (lf 14026940557) (lf 16912523388) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 936826794463068174) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 114359544709146) (lf 50033349713947) (lf 50033349713947)) (lf 3244315)) (node (node (lf 10403094669) (lf 7896017207143898185774) (lf 10403094669) (lf 10403094669)) (node (lf 17114325175) (lf 936845486160740400) (lf 17114325175) (lf 17114325175)) (node (lf 62129454243941) (lf 120957419880486) (lf 62129454243941) (lf 62129454243941)) (lf 3457359)) (node (node (lf 88859811120682653817520134) (lf 126456051843126) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 8191093036038052151308) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 936856481612562500) (lf 17114718383) (lf 17114718383)) (lf 3219847)))) (node (node (node (node (lf 286731) (lf 125353251864620) (lf 286731) (lf 286731)) (node (lf 7046897705) (lf 126457528238156) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939109294114947084) (lf 9396092940) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056437) (lf 122060286967896) (lf 2056437) (lf 2056437))) (node (node (lf 1384601) (lf 1117004866834595916) (lf 1384601) (lf 1384601)) (node (lf 450611) (lf 17047519332) (lf 450611) (lf 450611)) (node (lf 65427317923927) (lf 108861583835156) (lf 65427317923927) (lf 65427317923927)) (lf 1139548161054572732)) (node (node (lf 10182836929063844724740) (lf 1135033558995271782) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511025036863824265240) (lf 1022420479572934678) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16980353229) (lf 14496235552) (lf 16980353229) (lf 16980353229)) (lf 3440941)) (node (node (lf 14966546575) (lf 138550143057966) (lf 14966546575) (lf 14966546575)) (node (lf 46734412128323) (lf 936853182742134846) (lf 46734412128323) (lf 46734412128323)) (node (lf 13355938164704931299370) (lf 8117423177522647384120) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3391835))) (node (node (node (lf 1335443) (lf 1035923580733145134) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 16643981390) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232238784583) (lf 7674593210272011567118) (lf 52232238784583) (lf 52232238784583)) (lf 16712114357)) (node (node (lf 1155085) (lf 688133) (lf 1155085) (lf 1155085)) (node (lf 101716973740197) (lf 1144046262049177700) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631447) (lf 91269531746326) (lf 122609976631447) (lf 122609976631447)) (lf 3383707)) (node (node (lf 7896026202252887867526) (lf 981883680853491756) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622825) (lf 118753900298272) (lf 16711622825) (lf 16711622825)) (node (lf 1876195) (lf 104464611000356) (lf 1876195) (lf 1876195)) (lf 3211577)) (node (node (lf 158331889188880) (lf 117659824472116) (lf 158331889188880) (lf 158331889188880)) (node (lf 98530627489893313900199942) (lf 13959454800) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194661) (lf 855787290273235004) (lf 7584194661) (lf 7584194661)) (lf 3457383))) (node (node (node (lf 319495) (lf 12080685108) (lf 319495) (lf 319495)) (node (lf 97318524510375) (lf 1080989262411497556) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396716465226540187664) (lf 855762001505796110) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 17114783959)) (node (node (lf 3288473615) (lf 14630838362) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424645268) (lf 1022408384273760268) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691900403601495359512) (lf 120956346138646) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3195157)) (node (node (lf 14563877013) (lf 15301640236) (lf 14563877013) (lf 14563877013)) (node (lf 16980091061) (lf 1022418281623388198) (lf 16980091061) (lf 16980091061)) (node (lf 65427989127207) (lf 7010609516003201613862) (lf 65427989127207) (lf 65427989127207)) (lf 3260741)) (node (node (lf 810740302977712260) (lf 1144050656874528820) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436416069) (lf 7231790286609372577804) (lf 5436416069) (lf 5436416069)) (node (lf 1957999) (lf 107764890763326) (lf 1957999) (lf 1957999)) (lf 3359091))) (node (node (node (lf 598033) (lf 1026920779524898870) (lf 598033) (lf 598033)) (node (lf 1450033) (lf 9150611998930776129622) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 7674539170375017906196) (lf 14430134467) (lf 14430134467)) (lf 136905708437688)) (node (node (lf 1543675923) (lf 2080901) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 1022399588717477908) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287405265141786) (lf 11006148640) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244321)) (node (node (lf 14832328845) (lf 1144026467215704110) (lf 14832328845) (lf 14832328845)) (node (lf 12685090993) (lf 1022420481854636088) (lf 12685090993) (lf 12685090993)) (node (lf 62129454243881) (lf 8117423173124600873008) (lf 62129454243881) (lf 62129454243881)) (lf 3293521)) (node (node (lf 127005338427555) (lf 17047142454) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107521035) (lf 91268860657676) (lf 6107521035) (lf 6107521035)) (node (lf 13577312605488510992464) (lf 120959433146436) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3441021)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131950455947308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 17047322700) (lf 11879653541) (lf 11879653541)) (node (lf 114912724033677) (lf 81373390077966) (lf 114912724033677) (lf 114912724033677)) (lf 2056439)) (node (node (lf 1138699) (lf 139651667558407) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 17047535718) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 8191345242015231868948) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1148555360443678910)) (node (node (lf 12147925139) (lf 139654083772423) (lf 12147925139) (lf 12147925139)) (node (lf 11511308765289616048152) (lf 15234940950) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1576312102422495310) (lf 852000) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3457327)) (node (node (lf 14966841495) (lf 1144040760867078190) (lf 14966841495) (lf 14966841495)) (node (lf 97926090784102505085681668) (lf 124807321288766) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941707) (lf 8117504242315940200504) (lf 1941707) (lf 1941707)) (lf 3162463))) (node (node (node (lf 1089541) (lf 1116988374025961518) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651596) (lf 1135032458745249870) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 43435743043599) (lf 6936768483318561112078) (lf 43435743043599) (lf 43435743043599)) (lf 2023543)) (node (node (lf 13758472331) (lf 125353251864660) (lf 13758472331) (lf 13758472331)) (node (lf 103916265447589) (lf 1144046262183395430) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 8117396137233185439766) (lf 135804116066455) (lf 135804116066455)) (lf 3260681)) (node (node (lf 3825410071) (lf 963870381587218476) (lf 3825410071) (lf 3825410071)) (node (lf 4228358171) (lf 1859616) (lf 4228358171) (lf 4228358171)) (node (lf 1876069) (lf 114360215797796) (lf 1876069) (lf 1876069)) (lf 3359035)) (node (node (lf 12013838499) (lf 126455917625396) (lf 12013838499) (lf 12013838499)) (node (lf 127008023060679) (lf 15235481688) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501029) (lf 107764756545596) (lf 8389501029) (lf 8389501029)) (lf 3309929))) (node (node (node (lf 1368199) (lf 1080962875676033076) (lf 1368199) (lf 1368199)) (node (lf 105015240155279) (lf 1080990361923141716) (lf 105015240155279) (lf 105015240155279)) (node (lf 131955422757064) (lf 8117459183229922230286) (lf 131955422757064) (lf 131955422757064)) (lf 16577650871)) (node (node (lf 5435957261) (lf 15301640197) (lf 5435957261) (lf 5435957261)) (node (lf 34638441930791) (lf 1022431474018287628) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311374549144) (lf 90170288537626) (lf 119311374549144) (lf 119311374549144)) (lf 3326229)) (node (node (lf 6107127819) (lf 16912449580) (lf 6107127819) (lf 6107127819)) (node (lf 4228309039) (lf 936839988602601510) (lf 4228309039) (lf 4228309039)) (node (lf 108203214782563297027211302) (lf 103365233573926) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227975)) (node (node (lf 1026919682362613892) (lf 12214452278) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7047094345) (lf 7674521151578461880332) (lf 7047094345) (lf 7047094345)) (node (lf 7449927759) (lf 118760007204926) (lf 7449927759) (lf 7449927759)) (lf 3506547))) (node (node (node (lf 1106053) (lf 1080963975187660854) (lf 1106053) (lf 1106053)) (node (lf 62125695672361) (lf 126458467762266) (lf 62125695672361) (lf 62125695672361)) (node (lf 51133264076821) (lf 999880487445200916) (lf 51133264076821) (lf 51133264076821)) (lf 136905573990584)) (node (node (lf 1812127763) (lf 1035953267681312868) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 1022420479438716948) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 999900278654697504) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3506467)) (node (node (lf 14832607381) (lf 11677630510) (lf 14832607381) (lf 14832607381)) (node (lf 12752224432) (lf 15235219512) (lf 12752224432) (lf 12752224432)) (node (lf 66527500738633) (lf 891809490222497840) (lf 66527500738633) (lf 66527500738633)) (lf 3473749)) (node (node (lf 8486322021408760414342) (lf 1144040761403949110) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698504387) (lf 8191183108030599725068) (lf 14698504387) (lf 14698504387)) (node (lf 132507057660081) (lf 114362497499206) (lf 132507057660081) (lf 132507057660081)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 17046757420) (lf 1597573) (lf 1597573)) (node (lf 3020251171) (lf 1144050658485141580) (lf 3020251171) (lf 3020251171)) (node (lf 121509793800333) (lf 792711602964267022) (lf 121509793800333) (lf 121509793800333)) (lf 2056419)) (node (node (lf 9597722763) (lf 125353251864654) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579221) (lf 138555109113976) (lf 31339638579221) (lf 31339638579221)) (node (lf 122610110882003) (lf 7674539171474529533974) (lf 122610110882003) (lf 122610110882003)) (lf 3162371)) (node (node (lf 10256632912558071889926) (lf 139654620831864) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416639145) (lf 15234973722) (lf 12416639145) (lf 12416639145)) (node (lf 17114587355) (lf 7674638258362913259556) (lf 17114587355) (lf 17114587355)) (lf 3375413)) (node (node (lf 122058542629014) (lf 8486322028001467220020) (lf 122058542629014) (lf 122058542629014)) (node (lf 125907571876035) (lf 124807723941956) (lf 125907571876035) (lf 125907571876035)) (node (lf 1958091) (lf 8191345261806441168952) (lf 1958091) (lf 1958091)) (lf 3391845))) (node (node (node (lf 565253) (lf 139649654759470) (lf 565253) (lf 565253)) (node (lf 26941189349415) (lf 14630469716) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465358) (lf 96766553096206) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7986798679)) (node (node (lf 9961448974183116652550) (lf 136348502523988) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702591025301) (lf 1144052859924349040) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 103364159832086) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244301)) (node (node (lf 5972893717) (lf 139651667558444) (lf 5972893717) (lf 5972893717)) (node (lf 1414163271698956314) (lf 1022420480512458788) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 13134568224772871192612) (lf 122056797306916) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3506491)) (node (node (lf 24741763391523) (lf 17047126068) (lf 24741763391523) (lf 24741763391523)) (node (lf 8486466154191170060422) (lf 15235530846) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389500973) (lf 8191291220809935880252) (lf 8389500973) (lf 8389500973)) (lf 3457387))) (node (node (node (lf 204807) (lf 139650056749061) (lf 204807) (lf 204807)) (node (lf 105015105872015) (lf 139654620708948) (lf 105015105872015) (lf 105015105872015)) (node (lf 131955422724240) (lf 118756785979406) (lf 131955422724240) (lf 131955422724240)) (lf 1693419988264484952)) (node (node (lf 9731956877) (lf 15436144742) (lf 9731956877) (lf 9731956877)) (node (lf 34638307581975) (lf 15234859020) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354006106264) (lf 8117414153830718210074) (lf 136354006106264) (lf 136354006106264)) (lf 3277079)) (node (node (lf 1794203) (lf 139653412601900) (lf 1794203) (lf 1794203)) (node (lf 1564847) (lf 15235072038) (lf 1564847) (lf 1564847)) (node (lf 1108016365720846502) (lf 108862791794726) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457357)) (node (node (lf 30239724199971) (lf 9298122883533751631926) (lf 30239724199971) (lf 30239724199971)) (node (lf 14564270279) (lf 792710503452639244) (lf 14564270279) (lf 14564270279)) (node (lf 17114734831) (lf 7674737355146901635140) (lf 17114734831) (lf 17114734831)) (lf 3424633))) (node (node (node (lf 1646727) (lf 139650191630390) (lf 1646727) (lf 1646727)) (node (lf 11879702673) (lf 17047437402) (lf 11879702673) (lf 11879702673)) (node (lf 12544200349672429731860) (lf 7674638249566820237332) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 2072701)) (node (node (lf 14161191059) (lf 1135032459349426276) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1022435872601735188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 999902477677985824) (lf 1810525) (lf 1810525)) (lf 3260709)) (node (node (lf 120958896783508) (lf 8486466139891008454702) (lf 120958896783508) (lf 120958896783508)) (node (lf 4765294659) (lf 972880880249536572) (lf 4765294659) (lf 4765294659)) (node (lf 108807751488355205353373736) (lf 118759067680816) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3473751)) (node (node (lf 2751782949) (lf 13690847308) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 8191237151226128269324) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507124760752) (lf 122059079008326) (lf 132507124760752) (lf 132507124760752)) (lf 98964972404780))))) (node (node (node (node (node (lf 155655) (lf 9060384812) (lf 155655) (lf 155655)) (node (lf 7046766629) (lf 117661435084876) (lf 7046766629) (lf 7046766629)) (node (lf 51132458639373) (lf 118756651761676) (lf 51132458639373) (lf 51132458639373)) (node (lf 811091) (lf 13959495760) (lf 811091) (lf 811091))) (node (node (lf 1253521) (lf 1026932871938015239) (lf 1253521) (lf 1253521)) (node (lf 1466419) (lf 131956697071716) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 103364025614356) (lf 48934106587207) (lf 48934106587207)) (lf 139104664395965)) (node (node (lf 1220629) (lf 1117019160351539302) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 1022407285433204758) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766861) (lf 108858631045152) (lf 139103053766861) (lf 139103053766861)) (lf 3260711)) (node (node (lf 12819062935) (lf 126455514972206) (lf 12819062935) (lf 12819062935)) (node (lf 14161600707) (lf 15235252284) (lf 14161600707) (lf 14161600707)) (node (lf 811083) (lf 8191201146618365050936) (lf 811083) (lf 811083)) (lf 3277145))) (node (node (node (lf 1204363) (lf 95666437783598) (lf 1204363) (lf 1204363)) (node (lf 95668988559498) (lf 15301640270) (lf 95668988559498) (lf 95668988559498)) (node (lf 8707854107422429315212) (lf 738668411193950222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9224480056518695862450)) (node (node (lf 11476787339) (lf 138547525812302) (lf 11476787339) (lf 11476787339)) (node (lf 11363464596172608782372) (lf 9298194966416557129828) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 135804250415303) (lf 90170020102166) (lf 135804250415303) (lf 135804250415303)) (lf 3482023)) (node (node (lf 14429659287) (lf 11677319212) (lf 14429659287) (lf 14429659287)) (node (lf 12416622761) (lf 124807320944672) (lf 12416622761) (lf 12416622761)) (node (lf 843875) (lf 7010609514903689986084) (lf 843875) (lf 843875)) (lf 3473719)) (node (node (lf 19327623192) (lf 12080234548) (lf 19327623192) (lf 19327623192)) (node (lf 47834058006599) (lf 16845946950) (lf 47834058006599) (lf 47834058006599)) (node (lf 1663147) (lf 7674701321951836094524) (lf 1663147) (lf 1663147)) (lf 3359079))) (node (node (node (lf 1105927) (lf 98964972666932) (lf 1105927) (lf 1105927)) (node (lf 34637770711055) (lf 16912449620) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434569) (lf 846754802251038734) (lf 62127843434569) (lf 62127843434569)) (lf 16712130775)) (node (node (lf 1187857) (lf 1026938369496236039) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759956) (lf 1022401787203895308) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882133) (lf 108861718052886) (lf 66526426882133) (lf 66526426882133)) (lf 3244303)) (node (node (lf 12416393367) (lf 1035945568885194796) (lf 12416393367) (lf 12416393367)) (node (lf 8389107757) (lf 124805576458276) (lf 8389107757) (lf 8389107757)) (node (lf 1099004218327990436) (lf 7674674288259443916838) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3178821)) (node (node (lf 88255274378863047984037892) (lf 1144039661758087220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416071) (lf 7674485122781442850828) (lf 5436416071) (lf 5436416071)) (node (lf 16980484325) (lf 120958896275516) (lf 16980484325) (lf 16980484325)) (lf 3457393))) (node (node (node (lf 335877) (lf 100064484294710) (lf 335877) (lf 335877)) (node (lf 8781505959783715651726) (lf 136353804124246) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107619411) (lf 675621310113693716) (lf 6107619411) (lf 6107619411)) (lf 136905775325369)) (node (node (lf 14027202705) (lf 16912449543) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 1022431474152505358) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955625001034) (lf 120956614574106) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3277083)) (node (node (lf 12684845205) (lf 1144013273075974190) (lf 12684845205) (lf 12684845205)) (node (lf 12819341497) (lf 11811971120) (lf 12819341497) (lf 12819341497)) (node (lf 66527500755045) (lf 11140923430) (lf 66527500755045) (lf 66527500755045)) (lf 3211601)) (node (node (lf 88859811120685952419553286) (lf 131953610063926) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302231115) (lf 90169349013516) (lf 5302231115) (lf 5302231115)) (node (lf 1974385) (lf 114362363281476) (lf 1974385) (lf 1974385)) (lf 3375485)))) (node (node (node (node (lf 548875) (lf 126452763508780) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 131955086458956) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939107644646129676) (lf 7674512145478718750734) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007267) (lf 999920070535397468) (lf 2007267) (lf 2007267))) (node (node (lf 1646745) (lf 1135019265209892940) (lf 1646745) (lf 1646745)) (node (lf 3691405347) (lf 131956831289446) (lf 3691405347) (lf 3691405347)) (node (lf 52232775720983) (lf 8191291198819703324692) (lf 52232775720983) (lf 52232775720983)) (lf 1139548160517701820)) (node (node (lf 10182981044251920580612) (lf 139653412872294) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11511308765289750364200) (lf 1022425977131155478) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 138553297944780) (lf 999920069864292384) (lf 138553297944780) (lf 138553297944780)) (lf 3457325)) (node (node (lf 14966841499) (lf 17047076910) (lf 14966841499) (lf 14966841499)) (node (lf 55531042021443) (lf 1022431477373730878) (lf 55531042021443) (lf 55531042021443)) (node (lf 1958125) (lf 104465953177656) (lf 1958125) (lf 1958125)) (lf 3440987))) (node (node (node (lf 1597587) (lf 1035923580867362862) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 16912449614) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523106831) (lf 8117315068041846112270) (lf 44535523106831) (lf 44535523106831)) (lf 16980549861)) (node (node (lf 9887652990688889487364) (lf 1089620) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101716973740181) (lf 9298276031209849946212) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 7010555464011580047382) (lf 118211661586583) (lf 118211661586583)) (lf 3178761)) (node (node (lf 1253401) (lf 12080021548) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 124809065988128) (lf 16711622809) (lf 16711622809)) (node (lf 1892579) (lf 7674728330355460833316) (lf 1892579) (lf 1892579)) (lf 3227961)) (node (node (lf 2617548835) (lf 119858847760436) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 15235416144) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389533805) (lf 104466221613116) (lf 8389533805) (lf 8389533805)) (lf 3539303))) (node (node (node (lf 581639) (lf 1026919680013271092) (lf 581639) (lf 581639)) (node (lf 97318524510351) (lf 1117018059967332436) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716465226405969936) (lf 104463134605326) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 17114783927)) (node (node (lf 5435957263) (lf 1080983766396960858) (lf 5435957263) (lf 5435957263)) (node (lf 1499191) (lf 1022418279878557708) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 10067181590) (lf 136903762043081) (lf 136903762043081)) (lf 3227925)) (node (node (lf 14564139161) (lf 15435874348) (lf 14564139161) (lf 14564139161)) (node (lf 2072765) (lf 1022420480646676518) (lf 2072765) (lf 2072765)) (node (lf 57731273252903) (lf 7231970444888118886438) (lf 57731273252903) (lf 57731273252903)) (lf 3293509)) (node (node (lf 1026913085091496068) (lf 1144052855897817140) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973286981) (lf 7674512144379207122956) (lf 5973286981) (lf 5973286981)) (node (lf 7584211047) (lf 108864402407486) (lf 7584211047) (lf 7584211047)) (lf 3391859))) (node (node (node (lf 598041) (lf 1035927978779656246) (lf 598041) (lf 598041)) (node (lf 26941189365777) (lf 9298185951520720978006) (lf 26941189365777) (lf 26941189365777)) (node (lf 981902380672499858) (lf 84672327663636) (lf 981902380672499858) (lf 981902380672499858)) (lf 1121531563521802424)) (node (node (lf 1812111379) (lf 2080775) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322647) (lf 124804502126612) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610379350227) (lf 11140382752) (lf 122610379350227) (lf 122610379350227)) (lf 3277089)) (node (node (lf 14832607387) (lf 963865983540903982) (lf 14832607387) (lf 14832607387)) (node (lf 104466222612656) (lf 1022421581366280248) (lf 104466222612656) (lf 104466222612656)) (node (lf 66528037642341) (lf 104465416306736) (lf 66528037642341) (lf 66528037642341)) (lf 3342673)) (node (node (lf 127005875364007) (lf 9150611981338590085174) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980291) (lf 7674638245168773726220) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488510992432) (lf 13154189380) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3473789)))) (node (node (node (node (lf 1138821) (lf 136348368306220) (lf 1138821) (lf 1138821)) (node (lf 12416524453) (lf 1144039663368699980) (lf 12416524453) (lf 12416524453)) (node (lf 130306960662733) (lf 6124994650483552600078) (lf 130306960662733) (lf 130306960662733)) (lf 2023651)) (node (node (lf 1006739467) (lf 638981) (lf 1006739467) (lf 1006739467)) (node (lf 12282388643) (lf 136355548954736) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 120956211920916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1148555360443547838)) (node (node (lf 12147957909) (lf 1135043454465704056) (lf 12147957909) (lf 12147957909)) (node (lf 12416639157) (lf 1022420479841370138) (lf 12416639157) (lf 12416639157)) (node (lf 192420910907470) (lf 6936723459416915230756) (lf 192420910907470) (lf 192420910907470)) (lf 3522863)) (node (node (lf 14966841487) (lf 1144046258425298990) (lf 14966841487) (lf 14966841487)) (node (lf 97926681079912863791333380) (lf 12751495230) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941675) (lf 8191291218610912624696) (lf 1941675) (lf 1941675)) (lf 3318163))) (node (node (node (lf 106501) (lf 1116988374160179246) (lf 106501) (lf 106501)) (node (lf 90673421238057828838834188) (lf 139653278367822) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232104501263) (lf 7674638246268285353998) (lf 52232104501263) (lf 52232104501263)) (lf 8121147495)) (node (node (lf 13758505101) (lf 125351037140999) (lf 13758505101) (lf 13758505101)) (node (lf 103916265447573) (lf 1144050660229972070) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571270) (lf 8191183113528157863958) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293449)) (node (node (lf 5972893719) (lf 12214255660) (lf 5972893719) (lf 5972893719)) (node (lf 4094058523) (lf 1022408385884373028) (lf 4094058523) (lf 4094058523)) (node (lf 57731139018789) (lf 8191345250811324891172) (lf 57731139018789) (lf 57731139018789)) (lf 3391803)) (node (node (lf 11476983971) (lf 131953475846196) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 124809334554716) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315693645) (lf 8117459208518689669180) (lf 7315693645) (lf 7315693645)) (lf 3359083))) (node (node (node (lf 1630343) (lf 1116991672560844852) (lf 1630343) (lf 1630343)) (node (lf 131403519221903) (lf 1117019159478976596) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912656949392) (lf 108861181181966) (lf 114912656949392) (lf 114912656949392)) (lf 2039929)) (node (node (lf 3288604689) (lf 15301640199) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930775) (lf 1022435872064864268) (lf 34638441930775) (lf 34638441930775)) (node (lf 136354006220952) (lf 91269800181786) (lf 136354006220952) (lf 136354006220952)) (lf 3162391)) (node (node (lf 1270064574753816586) (lf 2080812) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12819292335) (lf 1022431475763118118) (lf 12819292335) (lf 12819292335)) (node (lf 131407143297191) (lf 7674701309857208188966) (lf 131407143297191) (lf 131407143297191)) (lf 3260743)) (node (node (lf 1368103) (lf 12214501430) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 82472767504396) (lf 7047159881) (lf 7047159881)) (node (lf 7449927727) (lf 120959030493246) (lf 7449927727) (lf 7449927727)) (lf 3252619))) (node (node (node (lf 1187975) (lf 1116992772072472630) (lf 1187975) (lf 1187975)) (node (lf 11215841098488869093392) (lf 131956025983066) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972254741) (lf 9932374036) (lf 48933972254741) (lf 48933972254741)) (lf 2072827)) (node (node (lf 10134659219) (lf 1080989263820882020) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 936830092997951508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 12348489760) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178789)) (node (node (lf 14832607373) (lf 139649654358062) (lf 14832607373) (lf 14832607373)) (node (lf 12752191664) (lf 1022421581634715708) (lf 12752191664) (lf 12752191664)) (node (lf 66528037642313) (lf 108863462883376) (lf 66528037642313) (lf 66528037642313)) (lf 3490133)) (node (node (lf 8486322024707362447494) (lf 1144046258962169910) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14698504331) (lf 101164465455116) (lf 14698504331) (lf 14698504331)) (node (lf 132507124990160) (lf 118760544075846) (lf 132507124990160) (lf 132507124990160)) (lf 100064484048903)))) (node (node (node (node (lf 1138823) (lf 810743599364210734) (lf 1138823) (lf 1138823)) (node (lf 368683) (lf 1144052857508429900) (lf 368683) (lf 368683)) (node (lf 8707854109071898132676) (lf 936826793187606542) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2056371)) (node (node (lf 10403029131) (lf 126452897726542) (lf 10403029131) (lf 10403029131)) (node (lf 33538930286629) (lf 17047683192) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748119) (lf 84672461881366) (lf 119311441748119) (lf 119311441748119)) (lf 3195139)) (node (node (lf 10256777027746147745798) (lf 139654889250940) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416639129) (lf 124805575901216) (lf 12416639129) (lf 12416639129)) (node (lf 17114587351) (lf 96768029491236) (lf 17114587351) (lf 17114587351)) (lf 3424565)) (node (node (lf 122058542629006) (lf 9297978767246163886132) (lf 122058542629006) (lf 122058542629006)) (node (lf 918844288368394372) (lf 15235317828) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958059) (lf 990893080071340088) (lf 1958059) (lf 1958059)) (lf 3424613))) (node (node (node (lf 1155205) (lf 139649654775854) (lf 1155205) (lf 1155205)) (node (lf 26941189349391) (lf 15301640276) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644899552838074382) (lf 8191183109130111352846) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7986798647)) (node (node (lf 9961593089371192508422) (lf 138547391594580) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103915996881045) (lf 1144052860461219960) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061472918) (lf 7674701301061115166742) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260685)) (node (node (lf 3825475609) (lf 639020) (lf 3825475609) (lf 3825475609)) (node (lf 1414164371210584090) (lf 1022421580024102948) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 134705543946405) (lf 11006705700) (lf 134705543946405) (lf 134705543946405)) (lf 3522875)) (node (node (lf 29140078338083) (lf 8486529193584326639668) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035945575462789254) (lf 1859688) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7315497005) (lf 114361826410556) (lf 7315497005) (lf 7315497005)) (lf 3506539))) (node (node (node (lf 335879) (lf 139650057412660) (lf 335879) (lf 335879)) (node (lf 131403384938639) (lf 119861129461846) (lf 131403384938639) (lf 131403384938639)) (node (lf 1080978823225868432) (lf 8191345238716696985614) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 1693419988264484920)) (node (node (lf 11879456911) (lf 16107044869) (lf 11879456911) (lf 11879456911)) (node (lf 65425170161703) (lf 16845471756) (lf 65425170161703) (lf 65425170161703)) (node (lf 1794139) (lf 103364428267546) (lf 1794139) (lf 1794139)) (lf 3293463)) (node (node (lf 14698111115) (lf 139654083772460) (lf 14698111115) (lf 14698111115)) (node (lf 17114325167) (lf 16845684774) (lf 17114325167) (lf 17114325167)) (node (lf 1071983720075411622) (lf 8117504232420335550502) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490125)) (node (node (lf 56628540203047) (lf 119858981978166) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399365) (lf 936825693675978764) (lf 14027399365) (lf 14027399365)) (node (lf 16175194287) (lf 891820485338775620) (lf 16175194287) (lf 16175194287)) (lf 3449251))) (node (node (node (lf 1187973) (lf 139650191646774) (lf 1187973) (lf 1187973)) (node (lf 16174686383) (lf 8486529214475047567450) (lf 16174686383) (lf 16174686383)) (node (lf 12544182333624451366932) (lf 96766955749396) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 208915598770268)) (node (node (lf 10403111059) (lf 139653278638180) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 15234924564) (lf 1515577) (lf 1515577)) (node (lf 51133398294605) (lf 12616957984) (lf 51133398294605) (lf 51133398294605)) (lf 3309861)) (node (node (lf 120958896783500) (lf 8855401021365870575662) (lf 120958896783500) (lf 120958896783500)) (node (lf 97322144410151951708749891) (lf 1022435875286089788) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 909421) (lf 120958090969136) (lf 909421) (lf 909421)) (lf 3490135)) (node (node (lf 3288670247) (lf 1026932871938031692) (lf 3288670247) (lf 3288670247)) (node (lf 51132458688525) (lf 107761535320076) (lf 51132458688525) (lf 51132458688525)) (node (lf 132506990543024) (lf 13288407110) (lf 132506990543024) (lf 132506990543024)) (lf 100064484048940))))))
set_option maxRecDepth 524288 in
private def p24543 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d4041801b11ca2d7c01a82cf03e23bdc1a980450a823c3c2de8735105623cc10d8e2303be18fc2eb824b11391cd64728b5f006a3c3c144835303863c444728b5f1e1e070c29285bd06a600fc022821b1c461cd43fa879b0e161f9c781853d046e1a142ce85dd09fa101c213889284df077c2a940358ffa00d4420835b10bd00d62de8353008a150401a865706b221b43fb882104420a2c711852503861cd43fa879b0e161c7429d853d04660a9c155820b07a209bc398c13b0e613c4610f833b0e6a1fd478488268ffb1ff4787c353008a15043fd880d1c4616d43564f0d8c22127c3374f0b8e3a0a9c17f866c9e1316d4292879b0e3a1f9c29e82ab08f21a12783c5b50d013bde2978ef69e0b190c76f4f038e1608cc13685f8994b348465282db1a2d3c063908eff8f921c3a77ecd29190e0a8c6c44efb8386349277cc3eb1c39388e1108e229def191476c4ef5838634a2779c5db0bf11d963e487648d5b1ab439a4ef18532189a777c22106aa0cea776c04100863baa3d0c2a70f421f243904eeb86560d2c1614ee98e3a0a9a4e2c553138a0cea773c7150e7538de71b86089dcb070c59e4ee383fa2d6a761cec300e53b860398ec301653b7e2ee86949dbb0c841ac82f49db70c841ac83769db3176c2ae4ed78bbe09fc2fc4ed58642192433645418a5a18ac2a04dcd9bb6373429b8d2c9da71f243d046b38fae1acc03946f18ede06943a086f09d6b01cc75a81c49da31e7c3ef87ec9d9f051c0494ecd84a207ca765c4a1095206825d0c1ab17421332764c7810daf1f8c36b47cf8fd61f3c30446b58d6a01ca763c1a516972d2c36d46cd8fca1b32762c34512653b0e30a86b09d831bb40d64ebf947a14145044ebd8a0614045014ebb81da047a75cca310a2629aa757ca7b142613fc5234e5d83461aee72e86ba8e4b1f7c39247d18fbe1f4430447858fae1e125e0c6e90d871f8c3614ba7834a2e863c28b4b8fae1bb24e2c7ad0e751df631e84950efa1542498c7670c2b1f9435d459b926227142cd85f90bee1854021804517822d2c29b8ba096bf0d1c1a287fc8c2b039c30686150cda086475c86790c3a166c0498e5100ae15744878bc116be153c5d34931938a187430a859b0c1a3ae449885f90bee150433685430432039c02280930046086419581cc938b18542cd860d0bee0f8c3354931938a3abc5458b8906560d1449849c58c2a18343364931938a0d1c4984eb98c2a1834335814f0cd93ade35d87e50db13ad637c86b08d6b1ad408787c30da1399e0398e670f0d3ace3c287d70ed13ac61b685f88df71f5c37d490191fe24040494eaf8c2a166c30685f91d5b0db43364eab81c2024a754c14f01253a9e14182810125135e26b8e1c9d4b11ac1c383b89d3319ec27b84f50b3a3a62751c6790c96178434a477b8fbe1dea3dcc5d1088a16343dc84389d43053c10c8e9f81ce024a39fc7430e7d3a7639387ad8f921eb273ac58d1cea1cea74dc45b0fcd3a6630c869a9d2f164c2c783651c291d863f387f50ec139e62938e789d2b168431084f89d270eac2a84e918b861a2a371c7e30dc53a3e3778e8d9cce01ca397c7d70e5d1ee63dc87eb0ec51cce3cb87328fd3119c24b47bd8f7a1632352c6a50fd13a2e22285f08d5b1ab4744c7e70d013a1e3f3867e8f171fd43c545838bba1a6226bc5830cfd134e269808f09ad12fe32a812b05f912e625f861909711556293855486c70d8c34a4e85841e150a741c52f0a6607ca3dbc6ad0f6e1632389c58d04921ee43f587128f2716343f387f50f6d1aa635487928f1b1fac3c643ef87e60fbc0194e818a6214cc0194e7f88d6146c27d4e7d8fde1d763e4875c8e6f1fa43f587c48d4f119427f84e6886b195409582f68497149c39b873b0d4a1a9c38987a90f7a092c21a85548e2f18942604435886a1632355c6ab0e2d1eae3ef87aa9cf7086c13882489c3f387c2c64e79875615523bec7ad0f921df273bc58d0f2239d63e487bc9ce70884146833e9ce3118c24a4e6f8f161fd43f347158f921c52736c1f10bc607d2735c0f7023139a602a81f10bc6392a398c31300e61cc4733c7c30d6939961c083ba859b010c10781b303a10b0e16186130599398e02a821104a207c2730c13901de04340d38e5f8d9a39763f286ea9cb711ac27a4e5981a2068a72bc0fd01f6189a72ac29105ed38663298e189ca714bc2ab85a89a0f06cc0e781cd0c660b1a681c1b3039d0e1602b83849a03340468383c51a0534061e583d11a010e161c283b89c2f385c1df83d907b6107a728c0550426024a727c3db08b9393668a85eb1a151be63f286f89c97083c02a81b303e939261288e4780aa08440fb47538fc61d4a722c6790c863902721c7e70d0939062f2835f0d2938fe33b85c70c5e1a2a71ec32d065e024a71dce390d0a1f9c35687350f9a0cec2c486089c7316042c28609067638de3e887df0e7138d604384d49c671d7c2c686a90f7d058e32384cf096d05860b081630065116e3fa873488ab1154045845a9c4314942dc8e209c6314b42a04e2f8db61f5c3634e2d84da08ca715c67b07e213e2714c12b0339389e33b85cb07e21a4430884f89c4b16f41a486809c470a2c19d4e21838614f270fc7eb0f713876232850109cd386e1c083d90c560e8a70cc52f0bc607bc2b14e17870a0f0270ac64f0d35) (q (ReplayFast.packedGroup 6 0x3c427adc62d065619ba74ec63f03be09bc74e82e09eb30d243424f578a4e18fc3e84f558dea1f9a7a9c3d501b23d4674781a29e9f0d2c1b94f4d8122023426e4f1d8a4e18fc78e435f86be1a6a7a5c08709b93d263cf87389e8f118c23d4f4587e2142427c4f438b6a19fa79ac6451e693d063138f3f87060e7a79ec64b0bc21a4a79dc32b0cd93cbe79784949e6b156c2b0858f0bc639fc79a81f09e73178c2ad4f37836a0732133c0e104cd3cd60d985429e670e041dc4f318c723874797c3a50ab51fae23384c70fd53cb62f0864b0ab53cae1af8ea29e53342c793cd09085e3082792c3951e471d040394f218b8e18bc3444f1f8f8e19743cc87d89e3b1aa43044f0f8b8e3c3a3f5c3930fd53c6e35287da9e33159c32f422584ce09a411281f49c3b119c2638e1d1e2f12543bd878e9e2b080c3594d0d83863c2a38dcd151a1a196c67b42798d621c6c13c4f138ace1f7e2db87de8fd713fc3f586a68faf1f5c7094f119cde1a123c6c5bd0d09135e3c686a509ad3c3e3178e309e1b172c3444f058c861a4a781c34f0d1909ee13e827b01251a661af85e50d313bae29c8ee188f63b7e3bb87a29dbb16ec33f4ed98c9a389a766ce6f0d053aee2e5868a9d2714342e5868e9cf7119c28183e909cd39ce3b2843c9c2f08540ea4e0d8c5219b2683c4650feb0fac27347eb88f61dcc3c747e588d613ca3f1c34f0d151f7e1c985388fbb140426b47d79b46196c70647d587020ef23e9c4c70cb91a9e1f486a680eb1cd403a424b8bb2092a3e6c0371dc11ee61f387b88efb149c3be47c98086341a3e3c63d1d251f0e02b8e168f83186478643638cf20d8a3dfc04b1d751ef602a8ecc8f67174c73d47a786aa39ca29cc5250a71043601c810c8aa3149c2a841c78076071a0e4c03b0391071601d81c4872f00f41cb4395807a0e521ccc03d073102be01b80ae816300dc05840b3806e02ca090c04b0241047e025811e8247012c091411d80960472088c039022102f602480bc817f012405f41e3809a078a0f2c04d03c9078602681e0822700e4089439b807a0e6a0f3c04d03cd043e01c810e875f013c1d743b1809e0ec21d6c04f07590ece02783b28aa7149c2a9479d8fd61e7237ac7f50de91ade3fa86b68f331fd43d340158f8600523a6c7c30e991c1e3e187068dfb1f0c37e46bf8f861afa364c7c30d911dae3e1876a8eaf1f0c3ab46a18fae1a823aac7d70f651d2e3eb874a8e0b1f5c38246db8fae1b6a367c7d70d9d1d0e3eb87548e531d0c39447118e861c421bfc79906fd1dfe3cc877e8eef1e643bb475f8f321d7a3ddc7c90f791ed63e487c68f3f1f7c3ee471f8fbe1c7a3b9c7df0ee51d463ef879e8e831d043a847898e821e223b7c7410edd1d663a087588f2f1e5c3da471b8f2e1c6a384c7970e111bfe3cb86fe8d3f1f9434f47498fca1d2234ec7e30d391e563f187948e031f8c38046098faa18223a2c7d30c111bd63e686088b1b1f042c646f38f7e163235cc7bb0b190dfe3a2837e83631bd40d846b78de606c2039c6b900e51ac635b80728d5f1ac403946a38d5e01ca00ac6a300291a8635080148d3f1a7c00a453b8a4a14ea29ec5250a793a9633c8f049d2b19e476f4e918a5e3b622cdc6770b353a1602b8ea48b0719e42c14e838cee3a42734c20f1cd139b602a8e6c9cff14b47424e6b808239aa732c0571cc9396e33d8e7e9c8319ec72d4d03841e340a713c6791c8107c602a81f083e701540f941f580aa07d20fcc05503f10ef602b83bc8783015c1e043bb80ae0eea1dcc05707710efe02b83be8d2f19e434b46958cf21a5234cc6790d311a4e33c86928d3719e434d4e158cf238520fbc05503ed073e02181ce89ef19ec27b44f58cf613d227dc67b09f513ce33d84f289f319ec27c45078a0e389a346c6770d19031602880c48ac714bc2b1412d80a604b205cc03f0171046602081188a8714b42a145478a5a151a2b0c52f0ac1157e297855e8abb14bc2ae455b8a5e156a0e6c0430399075602181d483a3010c0e841d38086074a1d0c04507410e7e022839e874701141d145458a5a15122a4c52d0a911a4633b86908d1f19dc347468b8cee1a2a344c6770d1138b62e085409c3719ec74a4cf580aa3a0a116c0451c3508a6116822917cd33ae1d58dfe8d3b1a7400a4c7586960de24e2cd831afa196c6b448e58c4e0414055c5a30b4202ac740489d830605f404f80b890a7183c30b866a909f18ac33543258b72070c1194323864a0c8a33ace0f1a6e14dc6f546738ce6182c33a43238646024a422cceb18ea0a8c67a481f80a6015417e47fd86822d7c19582c2806b3b5c01a435786ae0dda01ac04100863bac01a47f786aa21f239ac7ff06aa1fea137c5270bae18fc1374075901e1ffc3fd85270bae18fc0ef8221138900d62cd80351e0a01d442f470f8c923b7203ac59b006a3c14022854111fe166c01a80751e0a1c3c41e83550e691c3e2cd88e516be00d403a81c30fee2084190821f0e1d1fde0e188e50b7a166c7828b5f04360a2c43e83210fee149438687110fbe1d0c3cf871f0fe614f4155868508f22302387c5bd0d021fbc3e4870f0fef38b41bb47358086070c69640759e0a206a01ac8e516be01142a080750036020c1a98035059e07c477b8735103e213c42985b504420a3419d81df0c7e175c12588448e6b) (ReplayFast.packedGroup 6 0x1660268c33009e315c02f805905d6310c02e862d0c66040462e82c107b20442160c6330c5a013c62b85590223314c632865b0e9a22ec614847705823052080c149095201861ee84d880bb0134619805905d6310c02f804f18ae39ac60a805d18ba052425483dd09b208b43158c53059a0404632405d9cd630540268c3300b20bac621805f009e315c030847718a60f6402e4061809a30cc42482a318520b343158c650cb622ea02ece6b182a017c0278c57045a0e04030405980be013c62b8059095231742ab8851182a0174629822d0702156431980618af6319202ec851182a013c62b805909523174242804d186611dc02e83990a6a0b34614853718c9017623b8485000e0174030829b02221b543c484ca90a3155c0278c5700b212a462e805f1cd60b0415e862d0c6630a4621855918a631943a6c65b0a6e23ea2acc3810745155e0278c5700b212a462e848500be013461983b507b2392c6328c53185214dc1cc8477182a39ac31988d68733002402e806109960e6415dc74d0f0d016602f804d1866013c62b805918ca156462e82bb011e02441ec812d18a600b407f80f703ea306c60a855708ee22ec32d8c431fa20a6c7308c208577156462e804f18ae319415d812d028a051c60a8c430ce6196c45d84771e66314a15dc05f009e315c01780f7077a30542ab857b0c660e8c6298477117622dc32d853718860aec614457b80be01346198fd11886196c45d885908ee0a8c6298c290a7e0e8a2abc04f18ae013461985570c1618b4116862b202a314c61484770a6e22da2acc04f18ae01346198c6500be05241ee812d09b203dc316822d0cd218ac60a8c5318860b34080cc29054614dc428405f809a30cc0278c5715d62ba402f814909520f7426c857b025a00bc0808559077915ee17882eb0cd9017e02f8c2085db12bc25a862680bf0134619804f18ae2bac574805f095e12d431382ed037215ec0fa81f90422084c5d0c35d06ed15ee0278c5715d22bac25a84af0c4e121462e804d1866001c02d805d203231942bd865b18863f4414d82af182a231e0d586eb0d9a04322bdc05b00ba01845d0405f98ba0134619804f18ae016c02e805f118e152c2ac901918ca15ec16782eb1886196c80ec3130eab1cbc760457b95d22bac080804d1866013c62b805b00ba018402f901d1886196c45d812d011e051460a81ab08ee1bb46298755070215ec29a83a2a03b051c7e8812d052a040c31348c798ba0134619804f18ae2bac57487d518a640748108e4b1852151c6328537116e231c26388faa0430bc41768627203f0e1c1e0501da03e40740a38672a03f0bc4175866ea03b04b401686732037084c0fa50198ab219aa735c1451cd5405e0d981cc9a83091c6a045618422158280ac2cd0ab9404e07180e7084540462fa85f30b513fe61c98ff89e230fc42794e7b805a07422ffce7b0a063c422fec5ff0b1e17f2807c5270f8d40363148e82a01739bc27550098cfe39bc3fa5007805a07c2802c5190d353c7e2e885270ad63c7a801c7990fcd1d8623584b68e331d8433f427781a609dc05786150e314006328855a9fff176c2fb4ffd8f761d127fdced30f213fe629c840b1fef1d7c3d14ff585121bd27f9c6790c9e3fc614886269fdf087c19d4fed836607c27f5c61b05891e763ce87c49fcf15bc29d8fe70cbd3fa62b785389fcf1e743ed47cb8e221f2a7f2c295022a0b1a7f1c6190ce13f8608d8e549fbf0d143404fdd9286252428089549fb7091c0f04fd98196068a7ebc12d0203040c08086268853163c2ce8422884310a42ca84208de30364378844a8da7043418687330da53ef61e2837d021e3ef41ca4fd58a9e078a7e9c0d91d813f460a3821305d60cc27e7c2b902313f363ac86e09f97178434d4741872a1d043604fc99aee10dc61e4fc781ce117a7e2c41908bd3f0e072845c9f83047400881e09f7f163c2ce84249f7b1d0436a4e138bd6384a7ddc091011211727dcc565072d3ede1e586b28e2f19540958717097d194e32985e303de157237fc6310d210bee208841b0b510bce17d861b05e50c4609e80ed09220482035c1af00d201ac38487330dfe0794188856703913ed63d687449f3b03747ce4fb381da043a7d8c1b503a13ebe2548f329f5b03bc0874fab8db21b340874fa9801602c27d3c0ed021e1b2c36b87be8def1c0437b4fa585b606bc0f24fa1812e3e82362c6150d893e2e0868f8b023d3e8e1c0839e9f4302fc362861501610be6311861705f13e7e10a81d09f3b027405c4e378a0229d2711ce371c45277631d863913b93e6e37a87d89f3303d408e4f97819a032c6784f95813602fa3cbc0d9019e30723b6c7970ed93e4e23a810e9f2316f434047d587b21f527c7c1af03893e360868f8b8d9a1b627c4c2071d193e1e2db8f6e9f0b0fa42074f83936e2a1c0e189509ee719247b942e385120b8a7b9c62d1ee53e060e1853a9eff0d147114f7d86420dca7bdc2ff05ed0d8e32785e506c53de631b87d09eef18c41a6868a9eeb0a5c0f94f73863619ba7b8c6330c4d25662da85bd12b113a623284e89edf0e4c29e4f6d8d4a1a1221fc3eb0bb210fa7b5c6331c613cd63158f349ed3161c2734f598b7a3d627b3c5bb141d3d96321869686bf17941af4f638b7a19fa7b0c6471eb53d7e3218f5a9ebb131c24b4f118b76))) (q (ReplayFast.packedGroup 6 0x443623284eaa217014c02881a087130e242374e7f9cfe07ca884c4650f9d441e32085270756155430482dd220b1dfc24d472784420a340ef871585c2092438a87269fd7182c7f551038bc61572880c5b50a7543fe2e18e950c161a2a87ec56704dd43ee2b790eca1f31a3c34690f78b1e182c34a50f582ba13ea879c7110fe543c67ef8e9b1efd43be1ae83749fdf0a2c1a18fee8dcf00543738156949715bc52550ed860a18ec32f45558a4e155215dc3cf05751d9e06a87669e4b0f1479242bd82960af2002c04f0009397e09c8e5e8da704ec3694e1d8c7238723dcc5b10f71433e0a190cea0d703d483550eb82660692874c13f1fb13e8e1ef8fa29cc300e473047c9841e1f22868c14921a1044e09d8112a18b0f7c8624239827608e2825c0cf2095413e067904e9d7f0f4475f4f718a5a3dc2823c137208d40b60fe902c9dd704cc775503581be40d27d0c0c91f413f561018fd489af140426b4f198c6e3c620d8c52b03611ade29586b686ff14a41bf47c78baa1f1a86dc64b21b5434e0a490d28dff0d4437f42ad842e0ab27c7c1fd1f1d3fa62d68fe89f9f052c7e7500f8baa403a873c215039d3e5e0678f968f2f036c3cb49598b5e25623dfc1310f7d1ef610887bc9fdb083c7f6405980920162811c0dd204542f61f088489f97192c7e5459b8b26166a734c1b31cd139961ec8e649a07010c6814295852a42f2872c50b0371438e1f8850909ed43868708a3f128616f42d98a47148618bc86f50e18b72250a86fc34f1d0543763158ed4a1b7147c7e54ea984323aa286cc3a121af00ac05c50d5842a0732869c4ab02591c8e3e7872305c14346175849f025942561cf909507451ec63a487b0a19f196c18950cd8122022c0e780290171432e048808f03e200b40964f93809604dc3594f6b839a3dac0e741c7840614dc0d781c68a8718ac2a1400381de04f47c940018002000c0ab41138546044a864c615212d431e1fc8456a18b01140728415012600941d050c38c8e130284dc0e5213543061fc9074a17f105483a50bd852600ca85dc0e108ad0aee15d8394a173193474a46ff8a1a1bfa7a3c5051e8d42de1f3840a9fc718447f147c18972191c3e084b6a16b14c429786210c2e12dc2cfc3db077509a6005811c84c709a42cf8262a167149c2e787b6a163147c51141b98b8e06e2857c46b0a3213ca856c3171ca942ae30982f69e3f18f42638f1ea15316bc7ef50a7875642962b3877ca1470f8420f47e58a361f92850c51d0d2d416e1e6837d085a416a7d9c1311f651d9e3a0842d0ecd427e74687870999427630a905ca137105405c5099880a425e04b80c9016142562e48542a1270df48365091885a41b2847c1af03c1423601e83cd1d19422e0108019029a0f8c0494e5d9cba02c2844c3dd0125412e04d904aa10f00dc06c8fad82663eb2842c6670cd2395a841c3f920b942060278f50a0ff1d4c1d9507b805e41ea83ec3f9073d3b0e04c80d51d8641ba83dc4a9077141e67e683b085770aec265507787b60ee27b8c2911ee141d61c083d9073d41ce20a8456a0e30f8426a506f81aa100c058505d813202c282bc13920b91d9e3b487670e86185482b906d878e0eb2835c13320d33b1c08f50678e661b7a832c097019202fa831c5c10bf1417e366905ea0c30f741dc505f8dd606b282ec0ed1cbd416e24983aca0b3193c34b5057801e02c27dbc04f1f6d0a660da8298a0ab005c00f80928e830f1c216844a8027004c00584070e8202c2829c40701613eb60258f508aab1f3c3d485549e4b013c1be8f24855b0ab40e842bd82320abc15e8626814704e47d640a18142028c2d4505187c6052425284d4a09f10cc05f504d848e02f280bc20f202d412e21780be8d6b00e435a4ebf86fa153c1d74eafa0963afc757504b9d7a3aba824c24f04ae16a2823c491023d16160728411014602e211cc0ef05460432118c2310b0a08e2822c6b120871ccc1865041807604dc02583d71f1140fe09980f51d8e047281ec3bf0782022c01580c49c6b022c71a503b83fa06bc0e44fa782623e9a002c7571d1a00141d6503981ae3d4281bc5c5084d397e0d28e5f021d3cce1ec8f32a06b094c0f98029018940ce1ef8413073d40c604d80bca05f1244589502780a6015417c4b2f82b63a02578caf116762db41528af295cf032c5734aef95de04f45974bab8c1e1a2a525c56b14952e76150813b0219270e09880ed023926fe4df89c30ad627025cdcb9b173a0f345d54ee3a04e3b8c5a3502d854a3e3a57ec14102722bf2815c0d1205302640574f9f8a5a14cc7cf4af5829a1372578d02915ea0a7c578502985420a8c59e5027840e080c59b4b9b87aa0f445cd4eb5835e3ad256ac0d101b22b52812c2b90731408e04e80c48e9b0f743a65021829e0f7426e50198dba047a80ac7bb0e760cf252bca4f0aca295a7e2c11f1d92132a775c0d10132397405743998a5a14cc1cc4e67976a2a142b78a8e976b159c2b58a8691f7116c38e48d78266047a45dc04f00962c3a45bcbbf176a196c5ba48598b6e0e4c7754851973e11dc5da48498a5a14c41d1474d8a5e14c425083bc8dab1854057457b87be039420a845e8ab303947e2455781ca115a1ccc21703a10b06073845c837318bc34840598096016460c41119cce132a02fc1b9053101760a484a90259) (q (ReplayFast.packedGroup 6 0x193c25f83ef03d616bc0eb8389052e0a2c4d789a70a2626b214bc29708ca140433f87ed0fce3de43c584b887130fbc2d7838883d70fbc0f585af0a0219fc3f787e70f5a1e2c89e84b98972298a26bca77145629941f58f30897f2a645178a691e3e2a4a1c4c38905fe11bc3ed86a509ae3f7c4d744b9a2a228a2237d119225e298a1f7c9b7051609f21c4c2f505e60a1c08d827d0b5e0a5c232850109ae19fc3bc87ed1ef23d7453142979292297c53a83471f223bc43f6427d94ee11944a88a8f068e3e447bc87ec844f193c32b8227097e147c09586250e2e45bc17942279db2193c32b822705d60c7c28f90db22d6022c25c42279db242dc28f90db02560a5c8b5808903e507be108903483d725248be89af2006389208ad17f0229072e1088284822b0c5c148834b0c9e0d6c17a90ad22f60dbc10881eb050a038c08a85ab1d2e14440c4817f09fa143c2e481cb14f6255454c8a2f15162634534821f0ba60fac29287e90d71072e288864f0cfe1fb43f3878b1ca904561a5831706b60a4432782f50f9242b41b7821122f607ac14280e3011604540e581ef1f963cb40c48f33070a05fc809850e83df0d2c18b835b0522193c17a87c9215a0dbc108917b03d60a1407180df01ce022c32b81f300620e8c0f78e15033e173421481691d5e45e48ad91592302088453d8a990eb628d20f7c11b0a2206242a9817f09fa07bc53d8955153228bc4c68a691526119410f85b30ba644120f7c9590cfd072e148881f0c9e19e43198f71058a0e2423781cb005639fc11385e10b5107ae1a5831706b60a4432782f50f9242b41b7881f022a01048bd867906be17940f781eb049a09f4288818907de16a42d58d031c32154c78cc6810cfe0d1c7ee45538fde1fb43d6877b0aa5340e32786790b923dc4287846f21ae05fa40fc60f0a5a340c16243ef8522193c40f867907de0e248bc8f711e3146064ac83471fba25244a8893f129a249c33f85d307d614941108792a2ff0a4418b90b6a2fb29dc89e8a74a2f7193c1ad8e949427284c5178445153145e65038a0f13fa3c7c50651778a0a3b728b8c15d1c81456e32b84d31b8236c4263839314c145664bd898d0a0a3b748ac898d130a3b742dd91710fd9390628d8e40a14b0ac431344f389e605bc27d4f199c32141476e87ef0fda1eb43bd879f0aa60bfc88c8f1914c5154e17b82f50236075c8ad8a2314c6154c5304e1994d228bc5498a8b08c6131c70c85d5214945d60218041059545ce2f290058c9a40128b8c2ff07261d443b98f6f0fbe06ec32d82c3020e120a8b7d02109753c6678c8a60a2db28544ab85bf14fa263c8b68653152945b623283e90a4e18dc7fe85d51461395672a915c9c17325c70584771bd9154e31b85d50ace154a8b5c1a1033a02940624ecd94fa3b3451851699b8636d423b8c86a2cf0f8426e44b989ba12ec25c846d0775459632685190d2d458e32783652141458628f8696a2bf1e2c8ae4ecd9df214047664e5588c618e472a515d8a22297c77c90b09cab1e7c3bd84c71ca93f8628e815d21c5395688c82ff1fc2125a3f4c79f0ef6131c31c87e89c330e941d58e1915251fa63f491190236395270ac3651c29395617f8e54a26f03b40989136a16f0d9421a4ff58c763fd27cdc6391dc33e6c3024e339c6642da2a4c04500861522718c3931dc21e72301c7730f3e19843018e30a2b7118c7ae51598fda1e7c88c51578a4e17541f587ba9ef3149c7bc4e319c6211ea747c1a5009a3a3a8aac5a10c4d427e1eb909e852b0a543134ef188c63bc28a9c11b03ae0bf28a8c5131df107b60f69102a29f14dc1cb44e98a0213a2886c501221945361ea86b2a2970e4c85b4e31871638c28a4c6450ab517a61c985e8a28f17643dd514582ba3a62895c78b0b5e140489583eb067242ca8a1c6fb0d7a40a22b1c05500ae158a383c1e10e0e1b728a0c09103e544ae232912aa27f06cc0f9513d8b9e15ac31b85528ec319343b0513b817e44e65e081a49cbb02640688e5ca26f3e3408e513581de0432899c0ef118f04e446351318ed21d2c1cb512f8ad618dc32f511f8b921512882c63d0a4e0fac28983ab220a1bca778c527225d3b7e01780311de11f4e76f853c8eb716c41f484650a4a0e4c2058e770f6e1dd40a8875b0bd312043e98107015a05e2205c3930a4a0fa427f85b11da61d743dd87df0bd2102a7fbc7ad201d3fa67fb87d29fcf149c2ea87ba8f931f241614f858baa1eda3e9c4ff1f09162e2c5833c8ccb3fa423986648f3b0e4c7f4418189fe060237fc5cb0dfd181631c87d28a7716cc0e1856f1fce14ec30287a0881f17442b785ad072611147f4879d0bd906062d6846507d20e4c88f8fe902a21e8c3af8777081e12040568107030144be31e87d0a25b149c31b91088abb1784325855ca24b03e408c4fd387c20e7a553c4ff224929be3598fd2946b2a9c5378a34a2570fac2754e7789fe0fa473b4f5d8c723d72894c0e3017139de73b9124a24f16fc3dd4e8b8ba23a2a892c46522493f9e2d68fe6a24b0fa4275511f89fe447a891c58f0b3a107a890c3e10745447e2d6856f08ca0e4c1f485391ff613aa88ec6450ab9446e0c180e311391dbe039876f0895446631c84c70cc1445e0a68118a22b015c1db8032a227084c0f94a6f955e3c7c53751118aca2ae2887c56b1551) (ReplayFast.packedGroup 6 0x175488344c9822a13244f645a7844e24da264c65703d2134c31d828d154229ac23184c717661f443f6847f844e255a0f4c11503d227ac1aa8aa11db226320f4d16503d10ede1aa8989130e16bc33f87ef0fda1eb43cf860283d304544f681e90cae0d5454d898f08fe16bc33f87ef0fda1eb43cf83b70c062a521dbc51b11e223b432885e320020edc0f681610992440c129819e83d304544f6835503d2263a264c51b02ba06741ba83771cb60d2c2d38fd104c907a647688f103d22a54293851b08d6132450a8a3122ee17543f7858b12ad07a62ef827f0a3640041da815d033a396c0cf81270b4e030404981e904c9180e89782d5227918062b58434892b125430044bb828e04b224ac4bb092a2a8225dc4950c0617344ab44958c06045475191650caa12ec4f58a9314d2277423187cf0ef21ea424a8a990ad61f1c51744bb897618143bfc51d0b0512ee32b916509a6045425d47758a1245c23b0c2210fd118162e686050ec11dc62ce90f48ec325442d7867f0fde1fb43d687710ec2253a3b8c56b1de209bc4a29173124d181630287618a3a3f2a302c4fd103e141428ccfe122f112ee25d89d889731fbc3f687ad0f3e18144f28fcb0bc2192c28c84b913b1181608a856b0b9e18142a8865d13b20e9426185190ec11a46232863b1d462a4c89687790f521f6c24a8a990ad644f4137898d1c4e1a64326851114d2131c7ae82db0cc512567518a930c7642e42c18a690a22131c24a83ab145d195632b84d30a4e2e442638a628c133a8c31d8a7714ea42e42c1852714be144423184c70c121dfc24a83ab144918063008aa10c021954332c64d22c1195632b8a6909a612ea300c6030b9a255c30185cd172e195431d894908ca140430487d10d521fb43ee85110b06180232ac603022a27ac2e689368c070a3408a828b13360d2c4f58daf068e24da300c4650b9a25442d7867f0fda1f9c7bc878b0b96253a2e6c21f068e089c74d833a8b9711947e585e10c9614441c487f52161162e10f857787ce449a23fc4fd22e10b463cf8ef105a2446221ac4631f350fbe14582aa86df0bfc1bb43378516087c0e1833d11f60aaa0dcc359086906061a78e3e822b04541a785cd06b21df454d81810a1605742c581b90a0e05f45358a8d142a041c23184c70f3a0e4c3d1877708fd06062e6811506b21df454d834f0cae29f42328337137a0a2c0c084d314d6131c31c830b151a18bc2e381b906de13f4286898f142a08842e983e90b623ff45be8b91066a2a9c58d878f02d2180c1508afa861718e44ac41818b9a29f419b89bd022a0d643be8a9b025606042868a150b620dbc4c782210ba60fbc0a88aa71cee1e443c786010f6a1e7c1858a9b0ba628542d888eb11de28c422a84451d162cac2f682730aee40e21f7c3e90332067405d85110d4e28c43c884451ce50dbe2e685810b9a04542868a7d066e26f4145823b22d906062e6811506b21df454d834f03722a341b7818114290dbe2e6811506b21df454d834f03722a342d6856f0a4a04ac32a86570b02172c34886110c2610d417f83ef0a2228c42e883eb0de61ae435487510f3e1994683433788ca173408a83590efa2a6c1a786570dfe0a4418b8631142a10d416382c506de13fc2d884d314d6041c0dd826d12ae131c31c847d043e1dd43b887771dfe1e2c1198aa7066a0cdc5c886088efb0d3c2e1868f1c7e3ddc1b9850d12ae2a344de82ff142a16e40e1834305161e847b7468f8b861a3a3adc45b0f35173608a834f0c9e0d6c8bd83630d2a1a5c7518e3f21f2173428884fd0a1614348b0877d08ca288c51a82210eb6131c68187eb0b621a9c5428a270f22149c3e44d0393fa282c8538a0c8eb729843ad8a06946b26144b587eb12f5288e5438a0f0fd629923beca7714ea289452f83ab0ad6118c263877c934f14748a249598a4a15bc770481fa00a167485747e98bb20f9c3db47e583863c223e4c3eb228d0c2613f8262822b0c2408a8aa08e2f0d0c4aa46839696048a2c4c3590b510c261ac83088993142478844bf8a2213ea25dc4c71ba90c2e264830b0cc1057e0af83f709f50c2608a84bf14d618e426384630cae134c25d88eb11de16a44de834505161a0c3f787ed1dfe1dcc3cf87d108fa11ec88c86050b120c2225fc4bf0b17146c0ae8e288aa7149c7c244bb822a12fc27e8505142a0fc42a98a6b0b5226f40ae90e309f21444312861909761fb471289568977118c3bd879f1eba12ec88c4581843e255a2a9c4bf022a141450a83f109fa1f9225fc359097e154c38b84650cae134c08a88ef11d629ac26386390b5226f42c5834505161a0c71d87ef0fda0ce477f87730f3e1f4423e847b22321814184c581165a04ec15183d10612255c81c82328e2f045453e44bf822a12fa2d4c34b062e0dca2a9c3590caa04542a9812b215a06740a885a90e2e162e4de834505161a0c3f3878b08b6162c8864717935e0d1414586830fce116c19e821f129116a628089af068a0a2c38b85a90fcd1c5e7128fdc8b53116c19e821f1fb9154e32a81150a2204ac85689bd068a3b3225fc50114f912ee08d8f7a897314441c443ef8976408426043898c72131c231877b1e5d04568b18114852f288c4a28a630ba2087c31b856b216617b42158550844f0d1c7c841eb8756387208ac11506b6089c751835b22f6)))) (q (q (ReplayFast.packedGroup 6 0x18cc11085a9149e1c94540850108ca0a343058ab106c23a545198aab0bb20fac2d78ffd2012149c2888fcb15491c963198b1b0c5a2ac43198b1b0c5a182c3928b2b13211c963168b1b0c6616a4308860b06aa08841b0851d0efe28cc34d8fcb1556167455285af09f618fc0ef81510e492cb63058608965714741af4b1b822a18cc51f4aaf8a26402252dc755061917962f2869494af16bc89e90030cfd29461f182c093e30c5c0dc45a98c6618b43188aaf14a216a41ac89f08b5318cc3168631155e29442d489f185a227c252ac2d113e525ce2e885d312e529365268a5b0ace2952525ca4b14ad2bee1ee83bc94f73a843364a63885e332a530c3611d49297e1b08f64863f0d9482c424d824a0c7c17b41b7842206dc12681f0946b07f475a4a238db61c147e04a0d812e02f24f2d0850231277e314868893bb19a424f862688ef35f463f84771ae527063ef83931fd111f67ac8349038611f43f649b588ce144c3fa4959a2023b447a145ff8a2617fa301c5110c05198e244866292ab0f448a7494f841a433a4a2c5b91f01040e08190d0855b06d415649278b8a17e247dc567155923ae8b580df03410a5e14682970bc5239e09680270189207e096802701fe03140cf477f86c21dfa3f5c3e308ad1f761f5821f1ff91f6e1a189628f8f08541bc47a186c2160a3cec51d0a1d1e662b5856713811e3e1b086948efb0d8475145c782ba3d12286c50d03d50d36318834d0d1915262e385488e4b092c3d3472386c2459237fc47319151a460458f4a8d1f0f9c719465586aa259a304c3611d2918161b090da8c0319341b091608bc70a3477745cb81da3e2a2d3c22106750e861c083a08b0f03447a84581826e3f122bfc59d084d156e23e873889cb181c272852b843e16cc3dd44bf88c212fa28cc3d70d65141e1ae826489db15ac80744d786ba0672264c3791cc60dca263c0f9222d12e62ed855e876b19442ed83b50ab5126617f8378892f09fc877415b833606741ae90228187056c061819e82530564094819c851f14ac14786f4892b05740be4181828a04b208ac11505a206041b089ec85c70c14171447f84420e22237c5e320010ce60108338881f1ba40d3438986763a6c34242e18bb6418a168c18106c20b4420782e115420d3c53e83891c7e2a3219fc34f1d250b8620782d10c7606041a9828d15420d3c2e18e830d1e38fc7bb860b0a1a29f454689bd142a119429283051fea1c8c3cd81d71e263a4454a42d188de0b440c0836105c10b460c0836108de0b4455042e183020d4c54d8aa114620b8419f8a8c88fb1c7c153446f83020d84207c18106a6255c14685cc876f16bc33f433980f20462185c087050907a62928f551e8506a60298051033106060c08115035227b418589df08ca19944ec84c703d2279c1a7840f21f238fc4e884fd1c62278a185c181022a06a44f6827d869e0ce20c0c1a9030209f2170c34f21c909f6146863b03d2195c13e83b709a60b845468a8714c23a8c2638a85176a44b46e987a90fb60c2c89e42e1876e09f4232828d0c7607a40d4852522121bd43d487db0f360e2475182e1081f0d3c28690f885c3195c269863b05c215bc3ce8a07141a131c89e830b1ba50e26232828d0c76149437a879b22121f6c1c443b7876e199454643b784fa1194146863b0a4a1bd43cd91090fb607a40d4866507132a6c3ce8a150dfe43ec4de430b85aa198a13ec28d0c7607a40d4834f07120c2c53e8a731d4643e42928a750a1a28243ce879b0f321bd487e827d1db2260a185c1a9069e0a3428590f9151a45c4535846306150cfe1a7828d081e285437f85070b0226f40a8833f1e9243ea1c4c34f153629dc19cc50b21f10b865438a0f1e262a3a0f4c1a903d21df40d442d18a1607aa14bc1df0e721c94170427d88ca118c52f41eb869e1a3a0f4c34f21fd06a608a849503d20a5c0d489eb13be14040f589e70b5e19fc3f687e70f16172c4f2912b13a907ae08a89df0b063a8c85c851113ca27644ea83eb03d506a624a8297051a0d5424b827d131a2a6476c8a6909320a5c76c8a69098e195c26985e503d229ec23288e311ce3f2c3258511071228bc3c783eb0ba213b40a98155067225542d986b90a5214ac5968015035109f624a8497052e07a425c83b71db20edc146827d0fda11bc3b9877b0f3e0b4423184c708fe446471b847d0a220bfc182810706be26d4305861b06960b1a13ecf190b5e09f21dbc355130614041db44b9a1b63f2c2f0864b0a22135c2d78f190fda1f9c1c4915e892f0d54146863b052e07a42f385830c123a8c85c851108ca1a442808497099212e413f89870c0625c2264c7ed0fce1f443c58f6889730dd41a0878d0d0a253c49f857f220d125e5318f1d22b911fe31d84c722320b5c24b4297822a27b40f4863b051a2a8453e88eb11de119423f87ed0fce1f443c585870a5214ac886815302aa005459981a98dde069e0d38069035107a608a81e909920a5c4f589d90c721dfc4f385a7022a12e214bc4c903d20a343bf8297153229a428e8fcb09332a4c293860088df1fb43cf87ef0f5a298c532913d05aa11ba14bc28d0efe14747e586050fda1dec31d865709a605747f08519033a11542dd811b052e118c26382d109323d743e88a29085a2ea214bc7ef0f6a1eb43f3829714c918168bb85188c07) (q (ReplayFast.packedGroup 6 0x2cc2558ce3b177d297629785332035295652a8ab094a714b42978a5d14a538ee5ae854f174938c6296852f1c6138ce5df8b9f0a6e2d225fdcaad17f6272a4fdc9fb068a26824b1c52d12c6273a5f9c24116d10c5e5f983170c1e437a4b0c711046d1d6e4a2875b1fdd2186681886092b714b4297896112b50c5e7198bf3062e24762cc85911d610c5e719891d0a5a2e0c18b8399168e38765bc8e1d139d2de61a38ec4862f0c5c7194aab95a22de42018b7a90a3214457f465f9556197a71bc20504122ce255fc52f0a662afa719cbf30c2e188c297853306b20bd41bb8abf850209fc0f9491d8c1e3b5448e49cd8a5e14c425483bc923b16642c88bf30bf214b44e68ab111fe24745f98e37116d273648e8e33157e2fcc30b86230a5a14bc299860f050209fc0e78cf512c20bd41b482c5068e3b944e64e3785f2052481385990b223a9c1f185f69c531644714496192c2159c4ae491d923a38ce2c88bf31c5316642fc491d85fe2afc296852f04da38a418b836d139a24744ad8349170d24767198567123a2572719c961123b0d24681490f921e159c48e4a5d94b2159c52e4abf8c1e14b4559852f1572159c76a8abe85f3185c311852f0a660bdc3de82f89c63444455949639c3a258c1a18b3c975716445d54e1d9566070c4b14dfd8a5a14bc70e46d385461b4a05ac5a10b2202d25f9cbf31bfa38a63078ed49bf314cc2988df89c3b271c2b289c89c370a2c1a282a69c330a2c37a4e1596922da41158adc9bfb2efc6eac52f1ba937e60b08e1a9bab37542b78565156d3756296852f221e2ac26e9c5eb16d1341e296853321cd340e145821f03860c9478082a697e714b4556852f156a2fcc190831703d60e644e58567168e2fee0e1895e97e714b4556852f156a185c307866d03d62fae2b38bbe8d231a445dac3e308b92aee55d81ea939b27344e3856713912ece0688ba98272068a54fc3e31d552a766768be1045633ca54bc11503d52a466bd8d3504563012544ce0118be10bc6fc4a7998b610dc6fa4a679c0a37f42178c62949f191c26e4a4580f201f426a45e18bc2192c2b14a358c523c32519c3dd20f60172516cbeb17f62fcc173821303e1228645188a1006528460ae8e5a93e310142198fa093d3015c84449b98bae09224c5c2190509254e2818edc849b1864312835904991d7e1ed83bc8e470a2c1c445e98c7a28d214ac1b90cf616841fb82948b9b19ec8aa84fa83d72a7c0f58a790a3a458c34c8f3d13d228b44c58a91051a176431f81df0b9a1c8c53345cd875615542318a44867718fc14b41eb86761ddc3af86a90b9a2a7452281eb069e0cfc71f8a1115122a9c2db85e883d7254c54b85cd153a13f40f54953948a173454e833b0eee1d7c35489530b660d3c19f8e3f14222a2427f8aa70bd305442f4479388ca1f4205ac0b5084d1ab629285b50f263c1a2e6ca4f12a6173454b8a9f0b7a0d1c10f86ad152226e48598e428d5b0cec354860514651776356833c8b9b2a7c8bd89e9051a173454f917b13d217742de834706a61a5475190b90c6a2a44533852708ce27c2519ca67136a28b2379c7611d0d0cee19d8a9d14661bca58dcea303e51bce4a9833b153a1fc47c8433b953e0cec54b87a3069e0cfc71f8a11148a2a242d887df0a4a1594548864b1c4e2c6c4c582210ba61bca595c5af0d012c6e1f38a2c86770cec58d8a110b8a3b5a58dc33b145a2cac4a9821f04fe16fc1f38b1b0de62a2429382e115212cae2ea8a9f1e562a4219dc73d13162cac4f4828d06aa0cea596c64b0c112cae8bd8a9e86770cec4a94b1b8a4a16dc1f386f284930d542f181df1dce0922552cfef0e7e1fcc712455b85163dfc1a2855a946b175473c49b987d628b219dc21f1fde0cec4dc8341068e06e47418a9c93e30a3437a8e888c6306e40218041059118b614889f083732a940dc4539809a28d2295c3910aea14e20dcc52b0372290a295cb2d163506e63168a3d0c6206e451085d10a5518b63168b1b0c162caa295c3eb0a56250a316c6310c5a06e42b785b5144217445d487ef0f6a17bc4ba827112852ea631881b91e0e2e5e1a38942972303947274b7d883e05dc2114b338bee17e40738456963718b455dc11514912abe6b985371a3d2aae78d8680954b04543164a838a023d0a540c23701a608ca536d0430dbd18c63188a468c6705b420f462d8c6618b454f449ba2a6126a319cb2d0c65293e2808a44890311941c984ff090128e607681311f190dc618b837094670d1c4a9452b8a4a0d1c29587ef1e0d2646232850120111dc629285010f921fbc7a146338c5a18c454e862d0c661dc4522862d14f2264454b49ef9fee1e424c8c62d145a14040dc8f430fde11942da85250c5a182c1f585d120121eec288835f0442262a2f4c4650bd11dc6316863315062aec52e850103723d0c3f7852514720fac2e8852b12c118ce3168633153d1c9614283768c67184430583610a3a1dc434d45a986c242820dcc62d0c662c6c52785a90c261c944f78ab1062e45ec55585af037228cc536846313222a042808aae932318b43198b1b0e4a27bc558835b0c164282392c62d0c662c6c5588b1b0c6618b455289910e4a2a0452785a906ba1404232860b06be3a542888a33155616bc8044aa58c5a18cc58d8b330c7e19045588aa50c0a29b2599c62d1636) (ReplayFast.packedGroup 6 0x16640c881930d36029202dcab901b2031c0e4838b0a5a14cc01f90e700b6265c18b8b43013a2dec0798b1900d2071457c82a51cc103ce0e4838b0b42164431980b880d3036402d8b11081e036402d8ab9132e014401f809d1d0203ac0088b5700d2047416e8a5480b7032c57480f300b50d7e281839a81e7014401f809d02b23a0202dc051007e02747408ab9002214cc29690e700b6031c07980c504762efc53f835f01d607242d086210c462c0c0828b0716122c3c3aa8173035e0df47ea84f90d3e1c0a53fc52f0a62167a1afc09d018e031430b819306be029234fc1c9007a14b429781af0a6e1a7c0aa8a7e81e7027406380f301892afe1be83ac81e72ae404e8051007e3a0431086230236041412a840f01d62ae4008805100d2031c46b811d090a03cc55f82dd05b62e2c5b790470432052c54f8b92957f03ac5a88b5305ae411c5a68b590432422a383c70702392ae606b8b6893e707ec105820713e529be1e38a6e956b03bc72f4aad878e3a3252ec3cb1d1929565c78a5384aa408a4fbc6eb034d07265cf90bd039127ce2968533039e2ce24e6ce2f138527262968533039d24a60fd852d0a66073c7714267a13a1aba109c999124622ea0fac5990b4614bc299821303e607d472882e701ce099a0e2c0530389132e1e9844b1d66132a0e4cb9f125207224ccc04f009a2d4a0e4c5990b22214c0f585f703922efa45bc8b703d5265e06c8ae6932b29042b38a3e92cf07ac08a89aa92c72ec48178ba28b0303d42c0495d853639aa2e5c1310b95256e0ac8b2e92530f7c424492385d6297248ecbbf1ba62eba362c6c5015d1d7e1ee89cc881f1b5c207465581a241aa318c6170c42014c02b84bc8a57164430786888a0f0f8c57a41c98a5a14bc73341c581ee3a02089c6c3081d00ce028803281e714bc298875e81e3132c08a84cc802308441298cf4800f1bb439786eb0df21b3409d8039040a0a8c089810d062a0c34003801101e603c431d86b3038a072437a85b90f3614aa18bc5a10b2205dc20f8f9c86070324506427981b20692132c22f1f1d07e62cc8591157e17e20e8c32114b902963188533060614b40e98265014a0c5c29781f903a22cdc1aa82790ca9074629983030a5a074c13280a503a20b5459d850704f2259a487c5990b4623ee028805504d5141e132835501490c0e47d8d070c6214bc05282650a660c5c0fc81d106aa16642c883030a0d23ee0e886230c1e0d2c16246318c622efa39bc5ef0e6e2caa393c60f0b221f8a283cb7305aa2d6a052c0a504cb074430b860f0cda0c5c29789f50a5a27cc5f589f8814b09940528369173109262978533042207d2052c24903a20c5c29785330a620d742838b6f16c62e540fa8e4b1c6e024459f83bb00762e2c593804f079604fc81c4033808214cc29880a501f200ca318c1d10c2e16443078ed70cda23ea1ccc21f0711092612489290a5a264c13285990b220d2c4b3875b060717e44cb42799326070c494426584920e643938b7703a22db413286230c1e09e458683030c620b1c07b81911d022c945708095027e2186065885da27202f2181c30306ba259a13cc30303a22db418b86230a5a14bc299860f00960b6c09a8b4f03ea07e412e8e491c9607ec5708b61058a2e0c066885d138e37f42b4827886070c5c297853306062d3c1ae81f8860707445b6830305b62c340c38191162e2c94570881d819644e4818426580a6015413247278e4e2eac3edcb790fb6273a3aacb091626153c58747278c1e074431182c51a0e0de2283c5990b46141a1ccc52f17562ae4124899507320d745bb43998a5e0d1c4ae4265961a0b6c5a7424984ca0a34297852d04920d042d3873b0e7e1eb43f9826f15520e642c88f770e4d09260e883790c1e164434581d104ca08842978533062e08ec0fc86230a5a09b468382c50e4e175c0ef82491c3a2cda393c52d0a5e2aa44ae875b13910e667838ab884cb14bc2998317047607e45ae86170c1e0744336826486531d5418a426584760c5c297895b05a2294a0e8cbbf062e29742cc852d0b2214bc48e81d104ca17e447d8ab513ee0cac0ef839917f62cda132c1d1123a0bfc18b852f04da243c1328ab513ee18fc2eb83550e4d099610c8329029e0c5c198826504da183c2c8868b05fe166429685f7050600d41f18ea71202248c40e834710c1243e10c82650652053c2cc86230a5a1644297860f065645d447d85f705060f8c753890f1201074648e82650652053c2cc86230b22183c0e8821912c60cac8ba88fb0bee3b5c14183e3107e024a4b1c265043209b430785910d160ca40a782ff062e14b47cf89630662266455689cb068a340c4af49998c1e1644132868b065216642fb8ed7050600d41f1883f1c79074648e860f0b22099434585990a5a14cc2fc88fb13320cb419581d113960d145fd8b3c923b37541958dfd0c1e1644132868b1c620d145c38265977e0c5c52e826506ce0db448e899716ba2fcc5cc49999c622af24cbc52d0a5e26544cb856513250ca630b860f0cd60ca471d495b956e27e40ef899884cb16642d1836d06ce0992194c5330a5a16442cc85f90502073c48e860f1d0617dc30b866b062e2d245df895b14a62e1c1178add14aa387419490c51c6538ee47d8bbe965338ec59448fb9baa14b429781eb11f62ad271dcb210a9e))) (q (q (ReplayFast.packedGroup 6 0x8f417383a51ae108f60098277102608f440c43fb8026111447043a580fe021400983f908b223b413b84070f3a35e2173c8ed0086091411582e6873718cc020803f0036010c5e78be317de0a8c1228243145908fe03f80130c66020c14285d907ce02141fc8459002e03144268277008200fc021804518a22f1c6118c0f047e30dc21e840904560a943b18f6d10310e260098277122216ec03f808507f2116401f8043008a2d046978be3080e1bca173c3611a5508f622285b100fe021400983f908b221340208043008a08f4340867f05ce101c69782a519110b9e020803f00862f3c1528be2847f00fc0228c51080e2f1a11ec4450b6217641f3807f010a004c1fc845911da005c31980c5109a006c04187ef0fce1d943da85f1047e10ec57283a50fd23cb411e81f3185908fe22285b10c66010400d80430106091411f82430fd22d545c68af7168207c417382a316e10c066f685371a750a5e2d7808186aa43c203ac6430d2900d67f781c308b63c2a009c277010201fc0228083010a0ffc0098e2d006a171403a917b123e206c2c6890080eb004c13b83ff00ea0d04319829710321fec3ff8735100a0a241c44297810618cc00d81f11dee09dc01a85c5008a38b414b88bf104e22e445a888110020fea14bc0830c66006c0f88ef704ee00d42e280451c5a010c14b8ea506a60c0441c887911fa242c44781c303be0e4c68c430184ee00d42e285ab0c662004391850505160e24411429784ee18cc41e891f10fa0a243fb83888027004c14b917b158223fa14bc013052e0c0456088f886030b440218045157222d214bcac110d9004e13b853500260a5c8bd88790ffe219c2d388630eaa0e6a14bc013052e0ffc110881b118209dc48f85b514aa224c3aa88d30ee222a214bc633107a45ec41040138c66004c41a82d1104d004e0418081059e0cc41ff82890a6a01d41a08277052e1fe448b85b50442178c1aa8723102e1cec39c845b0eb6070c7698eff0e3e3c2429e82ab0ab608dc54083d102760c0400986b4852f0b3c13b8297123e16d43fb90f0852f18ec18282770e220d5414b8b2d12151c4618280431df616d431982cf0e6a43c21ffc85f22f61c4442b884105a2211a03ac3ff00ea1c46530885e80eb09dc01a85c5008a38b438880750ffa22ba388c27722f6247c40d88ff0b1b224c52a88c080eb09dc01a85c5008a38b4319801b010607c477b807510f220843ff886d10c621bc10d83fb8bae0fea03ac289010618cc00d81f11dee011471680430bce16343fd880f101a077c03a8d170a6e353a2c6c0830c66006c0f880451c5a00fc021858d11e620ac0ef8be91a2e08ac421458d80863bd21ffc04304ee18cc04080190036020c1ff891b10ae205c48b917b069207c41988877158223e40e18ca50c0204b21ffc08101060ffc42f917b0662210413b885b10be2d7c0418633003607c46c48d5505aa0d846d743ff91da45ec041808106620ffc041808106623624182811510cd0e6e13b863310f22084433886910ca21b42de821b0ee109de1a788ed04ee06e48ba8f770c36163213bc84d069e23b41cd8633010201fc00b801b00860114041829b0f1e26e413b8d291b6a0a8c6c4833106b63a8c6d78dcb03e614dc6aa80c51056091c624427793721e3c14d88ed0c66020403f803f002e006c021808307fe0a941988be722f60d6c7518d2d1a7e07cc68d80c504060a146148d1f048a025c388827693730d3c1cd8041007e010c0228c8b18f22f4c643822f193614dc406478f91da190c1a786290d1616362c7878e87ff16341ff49619ad62fc41178d1e908708844dc469f8f4a1a7a400c6330442087c3fd475b91f21d6c40b47a58ade159c4814711807e010c114458d8082010c14f82a118f10ffe02080431a4a0a9464143fb869216ec29281c307fe38841fd8f590fde3bfc40087ba87f70fec20389610b190ffe1a485bb0f361e943a887b70e221fb411b83ff1eb120061fe82368fcb176c8a445a790da1ffc52a88408713088433e80451c5a00d42d585c50ffa169c1c4845b0a0a200442187e511091ff602080430ff92b060218045157317042a248438cfa00d42e28eed108520062e2880091e701147168ef711e51a6e145869a94ab0e4c2828996941b06e479d499d8b86277a4cbcf591da23882457c3431031203e4098ef7101d1d5601f804507e2142481b47038386256234fc56b11e5197e15282a30cbd1a6e29287d08c67152472288ec8a17142c3148f028c5f18ac2a34549952e22ba1ccc5bd07310f6604b80c90d8a28321ddc043008a447a1d0c3931c410e6e3178548862f015402986250c320bf2164c091011e0e5c29a8e7b0231072e06f81ca81e7037c14240a987b20e82053c0c5005600a405380a91ca645041dd40698b6e3fe202dcb35006701b40e480d101962ae402d8ad51582004456d8acd14fe2b4c1be854f00d22b140198ac701ea03cc16483b11f9a235a164ca7f15a612142488ad7038b0f8c0a684d481e7016c0688069158a01b456a80cb15822ae40088acd15b629fc569854f01e607241be8051018e188c297860f158607142488ad707c63aa46838acf05920be456582a305b62672019c1c914fe2b4c1be8033031a2b0c56c8493038b41e43df40f3839214b4297804311e614dc565406981a2016c0658ac10c2e) (ReplayFast.packedGroup 6 0x2922353c8bf12ad102e42186290d16163c20588b51265102e42189af1086211c4db85a9108638fc4d988431356087c42186290d16163c20587910d4e144478289bc83ab075419686728b5318a475d88430eaa16a44d148bf8c521a2c2c788b4836b06d40e948b9851600d61a18034916b0d8403a48af83160dd2454c989088a25c2421c32b108e22a4163811706f23834339864709aa210c44948a98c36383244ec445127d226611785371299224e0458091050921f666c8ce50bd633a23aac3530c5221f471f868b0b1e01d444982ff06ea09b44de8a8d0eaa255a449c35306e5165e2cb858f11f5223e4f68355131d16a64fe893b0c522854321828b06863fbc39e845b0d5234345058f210c0216a427e8a07136a2822445ceb914f922261e28fac89af066c26b80c4910b024404684d489070e4c3d1877709052206811819890fb0cac1b9463986563d3a1fac1b9063619b214ac3f50529121e31c87ab0f3e3de42a884870cb91986182863b0cc121e62e987b682330d1c49640fd89f203f408c4877817a0b1414981f08a8b1514760487381da2e72437c415073d21b609b83c9092203c20d5c2d703562d2c3b842bb82820aea041c137099a3b24041486981aa4172433c0f502ad1c1e296862b0c4d02f614882c4801b07fc51186c7017a002c006870690cb0534838486385ae048a42fc0f5091e047a181c0c922720c0a42dc64510af18ac336484d87b642ea2b1c6291de63ffc2b1866b00ff0f8c03f4847869e4032421c35d06e521061f489530a06402a41ec20f227d1b1683280970d8920e671790648143028405c483585b640fa418c345109520b65eb8c0709223002415c0e30509209e72b911690470c843394821865631d240dc2ab1e0208da40cc5b51e0e3b4440bc03b007a14f2409c2450d691bf616d913683eb40b415286fd0da216aa009c01303e9203e009895a901b004c54f4805802637e214ac0130529200600989e88fff004c88a47fd8026446a3fdc0131d510586009816084f7004c13d47f9802622723fbc01311c902ae00980aa8647004c19147e980263a9a3ecc0131d011f160098e508127004c049422b97f208ac69447a5a1da3fd43ec479d86c62c6a3c7c01307c63a7a3b8c13502391d9632389dc8b4f013c2d3454585ba15121c4c28b07111d6e06890ea8e470d143914539807614e23abc5b722950eee85e83ba85cf111417347558686340a39ac5b713810cee1aa833a866f0d0c19b45ab826216aa388c0ef17391bce1e28abe807f0f7401f41cb84a6072a364c1fd211d1ad606590308d3f06e47f2465f83723fca162c1b905890b2e0dc82ca858f06e4163465b8c1a183c308860b057918ce01e8f248be30e0483b45bba272413a2d5c0ed0219169e06c8aac8b1b100c1cd4577826203b424983ff2031157623c80ed02623ef225ec60b0c2212f22adc05700a611ac86145498d4e3fec3ef4545848207fc511447f974e03c20d6c14103590e160dc8e6a803717143f28ef70a5e166c7798fff003606dc1c2901088b3004c71e443d892641aa21dc3e11f5d099e01b8266887304ec06880071cb110265fb8c0d0cb6301a1ffc6c90eae02fc00783ac80bf0abc02f41e5835e40ec2b381e487f7085c15c8e7b1f9d0ef61e6803d01b204fc3574383829a04640dc8fcf07c21364333909507060af21ddc14d07c2137426a86690cce421415e8fcf08da42521d2c0d101b2301217bc2f31eea0bda1cdc0d120b90e561e683d51bbd0c4e01c803717950b9e1f385d1087109de10082db0626419c091423f848a090c6ac423d987230bc1208c4a83e70f3c1ca408580763e22041c137023d01fe0098a7a808b059c0cc40438b82150a020c01300a63b3a01fc4a900ba00bc1de401d85ae270a00dc5c50bb611442fb40138a923bb40094019885e37fa00bc07f18c9004e11e88ed109a09dc31980410086006401f8ea30036004c00b8839104620b42d7801d106a18dc64d865f1a7d006e02180450a8e43dc2a240178036020c31988ed007e3a8c0f9801700ff376c1238d66802723b401f8ea3003208f4009869f00fe0074483856511f1007601f88ed0026007203fc8890aca221200bc03f002e01fc31980c5189a006c041863311da00fc75181f3002e01fc062884d0082010c6188c271826090415282a31876311c1b68c40807f0d84476401991da004c01f835b003221ca01fc013047e0b9c47b88ed07361e940f5823d1116007603f803f008a021403a845d085100663198013106223b41cd890303be18fc13b891105ce23dc2da801b002e006400e88a1109a0d4c110824b84963dfa1cdc6330036020c751855d06b607c211fc01305ce23dc03f808508ba08fa1c4c34508fd0b9e11e80130776222a11fc045007e08f4009888b084213f413b8911109a25640e18812847b226403f808500260fe422c8633007e010c041823d106211141428a910ff508f611e85bf043608fc1f388ed109a004c13b82e7088a244471287ef1fce3cf448142e780fe004c3198083050a02141fc8459002e0314426803f05ce09c41c4822b07362f1a173c5bf043601fc009863301060a142ec83e7010a0fe422c884d04ee01040218c7d1a3a2d941528e1f0aee1f143f785f10d02244211fc07f002618cc0418285010a0fe422c884d008a14441fd823f0736)) (q (ReplayFast.packedGroup 6 0x2ed2314c0cb01a22f22180cfdd129a0c04708442982d60dca006ccf318422cdc651800d19dd00d632180350bce063c71386950c5210a40b58b1a88533efc21483e1148a38d422c816f06e518a63218035031e1a542c78e270a3a179c4428e35050a2b1c314868b02de1a22545cae9165a2cba26cc3951ea213645454b3799ee328c16d8cee965f10840bf83a3161a00bc88b4b2d8c5617242a18e571f9e19b2593c17106e92c6e1ba80e306e5006600c8e06959b2b3484a4b198bd6379a01ac5e71c6a2ed401a472581b62bdc43e8b110d77068c35d839a806b134c32186790bce389c01a902306c21a542cc8725029e19a41908fd703311c961b084d30c86389c71a88850e4925ae4b58d82806b134c3218e271c6a221452280350bce0d8434a842907c2116439247f78c1e188c31087f692b7035c4ad4b0f826604fc65c49e5999e32c42f58cca92d735142a78d768aff163c2bf485d92d6217211ec2dd05b6363a03accc3195a0b5465c403589a608f401a86790a3a0d84287807506e605f42cc814f0656279217bc32106b60bda584c66d1cae0af2563c50f16111e5e5638797161d2b1e6858ce51922268455a40cd98b235e40668ac68d1b18a434649f78c2a27da588cbf1181a17ac60242f786c60bda587c87d15ee2ad4454c8a918fd08f611e84d29153326c2f58c90847b190c11e85e7110a38d445441d38266302c0e98c60961b06e415b866c847b08f432186790bce147422a891d02ea2c1c584ceaf15f32be47014b078c522c0e1a8882695f335fc2f58e1095b735fc63f84791ae52abe5578d829153389c142423d8c86179c71388851c6a0a1428e86431c4e08f4811823f02f508f628e83610c86389c34a81990b1e052426a823d047f16a4287423d8332179c22a89df1d5e380c454823d1db6432a11ec23f047a2b6c6b64af79c9a33ca158c2b11e6d2b1e6648d951abe316409a8ac695d342f45704ae789e2143a572cae102e6241a570c5910b42107a213c5910b42109a56dc2471a85041631186210209060607b8180958f0b6c00644d9872a2b1c7a8408b8116021c26c4ad7878e0f546ba4ad5829224fa3a1c7431371262e0a78330847f08fc11e413b931604ea569c3dd077d2b3e10f9014955314942938aa88d5b087c1a386ac959b06d414c8706959704e47a84ac787a20f2c6ee4ac58d7a425a55cc13f20392a7e01c803d006e2f324dcc1cd1f622ae206dc9b901b52a2e6f983c51bc904ee09d8c67026a31ca4dcc0d71371036e4dc80db01a62f7a4f1ca9f040a083469c49b3958a362c65f82db1aad178e4a68a8b1366278c2f18e24958b2b1465982d519512b1616b82dd1a8d2b0e16b82dd1a912b0616b903e85ef193c17b47d9813644ea082c1050fb12afe2988ede955b0f8c7e149af80962ab21cac0d9034a1bb437786b30b4e0e524b5c0d712d5217642e896a931704e44d7468382661a0c0d1485d81b6262a36ace59178241920e9c0971cb2217437582710da906d60da81d3157314cc3134aad809a012460b4a9f9a46081c6cf4a918802282a53dc0d501b22f8252ec097209d268606c89a0827704ec09c8131194128b606c8d7a908701444214a0999b22fc42c68d7293fb415405c49e99b02123c65849dd93ba381c1e58df493bb0f541e38dfe938330f47d08bf0937326e406880d917dd26e65ee80d519e125664ac8c1d01922f72067c9b9138203540678bc293832f7c0648c1e9373034406c80cb178d0fd632483f4935f04fc0998c689347014406e80929343032c62d496b9f2e1e5c61b47378e6e347a2c9c3df0b25256606880cb17891cde81d8d448b4b16bc39b459381ca2562212c5930b4a1092454c5e7115225aa4c5c0cd183d258609c905e828f051c175812c8a8b04cc2a2495b819a034c5e14027804e02e2090c0ed0241256682a909a9293013c52e493f81fe04b2496c24510b9247e36683bc923703448414917809600e435189118dae135424287be92170f3476149078b22168421142ef85de434a159c1b90566189a46dc54f11b5240e0d98e6289770ba425d490185f602e247fc149100123f6106914c91f7094c47cc21103e123de54b90e1147a28848ab8a40801b090c0064577878e10b42bb48f391e623dc605840117fd23de20184051bd923ce6f38c05080e380a476cc3d085e35da472ca67086610b462b422b840a082468f422992c208a411548e18a3e0c7a43cc22110f119162338f171369038e071898a8ac719142b144e98a0213a4737878c8bc7178c54648d38b5207aa2f1c5e3068e203654585a91019178e3f3845b0bc62614722880d952e28fa356c3eb0ba21ab23a1c1b921491606028880c875f0df43a1874b1f720eba041c0f507a6160408a80829183083401c813b1f6d22fe07283df20e522e61e6913108951b063ac86c0916b03b446b430b811a0c2a3bcc3ab0f9e1de4738484785160a344d0484381be024a3c9cc8318ee31bc63d883518d51d5635387550f260a8c647840519291e4e6ce84051b2d1d5669984051a6d1a9e5e88bf505462f922d4c34f0069142e06f83768817014c02a82f2806b142c01a8e3f14e61a9c20585a90eaa18a40e18fef11721cec3218ed31f0e2922353c949006b00d4314868b0b1e38fc45a8a8c806b1a9c20587550c5214941458fef006a1ce431a86430f26) (ReplayFast.packedGroup 6 0x1cc3a48759055900262f3831308aa179c2678007062615641fc80d3095212940048b59138100260ba8413153e12a42688009181a326c6ff8def0272013c1e2903903f609cc13a858107b23192004c417082615040ba83f902de0022156c37d1f720ec2004ca9f0952002409c8b3b18de2c045e98c8b191a1d941cd837d055a1af463c874b12a9002610584a9167e035c2689081167e338c6008de10736082435e804d001201643a58d5d0b0225541078d308627034c2528b2d0952001c0ba84cf090a170c0bb89dd115204e401c80db0b7619941898b4f1aee013c0d28f510dd215b483f46659c0e37fc5a1839f034a0dec374875321210c4e4ee83128b872cb41fc81770b772774454813900722c4406d85bb062635ec5a78ad68b77381c3b38dfe8627082c2f590811be9034e003816f000e05d426884cf090a170c65185e715ee15640698bdd19a231c43df86d90c2a1aec2dd905c81a7334c5f080d306262f8463b8d150f7e04c410586d90dba245c4a4861507a2342482e90c11a09170e2f386650b861aee0638bb48b87001c0ba85e7099e19942ac85c28d231ba437586d70c2a3ea408f46658afe035c51645c3890a170c5eb906b17b5170e2e1848520d604cc0d186e90dae1efc63745c38bce327c5a086bb0b770fe422a457f95ee121443e906b13c9158e07a90688a771efc75b905c8a571ba437586d70c2a14ac1cd8c9d0f7e31b2295cbd917aa111e07a88d6884314ac1d1c35f17710e0e2f3869086bf2014757432d81b216ea180d0bd07050ade09c86d484ef170c2b142678282217a07dc13310c5017e07d805e846307f47d2412182620482112c3df10dd079610181e48413034413341f19462111450a41598aca29ca060caa1142a14145244007800e053c06081671c8205c40f8834f09ba0f8c1f0815883e30304003817102ce390415b84cf0cce19a419c81f106ce11640708b4a83e3247457c882706021094757415988422b1a074c5e716b10306003814f05fe0d0406084dd07860f8c1f08af915ee07ac0d38a9722e20d3c1a586eb135628f44a18a4716321d2429d835e8183001c1b3860101d2014424284cf08b20c842d480dd018203845888af911522bdc5d986e90dae1efc8b8817b03a63f740c28271111e32ba074c0e903e2001a074c159000e053c0bd80e909ba0f84210815d069e2ce2074c17b02b203a400384cf15f205742d488b308b10566003815903e305ac1b38b4a82b3001c0a783e309ba16a4334866702f605740ac82090cca0684765812b044a25646eb8c0b192e34446bf81f118c108961968eaf07f2270475782250afd08261b3800683a7260c4ba415982f606240ac81d283e304e449641598bce11541fc8fbb02f6063c250849d0a3e06240ac815d000e053c1f184dd0b5219a43338321069608942bf8b6b18fe32c46bb81f104ed074e4ac81d2801b06441bb4007801a05c41d18797000e1f2c7208af90c020ddc1ae857f152e2d42003c601001a23343e58aad10ba001c68889770dd21b0c02c8e03192e36846bf8b3b11d200e410484471ea1001e3e58aad16960d744b987971c821344267800d015a0d0475788b3016e024c0fd8fdd10ba016454e857f1676068c6bd8b671ad231fc00380391ea608c2556c4cf001a179c7e14a9d8afe33ca474cce71f2a31823cbc00d02e200343cb88cd9742408a3cbc5a90f96179c3488a970f2d18366488bad1b3234d40038ba8874700342f38aac83e32afc566400d83e21f2c720834f001a2b1a180c677160507c60068b5d029a108421283e11092137432383a2801b179c22a85e716b22d7424287cb1c8223a41f1814d09ba191c1a59117005a0ddc1ae8e6b1db618042f38fbb03e207340a684dd119a195c336860d0c560e8c4ac800d06022c3c54e48e987c619dc0a684dd0c8e2c1c466d0bd084d22ce45988e90a022332260cf3f20ea13025aec7cb02f52d2e0cc84a5033d1f2e3e5818b06ed2cbe64c8b2f1b451f2e300816b16c6059c2428b5d03421f2c5a548399816325c6308ccd10721efa5b1c18706ed074e68881d31afd27066c08fc913812d8621b8d76969732c45f88c7f19e61d6e45a8b4b0eb52d7e6b78cb105ae35a213bc55d1ae500360068b5f1a8a32c413b8d6896bf15fc0e94b5d831e0dda5acc0e1176925de5d481a3027e32022bfcfdd04e2260c4bb422584c63ce41128e6d1cd215fc018909496af0f2c7a84b558dae1ba45d4492d812e24b23e5c35d0f952c666f78b191ae5219e04d886696a70b5c16a8caa9307260c280898c8d131a246108fa117c12d466bd8cd919e631fc07780d91cbd2b5e56b86f0969f35ec2168d76965f0a8c69e4b2d9c0a384c6c047cb92ae09c44c745b38b66380460484031bd517be09f8133196d16ce2d98bfd0802300a2d9c405080e378a118c5b304621f2c2f74b1b842a405c79b870e8e6300e43984b0d863e060253ccb2f1be1299e195837891cb0d2c41343a3961a2cb488b802f0745207e4728a7914cd022e06880b0806b2c6c01a8699063e022c1b0916b0292207a5a1cdef080630324adc2050402346a4acc95b12b1074e0e98ccc968304e40998c6a967f0f441e58de0967704e409f8c829673179c22a8ac6965f10dc62c4b1b806a297a574c3e3084100d601a84d28d132f8468884051a1500d601a85e71c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x18ae2ef827f20c518962b585a48c1b118c7da45fb8ab6107a2f1c641051a1f422bec3d50afa1db422745c3856e2fe22ddc88b1b9115fe4478dd88ab716542ce85f68a77222c6e2452b83720b1c285c61b0cd9128e30886190cd90fde31480c91841023e0e4838b120d021e0478086875f19241d743f18b5e3d9a086c13d02190ec6894802921a90dc62f983b080130334004888b07e20dc2060c19f03360d640c04009818200246e4437182fe05f406090e302b60dc40c040098182114c14d80090cae0cac25180c107e2114c004832b07ee3f8c27a43f182ba222c0608dc907e20a6c0ae80c10012195c19583f70947343c7048d9d034e0504376872f062a083470743f79fba0d1c55043f182a2114c4de89570516087c19e873f0fe63894550424d8f922882069c48b07921332060c0c1019b16a455d40c18a42030426f80d302ba05f40bf824d03020fdc55d832b06a214ac7ce819906ba3fb4251845510ba0334509850b068e337467d8cbb07e23612285c93b113a25421fbc45319ba370467d8cbb0282069c07a86e90dd61b5c3718749208e047443381571b6e0a34622800f1e66065c7ce8db11b560fe41e782d7072e2a844ab847d13790fc641a8d5081a70574069824d849a0fc41b840d382fa2aec0c080d286e305fc7ce817d06b209340cc83f71cd644a41b840c18a42114455d850b06560304295cfe31c55142e0be8abb01820fc471580fd0c2218640a5867081a705fc24b90230332128c53380d289470dac7f184f91c560fdc89440d382fe05f41bc832f01fa1614069424d82fa13e4126858901f9114e22983450e2d114e4dd8347125d002654b8b97001111460ae852088830a2c2ee442588f2324a043c08708b9105e15088c687e708347db43d981960a8489943b18bea02821d7c1b91fe10e96065913a8713224c7e340db8b7a036a1a8c2c51fd6189414a84f88663057427c41f183e22a6a189c6110c3219aa158c45308a2024a0afc0cb0fb1028607280a081a716542ce85fa816f05348b3404387c22ba2015c1c907a20f145d14009952e291a003c5a900861684015800714c2133c32380430c1e16442d08849000e00242cc815f094a2ccc4248427016a02dc0b8816b020a034c1b481a882bf133c02184d102be38a2004c50f0012114c75680d2816f02dc21341b589e2156a09dc509100900ae28d802a800f010c32380070a5a188430e860f06963e0c0da8b48808704ec28f88f10562010c26884cf0fd10ac6003813b0a3e2a6a09dc13b00861344267815f86d2442c3f4413b800e010c1b48f651535010e300804281b716d44a64043808617f406d40e99c3606ec2a1404381d211542cd84410b52191c26784570aae0224070804314922a840af813b12ad057e2828a1482770d2c52483410f1a1fbc3ae813b134a26a43ab89c682770d043c687e708b6087c2de86470e4604ec1a9816f1695010e021862b1c5a0ac47a0413b843e16f41a0828b0e460cf41a9815106ee05ec33488e481d3133c06d84530eea034e2e2834b01a60d4c1bb832108b23b5c41f835510fd034e0748ed7149229f44c789bd12ae140406940e98b522a8206dc0071535034e2de838880e72ac447a4007869e001a022c3f3018900ae23584f2800f001c039836d0056036c7ce85e703960114252818d0a36143c7578ccd1a2236846738d65074a20d2022c0730056036c300800706d20db47ce85e70396121402281f101a50116003836902520d2c88b836d1f3a142c028849f029206140bd850f02be0314022827a81b700ac039800706d212143008ecb169605740b5816f02ce0c4c2528eaf18c237ec701842f1071034e6858ccb13660e94341402b8c0200ac022c4cf157500ae003836d06d201142858051005606340c280db22d500ae003807306da0da4022834b00561294251800700a2034c81180db84f6134455d40d3800e0db41fc80d3029a05d426e84251515034e2f381cb090a04ec0748a7b0f26034c5d486e90dd61b5c30a80da81d3342c29583a5034500ae2858051033a12ac0a4812b04f6210c06282150056137442b9121111e37342f140458662128425283f9000e0da41b68073090a01140cc813b02d605bc06780e90346342c793868886630cc41a843838c9a1a5a1a8c00706d20682198c073000e0da425584a90d2e0c4e40f8a3080e7179c528800680132df42874007800e0024039816f00b6121458e8b3520d62c52039c009123a001c2f381c9007a42f4242875f02ea11541fc8b69177e2cd457f8ba501ae27cc59f813900e50ab60f58115140509d604d832c84e739745f840e98dd21bac36b861501d2425c3488c1881d32f4c3df8bd681b71efc64f886917ad034e63b8be119a614ec651400980120e0c0748009000e05dc0698053093e12ac252814902ea0404095916709ba0244454816f04e619dc34383511e1e0cc43a188a915ee04e406d8b110e4a2c64201860c84e72bdc09c816f10fa03bc588809901b6143c26f84f30e4a2c640ab829508061b941988e071b3223046fa40e9800e05dc07480090202001c2528175165a0fe424285bb15ed03a6003817701a7001c0b780db0afd002626780070bce034c25284a900122bdc22a85e715ee15641fc841301d234045f08d151a2634246828c21086e0ebc56240e981d22bda039c04f0d5e) (q (ReplayFast.packedGroup 6 0x2b841f18af5002201cc0e4838b016a00cc57083e3002613740a4880f020900ce009852d0a5e193c00881c9007a14b42c8852f176e2cc45d88033079e11cc0a08a3f1162201451e8727148e3abc2818fdd011e044431984850f862e8a047c52d0a6607ec0e081cf168d01ce21080118022004c03c807d09ba0044009805700a614b42978631118a159c4b140118b22183c03981750d16188c30786210022185c03981690b9a05d40b98013011e141c00986170b321a4c45b90250e2e084a047c07302e6188c30786210022185c03981690b9a023c2874073814a01cc1358d070156029409d40ab86da09aa052c26b02ee14b429990e70c460b2c009842712cd00461cc80ab002205cc0ba816906e605847cf869f0a6100460558399014a06d4299852f06e61ef40718d0714fe00ac008819503a106d605583991a0e05dc09dc523166a2dd45a48aff08722b72055c39906da04ec1cc80a506da168453f802b002214b429990e70b4607e415a40a5814a08e45d540a584720e642fb83a302e605a40528f9f0d3e02ac0cb8372814b07241c58399047217dc1d18ae502d205cc0098b9b007a187401980a50e9a134c00884a505f20b5c12481b4814b188c16284531706176c05241d180b60d7c0e843a38026188c68382c7074517de11c8399027616642c885f70a5a14cc87385a3977e004c0e4838b0c4614b42978e330596109c4df423982de0e6468381750b46004c54b88b10471168e1b683988b43039c1f187fa8a63065c0554399873209ae29883790a6209ac37281610b2216642fc85a1123a0f8c2ac45a1802607ac31182cb0a5a14bc54784270f322efa298c26b02ee004c30d8f4d13910e8e578896684d716642c885f904d50ad634482b4873305cc0ba86b106f107160bb8378814b18740e4838b0a5a2aac35d81c5110e0292135c1c9071621445df80130a5a14bc525826a856b072401e8b351dc61c8a135c0130a5a14bc5264231868e0e62109cb81039214b45dd8ad911322d120e8c02b01c60b5c5918231163d07160e48b3d0a6e2e0a0dacf5101c7038c10682031699038e5b9820116b502960e48b8315a22c5c1e8820880e7203c0bc40138c2e183c33680a510a6185c307814f0432038c81281b507c6039c009807f100207241c5852d0a5e38cc03941b58656183c0e285910d16038c0da81c907162b8419c83a2836b038c0e2813ba04a05cc0b040e38656164442980a50432053c0e4803d071616847cf80e30276404c570880107c6004c109802b00823b8c0da8b348277038c05281c50ff9038e0528f9f0432214c0a781c5039200f41c585a10b22038c8098801042600ac09d83e30832004c020861d1dc606d602d82b48277214c052821903920e2c2d085912026185c2cc85f7050a389c1b5890f027613444458521177905860e4852d170e2efc56e88991691038e0e285910c1e214c34580a50432053c07183e301ce126c4fe81b481c702940e285910c1e214c34585990bee07441b580e3036a29140b040e38b32168c7ce826b01c5109e5c38aff054a2d22052c1c506ea0d84052435f839200f434b41b58a1e07140b081b502f1058629985310a1e05840bc42b59ea204e40998aec838b0ad44298007038a1d0a15ac853056a1d0c1f18007148a13540a4835f03920e2c213816b016a04121afc853000e0ad4522859113be0d7c39247438e4a0ad442981c907162b8400385a9148a0d7a392c2b517711ac6812861a856b05d415a46978d2e3d4215ac6170c1e0ad43364697827204fc579423983922cd45d78b4915fe2c745ba8205123e08e215ac16f0569186e0e4838b0a5a186a15ac853056a0f8c003849a856b214c15a852f0a62001c57d821302ee1ac434b8ee3039200f459a8baf15fe2c7456e813912151ac62cc85910bee0724296852f123a2d245df85371546074455840118d6200444cc465d8656114a30ec1c90a5a197215ac6170c421874296860f042e0ad44dc472380663d4238bd0b511151b960e4838b0b2214cc10b8f6a8d772c940a08b7e8d63013c0248ae28d2f185c30e80550022248c3fb468995fa2bba32ecb1f164a2b2444c8b308c9f07ac08a89948acf07ac46c856711b9186e7198e15129908c65908b0500b6072401e88bb0d621c24594823085af0b5c591813516090b5e099813f161501d603a82d70cb912ce09a813f19450a460dc861b05223f5a1adc4b303010c761ed8686847b356c11e8cc285fb0d6c18e864f05f91a1e20c85568aa300c41cf42fd8f3a0bf2294c5510a5119de10189488ce300e401e8c8a8cbb0b746a545ed81b242321fbc62907ee2f822edc20d040e34822ddcac316a632d22a8c2410aa1169608a8a428aa729e4216843318a9108e0708e4e808b0114211453b87a6112c759853a89a3134426780928aa30914615453b87a61332294cd411869126e0a784d4890f148429d44498a4216ea21fc21f0aa509de2ed827683631aa40d8442b87561fbc24387ec8753068449f819e83ff118c0ff4223848e10fa0ffc28b1c45078629385af0ad618dc59585a50fde1fb43d687b50f3e44f42a885ed225e19740ff83a9089210ac0a186b10f760444384822104460b440f044878f5a1dec24d42d3a25e0b4c243449b893617a2234c52908d21f42332c61b0cdd15be2b789448c93370c65e848f1b91) (ReplayFast.packedGroup 6 0x71e0a083d71ea104760fd8089012202343e282171a3e35140d7803b19e62fc46b7803f187a03446c1813305ba071c6be90410dba048c08e846f891e3364233c18d1b01071e0998d6f17e203446c18089012202343e28d45042e07ec0e38c7f06ca068a0e3cd1f007601345b583bb1ae60f4474686af0dba1be408e81c719b2059c11441e397e20264068902b20a608a40ba8d7e807f03446a2804d1b06025c123904d0d8e1c147ed81e3059e0b742a5896b196200fc6be845582821462227c6470cde08b43e042a1854235aa220c49f03a110fe06880cb17e210e67ce8c3c881b06441ba43af82ea0dd213ac13904e90e8e2618c7f01da03648358e5f090a1244210847685c335cc83a8d7684c304cc7ec86e90dae032c0b28c7f20ae1efc56d8493217e35da12dc19d0336408c12d8261035504de6bf8d7d05c2059463f8137187a032c1d14137831a06146c08cb1091e04da1d1cd7d1afe0b840b28c7f08ea05ac82b8cb1030e0dd2170cd7f1afa05045f880d1034a1ba437586c30c2a0ebc1d18d81081a30f404b9065212e414c21b83f91ae611546bb80a905c239921d1c18f0745109e242849108433ccc6bb440d8dda1e140c28cb110da123c6bb869107f221321d7cd7d028235fc06881a50dd618546bd83d32132016c61e818d030a27a21d1cd7d1afe0dd40b38c7f08ea02021cccc7f07170f8c1b8cba906cb2444374435f8366347a1adc0d9019635ec2c08c3c86af05b45f8430598fe05945f842fb87a60f1c1e68d7d1aee35cc2508f3285f305c41bc42f58ce61f5c0f542f18402080c6d2406d80da0692176ce8509e907fe37486eb0d861b5c36690310f7e16ac7d9864103fd06ce72581b31cda452208ec0f505ba0472168c09701a20e9472c88610dd61bb42ec86150e5e425c057830d07ce086c2df82010e2509161228860855b0b744e6904c855330cc16d8c1885230844168428f83d6093608a8080823309341a28118849b252c1a189b0821f03b423c810e846716f47c890f3046507861e7805a81c7020408a88d2810329241478a4303c226ac0408601006a3d7a040c28f148607ac0408ed90c0a25d4520856b052102061478a4305e2291c07182ed147a280c12689531cfa0202148c28f14860a444eb835503be09bc3d786ab0f66250a148c1e10b1226aa147c28f149245ec4eb828d06c218043bf86091d4628ec51e86351442125c5208467075625d40ef85d70aa90a3e0f0834b13550786524860114760784521917b13ae1df4520863f0a4e0a2c870877f147a288423389430baa1f720f0d0e103c216a47228a4712ea43c40f08e4512ea174c11085a9148e0d1414583531d463d9452085110a3a147c5108a3d1476088e31e822283c30a2c0f5829106a63a8c52085270c6e07844eb835512ea1a6476c851d05520bc451d88f7051e291a148c29103c2275a148c1eb052225d414583050efa29042b58e9c85230a2c7138ed906c618d43258a3b13ae2904293856b0522403c51040e3947614740ae80e314be07aa071c51d0cae038c4eb836503c2160c2d240e38a3a0d843d08fcb1d32038c2d242a983d6045410f8942851f43843f7867f0e8a13f423389a7147909360f5811505e2291c0f5811505da0ab4420860708ce093451d8ed912e902060f5811502a605541788a4701020bd44d5408183d604540f089d7051a18ec87088ad116242a41a28081060a1fb43f389750e3e1e7c76c82a90cc228ec09e810f08ce11a4365828f0d390bd60f5811505e2291c0a884df21c20d2c17682ad1d7a143c1f4817f015a10342228a2085db07ac08a81e113ae0a348708fe1147a250c176821f068e290434085dd0b9e1fbc3f684e51ead093611081eb022a07844eb90e10f4e093439d41e183d6045487082f5148e07845cb868083c307ac08a81e1147628843f787ad09da0bb452041e183d6045417a8a471442174445688b1090a18143168a4112ce0d140f042f583d60454178c5e70efa0d3c19f8e3f1496288422a82ad088a381a071c4fd01c62902176c77d15750b9628d851f14fa28c417281eb0a2216a45508a490a023be435487f11ec6255a172c1150a3e2922171c5d50a4e0fac2de821f159e10fc7fe87e709c63d8a14ac46b052a396a111c3ab0a4e119c1f587cf0aaa3ff43b182231c710b5e293863d0c1a403a148c7ad0fc21ebc39487a9060a0a4433187ce85a70bc41ad42d19fda21da165cea3032a3cf2164c5d10f6d0af60dc86471e7504de09b80ed0f7e11d47d542bb83160dca13dc27b06ad0ad630982f480670eac01942b383020b1a148c63b05c50046008829084d70044159424980220eba11cc01106e1028600880a08427004458441f9802224020f6c0112091074600882bc839f004484241c9802240420e0c01105d906d6008865e8357004417d41618022395a09dc0110c4d044616889f4820b27bc4da40e3876e1fb43cf85cf0ad60b4c52b40c98ca207b43ff846e816b184c3324013879a004a055c3450881029609981aa811f0324362407381ae151202fc2e500bd016e0a0847e808f0f0c16440338a261912015c4730575004e20180d520de24c422740118a5e004402a805700262ca446e40138022004c296852f0ace004402b802b00a6016c02a8047039200f4589813312523d42008c011002607241c5803300e6))) (q (q (ReplayFast.packedGroup 6 0x6641a981030dd21bac37786c30dae1b3405f8447001a176432081ff051a017c11087110e29040e63f808999e6032c5d4405f890a076c0ee8e8d002a0f0c1d3837b077235da015ccf30d6a00ac65881330d861ba47ec402b811233cc35a86c30dd22dac0a1802b038a35a402f81031afa05047ec410381ee196c08182ef0275071636186e921d233ca015c143011233cc35a86c30dd2054406580bb033e00ac16980f716d606b602f8147095a0e1409d414399e61ad436186e90196050a07dc3c900b5023616d800c811333cc35a86c30dd2023467980cb0d6a03ec36381c50d861ba437d8b6b01120a6c39b81ad1afa0eec55741c58d861ba40a18cf281f733cc35a86c30dd2032c07d8143975231fa07dccf30d6a1b0c37480cb01120ae4046d0e91ad102266798e6b00bb43ac658402b9ad204fc0d1400d82663e62000c00106de00aa000c05d18fe00ac0008d7d0286003466c8187031e062c6798cb11b0230f424780cb00df3b1c45a405d8002003466c8cf302d204da000c00d19b200ac0008bf102d61262000c001005622142548cb1026a000444284a11b0212a46588485001a336467980d1038e062c61e8097065a35ec0688089012239648638690801b33cc00683f9005604fc139805d00560bfc0378cb105f202340488c7f09ba221424280070542172a037c05d000212a4442405d80560bfc4e2867303d500fe20c841d1af617b46b9400d800200ac044809119e604fc0378bf1007e3604006884d1af63974201805c801b33cc04c8c3d065a003201fc03f00de2fc4679800103f621340c98d7b19620bec843403f99e601bc5f880d1006e00ac09f81fb00b23d4461e8cf30112024472c815f0dd6185422b803f073501be0158cf3027e00040fd80910aae35ec06c82790dde3e7402c908d00bb41d46b9403f888635ea000ccf31aee00045f880d1006e360c015813f009e07ec5ab400d88ae35ea000c00100560bfc0e24001805604fc0068d77000201bc02e4001805604fc01f8cd9001a35dc02781fb0122137c2ab8d7b078e036413c8f510dd21b8c000406f83f602240488f2121b210fc07d8d7280bb3abc6bf403f80560bfc01f8bf102d60de201fc06f1aee003401f8cb119e6057409b805d1afe0234044809101a2101c2028d731af60e6422f80b702ce4034757406f807e35dc0b68cf317e232c406881e31b02063c03781c683c703446588493038e062c61e843720ca1b1c36d88b502d231fa0e3c02b19620bfc5af8682835f1ccc14d830c807f00ac17f8b62801b35dc01582ff007e00345b18cd8801b33cc015813f07f20bfc0fd800d19e639740d28bf10dd21bbc361876b01f635cc45f8d7b20961d0461e81931b0103ee027803d078a3d42006ccf30196003461e403f807e0fe46bb802b16d632c409a8cf300ba336407d8d811cba10f45f880d904b635ea07dc02b05fe0fe4679805d19b203ec61e819706ed03ee65880cb20d632c4037c485092222146be405d99e632c401582ff03f60234048813700ba36040c6818f187a2d7c0658ab90d06195c24284da80bb33cc09b802b026a124c02e8c3d031635bc20780fa80bb023404880cb1fb20d943488304807f33cc01f8bf1006e0fe46bb804f005607ec09f80d100ba35ec2098d73078a082466c8169159631fa02ec0d1006e35dc02783c7041233643b78d7711da10b4233403f87f235dc027802b05fe07ec20c841d1af635cc1e6803d19e604fc06c805d007e1a8c68f88ed085a1c0410790231b0235144b5823b032e064c5af81e680bb35dc1be804f005607ec1de874912aa360a01fc04f079a00f40fd876e805707ec0468089012235a43e282171a8a347c6c181af19e600fc037802b1af601746bb81c707f2078c20e8d73155e0df41cb874f0e8e1c243a98fd51d7e08ec81188ec83c725ac6bd80d91a3e00ec6a2804d16d63d440998141027232c46be8c7f01ee0eec32d8aaf2246151c2af8a84838f35ec06c806f042e347c01d8089012202343e28d45009a07ec5b581c71afe3d440998141027232c46be8c7f01ee0eec32d8d73155e151c54841c783f605b466c81c7027205cc63f41c781b200ec02686a30d86412c21c405d9ad200fc03782171a3e00ec0448091011a1f146a2804d19e600ac6bd80d903f63d44044807b012204cc0a08139196235f463f810101ee0c8c02e402b9ad200fc0378cf3042e347c01d8089012202343e28d45009a07ec45f8d73155e155c7e1868707f2106c2f389271afe3bcc2ef9023187a032c0e3859f0f860dec242839700561d246be86af095204cc65841c79b0635dc4b5837d0af21ec41cb411d82ca3362037cd8307aa0f446bd88bf1ae500fe6b48cf317e2034410b8d1f00760224048808d0f8a35140268d8303f6071c6be803f07a20f2c6b98d770702085c046809109ba19a484a403f83f635a40448091011a1f146a2804d042e347c01d8cf317e2034401f8f5119e62dac0378133028204e46588d7d18fe06540c382e9032203dc1dd8d8119b2060402e8c3d1ae612146bb896b03c610dc36083b2807f33cc5f880d1042e347c01d8089012202343e28d45035e01346c181fb16d635bc01f8c3d023a32c40c28cd9038e35f42718497027231fc1dd8d73155e078c35e86fb12ba40ea271c3d1079635cc21dc43b1aed125e0688e8f1a89) (ReplayFast.packedGroup 6 0x4cc0258137007e01c40784047800632c40248cf28013000c6588cf30db2002402380498f7e111c08e8c7e808f1b640238d6f000632c402482dd1a8a002437580011afa33cc099802b187a2dac2488d772046096412f805d00bf09e46bd405d83562132024c0011afa33cc0018cb1026600ac61e800d08de048a023c0011afa000c658802b187a33cc0c5819719b2099c6c0400999e62fc406886eb00060172000c003196200ac61e800116d600246bd8581029a053c63f8d69008e00744e18d6f05b6351412e80490f7e065c6bb84931b010126070884d084617140534047800632c463f80ed1ad233cc36c86d70d9a1ba45ce8d6b008e03445f888bf02d6336402f80a2808f000c65890eb19e500266798003196204cc06c800918fe01bc0018cb1001231fc0768cf301b200ac61e8049031635bc0528d69029e011c6c08133092635dc0d283dd06c901260238d81000632c40048c7f007233cc06c813300963364875843d20d61bb46bb848507ba126c6b488fd1b05011e0018cb1001231fc67980d90266012c0158c3d000206340cb82fb19b235bc89990eb158240fc835829b0dde35a416782dd090a262c71a814f1a8a360c400808506bd002667980d9000632c4099802b187a2dac0048d81031a065c66c8d6f01ea02946b483bb034a1bac30a8b27141100260158c3d001233640b388ae801305346798003196204cc0048bf10caa3974242840310ca35ca004c003196200ac61e8cf3000203744d1880107c235dc6b9849320b63f342234003805630f467980010322064c6c0800318fe0514004835b0b0235ec1d78d7f009203744d1880107860f846bb8d73085a0df420088b908961bc45578769027e1d2c6b482b9008d01260158c3d030a33640c8800318fe00246798145000216046bd83af1afe2fc420289f7073500260158c3d032636040c28cd919e635f40a08049011e35ec1e9800917e2397402d83f90806122c17040099afa023c6bd83d3009200ac61e819319e6000c63f805102e6016c2428b0d02e20022047c049005630f40c98d8119e6000c63f814500a20004070809307860f6c6bb80898916016a024c02b187a33cc0018c7f028a014400080c701b203440498d7b17e20f7c0b98d731afe11cc040400399e6069c6798139020e00ac61e81931b02061466c86eb0dda1b343c280a3009235f423b8003022a35fc0698d7720ea0fe420e8272809300ac61e818519b233cc36680a30c2a041c00081490b0235ec08a81eb0092001c26a83e11412017e0bb8ada809300ac2068c3c805701240158cd919e6032c0448187031e32c46c0805f02de059c0b58c7f17e2415c15b8adb152e10dc003842080bf33cc0158cd90112061c6588133031e360402480cb00be05a40b68c7f17e203b404b832d1af60f8c047814f06e1023e6b58cf30196105c6b4405f9ad633cc0158cd90112061c6588133031e360402480cb1fb21ba437586d70d9a017c13081651af631fc2bb8873116a35dc6b4848507ba126a02fccf300563364044818f1b02061c65881331afe3f6437586150dd21b0c02480cb17e2060c04b89f120ca414c058805f1af610dc6b983f907c635dc25384c0811300ac66c808902ce0dd2044c02b19b2023c65881891b0201246798c7f01121bac30a8375019605bc0b58d7f17e2025c82982b71ae610dc21d408f99e604cc024802b19b2032c0d186eb0c2a0ddc1ba8167029e05bc0b58c7f071635fc5f890991af5017e0b4816510ca35fc5f88d73012e414a024c02b19b233cc0658d7d026e05040248d81031232c402f848502d201bc63f405f80563364679813702da2fc404b80491b02063c6b78189196213c46be8141019605a40b78c7f1ad603b41568861118e351411d82a50a42347c751883c809333cc6be81410056336409b8fd90dd21b0c0248a5d06ad01266798d7d02823f6437687850dd6185437486c30056336409b84fd01962d9c6bd816d17e2025c05880af060641942df821b0bb210dc3478d77079e0f6c0788485091e0efc658815d0596222a015ccf3009232c409981510176066c01580cb00be0d840d185210dd2137c371886680bf01246588cf30266032c2428562809300ac0248cf316d603dc02f8141027e35f46b482ef088212ea02fc02b032a360402480f716d639ac0dc805f02ea05cc5f880bf1f9e0abc25d822903822d8404740bf8092017c0b98bf102ea39ac14d802b032a360407b814506a633cc5b58b671ad243a40af82d10dd610dc16786151aee04b481584af096a09ac114405f809239ac04d8cf3005606546c0832d1af605140298151000235fc1a68fd90dd6057c30a84371aee0f6c04982ed01ca3abc48d8bf080570124015815101762dac6b7819f0332091c6a2837705a603dc0d6404999e6032c63f896118fe33cc09c815f19e631fc0658ba90056176463f8cf3014604e40a89135009232c4077809b01762d9c37486eb0dc618540ab84df08ca017c1a9819f0a2202fc4768d7b20a235f423b8003117e1fd45f887910736162c81540bf8962148479982cb15a611da02fc09b18fe03bc37486e302ae0fac01582210dd618542ec8049196233cc5b38d6f032a360413a843709c235ec6bb8d7f063a2fc41cd902b0b7e39d47f7404998fe03bc679813900720544015809b0196012405d8b670236)) (q (ReplayFast.packedGroup 6 0x21643cd80b31492005408a84650a9213fc42c83e900d20f4c3ef87a30eee029c22284cd0f021e5428b4015802a292205dca1f0a021c0c49e4015802a285205bc5a9143d005623289bd0a4a0fa41c984ff0b6e1cd42a487df10b201a43cd87a307a61e2c3bb8aa70902029c04c810911de00543c380f10167123470c401581aa00dc3b586bf089a02bc218842d0f6e0dfc10e8014814f119427f8393090204f423d409388ca087c1458337067a1cec39e8ed30d52388423c84ea8033191c00c408388c6149c31e877880ff182c855407d8fa611ea00cc15d003101ee1a3821f046501e60a480528033006414a4077803209ea02fc01909a1015e00c82b080ab00641a8405380321e3a028c01900fd012600c87fa804b00643f440238032024a010c01908b1007e14482e28033006403b807d11e21174530828e8033007c05980a70032014402480571e52268409981a30dd21b0c36b8021016e0d641ae887f05b6028c1b58001048620fa010c2dd04d2413200fc8ab0033226c03c801900ae01440248361016d00662f0805700a2020c00f8019106620bc2b580491bfe381c21788248033007c00c8051004201540248247014d00861a985e10046014c48285d706aa21d42058317036a458c17e831f11c2215446782870a222324451834500bd007e041882906aa07ac2f0805300f60bdc43540198106006400f80bb0bc2008441d882f0b9e02fa010c5d3017e229a00fc0190106008400f8023004a209445080558bc201542b5889e80ab0d4c02a8051002d006604185e100a601ec00c80bb0ba202fc41d891906aa0bdc43d40bf817e0d4c2f0805500a216a419f827d069e242441b888d11a222f42948527044216c419a8e76817f01dc03d82848177234c489401980f617840418077050a02ec00c882f102209c400040bb86a6244c1a783748033015c028856b00320122041c3530bc2015c2cb85e50c16193432187e30106244c48688a7119602fc48c40838bc20d4c2f2864300a20154131826d010602ea05fc56b19d5020e1a9805100aa098c2f286430c9a18d413683630bc207ac05f80e50baa020a072c52706660d1c40a88090ad610d440340bf90e2029c16e80b281070d4c3128875102a0a341718083119d02ee451889f114a200c2e783470c4901e603c889a81670144024805700a602ea03cc0b300f102ee5318cc680f3029c028804900ae02dc1238079105102de6e8842f1b9d02ce1b088f0814f0144024805700aa35742178d60814b40ec37b86c8814736642178d92811f1414040408382ba06a203cc05500a20c22039c46b0cf6191c38340718aa62a22037c17f098e060a036c7f32151017e110822280bb24ac1a3899e80b303dc09690d308810126024806d18910126610802300f60174041805d00a63064099805718ae0154619807900f600ec0fe805918a6017c19c8c1500921b442c985a718b5017e02a8c3300ba014c60c8bc9045e07d402f405980aa30cc0fe803b00a63064099805718ae01641e2806f179218a411787cd0d5e07d42038615182a31848158169183501be0378c1500ba0ce2037c055186607f401d8053183204cc02b8c5700f201dc03d807d00921b444fe85a707f201c462d405d80ae315c0298c1900f201dc03d807d00ba305403786291342164c03989fc80e31064038407387f2106462980718aba3182037c29b00a6306402e8c150b561b4401c813300ae315c02a8c330cee319202ec29b00a63064099805d1886015c62b80551866009403e82b9185201bc0388bc9045e099429c86fb078a1af4629907d016501c603780551866017462182b9185207f401d8053183204cc02b8c57004a01645378c5b044a2224629406f8c52035c0b2800100ba310c1b581a880db308402e8c4300aa30cc0298c1906ce0db462780730001017602a805318320aa4036806f00e2017460a407180de01b402a8053055230cc1008c19026a01c40b28c21183629b4223406f804601ec14d806f010707346144071984201b402a805305523064314868280df01b40298c1905460a7c60a8c4902e2059c610862920d6306a036c0531832015c62b807900fa121424884d518b9017e19c8c1480bb28e40904049854a16aa023c04d1e2900fe1c28178805702dc00388648013100437840038dc21b5c3c486e900da03c2000ccf3005630f40018cb1000235f401f8bf101a2011c6bd800919b2063409b8d81091e0124426841303c235ca024c0011afa000c658802b187a002466c818d1b02123c679803f17e2034407d8d76801300ac61e80471af633cc01f8bf101a2002430a80011afa000c658813301ea0e6c1fc884d1aee3b1c8234047807e002430a80011afa000c6588cf3008e336450484270105011e0008d7d07a633cc01f8bf101a2000c658802b187a06346c0848f00b500fe01f80471af500fe0158c3d007e12140008d7d000632c42488d771e6635cc0048749109a106483b83f91afe0dec23981f2808f00fc0158c3d000235f40018cb1091e36040cb8d6f031a336467983a302e20cd46b5403f99e6000c6588133008e1b5c374805f005630f401f80470dc21e240008d7d000632c4426886d1aed00fe02386e10f1200046be8cf3000632c4099803f19b2020c6bd88bf1ae60f3c078403f808e1b843c486dd000235f467980031962) (ReplayFast.packedGroup 6 0x4548b48e6b03d603dc0dc81d10cdd022e0078dbb095e12d40208cff0092370c24280871712022c1fc80a51b7e1054209817f030603fc0408a9703a2113a052c14101b2132c08a853a8117003c83a8dba801f33fc0248dc30282121404383c901e21e043c187530c2a1bcc1d68db506f6003c0528dbf07be0e7c67f83f9082a022c5fc40a5890a021c0248dc3079233fc0a080411b9203c43c0875307661e1c3b5800581b20014226856d1b9501260528048813b034404e8bf8814b04ac02c4049810204540f584cf010e33fc06a8dbf014a337c0af8c4901c2064406680d71ad601241b940cd81aa36fc0a4808719fe02942548dbb0956127c0668cdf02be040462440a5810e33fc0c28c49019602946e3816902da170c64340d5890a12a406a8dba819b2e2401c803b019a321a06ac3c7010e33fc13c86f10dd20fe43a9909320da36d41bd8fd2814b12a46dd84850256029402cc14919fe2e2409f81391b12016464340a5810e33fc0208dc9034a1ba437787950a2a138466f818518920ffc1e58dca810f03546438cff00823724052808719be05e40be80ef01f636fc06c842d0866397c6dd8c491e6603748b4888511fd03ee64380e5117e1a1c72f83e322d1021e05280411b92061c07f818502ba31242248433063e160c6df808702590296095812719fe03546438139007201046e48081022a07ac07d84a9014a36ec624842d1b7e0394080c581034a07ec37789491b9503ee3238c871b8645a423a8dc701f608b433540fb9b9236ec25b842d08da40cc6df40e59712035c06880cb1ad62fe46248f9d2046104420d81ec817f036405f40d59cd606e406a80e503020a3c323866a81cb3dcc14740d59cd605140208dc9171203546dd842d086e36fc62481910b020dcc18c805881ab12a4080906114660e1c12440bf82820f4c23f40a78a9e2782052c0411b9210dc5198dba813f3ccc8b4406987f24322020c09f19fe01046dd80690312065466f8daf014a064c62480a70272321c0c08e6b06360402053c81d048e35541758a32814b33fc04f80690312337c0ca8daf014e370c0a081a50dd21b0c0c98c4901362074409904d047635ac6aa821905d6401c0a34069832a0dca020c0a51b1201040348c8719fe04e405381a50dda23046e540a58082062466f8069190e33fc09c80390292027c05381a50dd21bbc36190511b7e372c82585a70cee082c62481fb1aaa35ac421825305d6432a034c18919be052404f8b8901ee06540c081931b5e0b3c6248069028e39ac1808d5505360ae46da82471a52372c29b80a480d3026c67f8d89027e057c4308245085e091c6b58dbf00d23552020c09f19fe029c6e18141008206540c08189032636bc1678cdf034a3124376881d0e5e091c6aa82eb1b12253c6e540419b860f2467f804f014e321c05f818919be03bc0ca8e5f22d233fc0538dc30282062466f81a50dd21b0c6d781931892412c4098dbf008235aa05fcc87007233fc6e18141017e3d4204fccff014e027a066cd2904d639aa053c0cb0326312204fc4a51b8612c46dd83c919fe121402d40898792022204ec0cb18923e740658c49013a035c6b580d91b7e031c5c484110836029a00ec1071b1204fc5c4829b1dfa03346d7801d0dae1ba48758e59018e036406b80cb17f236fc6b58c49013e095c12781f8819b08ec09f90171aaa0b6c1008a230dda43ac065818b189102fe6c4820d1b9502ee7998dba816f036453740b3864e1f1c16240a783da0312049ca4f09a9010610c83df01ce010203ec3e309a901a61088052800b03642168004802b01f400a850d149201f4049806915062a82034caa112ae26f41a485b50fda1f9c22d871f0fde3bfc23289bd11de070c38189970722029c34d821f1fde386c54082d900d1029e38f83ee812713f42808abb133a2a8203eca49002a01f44e5833f1266087c2d685250fb6273c28086850fce26a41f582c880fb292423285350a4a0a2c049895f17f624542dc8343043e02cc55e85010d0a1c0c4cb847d046201f43f787ed0722083437a8eff0e3e196416c8a810e620aaa049c28b1492119400a83f90a4a02cc3ed8aa112ae23bc28080a701261bd2053c21f038616b4145879b0e161c747848817128a2a0415589210ae215cc08580a681670cfc00a40938b5a1a143f6871f0fde3bfc769828b0386087c381847d046215bc54082ab0ae215cc05f407d85160d1478440698cb208343984015802a26f42928a4908ca01a444a8891127a16e40e1828b0686087c03e80b3064a2a0411b820b014e024c058810b0d7a0aac19b87050e421c740a98ed308b61bd429e8fef071e1a8435b82df048202ea059c3430516070c2dc84650e1a3bfc3a8871f0d361fbc29e82ab054e11e432c8f59016e2872053c21f06860a2c0e185b908ca1acc35e80a7016608dc386870b0e3e1a6c22d82a71fde196405fc2d90e6102ee2a681e68167024c05840a7843e0d0c14581c30b720cdc40d8155016101f6232857507ae0f442b48571143a01f450c8a1b0a0209dc50f4093868602641f6809280d329244de8957019a2954550401580d226f400a879b128a24f200ac069137a005405383eb1401029e50284650b5a14940538a1d1fea274c14588790dea25b431b86531431029e50285a9017501a64de85251492119427f85490fbe)))) (q (q (ReplayFast.packedGroup 6 0x1fe40be85c500a20aec0c3812f135e12540c787c31116016420a808108a6121c64284791b650166229888b1b7a321467e8d871aa636e406c8039040229ba013c283029a445c028802680af0124002837305060a0402780090042166c2d481b90a5606040a68865004a007440080511c5a128c1098feb219a05fc15d815d031e222c7578d0f0bde317c60480710da90016027804900420024141800500ae052402880270259015e13f800500920da4214888080a317141408025003a0f842fd401b91f2391c014801b017100160278021001200140bd8ad506d209fc22888ea800b0da4027828305020024024802104fe16a40c0814d10ca007440084a30ab61f940b38171206e13e47238eaf000a23cc4e8404f8ce60126195836d008f16a422980028043166c14082830b520af4323805f008e0db4010832f0cd60c4c02485f50be6015c1ed80a102c612f4735817915ce060a024c64705060a0402f804704fe002401083b51c8e0dac1b6884f057a075424285a90cae223c32e8da719f236a46938d4d1b5a050406c803b040e013484f404785020a0c02f867280130d641908373069616a4190837321ba0a041418ed50ce6128c03f80090292001c029880109aa156c3f283e1008e13f41988eaf0b8a107a023c2810292014c2ad81d709aa0a0c40084c306e6385c1a0827f008e06242908f4500922a8406d86850fde1fb476987ad0ee62924027894114020e844d4404f809e281c2f48a18809f0e4c7a38a6a809328dc55980db0d0a1f9c5548a170ec2264a023c3e109e607bc445819f02d605bc2d98071008619d44ff4041808219f41a2805c808324e41a1899e803b014c339400f80ea08f2002c5bb0009002630582b4800b35642dd8cc105b63632001c00f0012370c0028cbd0006321c076813100722e1400e804108e2011c6dd83c900921b3c36d87851f26043418884cd05121e947fa8307040e3ba2024c003190e001465e81310dda069467f4047803a000c004804122d2370c64384751b8e41d42098dbf017e33fa020c005197a000c7d38c86803b33fc00e8005197a000c82b8c86803b00246e18005197a12446dd84850006027a004c0091b7e001465e8003190e007404883c307c20f7402387bf138612142698041001233fc1678dcb000a32f40018c87026200e402580491aaa06cc694820709b1012601c804b04062b2a023cdbf0006321c36b86e900822ea467f404181b233fa00ec0091b7e001465e8003190e04c467f80d90082337c13c86e90dae1efc242801c808333fc0018c87001236fc06c8005197a03b40988041090a2d5408f404199fe00246df80d9000a32f424d903f000a32f467f8003190e36fc06c8d8905b63554899829b202e3bf2004c00307c60024020868702f10106004800302f9002602084850006321c0028cbd19fe3e9c023800917f205b420a8dc708f236d2023c041090a001465e8003190e03b4098811f0dae1ba467f83e30aae2ecc5fc404199fe02741f1801d893636240028cbd0006321c07688c721d63bf400e86e90dae270c16782db1fda3552004c005197a000c3ad8c86800733fc00485110082011c66f80031b8e05cc5fc809901a200dc0018005197a03d46e181330096020472e8eeb0caa40fc0d28489098a01243748f511b6a1b8c1fe838d02ae1a74273821f051a07640de81b08007001465e8dc3026602042398db50092000c22340499b86001465e8485092202ea023c00919fe05a46e38081152e05943468bf901a2001465e8133034a05740c686eb1d5e01a46244041829a001465e8cff026601040b4817319be2fe40688655034a1214375886500fa18546da858d1b7d01060408a97029a00240028cbd19fe04cc0258b891b8e01046df80d9008e184430c849d09aa21941e183dd1b6a36ec6e5866d007a0df420080491a52081c7918954808f020454b8b89008e36240e7866703a1011e0208dbf029a001465e8cff0266012c02384d510ca0f746da8dbb1b9600f410680b6808f33fc0208dbf01b2371c0028cbd090a41ac66f816517f21014027404181022a5c08a814d0012001465e8cff02662e241f184d50126121424e80411b12011c88b80f919be03948354047853606e41358051000208ac06b83288083073c0e8400999fe37240208081022a07ac0238dc70d1a002424291711d5e0fe404e804f800a32f409981a520d61a4466f816517f100260238dc7029a001465e813309aa21941e183dd07c636d46dd8dbf085a0022023c005197a04cc025816919be05cc5fc803701a219540d2843d090a1bb43778dbb008e1acc0a68005197a012c5c480611b9608340428d891a5201260e78fce808f372c1e883d51b6a17c46df4041800a19246e18cff000a32f40998003088e337c0b28bf901a2016c1eb8dca801f027467f40058102003c0438cff000a370c0a4828f1c6a221426a88ff07860f841f18dbb1b6a36fc6e5804f007a03640208ad5025a016466f802d072a057c1058203189235ac47d8d54808333fc1fa8e6b190e04e40d286ed1b960fd47358c87007223040238d8905d63552002ccff0282130c00780870082372408a828f0092321c8b484751b8e3ccc6dd83c90916034c3c087870ea61dac1d983ad06f640cc0028dbe809306047b98e6a801f2e24024800f1b7612d4257808b0102) (q (ReplayFast.packedGroup 6 0x5e01680211d4a00bc034805f006a0eac00b8dff00361594406401780423a9403480350c861a542c785e51d4640f41e083bf006202743399113101a159400b402f8042190c7518679006613f40178033007202042808ceb1eca14745124039806613f401086430d2a16747b285111d4a3a8c33c8043075600bc01c84c3006a00ec6c9866d0946020471a81b90a0214140418bb5136e29dc507829d1f7e13e40b28c8c807700d42ce858f010213f42828e350936283c5da90a2807313f4321866b062619cc00d8df7037202042808475191a013c27c815914ed00be1e08ad3203e1f54017867303a200ea019c02d0042190c2f28ea51d4600cc6eb8e1100860eac6fd903d07822b4c63080310ce6091c8898d64806700cc01c808080673a9402e83f100423d942888043075600cc01a85650036282c38c82e680673a9401080431eca00cc02b80468067130c019851d14ed01760108ea50102118c01c804300ba011c26180330a1229da023c63d1eca14443218ea5003619ac543861303723d0c0f48047136e0a244f3405d9d4a008404080390086118c7b28511006a16bc2b2801b201214245394043945600d42b2801b144d00e601686431eca3a9433c803914560edc3f787ad04de003c4ea4039a01e04143d486a51e860b5c1db828714ee2a1c2778706805b008432185e51d4600b401a805d130e25c42d78039201e1ea4352867f0c8617947b2851d00fd00e62b2801b130900b632185e51d4a2622007cf7d001e3b6a010c51f1ec9004e5fb80131b21001e024828f001e001c1b6834115360b945358957069626f4145806304da00845958a8d0fda216c54a802b9de20202010c1c300f5003e024860106da0a3c722830b11261354339400786d2001c1c187a10d320c7c47580a10616037c4734007809201c4003836d06d20d041a5800f008600e40e58021051e00243874021839609b40968181005a03ac86a802113da26f4015828b165e255c031821f0b7a389411987ef0fda23bc53581bf1dfe190411a84691d720264373402199ae336c6378ce119aa080416a86d2801f0d2c1b68369034206740e5815105e6003c033899b004224da038c0710292001c1b48341033a05440ae888b00c602044ab84e914f901c61b68673051d010e0c2803986d2067c0b5807106da0d2c0b7815d02ce001c021888b007202942bf404386d2067c0ae800700e20db40218ad511160bd2021c34b02ba05ac0b7800706da0b3c0928077051e2c6c0218822807301244de803907f20e243aa407186d21a64050403980721a9c42289f7212d010e32b804307c601c4067888b1a1e36744f18ab8800f0a3c1b680070ce5029658d828e814318043d0831f06160ea204fc88503ed02761ce8540812705e420c817c80b3016452c40458a4a0112048c5411e663cd2047c5e719ee310c5fb81a7161e18a404b822f0dd60e946928615042a02c4142844501ce3662045c34705c5014e0a68052807700ec040404181c60102043c0e302310216071845280ff038c0e9407d81c61f6a03ac0e313f501c60718eae80df038c4c0406981c62a62033c0e313d501960718a9280c7038c550406181c629a202fc0e3145d0176071898c80b7038c4e7405982222ada02bc4630101011623185e2807b36846cc840517ed00ee0228e0b084a37a2019c63d0065008610f8020807330fc60882a31849004600882b2805700e401d803700ce018c015867117a6016429a8c9b007a0fe420a841d19223c84471824d0afa17ac03d880a807b00e401d802b18f219c401e803717a60ec402b88bf0bf9016601e8039007600ac63c867111aa0b3463d805900ae02a464d84b911b6323202cc03d006e00e40158bd30ce21074040811503d628d447188311031015e4418039005600dc5e9867111be15ec6488445112d00f601e8037007200ac5e9805702ee299c147405780ae220c01c802b192e0d3404788e280af00f401c802b006e2f4c33884151152015a01ec037007200ac5e9828f007a05dc195852a807b00ec405826d069a01ec471402b806e0174015829b00b62fdc126806117c100ae425803b006e01745f3803d17fe016c02c8e171016017c001802b0ce610240f5405f86820d2471f88e280bb01740dc829b00b600f408b828f0cae017c6c88d0500c3018c03280670651017e339866d07c2024a02dc05b0102045419581ea80b7016c02ec171051e000c0b9868d1062238a02dc037007600f45ff8be715be0eec15c83fb1f9e0a3c02d853f02c2191c461405b890a39ac799882c80b30164425837906ee0d3c1a9880b154a238a02cc2f9006e00ec5f382bf06f1015e2fe88de809f052c8924049800a0a3a022ce0b08ea1bfa010c5bd0155006e321884e800b298400240098c26142a002c01b001216a400284fd04fe223c027401b86960124339800900920014022823f04fe00841488ef70a56041c0dc84fd09862194716866d00363fac28881bb01022a3402b89d314322804503828d0105015e2418f8680a304c408740118c3e0042023c63d08550116010804905060a0400280470a5609fc2e2850902d2045c0b985210182009400e804507c219ca027caa112ae211c11840278552310a00dc15d050619cc25184fb0fd6156a002c28300120124010827f0b52013c002837300ae01bc00d8ef7004e) (ReplayFast.packedGroup 6 0xa3c00083611535000e41080030c71001679a911d1e66405c317400386b20a3c1b58369000e061c001800b042a0d74002882b02f200fc0c084ab0cd9000e1b4800300120214003836906d60b1c0c08f61051d00261b580b5051d001e004800d001e32b4100804d1946001c5eb80d1006e12cc005821506d2000c0d185870dd61bb41e186150d9a004460c8097074a425c22183f91996333c1f983d1198e3e8c66240118316210c64f871118d6045c042400f86ba003c005400d86ba002c006800f86b23fb2006c009001a08041068d66801b003c1ae8007001212cc005821506d2000c0068285018e039c00890eb0dda1cbc0094011809612cc16782db1fda2fb46b080371ea6359a006c00f00960d7400380090966002c10a836900060a0c00682cf05b63fb45f6803701a243ac2c386eb07861b34011887318f605346b183d71acd00360078007001212cc00683f714b60da40088002801b00241b4800303160034009c30d00230a6c1ac8040801b1cac39786d70dda003472c8bda801f0d7400380090966002c1b4800306d6003c009818b19a603d400883590ee201040d786de802700240088013009634546858be11842025c1fb8037001600241ea88fd208a1af414d909720de012486a83f91a0a224c2a840138016085407380490509001e1ae800b0092001a008c20d1a29003e1678903166d002e00483690006002c676829f06d6003c05e82c5052613246778011166e061c0c88cd300262f841fb822f22860992009c00f06d60da47f5800b058602f416282930992004459b8a0d1a2a06046778361002e004c2548d090ac2153c02c401786ba012441540138e3607aa008c00f00160da4001836b017a0b141618ced126e08bc5f0816519a605cc6888055022e0a4c2648cef1fd60024102829f06c234545068013061a0c3c259871b032a004402484a906ba344c4158d090ac2138405340138e561cb438086f903ca27e2007c00906d2000c0058ced053e0d84499800f00120da4001800b19da0a7c1b0805a801f0da41a38002801700241b4800300160a7c0078205027e068c376872f049a0c52007c00f04aa062c06383590322065c00988f90052135a009c00f0322062c068800900160da4001829f002e30345eb8bed17b60b6c009401794a6003e065835900120da4001800b053e0dac1fb89a115d60d74632801d1866003c60c80270dfa01ac60a86df02ca003460d400f95d60d741b48187001e005a00ec585042206dc0e4882a801f05140074017832a318c0c38c1b06ba161457583690006005c007817301fa31842708086802f0da41b58feb141a0d8455d4013811a01ac36f400f812605f411c88930ab1002e1ac835d002e346c004895b027e0da4001836b0016329c16d804105360b0c007830d02ca062c39786291d81002e0058893001204fc0c38191032a33546148d3d01360cb41608d34801700241b4800305060a040098187032206540054013802e346c004836900060d841b58ca705b6010414d82c3001e062c009401786d209441b5829100060d8403e400b827e30a466a800b1a7a026c0af8145065a10dc0118d3507b634c2009c13f0006329c61480cb21d61bb4397801312b6346c16d830d053601d2009c0f910ee445c3398aba801f04fc4ad8ca719aa346c16d8a6d0119002e66a8c2907b231e2004c36b19ee003c5fb80090316063c0c38c431b462c3c65c80cb03461ba437586d70d9a002c6c98013116a05946414013890a05940b68c831b42014400b400b8196068c37486d7086e124c1d2800b11ad00261ac836b19ee336c0098cb9032206546218da30196002400e81131f29007621b8a331b2500261b58cdb002632e40c88c43013633dc06581951b4600240078bf71b36050454b8089065a2ad46c98d9919062e441ed81450049004e1b58cdb19ee0d840998013032e310c06581a30dd21b5c371844710ce121426f8520802f3ccc6c8401386d6046c007815b17ed003e1b58cf701a202b41b4800306ba005c0d38d990dd21bac3618615001e08bc6928215003a004c1b4800306d6179c079808e80270dac67b80171b32069c37486c3003a1bac30a86d706ba0d840098283153500760c88195188629746d1401399ee03440568cb90026002c07a80ed0162336c64181690079004e65c8cf7161e366406880ad023e121400e8c430316065c0628cdb1b46025472e843d00260fe483a8d92803b3664056809720ca004c79980a2802f0dac1ac835d06d2000c67b80d1034e1bac30a800f045e34947f68d4b009a085437680371b4a0bc422a8d9b00a601e46418cb901da0d0c463400986d633dc1ae836900060d840028009034e33dc5fb80d10dd61854007822f0616224c6928215003a210c6cc8c43212e0fe40f8400fa05202bc66d80970316310a004c36b06d2000c007800901660212007c35d000a20aa003c215105500067518ea50c8617940108017000200d44bf8a7100360c844ed809f03be0d546ad40019d4a008400b8a650c863d6c00b80210bca3a8c0038001001e428400d837505fe0d0400f8271126a0cec4a3401f80de25f44b7897912ca25a4492863f003d001e00386430bca3df47ad8017004201844bd89ad052e276200dc373000e0dda00bcea3002e3a943218f650a2242840328a8f0b5e28a453a89910101))) (q (q (ReplayFast.packedGroup 3 0x29ac32089bd06920a2400385af14621744004858f0b2a17240028013152a17fc1f38527075629f410f90150f723ff40a884be801300040038a310ba229ac32089bd06920a242d78091152a149c045821f14fa00247f7833d02a2002c3f686b91ec60f9427e833109ee1184301400b8e3e1eac2f482d501d100260158738800f00040038009001a002c447801f137a255c4c78a95146216f410d81df0c7e092a00fc00113d900760008a8c80370c8400d40178002018a009ca15000300041474011800e2082007c063137a255c4cb8a8c800f0124003400d8c56001a005cef3000d00262e0800680030d8400040079536) (ReplayFast.packedGroup 2 0x11ac2e39171002613f414780810726006400080030a6a003a001c003000b0a3c1ac801a80070a3c00b8003003a00044de8957000e00147f7873f00d90016000801f137a0a244ab800506a6223c17281290186002453e8a3101922a5431f808a801304a40398a11053216542a14005800227b400089570002)) (q (ReplayFast.packedGroup 1 0x1453e80810002018c0008a97000600540088a310d5a255a002c001002e255c000800513da00040018081000e00240228a6a80131fb411340078006) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24543 : (runProg 6 (evenMask 217) (s24543,get4 s24543 0) p24543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h48 h58 h63 h64 h78 h79 h86 h96 h103 h106 h112 h116 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have good : Claims4 f s24543 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4142 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z978 4),(R (R Z5662 u63 63) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1935,(R (R Z6868 u64 64) u128 128),Z1935,Z1935⟩,⟨(R u57 Z2920 57),Z7837,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z165 68),(R Z4474 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1226 96),Z5825,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2161 u58 58),Z7124,(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z4692 u63 63),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1396,(R (R Z6168 u64 64) u128 128),Z1396,Z1396⟩,⟨Z2354,(R Z7461 u80 80),Z2354,Z2354⟩,Z3498⟩,⟨⟨(R u78 Z703 78),Z5283,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u65 Z1689 65),Z6558,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2722 53),(R (R Z7686 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4194,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 (R u29 Z1038 29) 53),(R (R (R (R Z5710 u48 48) u103 103) u106 106) u112 112),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨Z1972,(R (R (R Z6945 u64 64) u80 80) u128 128),Z1972,Z1972⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z207 65),(R Z4538 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1300,(R (R (R Z5852 u48 48) u63 63) u112 112),Z1300,Z1300⟩,⟨Z2220,(R Z7191 u80 80),Z2220,Z2220⟩,Z3321⟩,⟨⟨Z517,(R Z4731 u63 63),Z517,Z517⟩,⟨(R u96 Z1427 96),(R Z6298 u80 80),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2448 u103 103) u112 112),Z7512,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3568⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R Z5326 u63 63),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨Z1761,(R (R Z6628 u64 64) u128 128),Z1761,Z1761⟩,⟨(R u117 Z2747 117),(R (R Z7729 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4254,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1134,(R (R (R Z5769 u48 48) u106 106) u112 112),Z1134,Z1134⟩,⟨Z2030,(R Z6990 u116 116),Z2030,Z2030⟩,(R u57 Z3015 57)⟩,⟨⟨(R u79 Z315 79),(R (R Z4586 u63 63) u106 106),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1334,Z5954,Z1334,Z1334⟩,⟨Z2241,Z7261,Z2241,Z2241⟩,Z3380⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5147 u63 63) u86 86) u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1500,Z6377,Z1500,Z1500⟩,⟨(R Z2607 u116 116),Z7568,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3613⟩,⟨⟨Z877,Z5404,Z877,Z877⟩,⟨(R Z1817 u103 103),(R (R (R Z6712 u64 64) u116 116) u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2780 117),Z7759,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4312 u63 63),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1175,(R (R Z5796 u48 48) u112 112),Z1175,Z1175⟩,⟨Z2083,(R (R Z7033 u64 64) u128 128),Z2083,Z2083⟩,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨(R u68 Z367 68),(R (R Z4658 u48 48) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1363,Z6062,Z1363,Z1363⟩,⟨Z2299,(R (R Z7369 u64 64) u128 128),Z2299,Z2299⟩,Z3430⟩,⟨⟨(R u79 Z638 79),(R (R Z5191 u63 63) u86 86),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z6454,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R Z2663 u116 116),(R (R Z7622 u64 64) u128 128),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3680⟩,⟨⟨Z938,Z5483,Z938,Z938⟩,⟨(R u68 Z1859 68),(R (R (R Z6792 u64 64) u80 80) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2843 117),(R (R Z7802 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4156 u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z987 4),(R (R Z5680 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1943,Z6878,Z1943,Z1943⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z7843,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u68 Z169 68),Z4494,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1239 57),(R (R Z5840 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2193,Z7146,Z2193,Z2193⟩,(R Z3205 u128 128)⟩,⟨⟨Z450,Z4700,Z450,Z450⟩,⟨Z1409,Z6182,Z1409,Z1409⟩,⟨(R u78 Z2383 78),(R (R (R Z7473 u64 64) u80 80) u128 128),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3505⟩,⟨⟨(R u79 Z744 79),(R (R Z5294 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u65 Z1703 65),(R (R Z6568 u64 64) u128 128),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2732 53),(R (R Z7696 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4228 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1087,(R (R (R Z5733 u48 48) u103 103) u112 112),Z1087,Z1087⟩,⟨Z1976,(R (R Z6958 u64 64) u128 128),Z1976,Z1976⟩,(R u121 Z2973 121)⟩,⟨⟨(R u65 Z214 65),(R (R Z4550 u63 63) u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1311 u58 58),(R Z5856 u63 63),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2224,Z7221,Z2224,Z2224⟩,Z3337⟩,⟨⟨(R u79 Z532 79),(R (R Z5072 u63 63) u86 86),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u96 Z1432 96),(R Z6322 u80 80),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7530 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3579⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R Z5372 u63 63) u103 103),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1771,Z6653,Z1771,Z1771⟩,⟨(R u117 Z2752 117),Z7736,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4275 u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1151,(R (R (R (R Z5773 u48 48) u63 63) u106 106) u112 112),Z1151,Z1151⟩,⟨Z2040,(R (R Z7000 u64 64) u128 128),Z2040,Z2040⟩,(R u121 Z3029 121)⟩,⟨⟨(R u4 Z335 4),Z4608,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1338,(R Z5970 u80 80),Z1338,Z1338⟩,⟨Z2258,Z7279,Z2258,Z2258⟩,Z3386⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5165 u48 48) u86 86) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1518,(R (R Z6398 u64 64) u128 128),Z1518,Z1518⟩,⟨Z2611,Z7584,Z2611,Z2611⟩,Z3633⟩,⟨⟨Z888,(R Z5411 u63 63),Z888,Z888⟩,⟨(R u4 Z1827 4),(R (R Z6730 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2785 117),(R (R Z7767 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4338,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1180,(R (R Z5800 u48 48) u112 112),Z1180,Z1180⟩,⟨(R u57 Z2097 57),Z7042,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3094⟩,⟨⟨(R Z384 u80 80),(R (R Z4668 u48 48) u112 112),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1373,(R (R Z6098 u64 64) u128 128),Z1373,Z1373⟩,⟨(R Z2318 u61 61),(R (R (R Z7397 u64 64) u116 116) u128 128),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3469⟩,⟨⟨(R u78 Z685 78),Z5213,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1634 96),(R (R Z6490 u64 64) u128 128),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2669,(R (R Z7642 u64 64) u128 128),Z2669,Z2669⟩,Z3691⟩,⟨⟨Z950,(R (R Z5491 u48 48) u112 112),Z950,Z950⟩,⟨(R u53 Z1879 53),Z6808,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2865,(R (R Z7811 u64 64) u128 128),Z2865,Z2865⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4172 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R (R Z5690 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1954,Z6898,Z1954,Z1954⟩,⟨(R u121 Z2933 121),(R (R (R Z7851 u64 64) u116 116) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4509 u63 63),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1265 121),(R (R Z5844 u48 48) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2198,(R (R Z7162 u64 64) u128 128),Z2198,Z2198⟩,Z3209⟩,⟨⟨Z464,Z4714,Z464,Z464⟩,⟨Z1418,Z6210,Z1418,Z1418⟩,⟨Z2401,(R (R (R Z7485 u64 64) u80 80) u128 128),Z2401,Z2401⟩,Z3534⟩,⟨⟨(R u79 Z748 79),Z5300,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1726,Z6581,Z1726,Z1726⟩,⟨(R u117 Z2738 117),(R (R Z7711 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4238,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1097,(R (R (R (R Z5737 u48 48) u63 63) u103 103) u112 112),Z1097,Z1097⟩,⟨Z1985,(R Z6969 u116 116),Z1985,Z1985⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4563 u48 48) u106 106) u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1319,(R Z5861 u63 63),Z1319,Z1319⟩,⟨Z2233,(R (R Z7237 u64 64) u128 128),Z2233,Z2233⟩,Z3352⟩,⟨⟨(R u4 Z548 4),(R Z5082 u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1444,(R (R Z6342 u80 80) u116 116),Z1444,Z1444⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7551 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3585⟩,⟨⟨Z833,Z5395,Z833,Z833⟩,⟨Z1789,(R Z6682 u116 116),Z1789,Z1789⟩,⟨(R u53 Z2756 53),Z7744,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4291,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1160,(R Z5777 u106 106),Z1160,Z1160⟩,⟨Z2068,Z7010,Z2068,Z2068⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z345 4),Z4640,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1342,Z5990,Z1342,Z1342⟩,⟨Z2278,(R Z7295 u80 80),Z2278,Z2278⟩,Z3417⟩,⟨⟨Z599,(R (R (R Z5174 u48 48) u86 86) u112 112),Z599,Z599⟩,⟨(R u78 Z1545 78),Z6414,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2634,Z7593,Z2634,Z2634⟩,Z3641⟩,⟨⟨Z914,(R (R Z5447 u48 48) u112 112),Z914,Z914⟩,⟨(R u4 Z1834 4),Z6745,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2809 53),(R (R Z7786 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4352,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1186,Z5807,Z1186,Z1186⟩,⟨Z2140,(R Z7070 u80 80),Z2140,Z2140⟩,(R Z3102 u116 116)⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4672 u48 48) u63 63) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1387,Z6114,Z1387,Z1387⟩,⟨Z2325,(R Z7428 u80 80),Z2325,Z2325⟩,Z3475⟩,⟨⟨(R u78 Z695 78),(R (R (R Z5261 u48 48) u103 103) u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6509,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2678,Z7661,Z2678,Z2678⟩,Z3707⟩,⟨⟨Z964,Z5497,Z964,Z964⟩,⟨(R u117 Z1905 117),(R (R Z6828 u64 64) u128 128),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2883 u64 64),Z7819,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4182 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),(R Z5701 u63 63),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1965,(R (R Z6916 u64 64) u128 128),Z1965,Z1965⟩,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4526 u48 48) u103 103) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1282 u93 93),(R (R Z5848 u48 48) u112 112),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2213,(R (R Z7171 u64 64) u128 128),Z2213,Z2213⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z490 u106 106),Z4724,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1422,Z6270,Z1422,Z1422⟩,⟨Z2439,Z7493,Z2439,Z2439⟩,Z3546⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z5311 u63 63),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨Z1736,(R (R Z6598 u64 64) u128 128),Z1736,Z1736⟩,⟨(R u117 Z2742 117),(R (R Z7722 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4246,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1102,(R (R Z5751 u63 63) u103 103),Z1102,Z1102⟩,⟨Z1998,Z6978,Z1998,Z1998⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z277 u86 86),(R Z4570 u106 106),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1328,(R Z5868 u63 63),Z1328,Z1328⟩,⟨Z2237,(R (R Z7247 u64 64) u128 128),Z2237,Z2237⟩,Z3359⟩,⟨⟨(R u4 Z557 4),(R Z5100 u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u29 Z1461 29),Z6354,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R Z2581 u58 58),(R Z7562 u116 116),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3593⟩,⟨⟨(R u65 Z851 65),(R (R Z5400 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u103 103),(R (R Z6698 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2760 53),Z7751,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4303,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1167,(R (R Z5782 u63 63) u106 106),Z1167,Z1167⟩,⟨(R Z2079 u103 103),Z7023,(R Z2079 u103 103),(R Z2079 u103 103)⟩,Z3061⟩,⟨⟨(R u4 Z352 4),(R (R Z4652 u48 48) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1348,Z6018,Z1348,Z1348⟩,⟨(R Z2292 u106 106),(R (R Z7342 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3424⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z5179 u86 86),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u96 (R u79 Z1585 79) 96),Z6430,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2659,Z7601,Z2659,Z2659⟩,Z3651⟩,⟨⟨Z919,(R (R Z5474 u48 48) u112 112),Z919,Z919⟩,⟨(R u68 Z1848 68),Z6773,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2822 53),(R (R Z7795 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4362,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1207 u32 32),(R (R Z5820 u48 48) u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2154,(R (R Z7094 u64 64) u128 128),Z2154,Z2154⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z418 65),Z4682,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,Z6146,Z1391,Z1391⟩,⟨Z2346,(R Z7444 u80 80),Z2346,Z2346⟩,Z3489⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z5277,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z6538,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2689,Z7674,Z2689,Z2689⟩,Z3718⟩,⟨⟨Z969,(R Z5507 u63 63),Z969,Z969⟩,⟨Z1924,(R (R Z6847 u64 64) u128 128),Z1924,Z1924⟩,⟨(R (R Z2907 u116 116) u128 128),Z7827,(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩,Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4148 u86 86) u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z980 4),(R (R (R Z5665 u48 48) u106 106) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1937,Z6871,Z1937,Z1937⟩,⟨(R u57 Z2921 57),(R (R Z7839 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z166 68),(R (R Z4485 u48 48) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1228 96),(R Z5836 u63 63),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2162 u58 58),(R (R Z7127 u64 64) u128 128),(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z428 65),Z4694,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1397,Z6170,Z1397,Z1397⟩,⟨Z2356,(R (R Z7466 u80 80) u116 116),Z2356,Z2356⟩,Z3500⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R Z5285 u48 48) u112 112),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u65 Z1694 65),(R Z6562 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2724 53),(R (R (R Z7687 u64 64) u116 116) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4206,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 (R u29 Z1041 29) 53),(R (R (R Z5718 u48 48) u103 103) u112 112),(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨Z1973,Z6953,Z1973,Z1973⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z208 65),(R Z4540 u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1302,Z5853,Z1302,Z1302⟩,⟨Z2221,(R (R (R Z7201 u64 64) u80 80) u128 128),Z2221,Z2221⟩,Z3323⟩,⟨⟨(R Z518 u15 15),(R Z4732 u63 63),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1429,(R Z6306 u80 80),Z1429,Z1429⟩,⟨Z2507,Z7518,Z2507,Z2507⟩,Z3574⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z5356 u48 48) u112 112),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1762 u106 106),(R Z6646 u116 116),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2748 117),(R (R Z7731 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4266,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1135,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1135,Z1135⟩,⟨Z2031,(R (R Z6991 u64 64) u128 128),Z2031,Z2031⟩,(R u121 Z3026 121)⟩,⟨⟨(R u79 Z321 79),(R (R Z4593 u48 48) u112 112),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1335,Z5958,Z1335,Z1335⟩,⟨Z2242,(R (R Z7264 u64 64) u128 128),Z2242,Z2242⟩,Z3382⟩,⟨⟨(R u4 Z566 4),(R (R (R (R Z5150 u48 48) u86 86) u106 106) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u29 Z1505 29),Z6378,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2608 u116 116),Z7574,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3620⟩,⟨⟨Z882,Z5405,Z882,Z882⟩,⟨Z1818,(R Z6716 u80 80),Z1818,Z1818⟩,⟨(R u117 Z2781 117),(R (R Z7762 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4322,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1176,(R (R Z5797 u48 48) u112 112),Z1176,Z1176⟩,⟨(R u57 Z2086 57),(R (R Z7035 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3076 u58 58)⟩,⟨⟨(R u68 Z372 68),(R (R Z4665 u48 48) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1364,Z6074,Z1364,Z1364⟩,⟨Z2302,(R (R Z7382 u64 64) u128 128),Z2302,Z2302⟩,Z3441⟩,⟨⟨(R u79 Z640 79),(R (R Z5192 u63 63) u86 86),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1597,Z6458,Z1597,Z1597⟩,⟨Z2665,(R (R Z7626 u64 64) u128 128),Z2665,Z2665⟩,Z3682⟩,⟨⟨Z940,(R (R Z5488 u48 48) u112 112),Z940,Z940⟩,⟨(R u68 Z1862 68),Z6800,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2845 117),Z7805,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4161 u48 48) u86 86) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),(R (R Z5687 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1945,(R (R Z6880 u64 64) u128 128),Z1945,Z1945⟩,⟨(R u121 Z2930 121),(R (R Z7845 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z170 68),Z4498,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R (R Z5841 u48 48) u112 112),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2194,(R (R Z7151 u64 64) u128 128),Z2194,Z2194⟩,(R Z3206 u128 128)⟩,⟨⟨Z456,Z4702,Z456,Z456⟩,⟨Z1410,Z6190,Z1410,Z1410⟩,⟨(R u78 Z2384 78),(R (R (R Z7478 u64 64) u80 80) u128 128),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3527⟩,⟨⟨(R u79 Z745 79),(R (R Z5295 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1712,Z6574,Z1712,Z1712⟩,⟨(R u53 Z2735 53),Z7699,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4230,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R (R (R Z5734 u48 48) u103 103) u112 112),Z1088,Z1088⟩,⟨Z1978,Z6961,Z1978,Z1978⟩,(R u121 Z2974 121)⟩,⟨⟨Z225,(R (R Z4552 u63 63) u103 103),Z225,Z225⟩,⟨(R Z1313 u58 58),Z5857,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2225,Z7223,Z2225,Z2225⟩,Z3339⟩,⟨⟨(R u79 Z538 79),(R Z5073 u86 86),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u96 Z1433 96),(R Z6325 u80 80),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7533,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3581⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z5375 u48 48) u106 106) u112 112),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1782,(R Z6666 u116 116),Z1782,Z1782⟩,⟨Z2753,Z7737,Z2753,Z2753⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4285 u48 48) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1155,(R Z5774 u106 106),Z1155,Z1155⟩,⟨(R Z2052 u48 48),Z7005,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z339 4),Z4616,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1339,Z5974,Z1339,Z1339⟩,⟨(R Z2264 u48 48),(R (R Z7282 u64 64) u128 128),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3412⟩,⟨⟨(R u68 Z586 68),(R Z5170 u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R (R Z6400 u64 64) u128 128),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2613,(R (R Z7587 u64 64) u128 128),Z2613,Z2613⟩,Z3635⟩,⟨⟨Z899,(R Z5414 u63 63),Z899,Z899⟩,⟨(R u4 Z1828 4),(R Z6733 u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2787 117),(R (R (R Z7768 u64 64) u116 116) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4344 u48 48) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1181,(R (R (R Z5801 u48 48) u63 63) u112 112),Z1181,Z1181⟩,⟨(R u121 Z2121 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3099 u116 116) u128 128)⟩,⟨⟨Z387,(R (R (R Z4669 u48 48) u63 63) u112 112),Z387,Z387⟩,⟨Z1375,(R (R Z6100 u64 64) u128 128),Z1375,Z1375⟩,⟨(R Z2320 u61 61),(R Z7408 u80 80),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3470⟩,⟨⟨(R u78 Z686 78),(R (R Z5251 u48 48) u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u96 Z1637 96),(R (R Z6492 u64 64) u128 128),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2671,(R (R Z7651 u64 64) u128 128),Z2671,Z2671⟩,Z3692⟩,⟨⟨Z954,(R (R Z5492 u48 48) u112 112),Z954,Z954⟩,⟨(R u53 Z1885 53),Z6812,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2878,Z7812,Z2878,Z2878⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4174 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),(R (R Z5691 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1961,(R Z6899 u116 116),Z1961,Z1961⟩,⟨(R u121 Z2934 121),(R (R (R Z7852 u64 64) u116 116) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4510 u63 63),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1270 121),(R (R Z5845 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,(R (R Z7166 u64 64) u128 128),Z2207,Z2207⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z466 u14 14),Z4716,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1419 u32 32),(R Z6226 u116 116),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2412,(R (R (R Z7487 u64 64) u80 80) u128 128),Z2412,Z2412⟩,Z3538⟩,⟨⟨(R u79 Z749 79),(R Z5302 u63 63),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1729,Z6582,Z1729,Z1729⟩,⟨(R u117 Z2739 117),(R (R Z7717 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4240,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1098,(R Z5740 u103 103),Z1098,Z1098⟩,⟨Z1986,(R (R Z6970 u64 64) u128 128),Z1986,Z1986⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z254 u14 14),(R (R (R Z4564 u48 48) u106 106) u112 112),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1322,(R Z5862 u63 63),Z1322,Z1322⟩,⟨Z2234,Z7242,Z2234,Z2234⟩,Z3353⟩,⟨⟨(R u4 Z551 4),(R (R Z5087 u63 63) u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u29 Z1448 29),(R (R (R Z6345 u64 64) u80 80) u128 128),(R u29 Z1448 29),(R u29 Z1448 29)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7554,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3586⟩,⟨⟨(R u65 Z840 65),(R (R Z5397 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,(R (R Z6685 u64 64) u128 128),Z1790,Z1790⟩,⟨(R u53 Z2757 53),Z7745,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3795⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4294,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1161,(R (R Z5778 u63 63) u106 106),Z1161,Z1161⟩,⟨Z2072,(R (R Z7015 u64 64) u128 128),Z2072,Z2072⟩,(R u121 Z3040 121)⟩,⟨⟨(R u4 Z346 4),(R Z4646 u63 63),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1343,Z6002,Z1343,Z1343⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R (R Z7306 u64 64) u80 80) u128 128),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,Z3418⟩,⟨⟨(R u29 Z618 29),(R (R (R Z5175 u48 48) u86 86) u112 112),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1553,Z6422,Z1553,Z1553⟩,⟨Z2635,Z7594,Z2635,Z2635⟩,Z3642⟩,⟨⟨(R Z915 u86 86),(R Z5453 u63 63),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1836 4),(R (R Z6747 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2810 53),(R Z7789 u116 116),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4354,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1189,(R (R Z5817 u48 48) u112 112),Z1189,Z1189⟩,⟨Z2147,(R Z7071 u80 80),Z2147,Z2147⟩,(R (R Z3103 u116 116) u128 128)⟩,⟨⟨(R u1 Z396 1),Z4674,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1388,Z6126,Z1388,Z1388⟩,⟨Z2342,(R (R (R Z7433 u64 64) u80 80) u128 128),Z2342,Z2342⟩,Z3477⟩,⟨⟨(R u78 Z696 78),(R (R Z5267 u63 63) u103 103),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z6526 u116 116),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2679,(R (R Z7666 u64 64) u128 128),Z2679,Z2679⟩,Z3710⟩,⟨⟨Z966,(R Z5498 u63 63),Z966,Z966⟩,⟨(R u117 Z1907 117),Z6833,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2895,(R Z7821 u116 116),Z2895,Z2895⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4186 u63 63) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1027 53),(R Z5704 u63 63),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1966,(R (R Z6931 u64 64) u128 128),Z1966,Z1966⟩,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4528 u48 48) u103 103) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1288,(R (R (R Z5849 u48 48) u63 63) u112 112),Z1288,Z1288⟩,⟨Z2215,(R (R (R Z7172 u64 64) u116 116) u128 128),Z2215,Z2215⟩,Z3263⟩,⟨⟨Z493,(R Z4726 u63 63),Z493,Z493⟩,⟨Z1424,Z6273,Z1424,Z1424⟩,⟨(R u79 Z2440 79),(R (R Z7500 u64 64) u128 128),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3550⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R (R Z5320 u48 48) u112 112),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨Z1738,Z6606,Z1738,Z1738⟩,⟨(R u117 Z2743 117),(R (R Z7726 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4248,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1129,(R (R (R Z5754 u48 48) u106 106) u112 112),Z1129,Z1129⟩,⟨Z2000,(R Z6980 u116 116),Z2000,Z2000⟩,(R u57 Z3003 57)⟩,⟨⟨Z281,(R Z4579 u106 106),Z281,Z281⟩,⟨Z1329,(R Z5870 u63 63),Z1329,Z1329⟩,⟨Z2238,Z7253,Z2238,Z2238⟩,Z3373⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5131 u48 48) u86 86) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u29 Z1469 29) u61 61),Z6358,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨(R Z2582 u58 58),(R (R Z7563 u64 64) u128 128),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3594⟩,⟨⟨Z864,(R (R Z5401 u48 48) u112 112),Z864,Z864⟩,⟨(R Z1814 u103 103),(R Z6702 u116 116),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2761 53),(R (R Z7753 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3805⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4306,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1169,(R Z5783 u106 106),Z1169,Z1169⟩,⟨(R (R Z2080 u103 103) u112 112),(R (R Z7026 u64 64) u128 128),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,Z3072⟩,⟨⟨(R u4 Z353 4),(R (R Z4653 u48 48) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1349,(R Z6022 u116 116),Z1349,Z1349⟩,⟨(R Z2293 u112 112),(R (R Z7352 u64 64) u128 128),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3425⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R Z5182 u63 63) u86 86),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u96 Z1586 96),(R Z6442 u116 116),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2660 u116 116),(R (R Z7604 u64 64) u128 128),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3671⟩,⟨⟨Z922,Z5477,Z922,Z922⟩,⟨(R u68 Z1851 68),(R (R Z6778 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2833 117),(R (R (R Z7796 u64 64) u116 116) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4364,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1213 96),(R (R Z5821 u48 48) u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2157 u58 58),(R (R Z7106 u64 64) u128 128),(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z421 65),Z4683,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,Z6149,Z1392,Z1392⟩,⟨Z2347,(R Z7449 u80 80),Z2347,Z2347⟩,Z3491⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R Z5278 u48 48) u112 112),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1659,Z6546,Z1659,Z1659⟩,⟨Z2690,(R (R Z7677 u64 64) u128 128),Z2690,Z2690⟩,Z3719⟩,⟨⟨Z970,(R Z5508 u63 63),Z970,Z970⟩,⟨Z1929,Z6850,Z1929,Z1929⟩,⟨(R Z2909 u128 128),(R (R Z7829 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R Z4122 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4150 u86 86) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z984 4),(R (R Z5671 u63 63) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1939,(R (R Z6873 u64 64) u128 128),Z1939,Z1939⟩,⟨(R u57 Z2922 57),(R (R Z7841 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z167 68),Z4490,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1231 u86 86),(R (R Z5838 u48 48) u112 112),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2189,Z7134,Z2189,Z2189⟩,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z436,Z4696,Z436,Z436⟩,⟨Z1398,(R Z6174 u80 80),Z1398,Z1398⟩,⟨Z2365,(R (R (R Z7467 u64 64) u80 80) u128 128),Z2365,Z2365⟩,Z3501⟩,⟨⟨(R u79 Z742 79),(R (R Z5292 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1698 65),(R (R Z6565 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2725 53),Z7693,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4212 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z5725 u48 48) u103 103) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1974,Z6956,Z1974,Z1974⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z212 65),(R Z4544 u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1305,Z5854,Z1305,Z1305⟩,⟨Z2222,Z7205,Z2222,Z2222⟩,Z3331⟩,⟨⟨(R u79 Z525 79),(R Z5064 u86 86),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1430,(R Z6310 u80 80),Z1430,Z1430⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7521 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3575⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z5362 u63 63),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1765,(R (R Z6650 u64 64) u128 128),Z1765,Z1765⟩,⟨(R u117 Z2749 117),(R (R (R Z7732 u64 64) u116 116) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4270 u103 103),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1137,(R (R (R Z5771 u48 48) u106 106) u112 112),Z1137,Z1137⟩,⟨Z2033,Z6997,Z2033,Z2033⟩,(R u121 Z3027 121)⟩,⟨⟨(R Z330 u103 103),(R (R Z4596 u48 48) u112 112),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1336,Z5962,Z1336,Z1336⟩,⟨Z2244,(R (R Z7271 u64 64) u128 128),Z2244,Z2244⟩,Z3384⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5158 u48 48) u86 86) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u29 Z1507 29),Z6390,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2609 u116 116),(R (R Z7577 u64 64) u128 128),(R Z2609 u116 116),(R Z2609 u116 116)⟩,Z3629⟩,⟨⟨Z885,Z5406,Z885,Z885⟩,⟨(R u4 Z1822 4),Z6719,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2782 117),Z7763,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4326 u103 103),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1177,(R (R Z5798 u48 48) u112 112),Z1177,Z1177⟩,⟨(R u57 Z2089 57),(R (R (R Z7036 u64 64) u116 116) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u68 Z373 68),(R (R Z4666 u48 48) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1369,Z6077,Z1369,Z1369⟩,⟨Z2313,(R (R Z7387 u64 64) u128 128),Z2313,Z2313⟩,Z3445⟩,⟨⟨(R u78 Z683 78),Z5199,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u79 Z1598 79),Z6469,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2667,(R (R Z7629 u64 64) u128 128),Z2667,Z2667⟩,Z3684⟩,⟨⟨Z941,(R (R Z5489 u48 48) u112 112),Z941,Z941⟩,⟨Z1871,Z6803,Z1871,Z1871⟩,⟨(R u117 Z2847 117),(R Z7806 u116 116),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4166 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),(R (R Z5688 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1948,(R (R (R Z6883 u64 64) u116 116) u128 128),Z1948,Z1948⟩,⟨(R u121 Z2931 121),(R (R Z7847 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z171 68),Z4504,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R (R Z5842 u48 48) u63 63) u112 112),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2195,(R (R Z7157 u64 64) u128 128),Z2195,Z2195⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z461 u14 14),Z4704,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1415 u32 32),Z6194,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u78 Z2394 78),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3530⟩,⟨⟨(R u79 Z746 79),(R (R Z5296 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1717,Z6577,Z1717,Z1717⟩,⟨(R (R u53 Z2736 53) u61 61),Z7701,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4234,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1090,(R (R (R Z5735 u48 48) u103 103) u112 112),Z1090,Z1090⟩,⟨Z1982,Z6965,Z1982,Z1982⟩,(R u121 Z2976 121)⟩,⟨⟨Z228,(R (R (R Z4561 u48 48) u106 106) u112 112),Z228,Z228⟩,⟨Z1316,(R Z5859 u63 63),Z1316,Z1316⟩,⟨Z2228,(R (R Z7226 u64 64) u128 128),Z2228,Z2228⟩,Z3341⟩,⟨⟨Z543,(R Z5080 u86 86),Z543,Z543⟩,⟨(R u96 Z1438 96),(R Z6329 u80 80),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7538 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3582⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z5383 u48 48) u112 112),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1787,(R (R Z6669 u64 64) u128 128),Z1787,Z1787⟩,⟨(R u53 Z2754 53),(R Z7739 u116 116),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4286 u48 48) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1156,(R Z5775 u106 106),Z1156,Z1156⟩,⟨(R Z2055 u48 48),(R Z7007 u116 116),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z340 4),(R (R Z4624 u48 48) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1340,Z5978,Z1340,Z1340⟩,⟨(R Z2267 u48 48),(R (R Z7289 u64 64) u128 128),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3413⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5172 u48 48) u86 86) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1539 96),Z6406,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2622,Z7588,Z2622,Z2622⟩,Z3637⟩,⟨⟨(R Z911 u86 86),(R Z5416 u63 63),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1831 4),Z6740,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2806,(R (R Z7775 u64 64) u128 128),Z2806,Z2806⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4346,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1182,Z5804,Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z7062,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3100 u116 116) u128 128)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4670 u48 48) u63 63) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,Z6102,Z1381,Z1381⟩,⟨(R Z2321 u61 61),(R (R (R Z7410 u64 64) u80 80) u128 128),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3471⟩,⟨⟨(R u78 Z687 78),(R Z5257 u63 63),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1643 96),Z6494,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2673,Z7656,Z2673,Z2673⟩,Z3694⟩,⟨⟨Z956,(R (R (R Z5493 u48 48) u63 63) u112 112),Z956,Z956⟩,⟨(R u53 Z1891 53),(R (R Z6817 u64 64) u128 128),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2880 u64 64),(R (R Z7814 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4176 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z5692 u48 48) u63 63) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1963,(R (R Z6900 u64 64) u128 128),Z1963,Z1963⟩,(R u121 Z2935 121)⟩,⟨⟨Z175,(R Z4511 u63 63),Z175,Z175⟩,⟨(R u121 Z1271 121),(R (R (R Z5846 u48 48) u63 63) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,Z7167,Z2210,Z2210⟩,(R Z3259 u128 128)⟩,⟨⟨(R u78 Z472 78),(R Z4719 u63 63),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1420 u32 32),(R (R Z6230 u64 64) u128 128),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2423 u15 15) u48 48),(R (R (R (R Z7488 u64 64) u80 80) u116 116) u128 128),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3540⟩,⟨⟨(R u79 Z750 79),(R Z5306 u63 63),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1734,(R Z6594 u116 116),Z1734,Z1734⟩,⟨(R u117 Z2740 117),Z7719,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3750⟩⟩,⟨⟨⟨Z35,Z4242,Z35,Z35⟩,⟨Z1100,(R Z5741 u103 103),Z1100,Z1100⟩,⟨Z1990,Z6972,Z1990,Z1990⟩,Z2999⟩,⟨⟨(R u78 Z263 78),(R Z4566 u106 106),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1325,(R Z5865 u63 63),Z1325,Z1325⟩,⟨Z2235,Z7244,Z2235,Z2235⟩,Z3355⟩,⟨⟨(R u4 Z554 4),(R Z5093 u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u29 Z1450 29),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨Z2560,(R (R Z7556 u64 64) u128 128),Z2560,Z2560⟩,Z3589⟩,⟨⟨(R u65 Z845 65),(R (R Z5398 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1799,(R (R Z6686 u64 64) u128 128),Z1799,Z1799⟩,⟨(R u53 Z2758 53),(R (R Z7747 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4300,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1163,(R Z5779 u106 106),Z1163,Z1163⟩,⟨(R (R Z2077 u103 103) u112 112),Z7018,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u4 Z347 4),(R (R Z4649 u48 48) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1346,Z6006,Z1346,Z1346⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z7319 u64 64) u128 128),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3420⟩,⟨⟨(R u29 Z619 29),(R (R (R Z5176 u48 48) u86 86) u112 112),(R u29 Z619 29),(R u29 Z619 29)⟩,⟨(R u29 Z1564 29),Z6425,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2639,(R (R Z7596 u64 64) u128 128),Z2639,Z2639⟩,Z3645⟩,⟨⟨(R Z916 u86 86),(R (R (R Z5457 u48 48) u103 103) u112 112),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1837 4),Z6758,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2818 53),(R (R Z7790 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4356,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1195,(R (R Z5818 u48 48) u112 112),Z1195,Z1195⟩,⟨Z2149,(R Z7079 u80 80),Z2149,Z2149⟩,(R (R Z3104 u116 116) u128 128)⟩,⟨⟨(R u1 Z398 1),Z4676,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,Z6130,Z1389,Z1389⟩,⟨Z2344,(R Z7441 u80 80),Z2344,Z2344⟩,Z3485⟩,⟨⟨(R u78 Z697 78),(R (R (R Z5270 u48 48) u106 106) u112 112),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R Z6530 u64 64) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2680,(R Z7671 u116 116),Z2680,Z2680⟩,Z3712⟩,⟨⟨Z967,(R Z5502 u63 63),Z967,Z967⟩,⟨(R u117 Z1914 117),Z6836,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2901,(R (R Z7822 u64 64) u128 128),Z2901,Z2901⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4188 u63 63) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1030 53),(R Z5706 u63 63),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1968,(R Z6934 u80 80),Z1968,Z1968⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z202 65),(R Z4530 u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1291,(R (R Z5850 u48 48) u112 112),Z1291,Z1291⟩,⟨Z2216,Z7182,Z2216,Z2216⟩,Z3317⟩,⟨⟨(R Z514 u15 15),(R Z4728 u63 63),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 Z1425 96),(R (R Z6290 u64 64) u128 128),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u79 Z2443 79),Z7506,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3563⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z5322,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1741,(R Z6622 u116 116),Z1741,Z1741⟩,⟨(R u117 Z2744 117),Z7727,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4250 u63 63),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1130,(R (R (R Z5761 u48 48) u106 106) u112 112),Z1130,Z1130⟩,⟨Z2001,(R (R Z6981 u64 64) u128 128),Z2001,Z2001⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z302 u15 15),(R Z4580 u106 106),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1330,(R Z5871 u63 63),Z1330,Z1330⟩,⟨Z2239,(R (R Z7256 u64 64) u128 128),Z2239,Z2239⟩,Z3375⟩,⟨⟨(R u4 Z561 4),(R (R Z5137 u63 63) u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u29 Z1472 29) u61 61),Z6362,(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨(R Z2585 u58 58),(R (R Z7565 u64 64) u128 128),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3595⟩,⟨⟨Z865,(R (R (R Z5402 u48 48) u63 63) u112 112),Z865,Z865⟩,⟨Z1815,(R (R Z6706 u64 64) u128 128),Z1815,Z1815⟩,⟨(R u53 Z2762 53),Z7756,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4309 u63 63),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1172,(R (R Z5787 u63 63) u106 106),Z1172,Z1172⟩,⟨(R (R Z2081 u103 103) u112 112),(R (R Z7030 u64 64) u128 128),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R u68 Z361 68),(R (R Z4656 u48 48) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1358,(R (R Z6026 u64 64) u128 128),Z1358,Z1358⟩,⟨(R (R Z2294 u106 106) u112 112),Z7358,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,Z3427⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z5186 u63 63) u86 86),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z6446 u64 64) u128 128),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R Z2661 u116 116),(R (R Z7617 u64 64) u128 128),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3675⟩,⟨⟨Z928,Z5479,Z928,Z928⟩,⟨(R u68 Z1853 68),(R Z6781 u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2834 117),Z7797,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4366 u63 63),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1216 96),(R (R (R Z5822 u48 48) u63 63) u112 112),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2159 u58 58),Z7112,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3158⟩,⟨⟨(R u65 Z422 65),Z4686,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,Z6150,Z1393,Z1393⟩,⟨Z2348,(R Z7450 u80 80),Z2348,Z2348⟩,Z3493⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z5280,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u1 Z1663 1),Z6549,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2692,(R (R Z7681 u64 64) u128 128),Z2692,Z2692⟩,Z3721⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5656 u48 48) u103 103) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1931,Z6860,Z1931,Z1931⟩,⟨(R (R Z2910 u116 116) u128 128),(R (R Z7831 u64 64) u128 128),(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩,(R Z4126 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4152 u86 86) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z986 4),(R (R Z5673 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1942,(R (R Z6877 u64 64) u128 128),Z1942,Z1942⟩,⟨(R u57 Z2926 57),(R (R (R Z7842 u64 64) u116 116) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z168 68),Z4491,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1235,(R (R Z5839 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2191,(R (R Z7136 u64 64) u128 128),Z2191,Z2191⟩,Z3203⟩,⟨⟨Z440,Z4698,Z440,Z440⟩,⟨Z1403,Z6178,Z1403,Z1403⟩,⟨Z2382,(R (R Z7472 u80 80) u116 116),Z2382,Z2382⟩,Z3503⟩,⟨⟨(R u79 Z743 79),(R (R Z5293 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u65 Z1700 65),(R (R Z6566 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2731 53),Z7694,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4214 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R Z5732 u48 48) u103 103) u112 112),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z1975,(R Z6957 u116 116),Z1975,Z1975⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z213 65),(R Z4548 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1310 u58 58),Z5855,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2223,(R (R Z7214 u64 64) u128 128),Z2223,Z2223⟩,Z3335⟩,⟨⟨(R u79 Z526 79),(R (R (R Z5066 u48 48) u86 86) u112 112),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u96 Z1431 96),(R Z6314 u80 80),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7522,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3577⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R Z5366 u48 48) u103 103) u112 112),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1770,(R (R Z6652 u64 64) u128 128),Z1770,Z1770⟩,⟨(R u117 Z2751 117),Z7735,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3784⟩⟩,⟨⟨⟨Z88,(R Z4274 u106 106),Z88,Z88⟩,⟨Z1146,(R (R (R Z5772 u48 48) u106 106) u112 112),Z1146,Z1146⟩,⟨Z2036,(R Z6999 u116 116),Z2036,Z2036⟩,(R u121 Z3028 121)⟩,⟨⟨Z334,Z4599,Z334,Z334⟩,⟨Z1337,Z5966,Z1337,Z1337⟩,⟨Z2245,(R (R Z7277 u64 64) u128 128),Z2245,Z2245⟩,Z3385⟩,⟨⟨(R u68 Z580 68),(R Z5160 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u29 Z1509 29),(R Z6394 u116 116),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2610 u116 116),Z7582,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3632⟩,⟨⟨Z887,(R Z5407 u63 63),Z887,Z887⟩,⟨(R u4 Z1825 4),Z6725,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2784 117),(R (R Z7765 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4330 u106 106),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1179,(R (R Z5799 u48 48) u112 112),Z1179,Z1179⟩,⟨(R u57 Z2095 57),(R Z7038 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3088⟩,⟨⟨(R u68 Z379 68),(R (R Z4667 u48 48) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1372,Z6078,Z1372,Z1372⟩,⟨(R Z2316 u61 61),(R (R Z7394 u64 64) u128 128),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3446⟩,⟨⟨(R u78 Z684 78),(R Z5207 u63 63),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 Z1633 96),(R (R Z6489 u64 64) u128 128),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2668,(R (R (R Z7632 u64 64) u116 116) u128 128),Z2668,Z2668⟩,Z3690⟩,⟨⟨Z942,(R (R Z5490 u48 48) u112 112),Z942,Z942⟩,⟨(R u53 Z1874 53),(R (R Z6805 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2859,(R (R Z7807 u64 64) u128 128),Z2859,Z2859⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4170 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R (R Z5689 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1949,Z6895,Z1949,Z1949⟩,⟨(R u121 Z2932 121),(R Z7849 u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z172 68),Z4506,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1250 57),(R (R Z5843 u48 48) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2196,Z7160,Z2196,Z2196⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z462 u14 14),(R Z4708 u63 63),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1416 u32 32),Z6206,(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7483 u80 80),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3531⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5297 u48 48) u63 63) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1720,Z6578,Z1720,Z1720⟩,⟨(R u117 Z2737 117),(R (R Z7704 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4236,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,(R (R (R Z5736 u48 48) u103 103) u112 112),Z1093,Z1093⟩,⟨Z1984,Z6967,Z1984,Z1984⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4562 u48 48) u106 106) u112 112),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1317,Z5860,Z1317,Z1317⟩,⟨Z2230,Z7229,Z2230,Z2230⟩,Z3351⟩,⟨⟨Z546,(R (R (R Z5081 u48 48) u86 86) u112 112),Z546,Z546⟩,⟨(R u96 Z1439 96),(R Z6330 u80 80),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7540,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3583⟩,⟨⟨(R u1 Z814 1),(R (R Z5390 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R (R Z6670 u64 64) u128 128),Z1788,Z1788⟩,⟨(R u53 Z2755 53),(R (R Z7740 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4290,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1158,(R Z5776 u106 106),Z1158,Z1158⟩,⟨(R Z2056 u48 48),(R (R Z7008 u64 64) u128 128),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u4 Z341 4),Z4636,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1341,Z5986,Z1341,Z1341⟩,⟨Z2276,(R (R (R Z7292 u64 64) u116 116) u128 128),Z2276,Z2276⟩,Z3415⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5173 u48 48) u86 86) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z6410,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2623,Z7589,Z2623,Z2623⟩,Z3639⟩,⟨⟨(R Z913 u86 86),(R Z5417 u63 63),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1833 4),Z6742,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2807 53),(R (R Z7781 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4350,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1185,Z5805,Z1185,Z1185⟩,⟨(R Z2131 u106 106),(R (R Z7067 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4671 u48 48) u63 63) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1386,(R Z6110 u80 80),Z1386,Z1386⟩,⟨Z2322,(R (R (R Z7422 u64 64) u80 80) u128 128),Z2322,Z2322⟩,Z3472⟩,⟨⟨(R u78 Z688 78),(R Z5259 u103 103),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 (R Z1653 u80 80) 96),Z6498,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨Z2677,(R (R Z7659 u64 64) u128 128),Z2677,Z2677⟩,Z3696⟩,⟨⟨Z961,Z5496,Z961,Z961⟩,⟨(R u117 Z1903 117),Z6823,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2881 u64 64),(R (R (R Z7817 u64 64) u116 116) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4178 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),(R Z5697 u63 63),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1964,Z6904,Z1964,Z1964⟩,(R u121 Z2936 121)⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4525 u48 48) u103 103) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1276 121),(R (R Z5847 u48 48) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,(R (R Z7169 u64 64) u128 128),Z2212,Z2212⟩,(R Z3260 u128 128)⟩,⟨⟨(R u78 Z478 78),Z4722,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 Z1421 96),Z6254,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R (R Z2426 u15 15) u48 48) u63 63),Z7491,(R (R (R Z2426 u15 15) u48 48) u63 63),(R (R (R Z2426 u15 15) u48 48) u63 63)⟩,Z3543⟩,⟨⟨(R u79 Z751 79),(R Z5309 u63 63),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1735,(R (R Z6597 u64 64) u128 128),Z1735,Z1735⟩,⟨(R u117 Z2741 117),Z7720,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4244,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1101,(R (R Z5742 u63 63) u103 103),Z1101,Z1101⟩,⟨Z1995,Z6976,Z1995,Z1995⟩,(R u57 Z3001 57)⟩,⟨⟨(R u78 Z269 78),(R Z4567 u106 106),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1326,(R Z5867 u63 63),Z1326,Z1326⟩,⟨Z2236,Z7245,Z2236,Z2236⟩,Z3357⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5095 u48 48) u86 86) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u29 Z1453 29),Z6350,(R u29 Z1453 29),(R u29 Z1453 29)⟩,⟨Z2576,Z7561,Z2576,Z2576⟩,Z3591⟩,⟨⟨(R u65 Z849 65),(R (R Z5399 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,(R Z6694 u116 116),Z1805,Z1805⟩,⟨(R u53 Z2759 53),Z7750,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4302,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1165,(R Z5780 u106 106),Z1165,Z1165⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z7021 u64 64) u128 128),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,Z3052⟩,⟨⟨(R u4 Z351 4),(R (R Z4651 u48 48) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1347,Z6010,Z1347,Z1347⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R Z7331 u64 64) u128 128),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,Z3422⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R (R Z5177 u48 48) u63 63) u86 86) u112 112),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1584 96),Z6426,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2658,Z7599,Z2658,Z2658⟩,Z3647⟩,⟨⟨Z917,(R (R (R Z5466 u48 48) u106 106) u112 112),Z917,Z917⟩,⟨(R u4 Z1838 4),(R (R Z6763 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2819 53),(R (R Z7793 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4358,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1203 u32 32),(R (R Z5819 u48 48) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2151,(R (R (R Z7081 u64 64) u80 80) u128 128),Z2151,Z2151⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z415 65),Z4678,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,Z6145,Z1390,Z1390⟩,⟨Z2345,(R (R (R Z7443 u64 64) u80 80) u128 128),Z2345,Z2345⟩,Z3488⟩,⟨⟨(R u78 Z698 78),(R (R Z5276 u63 63) u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z6534,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2683,(R (R Z7672 u64 64) u128 128),Z2683,Z2683⟩,Z3713⟩,⟨⟨Z968,(R Z5505 u63 63),Z968,Z968⟩,⟨(R u117 Z1917 117),(R (R Z6838 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R (R Z2906 u116 116) u128 128),(R (R Z7826 u64 64) u128 128),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4190,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 (R u29 Z1032 29) 53),(R Z5707 u63 63),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨Z1971,(R Z6940 u80 80),Z1971,Z1971⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z206 65),(R Z4536 u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1299,(R (R (R Z5851 u48 48) u63 63) u112 112),Z1299,Z1299⟩,⟨Z2219,(R (R Z7187 u64 64) u128 128),Z2219,Z2219⟩,Z3319⟩,⟨⟨(R Z515 u15 15),(R Z4730 u63 63),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1426 96),(R Z6294 u80 80),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u79 Z2446 79),(R (R Z7511 u64 64) u128 128),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3566⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z5325,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R Z1760 u106 106),(R (R Z6626 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2745 117),(R Z7728 u116 116),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4252 u63 63),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1132,(R (R (R Z5768 u48 48) u106 106) u112 112),Z1132,Z1132⟩,⟨Z2003,Z6989,Z2003,Z2003⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z303 u15 15),(R Z4582 u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1331,(R Z5872 u63 63),Z1331,Z1331⟩,⟨Z2240,Z7259,Z2240,Z2240⟩,Z3376⟩,⟨⟨(R u4 Z563 4),(R (R (R (R Z5141 u48 48) u86 86) u103 103) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u29 Z1473 29) u61 61),Z6366,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨Z2606,(R (R (R Z7566 u64 64) u116 116) u128 128),Z2606,Z2606⟩,Z3596⟩,⟨⟨Z869,Z5403,Z869,Z869⟩,⟨(R Z1816 u103 103),(R (R (R Z6710 u64 64) u116 116) u128 128),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2763 53),(R (R Z7758 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4310 u63 63),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1174,(R (R Z5789 u48 48) u112 112),Z1174,Z1174⟩,⟨(R Z2082 u112 112),Z7031,(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u68 Z366 68),(R (R Z4657 u48 48) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1359,(R (R Z6028 u64 64) u128 128),Z1359,Z1359⟩,⟨Z2295,(R (R Z7361 u64 64) u128 128),Z2295,Z2295⟩,Z3428⟩,⟨⟨(R u78 Z634 78),(R (R Z5189 u63 63) u86 86),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1588 96),(R (R Z6448 u64 64) u128 128),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2662 u116 116),Z7619,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3677⟩,⟨⟨Z935,(R (R Z5481 u48 48) u112 112),Z935,Z935⟩,⟨(R u68 Z1857 68),(R Z6787 u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2836 117),(R Z7801 u116 116),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4368 u63 63),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1217 96),Z5823,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2160 u58 58),(R (R Z7117 u64 64) u128 128),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4690 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,(R (R Z6166 u64 64) u128 128),Z1394,Z1394⟩,⟨Z2353,(R (R (R Z7452 u64 64) u80 80) u128 128),Z2353,Z2353⟩,Z3495⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z5281,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1680,Z6550,Z1680,Z1680⟩,⟨(R u53 Z2721 53),(R (R Z7684 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3722⟩,⟨⟨(R u4 Z976 4),(R Z5657 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1933,(R (R Z6862 u64 64) u128 128),Z1933,Z1933⟩,⟨(R (R Z2911 u116 116) u128 128),(R (R (R Z7832 u64 64) u116 116) u128 128),(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩,(R Z4130 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24543 ok24543)
