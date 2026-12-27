import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s14674 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 999917874062229518) (lf 548875) (lf 548875)) (lf 4228177943) (lf 7584211023) (lf 927843783054671900)) (node (node (lf 2214731789) (lf 14899511332) (lf 2214731789) (lf 2214731789)) (lf 5436416071) (lf 3547567) (lf 7896134300734210031662)) (node (lf 33537319477269) (lf 132506252353743) (lf 3424599) (lf 7600977394952135344186)) (node (lf 15637749925) (lf 1144037465621446862) (lf 131950321729564) (lf 1008923970718318676))) (node (node (node (lf 565253) (lf 936830091722719252) (lf 565253) (lf 565253)) (lf 1564735) (lf 17114718383) (lf 113257751363612)) (node (node (lf 1812127763) (lf 14899675192) (lf 1812127763) (lf 1812127763)) (lf 15638077641) (lf 3277077) (lf 1080959576134516782)) (node (lf 14966841495) (lf 1531272257522515988) (lf 3375461) (lf 963872580610719802)) (node (lf 11879620749) (lf 57731139018789) (lf 126452763508788) (lf 1008923970986836054))) (node (node (node (lf 1384581) (lf 127553416003606) (lf 1384581) (lf 1384581)) (lf 12752126112) (lf 679987) (lf 1035951066443415580)) (node (node (lf 14429642899) (lf 127556503011396) (lf 14429642899) (lf 14429642899)) (lf 114912724082829) (lf 3375413) (lf 1144026463994478644)) (node (lf 1335331) (lf 53332287348821) (lf 3441009) (lf 9371954898024021098554)) (node (lf 131403519221927) (lf 1908841) (lf 113257751363591) (lf 131949449314404))) (node (node (node (lf 10403045515) (lf 96767761055776) (lf 10403045515) (lf 10403045515)) (lf 47834058006599) (lf 13872496543862660726840) (lf 1008901980485484590)) (node (lf 12416393365) (lf 114912858267791) (lf 3342661) (lf 1035945568885194804)) (node (lf 1035923583082487942) (lf 5570650139) (lf 3187075) (lf 963883575726997582)) (node (lf 1450129) (lf 909387) (lf 95663149137948) (lf 693631312455745548)))) (node (node (node (node (lf 1335429) (lf 84672327663636) (lf 1335429) (lf 1335429)) (lf 12416516248) (lf 7449927727) (lf 102261292744732)) (node (node (lf 5436219409) (lf 127554489745446) (lf 5436219409) (lf 5436219409)) (lf 7047028805) (lf 3227913) (lf 9371873826633658515502)) (node (lf 14966595739) (lf 8265082710607389065360) (lf 3359067) (lf 8486421110491804434490)) (node (lf 1400875) (lf 1585320401054597152) (lf 139647037456412) (lf 117655797940308))) (node (node (node (lf 1613957) (lf 7969876226739257507860) (lf 1613957) (lf 1613957)) (lf 8523341871) (lf 62129454063665) (lf 6711574556)) (node (node (lf 46732801187861) (lf 13288128572) (lf 46732801187861) (lf 46732801187861)) (lf 630859) (lf 3227927) (lf 927843783054671924)) (node (lf 999903581619568790) (lf 12618104419557713788998) (lf 3506533) (lf 102262635135034)) (node (lf 11409850508) (lf 1892455) (lf 918836587491065914) (lf 1080981566367072342))) (node (node (node (lf 1646737) (lf 96767358402586) (lf 1646737) (lf 1646737)) (lf 4765294659) (lf 8121147479) (lf 126450683117596)) (node (node (lf 3825410071) (lf 14899937368) (lf 3825410071) (lf 3825410071)) (lf 14027432077) (lf 3473719) (lf 1080977167783411764)) (node (lf 11476983971) (lf 66526963769429) (lf 3391859) (lf 8855473085556978401338)) (node (lf 8781442908838841073806) (lf 66528037642341) (lf 1080981567239487574) (lf 1144046255204139120))) (node (node (node (lf 81000833945388945089052676) (lf 10737909792) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 98531217821732469624815622) (lf 210015244697662) (lf 1144009971319865390)) (node (lf 14564139161) (lf 131406606491847) (lf 3440973) (lf 1035951066443415604)) (node (lf 3825541159) (lf 190221015138330) (lf 3383707) (lf 1144027563506171982)) (node (lf 483379) (lf 614443) (lf 1035923578652311580) (lf 96766418878476)))) (node (node (node (node (lf 1335435) (lf 7674566191972782178324) (lf 1335435) (lf 1335435)) (lf 11584834534455803985946) (lf 16175194343) (lf 1144016568389681180)) (node (node (lf 10805715085) (lf 107763951239216) (lf 10805715085) (lf 10805715085)) (lf 13490512069) (lf 3195149) (lf 1144009971320127534)) (node (lf 14966595727) (lf 8855446076609772716176) (lf 3490139) (lf 927843783457488954)) (node (lf 1532075) (lf 15101321377) (lf 95666437783598) (lf 123153356161108))) (node (node (node (lf 581639) (lf 8560262109091584475156) (lf 581639) (lf 581639)) (lf 17114325167) (lf 132507124957392) (lf 139646433132572)) (node (node (lf 83572884127876) (lf 1818684) (lf 83572884127876) (lf 83572884127876)) (lf 13758980235) (lf 3211553) (lf 1035930175722176564)) (node (lf 1318945) (lf 119311441649815) (lf 3457383) (lf 8486466146488078221370)) (node (lf 34637904994319) (lf 108203214782563297027211302) (lf 1080966174076698682) (lf 1080987063388242016))) (node (node (node (lf 7379454317793767374980) (lf 104463939911706) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 55531042086981) (lf 1040503) (lf 1080990361923141660)) (node (lf 5972893717) (lf 12322920481182758551622) (lf 3473723) (lf 123151745450036)) (node (lf 3154452519) (lf 123709622509769) (lf 3539315) (lf 9372026955618059157562)) (node (lf 1450033) (lf 132506789404841) (lf 139647037456484) (lf 972881979761164350))) (node (node (node (lf 9961593089371192508422) (lf 14899478560) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 127008023109831) (lf 17114710206) (lf 8264979110216524578862)) (node (lf 102264984453258) (lf 8781650092566125265038) (lf 3440975) (lf 126450683117620)) (node (lf 3825606697) (lf 140202833862871) (lf 3506559) (lf 1008919574282502222)) (node (lf 31339638464533) (lf 1663147) (lf 102258474123292) (lf 8560172032700990390284)))) (node (node (node (node (lf 7158066364012550996100) (lf 90169885884436) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12752216218) (lf 17114718439) (lf 113255335444508)) (node (node (lf 14027071633) (lf 14899609648) (lf 14027071633) (lf 14027071633)) (lf 14027399365) (lf 3260687) (lf 1008901982096457774)) (node (lf 14966546583) (lf 48933972369477) (lf 3408225) (lf 8486430117691059191866)) (node (lf 11745452171) (lf 15101272225) (lf 102263507337268) (lf 126451891093588))) (node (node (node (lf 1630343) (lf 87970996813846) (lf 1630343) (lf 1630343)) (lf 12819243169) (lf 974947) (lf 1080981565829988380)) (node (node (lf 1237015) (lf 127556100358206) (lf 1237015) (lf 1237015)) (lf 44535388921869) (lf 3309863) (lf 963882476215304244)) (node (lf 15100813465) (lf 118761685827734) (lf 3457387) (lf 1008908577824047162)) (node (lf 97318524510375) (lf 130857454854342) (lf 1080976069681348684) (lf 1080987063925211232))) (node (node (node (lf 9597722763) (lf 127553684439066) (lf 9597722763) (lf 9597722763)) (lf 918844288368394372) (lf 66528440164409) (lf 139646433427484)) (node (lf 10268893333) (lf 114912858300615) (lf 3547567) (lf 8053751860)) (node (lf 127005338427555) (lf 123159866687640) (lf 3424633) (lf 1080976068271833164)) (node (lf 132503030849705) (lf 131957033337000) (lf 139646903238776) (lf 5682263784414951669772))) (node (node (node (lf 1140973581) (lf 101166076067876) (lf 1140973581) (lf 1140973581)) (lf 8486466157489772093574) (lf 3195139) (lf 837765196256067630)) (node (lf 15944730714125) (lf 62127843434573) (lf 3424597) (lf 126451891093556)) (node (lf 11879653543) (lf 140202699579599) (lf 102263641554972) (lf 1035941172046774350)) (node (lf 3825623063) (lf 7315693645) (lf 131948911951900) (lf 6124994650483552600078))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 127552879132686) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11437512784544570687526) (lf 7584210991) (lf 102260219002908)) (node (node (lf 5435957261) (lf 96768163708966) (lf 5435957261) (lf 5435957261)) (lf 5973286983) (lf 3383707) (lf 8265069182209072152622)) (node (lf 33537319477261) (lf 123709085573265) (lf 3178841) (lf 7896125300132025040954)) (node (lf 12416589993) (lf 1843297) (lf 8926461980) (lf 117654455763028))) (node (node (node (lf 1155205) (lf 1044916484390223892) (lf 1155205) (lf 1155205)) (lf 4228341807) (lf 16040714415) (lf 1144027563506122780)) (node (node (lf 10134659219) (lf 1044939574134423612) (lf 10134659219) (lf 10134659219)) (lf 15638143177) (lf 3326229) (lf 9372026949020989390894)) (node (lf 14966841487) (lf 1531270608053633044) (lf 3391845) (lf 1008908577555513402)) (node (lf 11812552868) (lf 13134568226422340206660) (lf 131950321729588) (lf 1008923972329013334))) (node (node (node (lf 1646725) (lf 720660606801412122) (lf 1646725) (lf 1646725)) (lf 104465954111648) (lf 1666396739890462770) (lf 1080987063388209180)) (node (node (lf 963853893275631750) (lf 999917877820325958) (lf 963853893275631750) (lf 963853893275631750)) (lf 13758980237) (lf 3424565) (lf 113255335444532)) (node (lf 2617548835) (lf 66526426882133) (lf 3457393) (lf 1035930175722520634)) (node (lf 131403519221903) (lf 62129454243941) (lf 8926298196) (lf 1144046255204073572))) (node (node (node (lf 11476787339) (lf 828750296393383968) (lf 11476787339) (lf 11476787339)) (lf 56630687948871) (lf 2089087) (lf 95664222928942)) (node (lf 14563877013) (lf 131406606508239) (lf 3162439) (lf 1080981565829988404)) (node (lf 1035923583015338118) (lf 23220338762) (lf 3219847) (lf 113256409235534)) (node (lf 1974449) (lf 909355) (lf 963865983540641820) (lf 84671790792716)))) (node (node (node (node (lf 1138823) (lf 6051252713483388846100) (lf 1138823) (lf 1138823)) (lf 1531963) (lf 8523735119) (lf 1035930175722176540)) (node (node (lf 9731956877) (lf 101166881374256) (lf 9731956877) (lf 9731956877)) (lf 5973352521) (lf 3260681) (lf 963865983540953134)) (node (lf 10805764239) (lf 8855378520966094717072) (lf 3391835) (lf 8855355991966666555450)) (node (lf 3959808043) (lf 193520556769312) (lf 95666437521454) (lf 1144031961552699476))) (node (node (node (lf 122887) (lf 8560172037099036901396) (lf 122887) (lf 122887)) (lf 1564859) (lf 13577312605488510992464) (lf 126450682986524)) (node (node (lf 83417800140907063963435012) (lf 13959299132) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 647243) (lf 3277079) (lf 102260219002932)) (node (lf 999903581619568782) (lf 12618104419557713788950) (lf 3359079) (lf 1144016568389894202)) (node (lf 11812503692) (lf 57731273252903) (lf 102263507681338) (lf 9372026971011221946454))) (node (node (node (lf 1384601) (lf 101165404979226) (lf 1384601) (lf 1384601)) (lf 13356277955) (lf 991351) (lf 131948912345116)) (node (node (lf 5972893719) (lf 127557845188696) (lf 5972893719) (lf 5972893719)) (lf 13758931085) (lf 3522871) (lf 113257751363636)) (node (lf 1351717) (lf 103971162662587912732344344) (lf 3424627) (lf 1035930176930496570)) (node (lf 8781505959783715651726) (lf 66527500738601) (lf 1144037459580928096) (lf 11811971120))) (node (node (node (lf 918813498284261508) (lf 107762877497376) (lf 918813498284261508) (lf 918813498284261508)) (lf 118211393167559) (lf 210015244632126) (lf 7527109347266800336942)) (node (lf 1269787) (lf 122609439662223) (lf 3457357) (lf 1080987063388209204)) (node (lf 7046766631) (lf 1843405) (lf 3408255) (lf 8486466157483194499150)) (node (lf 31339638579221) (lf 13355938164704931299370) (lf 1080959575597105180) (lf 101164465455116)))) (node (node (node (node (lf 1335443) (lf 87970862596116) (lf 1335443) (lf 1335443)) (lf 11584825526706189451290) (lf 17114734831) (lf 1080976068271767580)) (node (node (lf 11879456909) (lf 108863462883376) (lf 11879456909) (lf 11879456909)) (lf 14027399367) (lf 3162383) (lf 8855401021365870575662)) (node (lf 14966841505) (lf 5839167571) (lf 3539291) (lf 7896134307331279798330)) (node (lf 1400971) (lf 123710025179345) (lf 1080959577006932014) (lf 1144037459110920276))) (node (node (node (lf 1171591) (lf 118757188632596) (lf 1171591) (lf 1171591)) (lf 2089151) (lf 132507124957360) (lf 1008923970718318620)) (node (node (lf 83572884127876) (lf 15570108476) (lf 83572884127876) (lf 83572884127876)) (lf 13893198019) (lf 3244321) (lf 1080966172666970164)) (node (lf 1297054836503805968) (lf 122609976533143) (lf 3539303) (lf 8855401027962940342330)) (node (lf 25841409253391) (lf 131407277777095) (lf 102263507845178) (lf 123153356193888))) (node (node (node (lf 1006739467) (lf 114359544709146) (lf 1006739467) (lf 1006739467)) (lf 97926090784102505085681668) (lf 7986798679) (lf 126451891093532)) (node (lf 3825475609) (lf 12322920481182758551566) (lf 3506491) (lf 6711574580)) (node (lf 3154436131) (lf 123709622509721) (lf 3252619) (lf 1144016568390189114)) (node (lf 1369121227842846736) (lf 131957033582792) (lf 1080990363332509798) (lf 122060287008856))) (node (node (node (lf 11745239183) (lf 127554087092256) (lf 11745239183) (lf 11745239183)) (lf 7896134315035445444742) (lf 17114579134) (lf 837765194913890350)) (node (lf 18143888236565) (lf 8781650092016033906830) (lf 3457359) (lf 131948912345140)) (node (lf 7046832169) (lf 15101321431) (lf 3539327) (lf 9371954909019137376334)) (node (lf 33538661720085) (lf 15973564586) (lf 5637570588) (lf 114358605185036)))) (node (node (node (node (lf 106501) (lf 96766955749396) (lf 106501) (lf 106501)) (lf 104466155389082) (lf 16040911055) (lf 1008919572671741980)) (node (node (lf 14027202705) (lf 127555160834096) (lf 14027202705) (lf 14027202705)) (lf 14564270277) (lf 3326223) (lf 9371954891426951331886)) (node (lf 14966546575) (lf 48933972369429) (lf 3440993) (lf 8855364999165921312826)) (node (lf 11879669925) (lf 1013431976446263456) (lf 112159112134708) (lf 131949449314388))) (node (node (node (lf 79791760605869320014184452) (lf 96767089967126) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 12416589985) (lf 974931) (lf 117655797940252)) (node (node (lf 10256777027746147745798) (lf 8560226106682844512324) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12249124497688531386436) (lf 3457327) (lf 112156897542196)) (node (lf 1319057) (lf 999917878962077846) (lf 3506539) (lf 8486511182484352008250)) (node (lf 97318524510351) (lf 130857454854310) (lf 112159112495180) (lf 9372026976508780085344))) (node (node (node (lf 10403029131) (lf 6789140497428692369440) (lf 10403029131) (lf 10403029131)) (lf 109964384813188) (lf 1693419988264484952) (lf 927837185984856110)) (node (lf 12416393367) (lf 114912858300559) (lf 3178821) (lf 139646433132596)) (node (lf 783718705347707014) (lf 119311374549144) (lf 3449251) (lf 1144026463994544204)) (node (lf 16174686383) (lf 909421) (lf 95661001654300) (lf 6051198665889813790732))) (node (node (node (lf 2214731791) (lf 936838887815741476) (lf 2214731791) (lf 2214731791)) (lf 8486466157489704943750) (lf 3260675) (lf 7600977388355065577518)) (node (lf 33537051025429) (lf 62128917192783) (lf 3490133) (lf 131949449314356)) (node (lf 12416524455) (lf 14967038159) (lf 112159112134684) (lf 1080977168320561230)) (node (lf 4228325415) (lf 1957999) (lf 8053489692) (lf 96766553096206))))) (node (node (node (node (node (lf 1138821) (lf 693635710502256660) (lf 1138821) (lf 1138821)) (lf 1515577) (lf 8523735143) (lf 963872580610506780)) (node (node (lf 3288604689) (lf 11140562982) (lf 3288604689) (lf 3288604689)) (lf 7047028807) (lf 3178761) (lf 8855364992568851546158)) (node (lf 33537050976269) (lf 132506252353741) (lf 3211609) (lf 8265060181606887161914)) (node (lf 15637815465) (lf 53332287299617) (lf 9060679708) (lf 1035945568885194836))) (node (node (node (lf 1220741) (lf 9932603412) (lf 1220741) (lf 1220741)) (lf 8523341883) (lf 9372026984762097385646) (lf 117653516222492)) (node (node (lf 10403094675) (lf 12751192124) (lf 10403094675) (lf 10403094675)) (lf 1663051) (lf 3162391) (lf 1144009971320422446)) (node (lf 855771900466610318) (lf 1761367) (lf 3424613) (lf 1035930175722389562)) (node (lf 96768433094796) (lf 13134568226422340206628) (lf 8926462004) (lf 1144031961552814166))) (node (node (node (lf 1253521) (lf 7674566195271317061658) (lf 1253521) (lf 1253521)) (lf 12349472928) (lf 8523817079) (lf 123153356161052)) (node (node (lf 1677910037) (lf 999917878491414608) (lf 1677910037) (lf 1677910037)) (lf 14027432133) (lf 3408183) (lf 963883575726948404)) (node (lf 11208532131) (lf 53332287348809) (lf 3482023) (lf 1080966172667314234)) (node (lf 7010555477762724118670) (lf 66527500755045) (lf 8926462036) (lf 1080990362460094566))) (node (node (node (lf 13624270987) (lf 101165807632416) (lf 13624270987) (lf 13624270987)) (lf 98530627489893313900199942) (lf 210015244697710) (lf 1080959575597154350)) (node (lf 12416458905) (lf 122609573945487) (lf 3260743) (lf 117655797940276)) (node (lf 1384489) (lf 23220338714) (lf 3416479) (lf 1080977167783460942)) (node (lf 434227) (lf 811083) (lf 1008901980485435420) (lf 720652910220017676)))) (node (node (node (node (lf 1204359) (lf 6789122476433113088020) (lf 1204359) (lf 1204359)) (lf 11584834534455804051498) (lf 8523735087) (lf 1080966172666970140)) (node (node (lf 11879456911) (lf 11811651632) (lf 11879456911) (lf 11879456911)) (lf 7047094345) (lf 3293449) (lf 1080959575597416494)) (node (lf 12819112087) (lf 8855446076609906966672) (lf 3440987) (lf 918836586618650682)) (node (lf 1433771) (lf 193520556703776) (lf 837765197128482862) (lf 1035951066443415636))) (node (node (node (lf 188423) (lf 107762072190996) (lf 188423) (lf 188423)) (lf 17114325179) (lf 13577312605488510992432) (lf 131948912214044)) (node (node (lf 83418980732527781374738436) (lf 122060286918716) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 13893214411) (lf 3162395) (lf 963872580610506804)) (node (lf 999903581619536014) (lf 122610110881991) (lf 3408231) (lf 8265105217603160948794)) (node (lf 1433647) (lf 108203214782563847118798918) (lf 1035930177802911802) (lf 1144031961552978006))) (node (node (node (lf 1646745) (lf 936833390257602586) (lf 1646745) (lf 1646745)) (lf 13624713411) (lf 8523800679) (lf 8053882908)) (node (node (lf 2214797333) (lf 15571075176) (lf 2214797333) (lf 2214797333)) (lf 1695823) (lf 3391803) (lf 1144027563506122804)) (node (lf 92370051022980) (lf 103972048106303450790821912) (lf 3473779) (lf 9371981919621785370682)) (node (lf 8781505959783715618958) (lf 108807751488355205487591464) (lf 8926462052) (lf 118753900298300))) (node (node (node (lf 1171471) (lf 114359947362336) (lf 1171471) (lf 1171471)) (lf 127008023060679) (lf 1720444884563640382) (lf 7600896323561772761134)) (node (lf 3959660571) (lf 8781650092566125297862) (lf 3490125) (lf 123153356161076)) (node (lf 3825541157) (lf 1835212) (lf 3441023) (lf 963883578008715342)) (node (lf 33538930286629) (lf 1958091) (lf 95665565057052) (lf 9395732492)))) (node (node (node (node (lf 1597587) (lf 7231862348601457147924) (lf 1597587) (lf 1597587)) (lf 11584834533905444192282) (lf 16175194319) (lf 112158239719452)) (node (node (lf 14026940557) (lf 114361021104176) (lf 14026940557) (lf 14026940557)) (lf 14564270279) (lf 3211535) (lf 963865985822670894)) (node (lf 10403111055) (lf 696403) (lf 3318163) (lf 8265069188806141919290)) (node (lf 11745452195) (lf 123710025113761) (lf 95666438078510) (lf 131948912345172))) (node (node (node (lf 1237127) (lf 14899380244) (lf 1237127) (lf 1237127)) (lf 12819308721) (lf 132507124760752) (lf 117654455762972)) (node (node (lf 10000416900) (lf 999917877283455038) (lf 10000416900) (lf 10000416900)) (lf 13893197963) (lf 3277089) (lf 102262634922036)) (node (lf 10625756950164750401552) (lf 122060287959238) (lf 3309929) (lf 963872582892437562)) (node (lf 34637770711055) (lf 131407277777063) (lf 112159112200268) (lf 1144037459110953056))) (node (node (node (lf 1812045835) (lf 118757591285786) (lf 1812045835) (lf 1812045835)) (lf 97926681079912863791333380) (lf 974951) (lf 131949449314332)) (node (lf 5972959257) (lf 12322920481182758518798) (lf 3522875) (lf 126450682986548)) (node (lf 6912598055) (lf 123159866687688) (lf 3375481) (lf 7896134317226884448332)) (node (lf 1450159) (lf 131957033582760) (lf 126452763656294) (lf 14496325720))) (node (node (node (lf 13892968591) (lf 96768029491236) (lf 13892968591) (lf 13892968591)) (lf 8486430125394151096454) (lf 140203706269886) (lf 8486340039101441851438)) (node (lf 18143888236557) (lf 1712209) (lf 3375445) (lf 139646433263668)) (node (lf 7046897705) (lf 15101321423) (lf 95666437472284) (lf 113257751543886)) (node (lf 11363464596172608782356) (lf 7584194661) (lf 123151745187868) (lf 14899314700)))) (node (node (node (node (lf 172037) (lf 7674674278363839266836) (lf 172037) (lf 172037)) (lf 12550750362) (lf 16040911023) (lf 113256409186332)) (node (node (lf 1543675923) (lf 936849882932019256) (lf 1543675923) (lf 1543675923)) (lf 15638012101) (lf 3178773) (lf 95665565499438)) (node (lf 14966841499) (lf 48933972254741) (lf 3490145) (lf 927843785873408058)) (node (lf 11879669901) (lf 827491) (lf 8926167092) (lf 1144046255204073556))) (node (node (node (lf 1187973) (lf 10066821142) (lf 1187973) (lf 1187973)) (lf 12752191664) (lf 811091) (lf 1144031961552699420)) (node (node (lf 118207768879251) (lf 118760409858116) (lf 118207768879251) (lf 118207768879251)) (lf 12249124496039062568972) (lf 3522863) (lf 1035940071326974004)) (node (lf 15100813457) (lf 122060220711062) (lf 3539307) (lf 8855446063959214129210)) (node (lf 105015240155303) (lf 127558852591782) (lf 1144026464464650316) (lf 1144037459111116896))) (node (node (node (lf 11476770955) (lf 738678303845810208) (lf 11476770955) (lf 11476770955)) (lf 112163609419908) (lf 1693419988264484920) (lf 95663149187118)) (node (lf 14563877015) (lf 122609573945543) (lf 3260741) (lf 1008923970718318644)) (node (lf 8486285992611741450374) (lf 1008925627905540248) (lf 3473785) (lf 963882478497087564)) (node (lf 1450153) (lf 892971) (lf 837765192095219740) (lf 666609714691473420))) (node (node (node (lf 3288473615) (lf 11006345252) (lf 3288473615) (lf 3288473615)) (lf 1646665) (lf 3416479) (lf 7896125293534955274286)) (node (lf 33537051025421) (lf 62128917192781) (lf 3359063) (lf 1144046255204073524)) (node (lf 15637749927) (lf 17114587351) (lf 8926298140) (lf 9372026966613175435342)) (node (lf 4228325399) (lf 7584211047) (lf 139646432870428) (lf 9529950222))))) (node (node (node (node (node (lf 1204357) (lf 7674539170375017906196) (lf 1204357) (lf 1204357)) (lf 8120639541) (lf 7449927759) (lf 1008908577555300380)) (node (node (lf 5436088337) (lf 8560172046994641551398) (lf 5436088337) (lf 5436088337)) (lf 5973286981) (lf 3211529) (lf 927837188803641390)) (node (lf 10805797015) (lf 8855446076609906966728) (lf 3227993) (lf 918836585276473402)) (node (lf 15637881001) (lf 193520556769360) (lf 139646903238684) (lf 1080981565829988436))) (node (node (node (lf 1351813) (lf 104463537258516) (lf 1351813) (lf 1351813)) (lf 69823216705583) (lf 1974385) (lf 123151745450012)) (node (node (lf 10403111059) (lf 13153894460) (lf 10403111059) (lf 10403111059)) (lf 5302231115) (lf 3211543) (lf 918836583665713204)) (node (lf 999887088542466190) (lf 48934106488855) (lf 3457381) (lf 1080966172667183162)) (node (lf 11812552844) (lf 13134568224772871192612) (lf 139646903238708) (lf 1035945570093285462))) (node (node (node (lf 1384593) (lf 87971265249306) (lf 1384593) (lf 1384593)) (lf 1597507) (lf 8121147495) (lf 1144037459110920220)) (node (node (lf 2214797335) (lf 14899871824) (lf 2214797335) (lf 2214797335)) (lf 114912724033677) (lf 3424567) (lf 113256409186356)) (node (lf 11476967587) (lf 66526963769431) (lf 3359091) (lf 1144016568390025274)) (node (lf 8781505959783715651750) (lf 66528037642343) (lf 139646903238740) (lf 9372026979807314968678))) (node (node (node (lf 9887580933094851559428) (lf 936836688792485920) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 98531217785703672605851654) (lf 1720444884563640382) (lf 95665565106222)) (node (lf 14563942553) (lf 122609439695047) (lf 3342663) (lf 1144031961552699444)) (node (lf 3288670247) (lf 23220273178) (lf 3359103) (lf 113257751412814)) (node (lf 3959857203) (lf 811051) (lf 95664222879772) (lf 87970325725196)))) (node (node (node (node (lf 1204363) (lf 720657308266528788) (lf 1204363) (lf 1204363)) (lf 11584834534455804051482) (lf 7449731119) (lf 102262634922012)) (node (node (lf 14026940559) (lf 104465416306736) (lf 14026940559) (lf 14026940559)) (lf 7047159881) (lf 3326217) (lf 95665565368366)) (node (lf 14966595735) (lf 8855446076609906933904) (lf 3473755) (lf 9371864826031473524794)) (node (lf 1400995) (lf 15101321433) (lf 918829990421299246) (lf 1080987063388209236))) (node (node (node (lf 319495) (lf 114359142055956) (lf 319495) (lf 319495)) (lf 1564847) (lf 132507191877809) (lf 8053751836)) (node (node (lf 83418980840614172431630340) (lf 14496235580) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 13758980291) (lf 3178785) (lf 1008908577555300404)) (node (lf 999903581216882830) (lf 122610110881943) (lf 3424615) (lf 963872581550260282)) (node (lf 34637904994343) (lf 108203214782563847118798886) (lf 1035930177937129530) (lf 1035951066443448416))) (node (node (node (lf 1646761) (lf 10335256602) (lf 1646761) (lf 1646761)) (lf 13624729795) (lf 8523800663) (lf 139646433263644)) (node (lf 3825410069) (lf 44535523106831) (lf 3440955) (lf 117653516222516)) (node (lf 1368103) (lf 103972048137830297584074776) (lf 3506547) (lf 1080966173204283450)) (node (lf 8781505959233624260750) (lf 132506789404873) (lf 139646903238756) (lf 882809987213590590))) (node (node (node (lf 9961448974183116652550) (lf 118757993938976) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 118211393151171) (lf 17114710238) (lf 7896044228741662457902)) (node (lf 10404224881745549475850) (lf 8191291231262545068174) (lf 3408207) (lf 1144037459110920244)) (node (lf 7046766629) (lf 123710025162959) (lf 3473791) (lf 9371909873022863589454)) (node (lf 33538930286613) (lf 1958059) (lf 1144009971319816220) (lf 104463000387596)))) (node (node (node (node (lf 1597603) (lf 7674584206371291693076) (lf 1597603) (lf 1597603)) (lf 12752216234) (lf 16175194287) (lf 1144026463994478620)) (node (node (lf 11879587985) (lf 118759067680816) (lf 11879587985) (lf 11879587985)) (lf 15638012103) (lf 3244303) (lf 9371909855430677545006)) (node (lf 12819062935) (lf 712787) (lf 3375457) (lf 927843784531230778)) (node (lf 12550791339) (lf 15101272273) (lf 1144009971790233646) (lf 139646433263700))) (node (node (node (lf 1368199) (lf 127553281785876) (lf 1368199) (lf 1368199)) (lf 12819308705) (lf 132506722107568) (lf 1035945568885194780)) (node (node (lf 10201768068) (lf 8560262132181328658494) (lf 10201768068) (lf 10201768068)) (lf 1679437) (lf 3227943) (lf 1144016568389681204)) (node (lf 1319065) (lf 122060287959190) (lf 3359083) (lf 9371909862027747311674)) (node (lf 91277957943850287122169894) (lf 128108608413863) (lf 963882479369502796) (lf 1035951067651424352))) (node (node (node (lf 1812062219) (lf 14899429402) (lf 1812062219) (lf 1812062219)) (lf 97926681115941660810297348) (lf 974935) (lf 1144046255204073500)) (node (lf 5973155865) (lf 12322920480632667160590) (lf 3350935) (lf 131948912214068)) (node (lf 88859811084653856798556166) (lf 1008925627905540248) (lf 3408249) (lf 927853681478058060)) (node (lf 16174686383) (lf 128108541313192) (lf 1144046255673950320) (lf 78074720927756))) (node (node (node (lf 7600842263877932630150) (lf 7674674287159932289060) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 8486466154191170060422) (lf 140203706269886) (lf 8855274920576303972398)) (node (lf 33537319477275) (lf 53331750412365) (lf 3391829) (lf 1080990361923141684)) (node (lf 11342766245) (lf 17114603743) (lf 95666571690012) (lf 1144027563506303054)) (node (lf 3825623079) (lf 7584194637) (lf 6711312412) (lf 127552744914956)))) (node (node (node (node (lf 303109) (lf 101165002326036) (lf 303109) (lf 303109)) (lf 33539064504349) (lf 17114718415) (lf 1080977167783411740)) (node (node (lf 1812111379) (lf 12348522552) (lf 1812111379) (lf 1812111379)) (lf 14564335817) (lf 3195157) (lf 1144009971320258606)) (node (lf 14966513807) (lf 1531272257522516036) (lf 3514795) (lf 9371873833230728282170)) (node (lf 11476967565) (lf 843875) (lf 8926298164) (lf 139646433427540))) (node (node (node (lf 1253509) (lf 114359276273686) (lf 1253509) (lf 1253509)) (lf 12752191648) (lf 811059) (lf 123152013983772)) (node (node (lf 14429659287) (lf 14899773508) (lf 14429659287) (lf 14429659287)) (lf 14027432139) (lf 3260721) (lf 1080976068271767604)) (node (lf 1843361) (lf 1777753) (lf 3285391) (lf 1008908579166224442)) (node (lf 97318524477583) (lf 130857387475110) (lf 113257751363589) (lf 1144040757645852772))) (node (node (node (lf 13624254603) (lf 91270202834976) (lf 13624254603) (lf 13624254603)) (lf 1630279) (lf 1693419988264353848) (lf 963865983540690990)) (node (lf 10805780629) (lf 131405666967751) (lf 3293509) (lf 117654455762996)) (node (lf 1035920284480454790) (lf 123159866572952) (lf 3506553) (lf 1144026463994839116)) (node (lf 16174686377) (lf 909411) (lf 918829986595848220) (lf 81373255860236))) (node (node (node (lf 5435957263) (lf 118758262374436) (lf 5435957263) (lf 5435957263)) (lf 4899528773) (lf 3514795) (lf 927837186387722286)) (node (lf 18143888187405) (lf 132505178595533) (lf 3408215) (lf 139646433427508)) (node (lf 12416524453) (lf 17114587343) (lf 126452763508764) (lf 1144027563506466894)) (node (lf 3825524759) (lf 8523751535) (lf 918836583665713180) (lf 8560172033800502018062))))))
set_option maxRecDepth 524288 in
private def p14674 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x261e1a383410f3526160a583a48837106c13883b8930707942a5496b845a25aa4c0c18d034d25fe0c681ca92fb0c541b2497b84a20e9a4bcc30d06cd006600c83f285db106c176497787ca0d8a4bac45502aa251c48ec91d040525ce1cf84550a9525c61e083ba922b2454099496f809e012c1af496d83d2083a4b5c90508e125a6022831092cf064410b41eb89f214942a5832103d6117a4b2c50b0ae211a2176c27105d9258e20c846e92c3159c1b183e108c90ca612f832892bf142c1b2495d849609ca4adc3170686156a4acc54b0a1a0d8a4abc31d106900ee12984d7007525561d6845b09fb13f42aa455b84a2156a181c3030735254e1e2845c92a3072c0e6819502bd253e19485010a19253607080b2832f065c10b455187f215422adc55b08fd12562b582b108fd11e623c8494925f06341f94475884211d2481c3a311df0c7c27d852891c713cc28747e1868e23222b4c349070d159646a88d28ac70c5c15483628a9b0aac1b141e183c215322adc31f0ab313e428645538692116a2a8c2510745153e0c5821487db107c23742ef87da0bba2a6c1dd00a1151e1a1845a8a8b0aa447743ad88a60eb22a1c22511c514fe08087e08a5700b449740978306025a291c22312050e8e1ce83a281570074055425580420952129c02104a5095e010825680cf006c0334069803601a205dc02d017502be00e80ae80df00ac0374071805601c20abc02f02ad02b600e80ac84cf00c41334269806209a2132c03104c90ebe1cf83ae89ef159427b451f8aca148a247c569091d13f62b4852a89cb15a427e40038a7e000a26ec53f09b912fe29f84be893314fc24c44d98a7e139225bc553096d132e26c84ca89f7147c27d44ed8a3e13b229cc5450a7114d62a285428a4b156c2ac44c38ab6130a27cc55b09f113862ad852489af135c27044e789ae139a28ac5150a6912e628a84b888f3158c23c44438aa2110a29ec54f088514ee2a68442891f151c22143eb8a7a0faa246c53b07d500ee247803a890f123401d4485890e00ea23dc4850075000e23d800288f311e4001446d844e1034076818b08d90e961ce83a4874f0e741d3424f8072093a492c18d124907060bc81c0891705dc24548f1806e23c24a5c40b12110f5601c83d485cf00e417340b1804a02c247bc17d11ed056e01b815a82bb00dc0ae415f806e057a0b1c03702c509de01c827684f700e413d4275807209d2139c03904e509e601c827882c300dc0b0406b804601aa05ac025016901de019807691cf009447340c3806a030a059c025016502de01280b6829b009c0a642598052096212dc02904b50976014825c80cb01941f942d990d222ac1c288ae849f0b6412782749293105417f8434928f0e7c204845502aa0eba4a2c1e30355250e43e882503e2227a467c2ab119d234e0c588d29283204c3f380f9108d24fe20a8301086924f6208843290870c5c1b244f38a8a13ca3f2c7e10fca03e442147e181e603fc3f048e991d2110a49dc029118124e62098470926f10441dd4935882e076c21949338ad6235410645278a8a149a498c375073512262a984890075158606d80508a07140c252c561094924ae298850e812f039404b45498aca152422144a9925612a2282c505093f158c24f492f813a02ea263c55b098d152e2ad854b088524b625784938ac2124a283c1350a0e24ae2a984b2925314c426844918ac6124204bc09700a1174627a83208b9f173c2e88050924f03a4028492583ae105c0e544d589aa13642894923883211c2284c22506a911f623e85088a03156c280492181360142477c0ed11dd247e26c84d4923b1324298c5450a61246e1bb88d087630e7c1d843ad84c60eb248cc2ab122f0c5c1b144ad8ac212b248ac4b5076b0ed401d4913862e0caa488c3ff08c9243e075821a91f7105c21a45398a720faa28ec41308dd11fe15488ce86b315a4284435588a211a215ac47f0a390ace1aa804d06b1006615a82b3003114de226840508cd144615688fa8907120c29b83ea8a1711fc28844bd897a142a486c30d06c50ac62b2850a855f0ac4157801892171194186c30d0a1512f618684bc9213113c23244eb8a8a13aa25ec45108c9120624084bc8a5f156c2974907831606da482c3ef042d0ec613183b091c30fac28785450a7111b6470846c9207062c0f482148977151425d48f182b610740af448b806e056c20e88f0876b14fc24541c1806e0ed40e0815c9203009c0bb8145029923fe01b8179037a056a47ec49f0ac612c247bc3b7052e23da173c2e7049e09ca1eac2e707a923ee0c883f291ef00dc47b48f9806e05ec02840b1814a038405848f782be005c13b48f585260b74187487390e610a443648f3846e08ec44748f182ee00dc0a2815e89c715842714231884208c423848ef842623b62208368843b06440d481a3043a016c049806a91d70a8402848e98a96156c26748e7814602d2472c42305e5238e0f48451042a235e46b846688fb15a428b430d88fa15aa183c30700920c32137c26f0031086e11581910435133626684d308fa11fc2b5851108ca0f841b348e191ae084246fc0a9064123761a0838691b7102c155846508760d8a46cc5670a2d235e2b588d58aca1332469c1e7041923461198474919f0c541b145678ad2159a1eac24f04f50f4e1e9804f07a9) (ReplayFast.packedGroup 6 0x12ec29a81b7085a053c4b84a49873e111c5134a41862a100c0c583f71476290421c843f1489291e1a18320948b1434289854b123e0f9c10a4a4185522902521c027004606aa4c1c44b130529064708a3a947f0c5451ec2ab06d128ee18a82a906d128e602e806a946f123c2904a3580da04b21d1c3f507920c5412882a9074614a41b44a338cb218f4518c4490686117a517c1e5144d28b60d38059038928ae0d3805912fd28a62ab8a27862a15222a2c445089e1e221f5c2a907d614e448f850f0a8924364848317121926161e483f511b217bc0e8856f130a068a512c1e30869132610181b70976132246cc3ff07ea17bc1e488d894471c9c076862c923b055448e8a21878a251a0ebc417031a075c0e389010345287e1e489c0943b100c206879c94370fe41fa875891db10340c582270a72134428788ed042927364e6842c93ff0f2450c451f87ea0f0c28f89fe943308a44e089970bdd27fe1e1894693eb04fc117824093c3081411e49c1840e112c22e434d81a20d32238c45308e1035e14780d6933f0f7c4cf42ed87fe0bb20e6c1830399141603f850488ef0a2423b437582d6270209cc373027104f61ba813c92a7111c4a942df852e0b7a1c9c39313e9271e0be89fe8bbb0fd44e3406781ea019a1d6c407075914ae062852a8297052c2ee45e78522179a045c08b13c12576148895c849f0a4c127448b828a122a4c0c1d71301285e0768366942b08cc49c4a1389aa084a508c367141f0c342334a0d85460d7a493c183124d13162a484c50405282e145808908f5282614982dd04f10196027804d02b6004c0614063811a01dc031806481af05d406b848885e70fbc1f882f2940f025416489a2934f0fbc0d144bf897e12d2475c08f00ed06160c288ea85bf0ecc16f8274918b05144d348c3854e0aea0e6c17f035507160e683ef0389120e1cf83fd090511ae2b9846a841f087c10748019002231416788c2935303144d449af935e01aa4f8c29500a1141602b89f084b303d400d8087018e0962170c29305c209ca1a6c0ad0a0a0d324f1c09513c50e661cc8a0581ce0d7a501c3a902bd2806074820893ff0edc0af45df8bbe04d24fec2cb00d527ee07482a306b50246048806a93f302ac47ec8fd0265107e163830880d30154034437986f2107a4fbc18700a126c6029807900e1029e05380c280b30164045806a8147028c2f5400d806226c2003c007001a0142178c0050016014212cc02d12290936126825880bf0334178405d80ba017c1f949f5853e0374197835684b70a7412d49f3836a01ba4f8c2cf00e127a600e89e888ef09241d58266883f107c23b41c386f20fb20ddc1bb03860fca4c6c01f019600b4147898c80c7018c0dd807693df23f405649ed85220bac4ae48eb813623aa3ecc05700dd14fe29f87d901ee1f7228fc3a50a3e14b24f5c1ef019e02aa4f4c3b5094202b20d4c027004606a2033c08100aa019a4f3c21f0e4d2796047805913c70b2403549e180b201da06fc0df016d277e05d85030695029605280b493bb0f1c1e4864893b70f141e387b093b3031c05d49d787d20da2481c559064114561fc82511205121e28a84868aef15d42bb805093ab0a6412c49d383be061c21949d18c9a19541e186529373038405b49a585320254163831092af02544dc4955812a0c222f7c3ff088a119a2f5c0dd1349179e125825a8bbf12c424f80aa81b3028c06c80c28bb70d24273c44509ce0e2a181c035006604ba176c45108cd087615682ff05d9052e2ed85ed043a17bc222814b0bca179c2f0839d06920c0c234846504420f8410c80eb062a0d9c0f5850c8607052c2f28349073a11142b6831503d5087618185eb0826087229dc30508610eb61cf83ac88fb11f42b4447188020e7c1e38954874f0f2422d43038bda25ac2f7844507fe11942b6852506060f242f34303888a052c2f2845b06921782116c8bf12ae232210ec22d08e1052e29d85dd0bce17841b585df04a20fe42f68303073a176c18a814b074e2724290414b8aea052c10e453b8bb6079c2f385e106d6177c12883f90bda0c0c1ce83150552123c29083a3079214ec2f549cf88ce0f8c106431b898614942a581f50636117a4e6c45d0bd314942a0453b87820e741fc8251078a14ec2f484eb0822178e15d82f508610d4e2088430827304e41a9839a8607111c2f48449088a178c2f7837112c504f609e83028a53149c28744ed89da14a24e5c29d04b927260f2848e91b323642b749c787920e8a4c2c5271309236629a842c89cf236423240bd817a0cda24dc4e70935271616183f2938709fc12480ad136a094a4e0c3ab02ad26fe009801101e10bc604f80f301590bbe17782f0937b0e1446449bb81360c424dcc2c9062126de14b8278936b135c251435d81ce0d724d9c429119926c61428488935f0b041f940c982da007c01680c9076926b61708076935714c429d49a9813a02b24d3c17702b5269619880c29347016c03549a18156264405d499f887210fc499c93308cd157602e809500d509be060826e87b7111422e855d0aaa149c2b383a307b6119a4cec8e911a5266e24785549333015c03849978a4a15b24cac0e3016d264e1a080a906260c824c8c49f094d263e2068466931b05bc1da497b87f225ea4c5c2a9057926262228468930f261c3c383490f51)) (q (ReplayFast.packedGroup 6 0x440c7806b034d125624a84668a9b15343384215842a0f8c1f48a108d7f0aac50b45f98d7e25c42fc472d83c624fa35dc5f712e21aea382c1e30356269c38244bb845e12ea38ac18d03451c160d1855d14491bae03a822f03aa108c4bf4489851e1222182c30511f51ba61e383ac85ab08bc16a46dd882a26ea357c40b0d911a6e12e861c8ce3102c23341f583d207d2330c825102603dc081880913461f7a323c047008a0822321c19b07e503f607e87e68c6707544fa461b848a23fc11f45f5873e26ac4a345e5873a094452a452f8bfa081c51941fb873a190a0fbc1f7045607ec22581f7044208cc3a0864703d213c618a80ed148a118e51589d683f707ec11581f683f7112c0fb822103f614bc0f4822f08c618fc278446383ee0884231452f83f628a439e44f183d2198418a80ed145a148a0fdc44b03ee088411785e503f615b4292852f05660c5431984f106861f542308a628a5f112c0fb822f0bca07ec2b588d50ada149426385f50a5e03b4291452f8d5e2a2429745f5889607dc11086070bea07a429b825d0c3627022f2c6710bca18fc33046338c6617d41038a308a5f112c0fb82210ce21abc48e820703ca1cec52c820289e31b7431f872c83eb081c054821f03e911860c581e908960c4c2a584cf0a46083407d88e883ef259c0fb42a585620c541b483e5144d07ee114898e83ef07dc0f4844b09e20f3c34d82b303f61ed43d887a112460d0c1e987af13b6292445b852d0aae1bac1d741fb8d3607dc0f4844b09e20f3c1ce8a270a5a155c152892307a614bc1e488b90e0a0d0c230820703f60ebc37447058c66116436e42a5862a07a4225839d0a96143426782a48d3713c434d8a650f691a6e18a81f703d2112c278839d0a96133c2868a65054b0c5432380ed0bba148c1b487730d360a94377c423125d1bae0fd84608c8728dc526463f843e0c6a297c64308b21baa278c1f7098b111418a81e907bd0c6e103822503d211144e7899f063512ee0ea84ba88c7190c31f8319863217ba1e7c1e3048208f40728209077f05fc4d389d284bb0894535421d8152123c54541f7889607dc491873b043a1cf41e389230e760e7c23182310ce2251c2968a2f0ddd087649c81f78e82087439d81f7045219c418a825d0e7a0efc2b68a8484bb1cec202839f03b6105c12e8433086a0bfc54782f514c61c5403684f105560b4a1dfc3c7089614bc29283af03f6117212ec1db082e10cc21a8a93151e0a8403a8308843b1d040fb82290ce20c541df871505aa1cb41a1825d043a1cf21dfc2ab062a112c357873903ca0e744ac425d86262a142b685010a4a2a4210ec41d0896076c21983c10d5e1ce4103839d14be11820fbc7410896087439e85ef0ade15b42b585310a4a097439d839f14ae0ebc0fb8a2684bb17bc2b6825d0ad60ac4467871508360b541e0867114321aba16ac37b00ea239212ec2b30e5a0c4c1a187d114c508763a0844b0d5e079412e821d0e7610145248a7884bb1d0435781e508960acc3968a87068614342b688b508fe119c1c08705081a25240ed8670843b0c5435782d50ce210341df871506f6106c10e83cf0e0a097439c8a6d04a21f3a1dfc44b0a9a119a16ac411062a1abc0f282070896076c21a873905ea0e7451384c514da13bc0a78705038a0efc4a4806d04be1c5420582d49527011c0398950923b1abc0f282070896247439c4a6d83ca081c22589c9098a14840a78a6d126d2a462258343146207f419549bb85fe10c2472c423083609c447282f305de0ab40e582a103b626ea494c3c70a4624a44a34a8f838a05f44a84a8d85420c224ebc0ed13ae08521efc50914d215b41ef854a951713040fa4a8987822702543c31306861f442a54a6b881629ac2334a85888a2442377c6af12d61bba484c843061a242230dc3c10c352a0e1ff89089503076c4a44a7f81da25f253ec1e3129129a6232856d14d215aa2a3c3130a8d29ee41280a5109d23ee0ed88fa94f315ac2334933844e10340c5893291d30c4c1a1848f0ba10c86190855906c50c661e4839d088a15bc2b685270a4a0c642a54459862a02a40f380ed043e11641b483e907ca23a41094a7780ea04b253ac4f90641190620584648c37186c20d864094e7089c4c74a718316084a22cc1e70a1a144c28584f90986247c19081f5042611641f3853c94df1264037490b921611fa536c3c10aa21ce22f1c3f904a20aa4209847f0a1e149c27585e30aa1272e4e5825d053210c22f1c3c10bc529ae18688ce94d3152c4bbc2b112ed1536186854c939f133c2b689ce8a6f14dc524856a933f0f9c4cf4a67915e229c18e882494cb0df42394a6393061aba530c29904b911f617d847d119d28a63578739143e07941ce844b1451297e2aa89c98896272252ec4190771151e224899b0a8d23be12888ef1499296e1e0841a8ab70c542ad4a478626291a2efc0f30bbd29660a789369187094446145a78152169a2eec0ed147d0c6622d83190bb90ff607983208637112c0f2831a875f0ff41e38447075d177e04f80cd0bbd295e1e3844708b913b6276898a94ab0c7c529c4fb0a7929460768a3b149f13541084a4d84a21772525c05b01e128ee0768a3a8a8f11242a34a13942628ea516ca451457133c1b483e50a9525c618a80ed148a28ea25dc18d145a28ac24581a2836f) (q (ReplayFast.packedGroup 6 0x7d40974403941e210a1e6c40108061a221c3c7650ece0f243b1431f890e0f3217ec47f0a5225ea17bc2a113ed072e154890c825f1c9417b873b03961d2c097873106260d0c17e831f04a21d0a17ec4f506b211fa17bc387025e1cc417b871906fe1d3422784210ac6142c2b8846904420bf4154890d081a19d403a8924870f04bc39883870e9a1d2c224834705ee1c642108563055214342858359121a14042b88517081a244c234838b0cea02e4110813114ed0e1e17b871905fa105446842fd884204bc39882fd0a320ac42b142fd8e92108417e812f0e620e1c1a3874a85ef108409787310ac60d6428b872505ee2372210c383025e1cc4392831308621d341198341084213ec2af86b10e4a182c054812f0e621d2c1598a311066081406f823e886310c42b38709025e1cc4227894b08ca244438c840d0e920bfc47d8674886304bc398872506820c4c27a84218d62237c30544198556102c48642f3888a1192177c251105909be46780a9062a240a097c72504de12fc3a6812f097a233a137c7250e32070c3a68451062a04bc35881e514d107660f28548839f039c0288295053e0bba0e5c36b0e1104be097874907fe100c3a682310ce904be1fd812f0cea10343a6819986fa11ba097c12f137e066409780eb04621d34205871900ea0fec1f0815f08a206340e78367044225920ccc12f01d608c43a6840b0e3201d41fd83e103b206340e5822106ce0ac42b58354825f08c43a6840b0e320fec2d685af06f601d40ed822f039607140978149033209bc17943e7912e206c18e889087bf21ac437831d10250f6e25080ae877f154412884ec86530d0c2ab855f056213dc15a897d148e03cc1c541df83be0efa18cc1d50e290c161bb823308e50b5628685130a96247c1f382128487013416a41fb8842246a0fac315048607d40fd81f5060a0e7c1ce844b06320d0c3ea838f12c61bc422c8648863307d4182839f0486112c1ef86e108b218da0fdc1f705660d243ea41f5860a090c22581e90a92123c2ab84f503ea07dc15983490aa6117c18f820703f615242ab855307820d2427f854b0a360ca41ed8413063210c21edc4bb07b507ee1e0844b03d21b7c20c83c507421b84263887e83eb07d40f4844b060a152427f85470aae28c410381fb078217dc26089350cc6088c23044c189760f7c37841fb87820d0c2f283c506520f6c26286bc83eb07a4225848f0982090c0fd863503ea1b7a0fdc243060a07a4225848f098207ec2668413123507ee22581e90a92155c12181fb143e0dac35c44cd8dc607d431c44c7920224da262c4130a750ca61948a5c89770f1c1e286f287b71bc41ed86f688331b8c1ed86de87bf106448d4305862a053c2258305073a131a182c4bb060a090c0a7844b03d215242478557098214bc0fa83de8977053c12183430c7a112c22c86e6860b0c14121814f089607a41b582b30faa152c2a4850d0aae29fc29743058976090c0a7844b03d20d241a181f70c7a0c14266869689770c5425d84c503ee0d2412182b30fa912ee0f4844b0a9212ec26281f70692112c2ab84ff029e07a427883db09d2193a278c55709fe053c22581e90cae13a654884f0897713140fb8243029e112c0f487ab06920f6c3d2445d808a0c22215c3f507920e9c2f482a485ab01141854243897e090a152c40105f610aa121c2d5048607dc0a7844b03d2117427880ed08b2088c15286690aae0c6c49a445d8692112c2fe820708be155c513839d0c9d090e16a836b06e604fc0a7844b03d2090c22e84f108b2088c334445d88960c540a781e90c2e0aa4327839d07f2152c27484ba8487076c49a822f04860f0410281870412117406d8557025203ac15242d5898a07dc1a4844b062a053c0f482d509fa0f6c32784f104461a7a27ec14f089607a43518657099b088c27842d5899a03b415285190aae154c27e87c3078e1efc16a877705f615a227ec315073a0f241e2854b0f8e143416a88cf0ef913361a483150cae0f6c32744c586d6053c22584c5098f193c22c86f4898b0c540a7844b03d20e74513848f0aae130426281f5143e195a262c6fd03f61b02261c4fd0aa512fe1198a6489771794128833f05760bd41cd43df8dea179436043db873a266c1d343bd86e214721b0c09d134108360c5820c831f063c0ad431b8782154a18cc2f5070d097625f81328033105400c42158196277a107c0ed041d053e12e84c506360c6431385f3044a17bc2b588d50ada1494263856f09e60ffc22581e9040e270452b820308be0f04315814f068e189420d83bd042a0f7c30c825f06c20bec1684319844a112c18c431b898a089422581e9063618b428485f30c5215b410384c70a4a080c4e08953029e0f0449b862a8637089418cc1e901da133410a425d84ba0c6411285ef0ada149418d85f3143e18a218dc0ed044a17bc2b588d507fe150c4b68189043e2614369431986d608940f483190bde15b429284c308961aec10381f51382295c51883c10d36192420d863484bb0dac10586c704ba288c3ca8759073a286c15488ed09761a3212ec36b044a112c0f485f9040e0c6c10f864b0c2609444ad853704ba0f6c31c865114b61872363c36b027e1ce230fc21f109d187611281e90d8e0c6c10f861f06321872363c6c906321b1a39cc1e30e0a09141df8647029a) (ReplayFast.packedGroup 6 0x20ca004c15505b5001600285cd0312010401f803d0086173c4b583d2800b0dbc01f803d0082010c00285950aee00241ec802306d6163a011c36f0012164c2c883c907ea009401483a3077e094407c882a80130dbc0c4859706d6163c2f18590800b00142c18025005217142d280a906d60bbc2dd40058312001418285c6800b00142348189004a00a4020804307b2175c1e4836b0352131441540058322178c12883f9056e0dbc01e80250046001400480290082010c1ec81b703860dc403b830b12c605740e8855110561fc43ff88bb110e148420d845b057206cc24141d187920f142e941b78082010c1ec8251007e0094014835b03a20f2420d81b70b910746128893a832312fc0c8836b0b6d0646021803f06b601040e883d906860dac01285b903220f2441841d186d60ef42bd859b0b6e25ac22484590b5106de1a18828835306242de82510b8d064621585b483130aec2d281a9032216cc0c4821f0b05062625d82bb035206442d982270b9a11a40cb83f507de062452181d10b4a103427f88d3089a13440db85d4857712a41d282bb03a2290a1d2c44508d212ec2d885a309fe087c2c042bb888a12ec15d85ab0b3e13fc10f857c85770104234804307b2111425d840d004a0fd41e488d9085a273411385410b32138415d83a48a2b00fc02085098a2a08242844515804a009c0f681ef10311426012802710f207cc40f44ff83ce24ca25dc36f0b1612ec27f857489770dbc2c580250b2212ec41244ff86de087c0d481910b190aee0f682ba897702a42ba44a9832206a2234c023004e251222dc57f01521682215c57b0152166a20dc5a3015216021e9c5c303ea16aa1dcc40b1215072e1ff81ca8743216c0f98862872f1f7440780f510090dbe0c681a886a712a4099431b88c2189a15dc1f1104509c622a85f483d707ac1a982710c1e180c1b7831f0c12232c1e283c9025e18342088937077224042f3887f074222f20f5c36f0c1e1824301831f0c0e0db418a839d0be20aec308831b0c0a11240f5850d119e0dfc300431b862a070c30088cf1306143215dc315088a0aec18683230c1a18042aa831b0db90dbe30786030c120dac2ff839712b611fc302850b06de0dc42b8860106ce18421cbc6030c120dac2ff82510c1e09c41a983970a1211a419a43978c0618242ff8251078a0f24097860d0822272c45f435384e2183c3018609067e0f4c1cb84bb078a0f2409783530c190f4e19f82710c1e180c304860705660f4c3088445119a0f14097841b061a18021e9c9630a3a0fb4097860d08561802138c60f0c0618241e0850907a6184422284ff067e0a8c25d8a0d0096037422d83d7067a155413885670c82180227fc3c10a12180c19a83370bce13fa284c60f0c0618243028313068614542ff836b0566232227fc8e704590f4e4b1851d07a512ee1b584bb0bfd13f6124826489f70a041da44f7850a0ed2242c485092201a607a806889e303cc04f89e889db189431582630c3113a60fb86d089a7028410a43618af2053c2c2434b818a0d8212ec34b063e0d3a0e9c0d3010a09740e944cd895e04ca263c17d02b911d623a82be898b169c2c344c38102033407f813288eb07dc3c94473888a0c32230c1f7057d101e18f845e87e30bec463436788160bca16bc2950bd60cc400a8272843b05ec0ad420f807227c20cbc655032e25ac3a780ed07e2248c1b387c50a1e144c298891f041e11cc1be837f0f521dec22982db04c6101c16b821d036a1a821f8c655032e25ac3a780ed0442083c23a84d286cf0d9c0cbc4610caa065c3a780ed07e111860cb874f08c21f2210ec7c1073a19540ea86fb047a1e6c10f81e7040a0872107c6550df6079c1074197832e1f241aa856b0562243c1f841978f92065c11486a0832f08840cb44758a160fc2231c2ab122e24ac16d43f192fa1e6a10ec31504390de6075890885af0aac48c88e305ad080e11181e9120e080c0e889e086cf0d941b3831705561ea41bc877a87870c5c51e43b1815229d216dc45307610afe16d87bd08a2085c39f822503d21e4418a82bf0a161914076846285db0c542a542db84660f0a15fc2db0f7a085c39f822505b61ef415f87b90ae20bb216dc6450dda0b6c26982170e7e083c16d82170e7e088423a89230f6e0df41cf87a308a60c5c29e42db842e07a439f42bf8986076c20b84c507e223ec49a82a1034e0afc0d1890112aa0b6c0e444c58986105c49744c38d32085c39f84d3098e148a246c39d07f20a9c24643c38dda0f3c3dc84c5042e1cfc23a89230f6e29941bf87a30ee2098c26188a904f20a5c45983c30f65130e10b84c30e7d131637682170e7e24e449187b90f660f4c26287b6898f03b432244c58786228c261c21f0c890ec620383b0842f064411582168983110421d822711ae153a23ac22108ea088c34c44bd863e1ef41a087ac83f307e4489444b88960f142618a208857111c21544bb862a1452247c891074221d2243c1f50ea110160a7872286470d644b0430d919e0c34320431f869207da15ec3ff081a1a3215dc445150a265c1d3416f844a19e2068c31504a20c8a041c2a9062a0fe4128839d05fa11fc2ad850f0a1a149c275853909f2154415e82bb080a0c8c0b7828d0106034418f446f844e1a52234c5e71181118628585710a1110c606689f88843)))) (q (q (ReplayFast.packedGroup 6 0x14f6113853981da09fa21fc445089e1cd2189c3130a9510f61ce8538887310f421c843f0a79153e227846d0cf5152e0f3899c8a931d7c0fa875a8a7f14fc3bf45478d12053c34342038466080a1b7c36f0ced150e0a7875c87870c5c07683c3123114fe0fa87688a7714fc2b544618556100448643ed86360da629d896b0a76285429d836906ff0dfc1f6436988c20da415f81f70e450da629d8543057e07dc3c7823103ee03b418b878d0a8e0aac1b4454792521a0a1b4c36912561ba22a1c3710a751506296853f8562246229ec2d506d114ee10b82568a730aac47089188a6f15b42b5897705d9118623087808a5f0c5c1f4c2d510850f8e07683e907c624221e1c1e705a90f0607683c2875b0eb41e089348a07140c15f4363820a0d8a245c82510d203cc427427184e2215a1adc36506b603d424540a7814e04aa294c76106921db210ec21d0c3510ce0f18432861f1d9c1a38760808b0134022830e8a4f1ca41a387208a47148c1a483410dc9148e36783470db10f861f08846877b0ef4438405580aa015c3eb42ff85fe2752290c3410c75145628a862e8a370d2428ac3470c4914261938000890f0134104434f890e065a188c31106920d0434a43118d1e0d1c34541c9869e191c188820882b305640e4418f82f6063a0ebc22f03ad141e1ff8908897b12f43c5834706821e7a22ec04d08b9106e03d841a89fb0e044644487890e1e72157c4fd0cb106961578196831b063420b81a5059210d2157c2af0c1905f642b87f501f220d2039c1e3045e01cc117817c8a071eec0a7873c89fb13f431844ff845604a227ec1f50c2105f60c68935082e05f227dc2a3053e10da235c91f08d50c8618a832080e7105c039897e89ef159c46d40ff90e220d407f87f484cf0a0413344f1904e1fbc07c885089c3188c310814f0c010006295800109551356063813286a702841a980ba89a702844ec414d81020532268c29f038f0264187417d82fa071a23ac83509a2228212bc2bf04ae11d20b0c3b702c113460f88880899b231c4d9889882df05bc26682230ea513360b786a486c30d842c4408980fe02243fd4041808221a2262c10302021f7a260c183140112ee074835689530404417449b90ca20e40ff885e88cf03cc080884e87570eac44d446386b60d9423180f308cd123e07c80fb0fd910a6420883b085220fa1d5c8830756224a245c7e90fee10a43f94485903620dc214882e890705c448a4469891e226a233c81b085220da22dc45b10c1118e1b2835b01e620ba22dc81b01e621221adc87310c10126024804506b50e5e1cb8940889b06741f94441846604a2215c82101e62132213c42713ba274213cc29504f1029e053812c87430e84405880d03da203a0f7c1ef085620840f8887a83df10ac0f781ed102d10b606684f0885721dc40e81f31139106e02b841a87a700b4017802b0ff10e861d081ef03e22172019c03307a5108e01b80508187003c061441f819a04ca20dc07109261332202c03109ed100e06680f311fa017a1fcc52b132226a201dc021007506de1678505093606da037c133125a01ba0a3c9b5028d0fd635686e7044e197a1cbc397020614fa179c97905e50e5e3f2839687df1fec1678892855f053c32b429d862e253c48c415d81ca02640ae40cf81420a2c269831f019500360ba801d019e0032133c2cf0a0a126c133424d812a0a6420f41c1828a070401b829d0c860abc1264075884601d21f4c0ed042613544214311809e0c421f0c38510a50f4e046805087a30e1441943cd87fe1aba0bec03702fa0142138c83501e621c203ac07512a107960f282708793229c53088aa878b0ffc1dfc44f09290ef64de88c684a30944287850d09d613e44c5810501a10e9e1c888b086cb2124429842910b10bc6076890881e303b4198400785e2001c078420f91aa0ac40768a1706ca0fa410743a5843e13fa1b8c23312450dbe0aa84628423062c113821086c704043f3435587d610fc509434f809a25a20cfc095033e01744d740cb81960d3c28180348663257c18541d988a20c2c285831506c60f841f2846703b215aa185c57106a90bde5278a3e85df04ec09b80508037006c00f8021003a1f6c165881485b7264c1898a5284eb272427a420f8882084a0b1c0a101dd05860b08163009e005c13a4005800a083a0e7c005039d00660028018857700144934185800a06120f0c00503c1025e0028096855f001415742b9800a23e2028c00500a109fe20681d084ef2314442416f845205ba132c005053e24820d4c031035109761fc88c284af07dc20241d1889e100a0e1c40d098102ae06280aa834f027c0d341b784fe13f2012c295004906ce03d87d883570ffc1e640ab813a02aa0d4c08709f5069e07d89ea8323141c12e418987a224f20aec00505ed053600d84848003126426c8071000209920a3c24904fe095a071c0e305360d7a034c08100d101de2248347074d010e0ea897f038a122c4d34041904a03fc3f6403f811e26b201ec28704a500d606580ba805306ac0d381470299009e00280350ac1009619885eb002a09da011c803117206d44444005804a00142d2896b00461662012c03f004e0104012851510fa07c4104889e804b00fc01280410a122092011c1f50b3900160c485d9000a172c01f80250086171c1af8349098a) (q (ReplayFast.packedGroup 6 0x1d84294876f01520c54041406380ee0e0c1c081cb056610041f88045016e232416484bd03a205f2004c077009203c41c180f3025e04f448c850f0a1a0d6427985310a02145c159852300c60dc4004406385560c5c1c186ff0702102c227854d06560a7411080b904be098c37c8411032a0bd447d880100c610d20cac38905a604c451a413d825e03cc02480f1032e100417d82ab1232143c28584f30ae20b4454182630dfe0dc437c412f81e601240788347089204bc4b58371053a098c21086d4825f01241c182b3068e01dc27e40f3809203c40798233025e0f3c1b8896b032e100417d813d043e0aac48c820f0a1a13bc27c82d11326098c3cc412f81e60dc4119804901e20f3c1a3896b025e09bc1288726825f0d1c2388251025d03ce078804900ee03cc0eb819708c2085c16a819483af0e0c1c082b3089207e410b819503ce075c12e41f98a760d9a079c217009203c41c1807707020acc3f0813d043e0b5422783a501e5075e1a087d305b504f609e872881e70e0c15988ad03ae0c42078c1f906e225ac0248077041a0c5c079844901e21c440978993073e09d2106c6cb0d8607d435440f38ece1c743bc81e701e507e603b804907060e0415988c906820c3a004c6f9075a002433341e587ba0a920e8c0eb05560bca0e1c22708d608320cac72b027b0d0413740f3873e114c16d40f1843e03c203bc37f00ed03c618b81e701da0fa2041c4450646174203bc077082a078c21a843314fa1c140cf8181005101de03b81d1055a012437780f3032a04f4078840d010504f6356865f07ea03b40e1833081e304f421d843f088a11bc078413d88ca15b42b584f9056207940fc813d0e4107e61a4831512fa0ff42ed41e58e6a0e9434a41958a2208ac48240f3855a1bbc15480f3032a0a9c3594195889e0c5c191819509ea264c39340f387fe2a0c2b6857109f20ad40f285230a0e0bc41c5827f0d5603cc52341e5950615b4292850107fe113c0fc81e48553144410d83fb06f108464b3811d043507e618b834714d207e422f407783a20ab40248383042e1bbc03b86e70e6e1a5c076821f03ce29c425e878b099e0c541d8407780ee1e740cb86fd04221d4203bc2a90dfe1b6c19480770de90aa618b8383097a0acc154821f03ce1f3416a844908860b6c48f869101da29c216ac79f14fe15644c942a9870612f43a9872b089202a44c98329064213d422f83e509ca07e416d42a78a7a19920cac21f032909fe17886b483cb113c0cb8a830ada13e44c98729074a1a3a0e8c04903970e0c1b6419583ce0f8a024c2170091020e1ff86928093020c1bf83ed010601240ca87210d5a02a439a836b0e061cbc1ce80d1062a09d20cac6eb06d61cb40e881e5032a1d144ad8726832b0c5c0e5834311de1d1c33983ff0329072e0e5872a83cb1c3c38586a70cd627fc38341d18ea61ca4386819702de0f12024c08306fe020c02483ec827b0e9434540498e5a074402481f5032d01261b5804901da04f410f80a914f504f636086ff07461bd2024c049027e0dac1ff80ed05e204f4427821f0dca1b7c1d186b883a307943ce80ed0dd61a3415e81d10f0d07960f2836b0dd61a4436d875b0316287410f83f707d507961ff81e483a3089c0e841e5827e0dac076804905e204f430f86ce827b02944d183628093012409e408387da020c13f837703f6258c09781e50a3a1c6c1b7873283cb0ddc4b1812f03f60a9c18a82a905aa1cd433783c703ca1ab216ac45304c6246414e850f068614c4004867885530ddc4b1812f03f61c7433683c703ca1aa2153c7210e221ca42a086e884ff020c13f871f0e6e1cac467850d09f21d4c52380a90d6d09fe041827f054e1c4c2398734854f0fb4041827f08321c741b5870112b61c5a13fc72108321c42041c3ed060a020c1f6425d8db61e7c3b48251843e152a041c633010506ae3b086c50c7e1db2041c08304ba06ac12888cf04fe053c333427f862a03b410f81e705aa111413f42518d0e111422c865a8357197410f82508107020c1b581ab03160a9c20785dd0a160aa410f8549091a1bd2154c5dd0a1603b42a48a13091a079c37a42a783561dbc3bf86cd0423112422c41ab8ed21e2c1e0850b03560dac3ad41ab8ed2103c0c5848d0f2d020e1b581ab081a089c108821f0a860a9c04182a9088a29aa154c3bf0dc9020e20682270316020c2228494810717042df80830ee90a9e1138545055203b40e1854c84230a9c222821105ee1034113818b05f20efc2a742f994a21d52108c2a901da089c108891f0ae619c2154c2270a721d82153c22703160a9c15482f781da089c0c582f68553151423642a78ece29443ab41ab86d606aa13fc6950cce113c0f3852e84a319fc2a2868b078619720d5c2510356097634b86a50d22112422c8668835706ac2a8827f1476143c28584eb0ae20a9c17c825d150a1a72153ca830d0109fe33f868b054e2432128c1ab031609fc154854907ee087c1aa8a3b04a21bd21aac7690f1610f43cb42a9831615241fb83550ed20a9c076843884ff150c1fb822704fe03b4520427f844e03b415488ed04fe0e743c14543844e03b413f854287d70fac3cb435581da0d522a8c2f10cf90fae1ce83ea8a9711241e1443988720faa0cac229077d03d643487ed01ea213a0acc19502b10d8e33083630081) (ReplayFast.packedGroup 6 0x85c05a82af00d602dc228806f0772138205bc301126102d610b800501260dac0d2806b016a01be03785fe816b0ffc228890a8127085c00282ae800f001c020406180c223aa048c5e103ea052a041c63b0c4a07d4302406b80d618ba039c24904d101be0a7861480d7053c3014063844a183a02ec2ff086d016e20e8158809b03540c8404980f601ba022c17103a5010e04d829f0575006604a82c91471004604c88f480170044005800f03260062020c48b016a0114409403f85320c2200dc2c9060d004e16489548013020c07a4005800a004c0728209039a004c002823b01ca0824027817f00360e64004401b80820242004c0090026006c0028237007e0394104817b009e08ec16482cb0126042c0e28005002603941048187047610dc00d84cd000a26e4009813f001212fc00d8205069e22c411682bd009100fe03183368027001400d8013098200fc074836b0086265407f40438c8e0824035817f0083269c02e403f802600140748209009e0d7a009c0050036010400980b101fd004e0048041007e004c1cb403f80820e5c0208043001212fc00d800511ce25340708129067613fc0078209046a08bc0c3803f06b610dc1de85028087006c09681268083006c00280410736281c164855d00b204ac11a80090036049c05f8005041205fc0d14041803600240208043022a0cda021c04100b20b2410d8009097e006c0ce40418012006c020822b0181010600280090036010425f825680830ef450382c9024e072405f81df0411008e0b584048037006c08480050162010400286470036046c08e8109016200241bd837306fa08144d1805b04220f3c4df8257140e27f416180430482087422680f303060fec50082d90092008c254886c80470bec0e18023070e0f7c08083d080930d3c0cb844508ca15b4292840713ce1b5a00dc04d000a00241b9821b016e04440898043027608ec08780e502620dec104804f02ca07340c3817b02fe077c0e383d3134e0eec51c8399003600241bd837306fa0c94024807306ca121421481cb01f622bc06284a51156282c446407384ae0d3c076822900e501360048005137208441bd837306fa08141cb836d0592095c05e804d032a03cc078823503060754104808b017e0492078c24108c6088407840f3830e121c1ec40f184ae065c22289890ada1494203845f14460f82026c1e303be10dc21a8209082201341eb40b793720012049c399066d020e04180fd108d020e07b81030fc5004e1b98082800f281c0204005821a00240098005027e024c052800681270024041839701260dac330848b016b119c07d8846800f04fc11f822b0082024c50381dd02720e6c1a88006808302d40204063820e0862002c063027604dc0098009016e041c00240b780c6004c06f817d001212fc031810d01be004c09b813b000a042c11c8303026206ac0d080b712de073c23a8048816f004c004810d00c60cd425f813704720c0c0d5807703aa03c40f04005866e001419e406380260024041827100c6045c11f40b5898a1f9c082881280c700240868013010609c411f822b137e23fc24d8835020222c2009c00906f60dcc08681ab097e004c11f813b0212043c10c806309a223d419c4063847e037c09881d5009202d42788063040e05ba05ac25700ee06841fd894303de087c0ca818d09ce04ba009c00906f60dcc08681ab097e08e408e8013072e122c0d080f308ce011607b8808802700241b984bf0456095c08e8121045e043411c837b035602dc4ca8045016a012c16c801302b6075c0e8886c83af126c1c280f710a9074607b8852821b08f41228137027e00240868113066e0cf414a835e836f06dc44a4045808a02da0e5c4850a5610a20e1c5470cd906ae0f18009035609120dbc8930ff622440db8848835704dc09f823d0226043419b84fb06bd067e0ff8884833b0ef412b4077812601dc51c413d876e131a096c8e7072d03c6135826d084903064b380c081db065c1a780ed01e211141d2813c81e70e8402440c1825a04ac0608a4a817b03cc05e40b3809a02ca0cac34f05f614fc38f418d825e0c7c39382fb0e2102f62158866809302f40c6819505f60e3428c82b1119e012436d41958dfa065c36b83cd0bb5063605e86cd0d961b0c1e6831f09cd04f61a781d90e4d04be0cb82fb0e3903e60bd88f0819f0e1406740f381e603dc080880681e7211407d881081e319940cb86d70dee112c37940ed8cee07d43464073832e1a340398684817b13a415f4083816e02d44ca80bc800b25bc0024077833a2712031c81f109603e43f5404985f60e3428c8517056213da004c04900c628540044073863e09ba004c009010601cc10b873480e7002404183830f5a002437281e7043e01dc3b6840b00c6070c34a841703b623ec0398981033e0632039c06311f624d4150807708ba01ca041c0770012085c1c1838101061dbc0d5871281070e0c15988c9069212f429382ab081603b417940638092002403b80630dca1db43c48315119e1434041896b06e21cd43d381e712e5020e00480770eda1e243d684510619018e004807700c625ac1b880f3010603c2079c6c50ec21c4c3b5844708b1020e23e86cf0e421e1410f81e701da1afc1e3850f0a26247c109853503c9018e00480770106018c078c6e3130e09bc3c340838d8a))) (q (ReplayFast.packedGroup 6 0x5c40ba8885111a22cc0e0801504b500e60bd8885009e00e40008237000a22940d78319012101764128943000a0d2a017c17f02ee00ba02dc32506d1014e12582df138e0edc0a4824f07e5012e0c182990136009a021c179009500a603b82e30035009601480250a2900ae015804280a300ac0ae404b80560992023c02b030900e60158096806f0144015c005005500be44281ff113d00ae10b801906c1009618f852080430e44035401f800a17ea00bc1470159003e4f1800b001e02ca001c3b305d226da000c00100061fec44c81230481000e00188491132047400082408007000400b80eb00da049c00180c1003e00841668233070100860008861002e20ec00280c70835007e0028001002e20ec43080c700f60c941a94017802e000e00180eb00da00044738124800703ac000886100f6206c22d80030027127c258841e8007206c0008861019a03ac22d841b0002218440d80eb08b601ec20f82cd10360004430805f01d6000c41d806d096212440098221025600841f7889507260f9c04a801e80430304199838112ba01bc13c83e68027000c41d8017111d000e40d809f00022184066801d01d6116c009805700f600ac03687cb017204941108021095e12c425a8493094a12b424f807109a603bc2078457014e07a4001818b034e1322010c81b00022184075845b00f6107a001c325059a05440a983b5000609f4130824704e6224a00fc0670fd1004e00088610366004c41d80c7092612bc03d80050265004e473800110c206cc24984af01d601ec009401782422262009c81b08b6107a000c0d110762264089888f005e000419280d11076226408488490142044c08887fb005a004c01b80250042005c0a0805b028a01d443a827b003e224c193889700720bba010c03700260bbc01281ad0002034441d88990212212408887fb022600b40238897064e224c14982970522225444d8891011200843ec849701ae222c07c897e808f22640888013021221243fd829f05360a5444a88911126092450182668073015c14f829b112a2244282824908f1009644c80d11076044c44781fd1116063c46281a280032264084884902221fec02b80d110760284089888f0002225c01a84ab0932009444a80890a0a27cc3ec80711126220c0d682cd02c22264084884901a220ec0508001112e00d4255849902221fec01288950112044c447805713e6220c3ec81ad113626344628874804b034441d8899021221240508001112e00d425584d902221fec02b802d0026009413e82a105320a4c448889300420924039800307520eac0a0815e804b226404c80d11076044c4478013026e011a000c0d1107622640848113111e044400980e70096000404c80468003226408481110096004c000803905dd000644c8111112a0224068883b02121fec0608893036e0094140800101c6206a025c29f05360a540db4047884600be10088828027004c01788608027004c0988205048900be00980d1107607f4070888e804b0fbc08888988027012c023804f11160ae40bf8187110621d444d814301da2184012805d002622540518893005e0adc165889108d2092412a84df09b612e4271837508ee06b4166808b07dd00be44a818700ba05fc43a8047009e012c15c888302ca011c4d1884900a6021c00f802f08f6124c28280bc8147222c0c3802500ba05fc43a801f008e013c02582b9110600bc07688610026225404381650146001448a40a3818e0354066883b112e028c40d4013804a013c06080131116009402780c112ae10544e94095818209344d284150129017644d80c1051a0a2414288951122224c12689a504960172012c88b01da21840bf8875003e011c027804b0572220c017818711361fa401280f11132048408e8123107621243fd80f3051a0a3c1448285112a225c4488893065a02da079c08102ca011c02780c108f609640a68493112a0adc4d882cd061103c64308053818e0334078883a804b03b443087e902fe21d400f8047009e012c15c88830286061c0b2888f004a1fec029883b023e2262078c8e71035014e023804f00960ae44418201111d00960408883005e226c02981b513e6125c25b815704020ea41d5883b004a225c06a848881db034441d8047009e012c15c8883040223ca070c113113103460878898819305d420240c18182225c1c788988183030419f80608187013c0b28273048e00ea060c391113102f602c87fa816f0b744ae4095812a0b1c51c400b93c6255c0058012816b027406481f107b502ae23f850d09f20bf40f980d0814f015c04e84af0962124c25284ad093e1f6429580ef015626a422b8312810706c40244029857e07dc002862680330dc400c80a70169006600c82310121006605a81e90032088c01481970bf6109c326894712ea147c29681ed0ac900a60aa840908aa07d401483af0a6612042658202805318b400cc083082602d405381e3086a062400c8028816b25ac0f540838826020c48d831a810725ac0f5839f010618bc22a81e905da1434467837f0c41020e0fa808306fe1862041c2cd088e0ea420981990105029e32981f50c55020e105851b01060a740fa84ec812302442f6406f924604844b1406b871e018603583770a3a0dac25f8377073607ec1bf82430466029c03088eb01861102035c36b000a) (q (ReplayFast.packedGroup 6 0x2c0018a67001e22bc1a0800711560a2c006883d104a0274062801d005a081400a801108f5000e006883d0012209404e80c50026002c457800d107a005c19388a9064a001c45588b10516002441280c5003a00b425083b50036227c05a816902e205d443e8885111a22cc0a283b7027a000c1ea81b907e5006e006883d005a0024412801d018a002c457800711560a2c25083b5002e0c9c4548325001e0b6411d800102e6059c0154017801622bc006883d0012209404e80170022127200bc00d107a002441280c5013a004e00280ac8023129401a40079162003441e8009104a02740628033002221a400380128023003c1c180310066005c4548293001622bc006883d0012209404e80c5005a02640088309056e006c192834512ba09cc50482e7114e091c20880c30076094c1f9803709ae0394251889f015e05c44a1819b1119006e019800d107a002441283f9001e0e0c00b88a90526042400d40178062003c1c1800b115e003441e8009104a0274062802d05060c9c01980230072026401788a7000a002c457800d107a0c9c1418009104a0274062834d1386005c15b83cb151a22ca01cc009104a003441e800707f100ce17a800b115e00244128a67063a0b141e4403180421ff400588af001a20f40048825059a00cc0188509115100ce00588af050622a4018c2dd1161008601088b0805f0a640194021801e002c01088a9006200ba019c165002a039401b4031801622bc006883d064e023c17281110706002c0048825001a20f400383f914ce0b1401f4021801e0e0c0058009104a003441e82eb004200c408882d9011e0a4c18482c514ce0fe2018c02105d60e0c00588af001a20f40048825013a0314192834113da229c05684a109ba00bc047829305c20c2412382b7007900860058021005f044416c40218012001c08d83950526006a007c00f11620c94017802106d1003e017800b115e003441e8009104a02740188215005e00c400588af001a20f40048825013a032c007831e8063002c457800905160a1c14782831156229c45988a9000e014444f800d107a07fc0298884805f00bc1d3831a805f01b4005c00b001f0084458400b916200bc007800b11560024412884f006221a404384028063003c00588ab000a213c006883d0012209404e80c5015a127424984ad0222044c3fe88a500ae00c41118162806301fc3ec402f8212003c00588ab001a20f40048825013a03144348087000a004a011c00513d1003e005800d107a0024412800f052a0a8c4548023005e14aa011c8b31156003441e8009104a031400e84ab094a12bc4588023080a03240b9889f111a08ec4348005083d008e043807f004621a2007ca05000a002c4558869010e0d7c074803280170a7c0058a0510d1002e14f800f109e003441e800b0fda00c4017c3250565006e427800900362092007c00f064a010414f809901ce00dc006883d001200bc01c805c8083003c192800d107a0024412809d018a02ec25284af10d2281c26187ec801f00240208043001e22c2021c29f06b9010614f835d000d003e434800f001a0a7c41e8009104a027406284bb09aa27bc019c89f001a20f40048825013a10c44a1804503fe09da009c013015900ae45988f71109009608888b0804704443fe400981be0022007c08700f622ac3fe82e50045002645880210056213c0048995115e21a4006883d06360b6400787ed00620c94012403189a6129c2488069056e0db2015c8b10162047411f4009814a2654427800900c2003c4348061001a20f445788ab05b2016c06740278102013c3f64023810a020403d888d0fda1ff402c808b058206ea006c00d1161006e005848e801b043c43480410036003401188af05b200ac08c8121109e229408f80d50ffa015c041888d0306026c0138049035a06d403288848057048411f4023823e0464427886900821ff402b80231152012c41280cd006204844528083111a00ac45582cf083500c601188a90232213c3fe80dd0082010c09088a480470374006838300360a541ab400d803621a40358041001a22a408c884f008e047c3fe8023019a017a011c135095e124c4cc82cd05ad0036011889f008e0464427804b104a21a4066801d01ba00c403580410bbe04d44a184af0966124c0068393116622ac15181810502141401b84830ffa02344464023808e0464427804b104a21a4066801d01ba006c0358041026a12bc25a8493072627ec45588b30a0a06a401181730ffa0594442888d006606fc032404b80360362021c05710d2227c069841b0092020c16781b5111a22ac0218884808f01040364015913e05b400a887c8037006c4738825003a21a403580bf00cd006e023832f115e0ccc454828310d20354192806b00820464090811f06f60dcc42788a50ffa013402b82d90036020c0f1888c808f036c4738825065e22bc19988a9050600c443480d5064a01ac02081190242047c1b9884f114a1ff402a804d013e020c16c888d0096011c4538a671166005c21683cb069901b6030831a80d701ec08f87fc80cf227c19788af066622a4141803110d20354192804106e6013424182d9111a011c48a81751165010647381190081017e06c8824809f021c03d88ab13ca1ff2022c89f015201140fe88a4808b067c0d681bd008a000200ac89f02d2) (ReplayFast.packedGroup 3 0xa00040018217029e07aa001c093000a0062000c0050002085c00f80190c5e183c003865908a2079c0018a731222024454081968003000400282170c1d0006000800d0012002c317400d8c9a002e10f801e8013007c10f80ab0c29001e10b8621003218bc32c88cf0a16018c1854003862a14da000c0010006009c4344003800200943fe807f00f201f445587ed111a22c41ca8077085e00a2000c011113e003c00588af00060d0400388b105b200843fe800d107a0024412809d047600040848113006a213c45284ab00ae06c453740118012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14674 : (runProg 6 (evenMask 217) (s14674,get4 s14674 0) p14674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h45 h46 h47 h58 h64 h78 h79 h86 h91 h96 h106 h109 h126 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u126 (R u96 (R u86 Z1541 86) 96) 126)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u126 (R u117 (R u86 Z2788 86) 117) 126)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u122 := (R (R u126 (R (R (R Z3206 u94 94) u118 118) u125 125) 126) u128 128)
  have u110 := (R (R u126 (R (R (R Z3208 u94 94) u118 118) u125 125) 126) u128 128)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have good : Claims4 f s14674 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z7028 u47 47),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u27 Z1358 27),(R u53 Z2809 53),(R Z4815 u78 78)⟩,⟨⟨(R u4 Z345 4),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u4 Z1825 4),Z3339,Z5259⟩,⟨Z664,Z2064,Z3719,Z5521⟩,⟨(R u68 Z1012 68),(R Z2448 u109 109),(R Z4034 u78 78),(R Z5754 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z7131 u94 94),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1553,(R u117 Z2847 117),(R (R Z4856 u78 78) u124 124)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u68 Z1863 68),Z3417,(R Z5307 u124 124)⟩,⟨(R u79 Z750 79),(R (R Z2159 u46 46) u58 58),Z3775,(R Z5542 u106 106)⟩,⟨(R u86 Z1114 86),Z2576,(R Z4294 u90 90),(R Z5796 u114 114)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z7292 u64 64) u128 128),(R u68 Z166 68),(R u68 Z166 68)⟩,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R u57 Z2928 57),(R Z4884 u78 78)⟩,⟨⟨(R u79 Z532 79),(R (R Z7817 u64 64) u128 128),(R u79 Z532 79),(R u79 Z532 79)⟩,Z1954,Z3563,(R Z5362 u90 90)⟩,⟨Z811,Z2243,Z3828,Z5571⟩,⟨Z1162,Z2666,(R Z4543 u124 124),(R (R Z5857 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z7433 u64 64) u128 128),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1770,(R Z3076 u58 58),(R Z5201 u90 90)⟩,⟨(R u68 Z586 68),Z2010,Z3641,(R Z5385 u90 90)⟩,⟨(R Z968 u91 91),(R u45 Z2313 45),Z3866,(R Z5708 u106 106)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R u53 Z2728 53),(R (R Z4774 u78 78) u106 106),(R Z6769 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7067 u64 64) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1444 u90 90) u91 91) u124 124),(R u53 Z2819 53),(R (R Z4820 u78 78) u114 114)⟩,⟨⟨(R u4 Z353 4),(R (R Z7632 u64 64) u128 128),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u4 Z1834 4),Z3353,Z5267⟩,⟨(R u79 Z735 79),Z2078,Z3733,Z5527⟩,⟨Z1023,(R (R Z2476 u46 46) u47 47),(R Z4048 u78 78),(R (R Z5758 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z7147,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u27 Z1571 27),Z2878,(R (R (R Z4862 u78 78) u106 106) u114 114)⟩,⟨⟨Z459,(R (R (R Z7753 u64 64) u94 94) u128 128),Z459,Z459⟩,(R u53 (R u45 Z1879 45) 53),Z3425,(R Z5329 u90 90)⟩,⟨(R u79 Z754 79),(R Z2210 u47 47),Z3782,(R (R Z5548 u106 106) u124 124)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),Z2613,Z4374,(R Z5811 u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z7342 u64 64) u128 128),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u1 Z1663 1),(R u57 Z3002 57),(R (R Z4889 u78 78) u114 114)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u110 Z1965 110),Z3577,(R Z5369 u90 90)⟩,⟨(R u65 Z849 65),Z2254,Z3835,Z5577⟩,⟨Z1178,Z2677,Z4606,(R Z5870 u124 124)⟩⟩,⟨⟨⟨Z250,(R (R (R Z7452 u64 64) u94 94) u128 128),Z250,Z250⟩,Z1789,(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z5207 u90 90)⟩,⟨(R u68 Z592 68),Z2020,Z3674,(R Z5398 u90 90)⟩,⟨(R u4 Z978 4),(R (R (R u45 Z2320 45) u46 46) u61 61),Z3881,(R Z5716 u106 106)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u53 Z2735 53),(R Z4779 u78 78),(R (R Z6828 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7076,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1471 u61 61),(R u117 Z2833 117),(R Z4825 u78 78)⟩,⟨⟨(R u68 Z371 68),(R (R Z7666 u64 64) u128 128),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u68 Z1848 68),Z3373,(R Z5276 u106 106)⟩,⟨(R u79 Z740 79),Z2082,Z3739,(R Z5532 u106 106)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R u110 Z2484 110),(R Z4214 u106 106),(R (R Z5771 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z7165,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u96 Z1588 96),(R (R Z2906 u118 118) u128 128),(R (R Z4867 u78 78) u106 106)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,(R u117 Z1907 117),Z3470,(R Z5335 u90 90)⟩,⟨Z758,Z2224,Z3789,Z5554⟩,⟨Z1137,Z2639,Z4406,(R Z5839 u114 114)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z7369 u64 64) u128 128),(R u68 Z174 68),(R u68 Z174 68)⟩,Z1729,(R u57 (R u27 Z3012 27) 57),(R Z4894 u78 78)⟩,⟨(R u4 Z561 4),(R Z1998 u47 47),Z3594,(R (R Z5375 u90 90) u106 106)⟩,⟨(R u27 Z922 27),Z2273,Z3841,Z5583⟩,⟨Z1182,Z2699,(R Z4692 u114 114),Z6581⟩⟩,⟨⟨⟨(R Z303 u15 15),(R (R (R Z7487 u47 47) u64 64) u128 128),(R Z303 u15 15),(R Z303 u15 15)⟩,Z1808,(R (R (R Z3259 u123 123) u125 125) u128 128),Z5228⟩,⟨(R (R Z650 u78 78) u109 109),Z2028,Z3683,(R (R Z5403 u90 90) u114 114)⟩,⟨(R u4 Z987 4),Z2433,Z3885,(R Z5735 u124 124)⟩,⟨Z1302,(R u117 Z2751 117),(R (R Z4785 u78 78) u90 90),Z6861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7094 u64 64) u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),(R u117 Z2843 117),(R (R Z4849 u78 78) u106 106)⟩,⟨⟨(R u68 Z378 68),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u68 Z378 68),(R u68 Z378 68)⟩,(R u68 Z1857 68),Z3386,(R Z5295 u124 124)⟩,⟨(R u79 Z744 79),Z2138,Z3759,Z5537⟩,⟨(R u117 Z1065 117),(R u110 Z2493 110),(R Z4258 u90 90),(R (R Z5780 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z7201 u64 64) u128 128),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u96 Z1640 96),(R u57 Z2920 57),(R Z4872 u78 78)⟩,⟨⟨Z493,(R (R Z7796 u64 64) u128 128),Z493,Z493⟩,Z1928,Z3505,(R Z5354 u90 90)⟩,⟨(R u79 Z791 79),(R (R Z2239 u105 105) u123 123),Z3806,(R Z5566 u114 114)⟩,⟨Z1156,(R (R Z2660 u113 113) u123 123),Z4498,(R Z5847 u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z7397 u64 64) u128 128),(R u65 Z202 65),(R u65 Z202 65)⟩,(R Z1760 u106 106),Z3062,(R (R Z4902 u78 78) u124 124)⟩,⟨(R u68 Z574 68),Z2004,Z3620,(R (R (R Z5379 u90 90) u106 106) u124 124)⟩,⟨Z956,(R (R Z2291 u106 106) u124 124),Z3860,(R Z5668 u106 106)⟩,⟨Z1215,(R (R Z2718 u114 114) u124 124),(R Z4726 u124 124),Z6732⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z7521 u64 64) u128 128),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1816,Z3319,(R Z5232 u124 124)⟩,⟨Z657,Z2033,Z3710,(R (R Z5409 u90 90) u124 124)⟩,⟨(R u68 Z1002 68),Z2444,(R Z3996 u78 78),(R Z5744 u124 124)⟩,⟨(R u27 Z1344 27),(R u53 Z2759 53),(R (R Z4795 u78 78) u90 90),Z6904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7036 u64 64) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u27 Z1363 27),(R u53 Z2810 53),(R (R Z4816 u78 78) u106 106)⟩,⟨⟨(R u4 Z347 4),(R (R Z7577 u64 64) u128 128),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u4 Z1827 4),Z3341,Z5261⟩,⟨Z666,Z2065,Z3725,Z5523⟩,⟨(R u68 Z1013 68),Z2454,(R (R Z4038 u78 78) u124 124),(R (R Z5755 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z7135 u94 94),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u27 Z1564 27),(R u117 Z2848 117),(R Z4858 u78 78)⟩,⟨⟨(R u65 Z415 65),(R Z7739 u94 94),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u68 Z1864 68),Z3420,Z5309⟩,⟨(R u79 Z751 79),(R (R Z2161 u46 46) u58 58),Z3776,(R Z5544 u106 106)⟩,⟨(R (R (R u86 Z1124 86) u94 94) u118 118),(R Z2581 u58 58),(R Z4298 u90 90),(R Z5799 u124 124)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z7297 u94 94),(R u68 Z167 68),(R u68 Z167 68)⟩,(R (R u96 Z1657 96) u128 128),(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z4885 u78 78)⟩,⟨⟨(R Z543 u91 91),(R Z7824 u47 47),(R Z543 u91 91),(R Z543 u91 91)⟩,(R u110 Z1959 110),Z3566,(R (R Z5363 u90 90) u106 106)⟩,⟨(R u1 Z814 1),Z2245,Z3829,(R Z5572 u114 114)⟩,⟨Z1165,Z2667,(R (R Z4566 u106 106) u114 114),(R Z5859 u114 114)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z7434 u94 94),(R u65 Z213 65),(R u65 Z213 65)⟩,Z1782,Z3211,(R (R Z5202 u90 90) u114 114)⟩,⟨(R u68 Z587 68),Z2011,Z3642,(R Z5386 u90 90)⟩,⟨(R Z969 u91 91),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z3868,(R (R Z5711 u106 106) u114 114)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R u53 Z2729 53),(R Z4775 u78 78),(R (R Z6778 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7068,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1447,(R u53 Z2820 53),(R Z4821 u78 78)⟩,⟨⟨(R u68 Z361 68),(R (R Z7642 u64 64) u128 128),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u4 Z1836 4),Z3355,(R Z5268 u106 106)⟩,⟨(R u79 Z736 79),Z2079,Z3735,Z5528⟩,⟨(R u53 Z1038 53),(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z4190 u90 90),(R Z5760 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z7150,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u96 (R u79 Z1582 79) 96),(R Z2880 u64 64),(R (R Z4863 u78 78) u106 106)⟩,⟨⟨Z461,(R (R (R Z7758 u64 64) u94 94) u128 128),Z461,Z461⟩,(R u53 (R u45 Z1885 45) 53),Z3427,(R (R Z5330 u90 90) u106 106)⟩,⟨(R u79 Z755 79),(R Z2212 u47 47),Z3784,(R Z5550 u106 106)⟩,⟨(R (R (R u86 Z1128 86) u94 94) u118 118),Z2623,(R Z4398 u114 114),Z5813⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z7352 u64 64) u128 128),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u65 Z1689 65),(R u57 (R u27 Z3003 27) 57),(R (R Z4890 u78 78) u114 114)⟩,⟨⟨(R u4 Z555 4),(R (R Z7848 u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u110 Z1968 110),Z3579,(R (R Z5370 u90 90) u124 124)⟩,⟨Z864,Z2264,Z3837,(R Z5578 u124 124)⟩,⟨Z1179,Z2681,Z4670,(R (R Z6489 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z276 u78 78),(R (R Z7467 u64 64) u128 128),(R Z276 u78 78),(R Z276 u78 78)⟩,Z1796,(R (R (R Z3235 u47 47) u61 61) u64 64),Z5223⟩,⟨Z599,Z2021,Z3675,(R Z5399 u90 90)⟩,⟨(R u4 Z980 4),(R u126 (R u110 Z2388 110) 126),Z3882,Z5720⟩,⟨Z1291,(R (R u53 Z2736 53) u61 61),(R Z4780 u78 78),(R (R Z6838 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7081 u64 64) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1472 u61 61),(R u117 Z2834 117),(R Z4845 u78 78)⟩,⟨⟨(R u68 Z372 68),(R (R Z7672 u64 64) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u68 Z1851 68),Z3382,Z5281⟩,⟨(R u79 Z741 79),(R u57 Z2086 57),Z3741,Z5533⟩,⟨(R u117 (R u86 Z1059 86) 117),Z2485,Z4238,(R Z5773 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z7166 u64 64) u128 128),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u96 (R u79 Z1589 79) 96),(R (R Z2907 u118 118) u128 128),(R Z4869 u78 78)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R Z7768 u64 64) u94 94) u128 128),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R u117 Z1909 117),Z3471,(R Z5336 u90 90)⟩,⟨(R (R Z779 u15 15) u32 32),Z2233,Z3792,Z5555⟩,⟨Z1141,Z2645,(R Z4410 u124 124),(R (R Z5840 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z7387 u64 64) u128 128),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1734,(R u57 Z3013 57),(R (R Z4895 u78 78) u124 124)⟩,⟨(R u4 Z563 4),(R Z2001 u47 47),Z3595,(R (R (R Z5376 u90 90) u106 106) u114 114)⟩,⟨(R u27 Z928 27),Z2275,Z3854,(R Z5585 u124 124)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z2713 u114 114) u124 124),Z4694,(R Z6677 u47 47)⟩⟩,⟨⟨⟨(R u79 Z315 79),(R (R Z7488 u64 64) u128 128),(R u79 Z315 79),(R u79 Z315 79)⟩,Z1813,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z5229 u114 114)⟩,⟨Z653,Z2029,Z3684,(R (R Z5404 u90 90) u114 114)⟩,⟨(R u4 Z989 4),(R u79 Z2434 79),Z3886,Z5737⟩,⟨Z1305,(R (R (R u117 (R Z2752 u113 113) 117) u118 118) u125 125),(R (R (R Z4789 u78 78) u90 90) u106 106),(R (R Z6873 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z7117 u64 64) u128 128),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R (R Z1497 u94 94) u125 125),(R u117 Z2844 117),(R Z4852 u78 78)⟩,⟨⟨(R u68 Z379 68),(R (R Z7687 u64 64) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u68 Z1859 68),Z3390,Z5297⟩,⟨(R u79 Z746 79),Z2140,Z3760,Z5538⟩,⟨(R u86 Z1103 86),(R Z2505 u128 128),(R Z4266 u90 90),(R (R Z5783 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z7237 u64 64) u128 128),(R u4 Z158 4),(R u4 Z158 4)⟩,(R u96 Z1649 96),(R u57 Z2921 57),(R (R Z4873 u78 78) u124 124)⟩,⟨⟨(R Z515 u15 15),Z7806,(R Z515 u15 15),(R Z515 u15 15)⟩,(R Z1945 u46 46),Z3540,(R (R Z5357 u90 90) u114 114)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z2240 u123 123),Z3808,Z5567⟩,⟨Z1158,(R (R Z2661 u113 113) u123 123),(R Z4502 u124 124),Z5849⟩⟩,⟨⟨⟨(R u65 Z206 65),Z7400,(R u65 Z206 65),(R u65 Z206 65)⟩,(R (R Z1762 u106 106) u114 114),(R (R Z3073 u58 58) u64 64),(R Z5197 u90 90)⟩,⟨(R u68 Z580 68),Z2007,Z3632,(R (R Z5381 u90 90) u106 106)⟩,⟨(R Z964 u91 91),(R (R Z2292 u106 106) u124 124),Z3861,(R Z5671 u106 106)⟩,⟨(R u96 Z1217 96),(R u53 Z2721 53),(R (R Z4768 u78 78) u90 90),Z6734⟩⟩,⟨⟨⟨(R u4 Z339 4),(R Z7525 u94 94),(R u4 Z339 4),(R u4 Z339 4)⟩,Z1817,Z3323,Z5247⟩,⟨Z658,Z2038,Z3713,(R (R Z5412 u90 90) u124 124)⟩,⟨(R u68 Z1004 68),(R u79 Z2445 79),(R Z4002 u78 78),(R Z5747 u124 124)⟩,⟨(R u27 Z1346 27),Z2806,(R (R (R Z4796 u78 78) u90 90) u124 124),(R (R Z6981 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7058 u94 94),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1394,(R u53 Z2817 53),(R Z4817 u78 78)⟩,⟨⟨(R u4 Z351 4),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u4 Z351 4),(R u4 Z351 4)⟩,(R u4 Z1828 4),Z3351,Z5264⟩,⟨Z669,Z2070,Z3726,Z5525⟩,⟨(R u68 Z1015 68),Z2472,(R (R Z4040 u78 78) u124 124),(R Z5756 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u27 Z1566 27),Z2857,(R (R Z4859 u78 78) u106 106)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1871,Z3422,(R Z5311 u124 124)⟩,⟨(R u79 Z752 79),Z2189,Z3778,(R Z5546 u106 106)⟩,⟨(R (R u86 Z1125 86) u118 118),(R Z2582 u58 58),(R (R Z4302 u90 90) u124 124),(R Z5806 u114 114)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z7301,(R u68 Z168 68),(R u68 Z168 68)⟩,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R u57 Z3000 57),(R (R Z4886 u78 78) u124 124)⟩,⟨⟨(R u4 Z548 4),(R Z7834 u47 47),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u110 Z1961 110),Z3574,(R Z5364 u90 90)⟩,⟨(R u65 Z840 65),Z2247,Z3830,(R Z5573 u114 114)⟩,⟨Z1176,Z2668,(R (R Z4578 u106 106) u124 124),(R Z5863 u124 124)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z7443 u64 64) u128 128),(R u65 Z214 65),(R u65 Z214 65)⟩,Z1787,(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z5204 u90 90)⟩,⟨(R u68 Z589 68),Z2012,Z3647,(R (R Z5387 u90 90) u124 124)⟩,⟨Z970,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z3875,(R Z5713 u106 106)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u53 Z2731 53),(R Z4777 u78 78),(R Z6783 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7071,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1469 u61 61),(R u53 Z2821 53),(R Z4822 u78 78)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u4 Z1837 4),Z3357,(R Z5273 u106 106)⟩,⟨(R u79 Z737 79),Z2080,Z3737,(R Z5529 u124 124)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R (R Z2478 u46 46) u47 47) u64 64),Z4198,(R Z5769 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z7151 u64 64) u128 128),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u96 Z1583 96),(R Z2881 u64 64),(R (R Z4864 u78 78) u106 106)⟩,⟨⟨Z462,(R (R Z7760 u47 47) u94 94),Z462,Z462⟩,(R u117 Z1900 117),Z3441,(R Z5331 u90 90)⟩,⟨(R u79 Z756 79),Z2220,Z3786,Z5552⟩,⟨Z1129,Z2634,Z4402,(R Z5815 u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z7356 u94 94),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u65 Z1692 65),(R u57 Z3010 57),(R (R (R Z4891 u78 78) u114 114) u124 124)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u4 Z557 4),(R u4 Z557 4)⟩,Z1977,Z3591,(R Z5372 u90 90)⟩,⟨(R (R Z914 u90 90) u114 114),Z2266,Z3839,Z5580⟩,⟨Z1180,Z2691,(R (R Z4682 u114 114) u124 124),(R Z6549 u94 94)⟩⟩,⟨⟨⟨Z281,(R (R Z7478 u64 64) u128 128),Z281,Z281⟩,Z1799,(R (R Z3237 u47 47) u61 61),Z5224⟩,⟨(R u45 Z609 45),Z2024,Z3677,(R (R Z5400 u90 90) u124 124)⟩,⟨(R u4 Z984 4),(R u110 (R (R (R Z2396 u78 78) u106 106) u109 109) 110),Z3883,(R Z5722 u124 124)⟩,⟨Z1299,(R u117 Z2744 117),(R (R Z4781 u78 78) u124 124),(R (R (R Z6847 u64 64) u94 94) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7087,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1473 u61 61),(R u117 Z2835 117),(R (R Z4846 u78 78) u124 124)⟩,⟨⟨(R u68 Z373 68),(R (R Z7677 u64 64) u128 128),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u68 Z1853 68),Z3384,(R Z5282 u124 124)⟩,⟨(R u79 Z742 79),(R u57 (R u45 Z2089 45) 57),Z3756,Z5535⟩,⟨(R u117 Z1062 117),Z2489,(R Z4242 u124 124),(R (R Z5775 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u96 Z1637 96),(R (R Z2909 u118 118) u128 128),(R (R Z4870 u78 78) u114 114)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z7788 u47 47),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,(R u117 Z1913 117),Z3472,(R (R Z5337 u90 90) u124 124)⟩,⟨(R Z780 u15 15),(R (R Z2236 u105 105) u123 123),Z3799,(R Z5556 u124 124)⟩,⟨Z1146,Z2646,(R Z4474 u106 106),(R Z5842 u114 114)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z7391 u64 64) u128 128),(R u1 Z180 1),(R u1 Z180 1)⟩,Z1735,(R u57 (R u27 Z3014 27) 57),(R (R Z4898 u78 78) u124 124)⟩,⟨(R u4 Z564 4),(R Z2002 u47 47),Z3596,(R (R Z5377 u90 90) u106 106)⟩,⟨(R u27 Z935 27),(R (R Z2289 u106 106) u124 124),Z3858,Z5654⟩,⟨(R u96 (R u86 Z1210 86) 96),(R (R Z2714 u114 114) u124 124),(R Z4698 u124 124),(R (R Z6685 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u79 Z327 79),(R (R Z7511 u64 64) u128 128),(R u79 Z327 79),(R u79 Z327 79)⟩,Z1814,(R (R Z3261 u125 125) u128 128),Z5230⟩,⟨Z654,Z2030,Z3707,(R (R Z5407 u90 90) u114 114)⟩,⟨(R u4 Z990 4),(R u79 Z2436 79),(R Z3982 u78 78),(R (R Z5740 u114 114) u124 124)⟩,⟨(R Z1311 u58 58),(R u53 Z2754 53),(R (R Z4792 u78 78) u90 90),(R (R (R Z6882 u47 47) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z7122,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u117 Z2845 117),(R (R Z4853 u78 78) u114 114)⟩,⟨⟨(R u1 Z389 1),(R Z7691 u94 94),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u68 Z1860 68),Z3412,(R (R Z5300 u114 114) u124 124)⟩,⟨(R u79 Z747 79),Z2151,Z3762,(R Z5539 u124 124)⟩,⟨(R u86 Z1105 86),(R u57 (R u53 Z2512 53) 57),(R (R Z4274 u90 90) u106 106),(R Z5785 u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u68 Z164 68),(R u68 Z164 68)⟩,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R u57 Z2926 57),(R Z4875 u78 78)⟩,⟨⟨Z523,(R (R Z7811 u64 64) u128 128),Z523,Z523⟩,(R Z1949 u46 46),Z3543,(R Z5358 u90 90)⟩,⟨(R u79 Z793 79),(R (R Z2241 u105 105) u123 123),Z3809,Z5568⟩,⟨Z1160,(R (R Z2663 u113 113) u123 123),Z4510,(R Z5851 u124 124)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z7401 u94 94),(R u65 Z207 65),(R u65 Z207 65)⟩,(R (R Z1764 u106 106) u114 114),(R (R Z3074 u58 58) u64 64),(R (R Z5198 u90 90) u106 106)⟩,⟨(R u68 Z581 68),Z2008,Z3637,(R Z5383 u90 90)⟩,⟨Z966,(R Z2293 u124 124),Z3862,(R Z5677 u124 124)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R u53 Z2725 53),(R Z4770 u78 78),(R Z6738 u94 94)⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u4 Z340 4),(R u4 Z340 4)⟩,Z1818,Z3331,Z5249⟩,⟨Z660,Z2044,Z3716,(R Z5414 u90 90)⟩,⟨(R u68 Z1006 68),(R u79 Z2446 79),(R (R Z4026 u78 78) u114 114),Z5749⟩,⟨(R u27 Z1347 27),(R u53 Z2807 53),(R (R Z4798 u78 78) u90 90),(R (R (R Z7000 u64 64) u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7062,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z1398 27),(R u53 Z2818 53),(R Z4819 u78 78)⟩,⟨⟨(R u4 Z352 4),Z7610,(R u4 Z352 4),(R u4 Z352 4)⟩,(R u4 Z1833 4),Z3352,(R Z5265 u124 124)⟩,⟨(R u79 Z732 79),Z2077,Z3727,(R Z5526 u114 114)⟩,⟨(R u68 Z1016 68),(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z4046 u78 78),(R Z5757 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z7144 u64 64) u128 128),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1568,Z2859,(R (R Z4861 u78 78) u106 106)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u53 Z1874 53),Z3424,(R Z5328 u90 90)⟩,⟨(R u79 Z753 79),Z2198,Z3780,(R Z5547 u106 106)⟩,⟨(R (R (R u86 Z1126 86) u94 94) u118 118),(R Z2585 u58 58),(R Z4310 u90 90),(R Z5808 u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z7306 u64 64) u128 128),(R u68 Z169 68),(R u68 Z169 68)⟩,Z1659,(R u57 Z3001 57),(R Z4888 u78 78)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,Z1963,Z3575,(R (R Z5367 u90 90) u114 114)⟩,⟨(R u65 Z843 65),Z2248,Z3833,(R Z5576 u114 114)⟩,⟨Z1177,Z2671,(R Z4586 u106 106),Z5865⟩⟩,⟨⟨⟨(R Z249 u22 22),(R Z7447 u94 94),(R Z249 u22 22),(R Z249 u22 22)⟩,Z1788,(R (R Z3233 u61 61) u64 64),(R (R Z5205 u90 90) u124 124)⟩,⟨(R u68 Z590 68),Z2014,Z3651,(R Z5389 u90 90)⟩,⟨(R u4 Z976 4),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z3880,(R (R Z5714 u106 106) u124 124)⟩,⟨(R u57 Z1242 57),(R u53 Z2732 53),(R (R Z4778 u78 78) u114 114),(R (R Z6792 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7072 u94 94),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1470 u61 61),(R u53 Z2822 53),(R (R Z4823 u78 78) u124 124)⟩,⟨⟨(R u68 Z367 68),(R (R Z7659 u64 64) u128 128),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u4 Z1838 4),Z3359,(R (R Z5274 u106 106) u124 124)⟩,⟨(R u79 Z738 79),Z2081,Z3738,Z5531⟩,⟨(R u117 (R u86 Z1056 86) 117),(R u110 Z2481 110),Z4206,(R Z5770 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z7162 u64 64) u128 128),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u96 (R u79 Z1587 79) 96),Z2895,(R (R (R Z4865 u78 78) u106 106) u124 124)⟩,⟨⟨Z464,(R (R (R Z7762 u64 64) u94 94) u128 128),Z464,Z464⟩,(R u117 Z1903 117),Z3469,(R Z5333 u90 90)⟩,⟨(R u79 Z757 79),Z2222,Z3787,(R Z5553 u114 114)⟩,⟨Z1134,Z2635,Z4404,(R Z5838 u114 114)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u65 Z1698 65),(R u57 Z3011 57),(R (R Z4893 u78 78) u114 114)⟩,⟨(R u4 Z560 4),Z1984,Z3593,(R (R Z5373 u90 90) u106 106)⟩,⟨Z917,Z2267,Z3840,(R Z5581 u124 124)⟩,⟨Z1181,Z2698,(R Z4690 u114 114),Z6569⟩⟩,⟨⟨⟨(R Z302 u15 15),(R (R Z7482 u64 64) u128 128),(R Z302 u15 15),(R Z302 u15 15)⟩,Z1802,(R (R (R Z3258 u123 123) u125 125) u128 128),Z5226⟩,⟨(R Z620 u15 15),Z2025,Z3682,(R Z5402 u90 90)⟩,⟨(R u4 Z986 4),Z2432,Z3884,Z5724⟩,⟨Z1300,(R u117 Z2745 117),(R Z4783 u78 78),(R (R Z6855 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7089,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u117 Z2836 117),(R Z4848 u78 78)⟩,⟨⟨(R u68 Z377 68),(R (R Z7681 u64 64) u128 128),(R u68 Z377 68),(R u68 Z377 68)⟩,(R u68 Z1854 68),Z3385,Z5284⟩,⟨(R u79 Z743 79),(R u57 (R u45 Z2095 45) 57),Z3758,(R Z5536 u114 114)⟩,⟨(R u117 Z1064 117),(R u110 Z2491 110),Z4250,(R (R Z5778 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z7172 u64 64) u128 128),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u96 Z1638 96),(R (R Z2911 u118 118) u128 128),(R Z4871 u78 78)⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z7789,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,Z1924,Z3501,(R Z5339 u90 90)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R Z2238 u105 105) u123 123),Z3801,Z5558⟩,⟨Z1151,Z2649,Z4478,(R Z5844 u124 124)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u1 Z186 1),(R u1 Z186 1)⟩,Z1736,(R u57 (R u27 Z3015 27) 57),(R Z4900 u78 78)⟩,⟨(R u4 Z566 4),(R Z2003 u47 47),Z3613,(R (R Z5378 u90 90) u106 106)⟩,⟨Z940,(R Z2290 u106 106),Z3859,(R Z5660 u124 124)⟩,⟨(R u86 Z1212 86),(R (R Z2716 u114 114) u124 124),Z4718,(R (R Z6730 u64 64) u128 128)⟩⟩,⟨⟨⟨Z330,Z7516,Z330,Z330⟩,Z1815,(R (R Z3263 u123 123) u125 125),Z5231⟩,⟨Z655,Z2032,Z3708,(R Z5408 u90 90)⟩,⟨(R u68 Z999 68),(R u79 Z2437 79),(R Z3984 u78 78),(R Z5742 u114 114)⟩,⟨(R u27 Z1343 27),(R u53 Z2756 53),(R (R (R Z4793 u78 78) u90 90) u114 114),(R (R Z6883 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z7127 u64 64) u128 128),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1506,(R u117 Z2846 117),(R Z4855 u78 78)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u68 Z1862 68),Z3413,(R Z5302 u114 114)⟩,⟨(R u79 Z749 79),(R (R Z2157 u46 46) u58 58),Z3763,Z5541⟩,⟨(R u86 Z1108 86),(R u57 (R u53 Z2518 53) 57),(R (R Z4290 u90 90) u114 114),(R (R Z5787 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z7282 u64 64) u128 128),(R u68 Z165 68),(R u68 Z165 68)⟩,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R u57 Z2927 57),(R (R Z4883 u78 78) u114 114)⟩,⟨⟨(R u79 Z526 79),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u79 Z526 79),(R u79 Z526 79)⟩,(R u110 Z1952 110),Z3548,(R Z5359 u90 90)⟩,⟨(R u96 (R u79 Z794 79) 96),Z2242,Z3823,(R Z5569 u124 124)⟩,⟨Z1161,(R (R Z2665 u113 113) u123 123),(R Z4541 u124 124),(R Z5856 u114 114)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z7422 u64 64) u128 128),(R u65 Z208 65),(R u65 Z208 65)⟩,Z1765,(R (R Z3075 u58 58) u64 64),(R Z5199 u90 90)⟩,⟨(R u68 Z583 68),Z2009,Z3639,(R (R Z5384 u90 90) u114 114)⟩,⟨(R Z967 u91 91),(R (R Z2294 u106 106) u124 124),Z3863,(R Z5706 u124 124)⟩,⟨(R u86 Z1221 86),(R u53 Z2726 53),(R Z4772 u78 78),(R (R Z6747 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R Z7560 u64 64) u128 128),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u4 Z1822 4),Z3337,(R Z5258 u106 106)⟩,⟨Z663,Z2059,Z3718,(R (R Z5416 u90 90) u124 124)⟩,⟨(R u68 Z1010 68),(R u79 Z2447 79),(R Z4030 u78 78),(R Z5751 u124 124)⟩,⟨(R u27 Z1349 27),(R u53 Z2808 53),(R Z4814 u78 78),Z7014⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14674 ok14674)
