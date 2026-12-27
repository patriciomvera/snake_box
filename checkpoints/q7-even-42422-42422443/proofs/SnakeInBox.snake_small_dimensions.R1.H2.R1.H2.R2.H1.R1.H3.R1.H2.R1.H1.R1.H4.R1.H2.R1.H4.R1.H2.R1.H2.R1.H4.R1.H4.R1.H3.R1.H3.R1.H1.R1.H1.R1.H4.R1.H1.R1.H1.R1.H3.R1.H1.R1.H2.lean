import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s37008 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473751) (lf 990910676015480920) (lf 90117)) (node (lf 8412526040113556504708) (lf 6443139100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638077641) (lf 1135006070466150452) (lf 15638077641) (lf 15638077641)) (node (lf 8389501029) (lf 118753900347480) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812062219) (lf 94566925828124) (lf 990899682509815876) (lf 1812062219)) (node (lf 8707709976289488437388) (lf 7896125284738862252062) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434573) (lf 8855401037858544992332) (lf 62127843434573) (lf 62127843434573)) (node (lf 679987) (lf 675618015739559950) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 1135009369605242938) (lf 140751984640088) (lf 10134659219)) (node (lf 1396149972701069334) (lf 8855274919476792344620) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 6510288983) (lf 9298239994716249522262) (lf 6510288983) (lf 6510288983)) (node (lf 1720444884832075838) (lf 7674701299961603538964) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 51129237069837) (lf 1080950779503951900) (lf 51129237069837) (lf 51129237069837)) (node (lf 2621502) (lf 963883575726948398) (lf 2621502) (lf 2621502)) (node (lf 107598678076773038304280612) (lf 17181728928) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326245) (lf 103364428546074) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597579) (lf 3457381) (lf 1153018272770555942) (lf 1597579)) (node (lf 7046832169) (lf 1035953265466703900) (lf 7046832169) (lf 7046832169)) (node (lf 51132727140365) (lf 7896134307331279798330) (lf 51132727140365) (lf 51132727140365)) (node (lf 1957999) (lf 720660612170072076) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 1080950781048127518) (lf 882809993186279486) (lf 81000833945388945089052676)) (node (lf 7583703087) (lf 1080950779504394270) (lf 7583703087) (lf 7583703087)) (node (lf 941365585509941392) (lf 113256140800078) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958549) (lf 7010510423617259749390) (lf 958549) (lf 958549))) (node (node (lf 83418980840614172431630340) (lf 6443139079) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916399648939) (lf 94564443127852) (lf 103916399648939) (lf 103916399648939)) (node (lf 14765605018) (lf 9298240003512342544486) (lf 14765605018) (lf 14765605018)) (node (lf 141304291885296) (lf 101165808402454) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 52231030431759) (lf 102258474074140) (lf 52231030431759) (lf 52231030431759)) (node (lf 97926681079912863791333380) (lf 1135024762163740718) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076843046387410583718) (lf 103365904982064) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424565) (lf 972867690203643940) (lf 3424565) (lf 3424565)))) (node (node (node (lf 581639) (lf 3457393) (lf 103365904941104) (lf 581639)) (node (lf 3959775243) (lf 8855211861385427648542) (lf 3959775243) (lf 3959775243)) (node (lf 130305886822541) (lf 9298122885732774887482) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718415) (lf 103366442188812) (lf 17114718415) (lf 17114718415))) (node (node (lf 81605370723237347941498886) (lf 98964972404782) (lf 891817186132803646) (lf 81605370723237347941498886)) (node (lf 12148170915) (lf 9371972897029367824414) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 9371981930616901648462) (lf 48933972254741) (lf 48933972254741)) (node (lf 206715971502168) (lf 990869989656068110) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 963853893275631750) (lf 1144031962157006934) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1135011022429913260) (lf 8486529189186280128556) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332690001999) (lf 1022407285298987028) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326217) (lf 972878684648833046) (lf 3326217) (lf 3326217))) (node (node (lf 855771900802154638) (lf 98962489376796) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 98531217821735768159698950) (lf 7896044232040197341236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080992019110461608) (lf 107764756799556) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3375425) (lf 12617973920) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1384583) (lf 3187075) (lf 990888681353740336) (lf 1384583)) (node (lf 95119232770189) (lf 810734800788160542) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644899552838074382) (lf 927853679062138956) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419347153) (lf 1153029266142167052) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9731956877) (lf 963869285364187188) (lf 8560226107782356140102) (lf 9731956877)) (node (lf 134702591025317) (lf 1135001672419229740) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 1144039658134208596) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224719069) (lf 140748226986004) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14564139161) (lf 1135039056419192944) (lf 14564139161) (lf 14564139161)) (node (lf 4228341791) (lf 927843783054671918) (lf 4228341791) (lf 4228341791)) (node (lf 53332555800657) (lf 124805576917028) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227927) (lf 103364831690778) (lf 3227927) (lf 3227927))) (node (node (lf 1351717) (lf 927853678659469340) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 9298086853637220974644) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 124807723860036) (lf 1958125) (lf 1958125)) (node (lf 3457357) (lf 891817190561988670) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548899) (lf 3244383) (lf 140752253616220) (lf 548899)) (node (lf 6912598055) (lf 138546787287068) (lf 6912598055) (lf 6912598055)) (node (lf 13893214411) (lf 9298239976024551850036) (lf 13893214411) (lf 13893214411)) (node (lf 8389500973) (lf 140752723837016) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624254603) (lf 102263507337244) (lf 972891881070067792) (lf 13624254603)) (node (lf 34637904994319) (lf 9371864810638310735902) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192721) (lf 1035940071327137868) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007251) (lf 8117261024846317568014) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 1080976069681348684) (lf 10403111059) (lf 10403111059)) (node (lf 12416516248) (lf 918828888426643500) (lf 12416516248) (lf 12416516248)) (node (lf 14564376776) (lf 1080989262411497568) (lf 14564376776) (lf 14564376776)) (node (lf 141304358953199) (lf 1153025968144105492) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10478164980977407000588) (lf 810742494416699420) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 1144027563506122798) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 103365099675684) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375405) (lf 8117423161029972967450) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 1044936279760633894) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 1080990361923141660) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939107644646129676) (lf 9298086856935755857978) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584210991) (lf 792721504743063564) (lf 7584210991) (lf 7584210991))) (node (node (lf 774698310208405636) (lf 918828890909671468) (lf 140750643232836) (lf 774698310208405636)) (node (lf 132503030833321) (lf 8412679154799943008286) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728595) (lf 963883576398102606) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 1153018271159943182) (lf 8389566517) (lf 8389566517))) (node (node (lf 83572884127876) (lf 131950321729620) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015911276699) (lf 1144008871808499756) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555767885) (lf 124805308317708) (lf 53332555767885) (lf 53332555767885)) (node (lf 3195139) (lf 936836693490270230) (lf 3195139) (lf 3195139))) (node (node (lf 88521357615247) (lf 117653515911196) (lf 88521357615247) (lf 88521357615247)) (node (lf 125907840344261) (lf 131948912312366) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274597) (lf 15235252408) (lf 7047274597) (lf 7047274597)) (node (lf 3359031) (lf 855775199403425830) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1630343) (lf 3359091) (lf 1153025970023153712) (lf 1630343)) (node (lf 12550758563) (lf 837756396002197534) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 1080966172667281466) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510992464) (lf 855787292689154060) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 711647915559436422) (lf 8926167086) (lf 8117540274411494113342) (lf 711647915559436422)) (node (lf 837768498751226002) (lf 9298239963929923944478) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 102762974726246480931749908) (lf 117654187327572) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 206715971502168) (lf 720660612706942996) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 1677910037) (lf 131950455947360) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 8855473077860397006892) (lf 1564735) (lf 1564735)) (node (lf 53332689936415) (lf 1022435872601735188) (lf 53332689936415) (lf 53332689936415)) (node (lf 3260685) (lf 1153025968278323222) (lf 3260685) (lf 3260685))) (node (node (lf 10805821592) (lf 1135006070465789980) (lf 10805821592) (lf 10805821592)) (node (lf 118211393151171) (lf 9371783757939645825076) (lf 118211393151171) (lf 118211393151171)) (node (lf 1080992018976014504) (lf 124808529936464) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3522881) (lf 118759605141592) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1384581) (lf 3416479) (lf 114361827262544) (lf 1384581)) (node (lf 103915728511117) (lf 7527109338470707314718) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858267791) (lf 9298086866831360507980) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419314353) (lf 8117540246923703418892) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10805715085) (lf 1080962875541815348) (lf 990900775981645894) (lf 10805715085)) (node (lf 134702859460757) (lf 7896017206044386557996) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415255) (lf 1135039055815114836) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224522429) (lf 1153012774004375572) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85231410240267290920763402) (lf 1144052852877934716) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228243487) (lf 1026922976333217838) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401323098192) (lf 15235219616) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162395) (lf 972865490777735194) (lf 3162395) (lf 3162395))) (node (node (lf 88255274414891845003001860) (lf 1080976068271767580) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028805) (lf 1026919677798547508) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 1022435875957178438) (lf 1958115) (lf 1958115)) (node (lf 3490127) (lf 104464342827070) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 8560036937906308562980) (lf 1335429)) (node (lf 126455112851590) (lf 1080981565829988380) (lf 126455112851590) (lf 126455112851590)) (node (lf 13893198019) (lf 918836584202731578) (lf 13893198019) (lf 13893198019)) (node (lf 16175177933) (lf 720654015100207116) (lf 16175177933) (lf 16175177933))) (node (node (lf 11476885643) (lf 8926265372) (lf 990910677626093656) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 8486430102297896402974) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858317001) (lf 8486529206778466173004) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023603) (lf 855771899660582926) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 113258758144078) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 9371864818334892130348) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 119311374549144) (lf 1135033558256894048) (lf 119311374549144) (lf 119311374549144)) (node (lf 1153061708850118846) (lf 8117540251321749930004) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 34636696870935) (lf 94563637493788) (lf 34636696870935) (lf 34636696870935)) (node (lf 13624729795) (lf 126450682986542) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 1022435873675477028) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 972862188216320026) (lf 3359023) (lf 3359023)))) (node (node (node (lf 565253) (lf 3359083) (lf 855775194974240806) (lf 565253)) (node (lf 12416589993) (lf 1144052852273938460) (lf 12416589993) (lf 12416589993)) (node (lf 112713566560397) (lf 1026922976333430842) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735119) (lf 936836692819181580) (lf 8523735119) (lf 8523735119))) (node (node (lf 918828891648401540) (lf 94566926254124) (lf 140751448539216) (lf 918828891648401540)) (node (lf 131953275011216) (lf 9371909846634584522782) (lf 131953275011216) (lf 131953275011216)) (node (lf 14430134467) (lf 9298122896727891165262) (lf 14430134467) (lf 14430134467)) (node (lf 16980549861) (lf 103363623239694) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 139646903238740) (lf 1237015) (lf 1237015)) (node (lf 855787295844155546) (lf 8855401020266358947884) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332555702301) (lf 1022425976460066828) (lf 53332555702301) (lf 53332555702301)) (node (lf 3416479) (lf 140748227002390) (lf 3416479) (lf 3416479))) (node (node (lf 105014166282383) (lf 131948911902748) (lf 105014166282383) (lf 105014166282383)) (node (lf 1026932878448541828) (lf 1080989262411497518) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584161893) (lf 124809066774616) (lf 7584161893) (lf 7584161893)) (node (lf 3522871) (lf 103365905481776) (lf 3522871) (lf 3522871)))) (node (node (node (lf 598033) (lf 3252619) (lf 1153030368069730352) (lf 598033)) (node (lf 26941055131661) (lf 86867861422110) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 8855464078357723643962) (lf 1695823) (lf 1695823)) (node (lf 13577312604388730732592) (lf 140750105968652) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 927828394254614662) (lf 125353251864622) (lf 1153042463637340222) (lf 927828394254614662)) (node (lf 103916265447603) (lf 837764092583591980) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232775721031) (lf 125351037239380) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072701) (lf 792721505279934484) (lf 2072701) (lf 2072701))) (node (node (lf 10805780631) (lf 1135032459349426276) (lf 10805780631) (lf 10805780631)) (node (lf 8523341883) (lf 837768490630152238) (lf 8523341883) (lf 8523341883)) (node (lf 69825364418591) (lf 103364160151574) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260687) (lf 1153035863883120662) (lf 3260687) (lf 3260687))) (node (node (lf 2617548835) (lf 102260219002908) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 918833286473154612) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 892971) (lf 12617277534) (lf 892971) (lf 892971)) (node (lf 3227973) (lf 17181376672) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646737) (lf 3539325) (lf 127555966795880) (lf 1646737)) (node (lf 130304812884133) (lf 837756398552432670) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071971074416656582) (lf 1026932871938080844) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9445818464107210014896) (lf 140746884366348) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14027071633) (lf 918836587491065914) (lf 8560262142076933308496) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 9371756731943835041836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 972895731106496662) (lf 1080981565830070358) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1153060609204256988) (lf 882806691967041556) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 102815008776331) (lf 837756396002066460) (lf 102815008776331) (lf 102815008776331)) (node (lf 140200551866527) (lf 1144016568389681198) (lf 140200551866527) (lf 140200551866527)) (node (lf 811043) (lf 124807321747518) (lf 811043) (lf 811043)) (node (lf 3490077) (lf 846773497304055834) (lf 3490077) (lf 3490077))) (node (node (lf 125906229436579) (lf 963883575726948380) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512069) (lf 1144013269855010868) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 972891876976427088) (lf 1859755) (lf 1859755)) (node (lf 3375445) (lf 140750643003460) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1153040262869221412) (lf 1335431)) (node (lf 3288670247) (lf 126450683084828) (lf 3288670247) (lf 3288670247)) (node (lf 1663115) (lf 8855355991966666555450) (lf 1663115) (lf 1663115)) (node (lf 15906676909) (lf 1153002877862707212) (lf 15906676909) (lf 15906676909))) (node (node (lf 15944059559947) (lf 139646903238684) (lf 120958627856476) (lf 15944059559947)) (node (lf 3288719405) (lf 963857187447930910) (lf 3288719405) (lf 3288719405)) (node (lf 132505178595473) (lf 9298239989218691383372) (lf 132505178595473) (lf 132505178595473)) (node (lf 1108019663920054450) (lf 990879888481943566) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 46731190542357) (lf 1135020364855738446) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124557991190806554) (lf 8855364991469339918380) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832722075) (lf 1144052852273938528) (lf 14832722075) (lf 14832722075)) (node (lf 141304359002353) (lf 720660612841160726) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 52231030431771) (lf 1035922479140667420) (lf 52231030431771) (lf 52231030431771)) (node (lf 1613893) (lf 117654187327534) (lf 1613893) (lf 1613893)) (node (lf 13208364209366475784230) (lf 1022421580158320678) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3506479) (lf 140747823890458) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1613957) (lf 3285391) (lf 1044936280431722544) (lf 1613957)) (node (lf 3154485291) (lf 774706002963824670) (lf 3154485291) (lf 3154485291)) (node (lf 130306960662733) (lf 1144016568389894202) (lf 130306960662733) (lf 130306960662733)) (node (lf 17114734831) (lf 140748226920460) (lf 17114734831) (lf 17114734831))) (node (node (lf 43433863536651) (lf 1026915282100977708) (lf 140751985410136) (lf 43433863536651)) (node (lf 434227) (lf 1144001175227203614) (lf 434227) (lf 434227)) (node (lf 48933972369477) (lf 1144027563506270286) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114783959) (lf 1153030365788028942) (lf 17114783959) (lf 17114783959))) (node (node (lf 118208171548823) (lf 1035945571099918422) (lf 118208171548823) (lf 118208171548823)) (node (lf 139100906021045) (lf 1035922479141093420) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725718556701) (lf 1022424877082640398) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178761) (lf 7969786155846221561878) (lf 3178761) (lf 3178761))) (node (node (lf 105014031999119) (lf 918833285130780700) (lf 105014031999119) (lf 105014031999119)) (node (lf 98530627489893313900199942) (lf 1135033558256893998) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404873) (lf 17181376611) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473723) (lf 990888685782925360) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79791760605869320014184452) (lf 3449251) (lf 1153035865627951152) (lf 79791760605869320014184452)) (node (lf 97318390292645) (lf 6862999530218191224862) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232104501263) (lf 9371981919621785370682) (lf 52232104501263) (lf 52232104501263)) (node (lf 141303419363505) (lf 855760901323079692) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5435957263) (lf 139646903238702) (lf 1153040265016705092) (lf 5435957263)) (node (lf 103916265447589) (lf 963864884029014060) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 139646433230932) (lf 52232641372183) (lf 52232641372183)) (node (lf 1711436586065690716) (lf 936836693356052500) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 12416393365) (lf 1080990363332509798) (lf 12416393365) (lf 12416393365)) (node (lf 4228243487) (lf 98962489376814) (lf 4228243487) (lf 4228243487)) (node (lf 12913288357932668928030) (lf 124804636852246) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277077) (lf 990874387702579222) (lf 3277077) (lf 3277077))) (node (node (lf 11476983971) (lf 1035930175722176540) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 927840484922605620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811051) (lf 1022424880303865918) (lf 811051) (lf 811051)) (node (lf 3211591) (lf 120958896832604) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7379454317793767374980) (lf 3441023) (lf 990896383974932542) (lf 7379454317793767374980)) (node (lf 8707709976289488486564) (lf 9297996769550045495326) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074416623758) (lf 1144026463994544204) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9445818463007429755056) (lf 6124994650483552600078) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1812111379) (lf 1080966172666970117) (lf 140751447769168) (lf 1812111379)) (node (lf 4228177943) (lf 7896044227642150830124) (lf 4228177943) (lf 4228177943)) (node (lf 1108003719927611542) (lf 9298185951520720978006) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1139544861982818492) (lf 936852086518841364) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 12550627467) (lf 963857187447488540) (lf 12550627467) (lf 12550627467)) (node (lf 139650796044446) (lf 112156629106734) (lf 139650796044446) (lf 139650796044446)) (node (lf 1859747) (lf 124809066578008) (lf 1859747) (lf 1859747)) (node (lf 3178789) (lf 990893083426783258) (lf 3178789) (lf 3178789))) (node (node (lf 125906229502117) (lf 1080977167783411740) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399365) (lf 9371909858729212428340) (lf 14027399365) (lf 14027399365)) (node (lf 7584194661) (lf 140752723771472) (lf 7584194661) (lf 7584194661)) (node (lf 3490133) (lf 972891879459455056) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155659) (lf 3178841) (lf 118757993988184) (lf 155659)) (node (lf 8412526040113757855876) (lf 125351037141020) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15638143177) (lf 1144013269855109172) (lf 15638143177) (lf 15638143177)) (node (lf 7315693645) (lf 124809066037336) (lf 7315693645) (lf 7315693645))) (node (node (lf 9597722763) (lf 8925855772) (lf 140750643200068) (lf 9597722763)) (node (lf 26941189349391) (lf 918821191845249054) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192783) (lf 9298122895628379537484) (lf 62128917192783) (lf 62128917192783)) (node (lf 13651140117477859147826) (lf 1153003977508569102) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 10403094675) (lf 1144016568860000314) (lf 1153049062452035672) (lf 10403094675)) (node (lf 101716906541208) (lf 9297996777246626889772) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510288981) (lf 9372026971011221946454) (lf 6510288981) (lf 6510288981)) (node (lf 1720444884831944766) (lf 7969849205141493235732) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 51129237020685) (lf 1134993975837704220) (lf 51129237020685) (lf 51129237020685)) (node (lf 21475344432) (lf 113256140750894) (lf 21475344432) (lf 21475344432)) (node (lf 107598678076771388835266596) (lf 1022408385884373028) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211559) (lf 140750106083354) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3506533) (lf 103366442401830) (lf 1335443)) (node (lf 11342766245) (lf 1080989262411497500) (lf 11342766245) (lf 11342766245)) (node (lf 51132458639373) (lf 927843784262795322) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211047) (lf 828747003226963980) (lf 7584211047) (lf 7584211047))) (node (node (lf 81000834017446539126980612) (lf 94566925844524) (lf 972881985733853246) (lf 81000834017446539126980612)) (node (lf 7583703085) (lf 1134993975838146590) (lf 7583703085) (lf 7583703085)) (node (lf 1080978823360118928) (lf 1080977167783460942) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 958517) (lf 7969741115451901263886) (lf 958517) (lf 958517))) (node (node (lf 83418980840616371656237060) (lf 9060483156) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103916399648923) (lf 1026915279752036396) (lf 103916399648923) (lf 103916399648923)) (node (lf 120960373571738) (lf 9372026979807314968678) (lf 120960373571738) (lf 120960373571738)) (node (lf 17249059056) (lf 103364831658006) (lf 17249059056) (lf 17249059056))) (node (node (lf 10551960982613777399830) (lf 112155286683676) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115941660810297348) (lf 1144031961552699438) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870067985174806694) (lf 1022424879364341808) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473717) (lf 140748495519780) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1171591) (lf 3482023) (lf 140750106263600) (lf 1171591)) (node (lf 11611234467) (lf 9297933719155262193694) (lf 11611234467) (lf 11611234467)) (node (lf 130306960629901) (lf 9371909862027747311674) (lf 130306960629901) (lf 130306960629901)) (node (lf 1144046262788341966) (lf 972878683977744396) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 81605370723245044590043142) (lf 102263507337262) (lf 7969930293024530235454) (lf 81605370723245044590043142)) (node (lf 12148170899) (lf 8855473070163815612446) (lf 12148170899) (lf 12148170899)) (node (lf 51132995510293) (lf 9298239990318203011150) (lf 51132995510293) (lf 51132995510293)) (node (lf 25233883240) (lf 140747018584078) (lf 25233883240) (lf 25233883240))) (node (node (lf 963857191877664902) (lf 125353251864672) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 138551150198964) (lf 8855464070661142249516) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825498701911) (lf 792714904921833492) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178765) (lf 140749837615126) (lf 3178765) (lf 3178765))) (node (node (lf 855771350710796430) (lf 1026919677798285340) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 118210990497987) (lf 837768493180338228) (lf 118210990497987) (lf 118210990497987)) (node (lf 8855486620552901755048) (lf 124807724630084) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408193) (lf 104465953980478) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1646727) (lf 3219847) (lf 1153042462697816112) (lf 1646727)) (node (lf 103915460059277) (lf 8855247890182446678046) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300615) (lf 7896134317226884448332) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419347121) (lf 7969930265536739541004) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10805715087) (lf 98965106982964) (lf 1153035867104346182) (lf 10805715087)) (node (lf 134702591025301) (lf 1144008871808188460) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 1080990361923141716) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224719037) (lf 8117306064141126238228) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269787) (lf 1144046255673950320) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 102260219002926) (lf 8523341883) (lf 8523341883)) (node (lf 12986944728738600517712) (lf 124805711134758) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277079) (lf 855771900465889306) (lf 3277079) (lf 3277079))) (node (node (lf 55528894341157) (lf 112155823800348) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028807) (lf 9371873829932193398836) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 1044959921273897028) (lf 1941731) (lf 1941731)) (node (lf 3490125) (lf 936853186835775550) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 17181179998) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 139646433132572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980291) (lf 9372026952319524274228) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 127558583386206) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403045515) (lf 102263641554972) (lf 990906279579582544) (lf 10403045515)) (node (lf 34637770711055) (lf 927828390294700062) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553310987325458780586000) (lf 1080976068271931468) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007219) (lf 792721504877281294) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 1144026464464650316) (lf 12013723795) (lf 12013723795)) (node (lf 101716906541208) (lf 8412634126500250615852) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311374549144) (lf 1135032458745249888) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304358953151) (lf 1153029266679037972) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1279072873654419468) (lf 837764092583575580) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4765294659) (lf 117653516222510) (lf 4765294659) (lf 4765294659)) (node (lf 8707908163813707907236) (lf 124807187562532) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3391789) (lf 855768597904474138) (lf 3391789) (lf 3391789)))) (node (node (node (lf 106501) (lf 3457383) (lf 140749837746214) (lf 106501)) (node (lf 11879653541) (lf 1135033558256893980) (lf 11879653541) (lf 11879653541)) (node (lf 114912724082885) (lf 9371873833230728282170) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735143) (lf 101165808320524) (lf 8523735143) (lf 8523735143))) (node (node (lf 918813498284261508) (lf 94566926155820) (lf 140750777450566) (lf 918813498284261508)) (node (lf 132503030833297) (lf 8486466131094915432478) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839167571) (lf 8412679181188222074958) (lf 5839167571) (lf 5839167571)) (node (lf 7852564565) (lf 103366442205198) (lf 7852564565) (lf 7852564565))) (node (node (lf 810731505810817156) (lf 131950455947348) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911211163) (lf 963864884700430380) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725987057749) (lf 103363489062924) (lf 68725987057749) (lf 68725987057749)) (node (lf 3260675) (lf 972865490509299734) (lf 3260675) (lf 3260675))) (node (node (lf 105014166282395) (lf 6442827804) (lf 105014166282395) (lf 105014166282395)) (node (lf 918844288368394372) (lf 138546787385390) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584161895) (lf 124807321944126) (lf 7584161895) (lf 7584161895)) (node (lf 3408183) (lf 972868789715271718) (lf 3408183) (lf 3408183)))) (node (node (node (lf 204807) (lf 3391859) (lf 7969876242132420296752) (lf 204807)) (node (lf 12550758539) (lf 927828389891784734) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132620) (lf 1135009369001033786) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510992432) (lf 936852085981970444) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7600770206283894702214) (lf 9060384814) (lf 972881979425620030) (lf 7600770206283894702214)) (node (lf 1482805) (lf 9372026940224896368670) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400518164) (lf 1080981565829988436) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1024123) (lf 828747003763834900) (lf 1024123) (lf 1024123))) (node (node (lf 5972893719) (lf 138547391594592) (lf 5972893719) (lf 5972893719)) (node (lf 516155) (lf 9298239971626505338924) (lf 516155) (lf 516155)) (node (lf 69825498701855) (lf 1044959918052671508) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162383) (lf 891795195900248086) (lf 3162383) (lf 3162383))) (node (node (lf 10805821584) (lf 1144013269854748700) (lf 10805821584) (lf 10805821584)) (node (lf 127007486173379) (lf 7600977391653600460852) (lf 127007486173379) (lf 127007486173379)) (node (lf 909421) (lf 118759873077336) (lf 909421) (lf 909421)) (node (lf 3547567) (lf 120958628397148) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646725) (lf 3441021) (lf 118759873773656) (lf 1646725)) (node (lf 130304812916909) (lf 7600896314765679738910) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405666967695) (lf 9371873843126332932172) (lf 131405666967695) (lf 131405666967695)) (node (lf 132506789224625) (lf 1153040261258608652) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879456909) (lf 1135006071070359604) (lf 140750776680518) (lf 11879456909)) (node (lf 6936804533563976614036) (lf 810742497369554988) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 1144046255204073556) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664527069) (lf 846773496901402644) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10404098780955983101962) (lf 774706000279355420) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8523341871) (lf 1035930175722176558) (lf 8523341871) (lf 8523341871)) (node (lf 827491) (lf 12349341819) (lf 827491) (lf 827491)) (node (lf 3244315) (lf 990879889287249946) (lf 3244315) (lf 3244315))) (node (node (lf 88255274414894044026257412) (lf 1135019264605519900) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5973352521) (lf 1035926877187506228) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 124807858077766) (lf 1958091) (lf 1958091)) (node (lf 3178833) (lf 140750240350270) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 828759099465662500) (lf 1597573)) (node (lf 126455045701766) (lf 1135024762163740700) (lf 126455045701766) (lf 126455045701766)) (node (lf 1695947) (lf 7896125300132025040954) (lf 1695947) (lf 1695947)) (node (lf 16175177901) (lf 720657313635139596) (lf 16175177901) (lf 16175177901))) (node (node (lf 13624369291) (lf 9060483100) (lf 118759604600920) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 8855364983772758523934) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132505178595533) (lf 8855464088253328293964) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859795) (lf 891800696679612430) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 1080977169192976462) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 7896134299634698403884) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14564262040) (lf 1144040757645852768) (lf 14564262040) (lf 14564262040)) (node (lf 140754603131070) (lf 1153040261795479572) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 52228882915351) (lf 963864884028997660) (lf 52228882915351) (lf 52228882915351)) (node (lf 14161600707) (lf 131948912214062) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 140752723410980) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408175) (lf 1153040262198132762) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1155205) (lf 3391851) (lf 1153030367398641702) (lf 1155205)) (node (lf 15637815465) (lf 774706000413687838) (lf 15637815465) (lf 15637815465)) (node (lf 121509793849485) (lf 1035930175722389562) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735087) (lf 972865489838211084) (lf 8523735087) (lf 8523735087))) (node (node (lf 1171471) (lf 94564442800135) (lf 990910677894529112) (lf 1171471)) (node (lf 131953274978448) (lf 1026907583170740254) (lf 131953274978448) (lf 131953274978448)) (node (lf 14430134419) (lf 9371909873022863589454) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 140750105985038) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838725143) (lf 139647037456468) (lf 5838725143) (lf 5838725143)) (node (lf 846779546229620890) (lf 9298122878036193493036) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 68725987057693) (lf 1044959917515800588) (lf 68725987057693) (lf 68725987057693)) (node (lf 3514795) (lf 7969741119849947774998) (lf 3514795) (lf 3514795))) (node (node (lf 87421577519247) (lf 138546786975772) (lf 87421577519247) (lf 87421577519247)) (node (lf 1026932878649892996) (lf 1135032458745249838) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047258185) (lf 118759604838488) (lf 7047258185) (lf 7047258185)) (node (lf 3359035) (lf 855780696961564720) (lf 3359035) (lf 3359035)))) (node (node (node (lf 335897) (lf 3375481) (lf 7969930285327948841008) (lf 335897)) (node (lf 26941055082509) (lf 1080950779504082974) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784583) (lf 9298185936127558189114) (lf 52232238784583) (lf 52232238784583)) (node (lf 141303419363561) (lf 7674701295563557027852) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1187857) (lf 126452763508782) (lf 140750239809598) (lf 1187857)) (node (lf 101716973740197) (lf 918828887084220460) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775720983) (lf 126450683084884) (lf 52232775720983) (lf 52232775720983)) (node (lf 14020088513050675347548) (lf 101165808386068) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12416393367) (lf 1135032459483644004) (lf 12416393367) (lf 12416393367)) (node (lf 516143) (lf 927840484519739438) (lf 516143) (lf 516143)) (node (lf 69825364353055) (lf 1022424877619511318) (lf 69825364353055) (lf 69825364353055)) (node (lf 3326223) (lf 972859989193064470) (lf 3326223) (lf 3326223))) (node (node (lf 11208532131) (lf 963872580610506780) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 8855355988668131672116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909411) (lf 127555966140515) (lf 909411) (lf 909411)) (node (lf 3293509) (lf 104466222415934) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1384601) (lf 3359103) (lf 17181409464) (lf 1384601)) (node (lf 130303739076749) (lf 8412553054010376405022) (lf 130303739076749) (lf 130303739076749)) (node (lf 936862535504150670) (lf 1035940071327039564) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8892402629997261095088) (lf 720657313769357326) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14027202705) (lf 102263507550266) (lf 1153040265822011472) (lf 14027202705)) (node (lf 9002857884217955877012) (lf 7527109346167288709164) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270019068054) (lf 1135024762163822678) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153060609204256956) (lf 972878684514615316) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10671579275) (lf 918821190502694940) (lf 10671579275) (lf 10671579275)) (node (lf 12819316894) (lf 927853678659469358) (lf 12819316894) (lf 12819316894)) (node (lf 1876195) (lf 124807724400708) (lf 1876195) (lf 1876195)) (node (lf 3522845) (lf 1153018271965249562) (lf 3522845) (lf 3522845))) (node (node (lf 99517413531813) (lf 113256140750876) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399367) (lf 963869282746941492) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 124808529166416) (lf 1663147) (lf 1663147)) (node (lf 3391829) (lf 936857584882286662) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1153042461892509732) (lf 1597575)) (node (lf 7046766631) (lf 131948912312348) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 9298077849736501100602) (lf 1679437) (lf 1679437)) (node (lf 16980484301) (lf 720658413146783756) (lf 16980484301) (lf 16980484301))) (node (node (lf 42333143932939) (lf 963857187447488517) (lf 140752253812828) (lf 42333143932939)) (node (lf 62125695688749) (lf 86867861733406) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178579145) (lf 9372026965513663807564) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007157) (lf 87970460450830) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 117656804573268) (lf 46732801187861) (lf 46732801187861)) (node (lf 105016045559987) (lf 9298086849239174463532) (lf 105016045559987) (lf 105016045559987)) (node (lf 14161633435) (lf 9371981942711529554020) (lf 14161633435) (lf 14161633435)) (node (lf 141304291885296) (lf 7969687076654419230742) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 34636696838159) (lf 1080958476085461020) (lf 34636696838159) (lf 34636696838159)) (node (lf 46734412128323) (lf 1026938369496236078) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407143297191) (lf 1022424878693253158) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522863) (lf 101166076919844) (lf 3522863) (lf 3522863)))) (node (node (node (lf 122887) (lf 3375473) (lf 140749837828144) (lf 122887)) (node (lf 3959791659) (lf 7895981169550786134046) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301325) (lf 963872581281824826) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194319) (lf 8117315066942334484492) (lf 16175194319) (lf 16175194319))) (node (node (lf 43433863667727) (lf 1080958477495304236) (lf 140752253845596) (lf 43433863667727)) (node (lf 3959857203) (lf 8486529181489698734110) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369429) (lf 9298185947122674466894) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781975) (lf 8117504219226196017166) (lf 16577781975) (lf 16577781975))) (node (node (lf 118208171532435) (lf 1080981567239487574) (lf 118208171532435) (lf 118208171532435)) (node (lf 139100906021037) (lf 1080958476085887020) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718491165) (lf 1022425976594284558) (lf 68725718491165) (lf 68725718491165)) (node (lf 3211529) (lf 1153018271696814102) (lf 3211529) (lf 3211529))) (node (node (lf 720663361889681550) (lf 927840484519739420) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 98531217785703672605851654) (lf 1135039055815114798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404841) (lf 17181728952) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506491) (lf 96767761432624) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1106053) (lf 3473785) (lf 8117540266714912718896) (lf 1106053)) (node (lf 103915728511147) (lf 7527082316872943042590) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644900102929465414) (lf 9298239979323086733370) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507191877809) (lf 1153025967607234572) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473613) (lf 139647037456430) (lf 1153042464039993412) (lf 3288473613)) (node (lf 103916265447573) (lf 94564442816556) (lf 103916265447573) (lf 103916265447573)) (node (lf 12617996333166656897094) (lf 1035953265466703956) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 14020088513050675347548) (lf 972865490375082004) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14563877013) (lf 1135033558861054054) (lf 14563877013) (lf 14563877013)) (node (lf 8523341871) (lf 1080962874132037678) (lf 8523341871) (lf 8523341871)) (node (lf 53332690051161) (lf 124805308432410) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326229) (lf 140747555454998) (lf 3326229) (lf 3326229))) (node (node (lf 12013854883) (lf 1080966172666970140) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 7896134304032744914996) (lf 1646665) (lf 1646665)) (node (lf 1007659) (lf 1022425980218163268) (lf 1007659) (lf 1007659)) (node (lf 3260743) (lf 12617777246) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138699) (lf 3473791) (lf 104465953439806) (lf 1138699)) (node (lf 8707655931444491223180) (lf 9371783745845017919518) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071970524325265550) (lf 963882476886474828) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958563) (lf 828744804337893390) (lf 958563) (lf 958563))) (node (node (lf 1812127763) (lf 1080966174076698682) (lf 1153049061915164752) (lf 1812127763)) (node (lf 170428463464486) (lf 837764095133827116) (lf 170428463464486) (lf 170428463464486)) (node (lf 1777753) (lf 8855473100950141190230) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 972880883537870868) (lf 2089087) (lf 2089087))) (node (node (lf 837756402512576650) (lf 86867861291036) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17047216286) (lf 1080976068271767598) (lf 17047216286) (lf 17047216286)) (node (lf 1876069) (lf 124809335013468) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 140749837647898) (lf 3195173) (lf 3195173))) (node (node (lf 6641602578041397330052) (lf 1135020364117164060) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564270277) (lf 1026919677798645812) (lf 14564270277) (lf 14564270277)) (node (lf 8389533805) (lf 140751448006736) (lf 8389533805) (lf 8389533805)) (node (lf 3539285) (lf 990906277968969808) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 286731) (lf 3211609) (lf 140751985180760) (lf 286731)) (node (lf 1368103) (lf 126450682986524) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 9371972909123995729972) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 1044959922616074328) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403029131) (lf 9060073500) (lf 972886383511928902) (lf 10403029131)) (node (lf 34637904994343) (lf 8855355976573503766558) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192781) (lf 9371909871923351961676) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023669) (lf 720660612304289806) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 112159112200268) (lf 140753058463838) (lf 12013707411)) (node (lf 12416614568) (lf 918828887621337132) (lf 12416614568) (lf 12416614568)) (node (lf 5973385241) (lf 9372081014206750490710) (lf 5973385241) (lf 5973385241)) (node (lf 14093884496544365527102) (lf 8117423157731438084116) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1279072873654468628) (lf 1144001175226662940) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 21475344432) (lf 1080977167783411758) (lf 21475344432) (lf 21475344432)) (node (lf 128108474179749) (lf 1022413883442593828) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227943) (lf 7674701303260138422298) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3359079) (lf 882806693175001126) (lf 1597587)) (node (lf 11879653543) (lf 1135032458745249820) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114947140) (lf 8486430117691059191866) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523751535) (lf 8117261023746805940236) (lf 8523751535) (lf 8523751535))) (node (node (lf 112711552835723) (lf 810742499852582956) (lf 1044939579771912254) (lf 112711552835723)) (node (lf 7583703081) (lf 1144001175227105310) (lf 7583703081) (lf 7583703081)) (node (lf 1080978823360086160) (lf 1135020364117213262) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8389566565) (lf 846773496498749454) (lf 8389566565) (lf 8389566565))) (node (node (lf 99516071190675) (lf 125353251864660) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916399583387) (lf 1080958476085788716) (lf 103916399583387) (lf 103916399583387)) (node (lf 14094516378) (lf 9372081023002843512934) (lf 14094516378) (lf 14094516378)) (node (lf 17249042672) (lf 855771900197453846) (lf 17249042672) (lf 17249042672))) (node (node (lf 10551960982613777399822) (lf 113254932529180) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 112713432342723) (lf 125351037239342) (lf 112713432342723) (lf 112713432342723)) (node (lf 1908841) (lf 140752723509296) (lf 1908841) (lf 1908841)) (node (lf 3506485) (lf 101166211137574) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1237127) (lf 3506545) (lf 7674701315354766327856) (lf 1237127)) (node (lf 12550774955) (lf 9371720695450234617886) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132676) (lf 1026922976333529146) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 990893082487259148) (lf 1974385) (lf 1974385))) (node (node (lf 113810124972175) (lf 112159112134702) (lf 936853182406590526) (lf 113810124972175)) (node (lf 12550824099) (lf 9298194927933650157598) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400632900) (lf 9372026966613175435342) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 25233883224) (lf 720658413683654676) (lf 25233883224) (lf 25233883224))) (node (node (lf 963857191810515078) (lf 126452763508832) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 138551150198956) (lf 9298185928430976794668) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332690001951) (lf 103364025933844) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195149) (lf 140750106050582) (lf 3195149) (lf 3195149))) (node (node (lf 88521290481808) (lf 1035926877187244060) (lf 88521290481808) (lf 88521290481808)) (node (lf 118211393167559) (lf 8486340042399976734772) (lf 118211393167559) (lf 118211393167559)) (node (lf 1049465172316979368) (lf 108864268427334) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3440961) (lf 107764488863812) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1187973) (lf 3375485) (lf 140749300285488) (lf 1187973)) (node (lf 103915728511141) (lf 9297969747952281223198) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858300559) (lf 927853679867445324) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057660081) (lf 8117504218126684389388) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879456911) (lf 1026919680013271092) (lf 8560262136579375169606) (lf 11879456911)) (node (lf 103915996881045) (lf 7600869300864496861228) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 1135033558256894036) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224653533) (lf 1153011674492731412) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 32437673631771) (lf 1144046255808168048) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576082975) (lf 963872580610506798) (lf 34638576082975) (lf 34638576082975)) (node (lf 1585320401457348696) (lf 124806382223408) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293463) (lf 882793498230161434) (lf 3293463) (lf 3293463))) (node (node (lf 88253503491431971867082756) (lf 963882476215304220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416069) (lf 963869282075836468) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 140752723673156) (lf 1941707) (lf 1941707)) (node (lf 3539277) (lf 972881983854805054) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 140753058922600) (lf 1138821)) (node (lf 92370185240710) (lf 117654187327516) (lf 92370185240710) (lf 92370185240710)) (node (lf 1679563) (lf 9372080995515052818484) (lf 1679563) (lf 1679563)) (node (lf 16175177957) (lf 17181728862) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476787339) (lf 112159112134684) (lf 114361558089808) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 7896134291938117009438) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553901283135817486237712) (lf 1135019264605683788) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023651) (lf 101165808336910) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 1144026464598868044) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 8855355984270085161004) (lf 1531963) (lf 1531963)) (node (lf 14564376728) (lf 1144039658134208608) (lf 14564376728) (lf 14564376728)) (node (lf 141304358887615) (lf 8117504222524730900500) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1302559) (lf 918828887084204060) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 6443139118) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 1022424878559035428) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440941) (lf 1153025968546758682) (lf 3440941) (lf 3440941)))) (node (node (node (lf 172037) (lf 3506535) (lf 855787294433984550) (lf 172037)) (node (lf 12416524453) (lf 1135039055815114780) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301387) (lf 963872580610719802) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927759) (lf 103364831576076) (lf 7449927759) (lf 7449927759))) (node (node (lf 7527046280383705464964) (lf 963864887317676076) (lf 972891881338503248) (lf 7527046280383705464964)) (node (lf 97318323159184) (lf 8855401012569777553438) (lf 97318323159184) (lf 97318323159184)) (node (lf 5704933443) (lf 8486466157483194499150) (lf 5704933443) (lf 5704933443)) (node (lf 7852564533) (lf 855785093800116238) (lf 7852564533) (lf 7852564533))) (node (node (lf 98966046916740) (lf 138547391594580) (lf 98966046916740) (lf 98966046916740)) (node (lf 855787295844221098) (lf 8412679162496524402732) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332555767837) (lf 124807187365900) (lf 53332555767837) (lf 53332555767837)) (node (lf 3293443) (lf 990879889018814486) (lf 3293443) (lf 3293443))) (node (node (lf 88521357582479) (lf 125351036829724) (lf 88521357582479) (lf 88521357582479)) (node (lf 8412634141899923931268) (lf 139646433230894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274569) (lf 124807724597316) (lf 7047274569) (lf 7047274569)) (node (lf 3424567) (lf 140748629737510) (lf 3424567) (lf 3424567)))) (node (node (node (lf 204805) (lf 3424627) (lf 1153029268558086192) (lf 204805)) (node (lf 837764100167843978) (lf 86867056115742) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854107422429315212) (lf 1144016568389992506) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510795824) (lf 972880883000999948) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 927820697673220230) (lf 117656804573230) (lf 1153040264614051902) (lf 927820697673220230)) (node (lf 1387172460461703204) (lf 9372080983420424912926) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1761367) (lf 1135024762163740756) (lf 1761367) (lf 1761367)) (node (lf 1040507) (lf 8117261028144852451348) (lf 1040507) (lf 1040507))) (node (node (lf 5972893717) (lf 138547525812320) (lf 5972893717) (lf 5972893717)) (node (lf 4228341807) (lf 9372026947921477763116) (lf 4228341807) (lf 4228341807)) (node (lf 69825364418639) (lf 140752723279892) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211535) (lf 1153030366324899862) (lf 3211535) (lf 3211535))) (node (node (lf 88521290481808) (lf 918836583665713180) (lf 88521290481808) (lf 88521290481808)) (node (lf 127008023044291) (lf 918833285667848244) (lf 127008023044291) (lf 127008023044291)) (node (lf 893027) (lf 118759873273944) (lf 893027) (lf 893027)) (node (lf 3178821) (lf 12349341790) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1253521) (lf 3473789) (lf 120958897029212) (lf 1253521)) (node (lf 130304007577741) (lf 837756397747126302) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813078204559) (lf 963882476215369804) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419117745) (lf 990868890144440332) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14026940557) (lf 1144013270325116980) (lf 8117540284307098763344) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 8412526040109193527340) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 1144052852273938516) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664395965) (lf 1153018271562596372) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 102815008776339) (lf 86864505847836) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341855) (lf 1080966172666970158) (lf 8523341855) (lf 8523341855)) (node (lf 843875) (lf 12617777251) (lf 843875) (lf 843875)) (node (lf 3277083) (lf 87971265757210) (lf 3277083) (lf 3277083))) (node (node (lf 99517413499043) (lf 1144026463994478620) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047094345) (lf 1080962874132299828) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 1044959921408114758) (lf 1958059) (lf 1958059)) (node (lf 3211601) (lf 936856485370658884) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 855787294299766820) (lf 1138823)) (node (lf 1384489) (lf 1144031961552699420) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 918836585008037946) (lf 13893197963) (lf 13893197963)) (node (lf 16980484325) (lf 6051198665889813790732) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 125353251864604) (lf 1044953873154637912) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 9298086841542593069086) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858316945) (lf 9298194953222417596492) (lf 114912858316945) (lf 114912858316945)) (node (lf 1859763) (lf 936836692953399310) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 1080977169327194190) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957843482) (lf 927836087681400876) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832787659) (lf 1135039055815114848) (lf 14832787659) (lf 14832787659)) (node (lf 140754603065534) (lf 1153042460818767892) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 34636696870927) (lf 94564442800156) (lf 34636696870927) (lf 34636696870927)) (node (lf 14161633475) (lf 138546787287086) (lf 14161633475) (lf 14161633475)) (node (lf 13208364209916567371846) (lf 103365233893414) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3440943) (lf 990876586725834778) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1220741) (lf 3457387) (lf 103366442483760) (lf 1220741)) (node (lf 15637881001) (lf 6641602572536254922782) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301381) (lf 1080966172667183162) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449731119) (lf 990879888347725836) (lf 7449731119) (lf 7449731119))) (node (node (lf 25840603766799) (lf 94567060471852) (lf 118759873036376) (lf 25840603766799)) (node (lf 1080961228892078224) (lf 1080950779504492574) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1728707) (lf 1080977167783559246) (lf 1728707) (lf 1728707)) (node (lf 16443547829) (lf 8117459183229922230286) (lf 16443547829) (lf 16443547829))) (node (node (lf 84023517438318590189256710) (lf 1026938371710943318) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855786745484361882) (lf 9371909854331165917228) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725718556749) (lf 124805308334094) (lf 68725718556749) (lf 68725718556749)) (node (lf 3547567) (lf 1153012774138593302) (lf 3547567) (lf 3547567))) (node (node (lf 105014032031895) (lf 139646432821276) (lf 105014032031895) (lf 105014032031895)) (node (lf 1630279) (lf 1144039658134208558) (lf 1630279) (lf 1630279)) (node (lf 7047258153) (lf 120958627897436) (lf 7047258153) (lf 7047258153)) (node (lf 3391803) (lf 936845490254381104) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598041) (lf 3408249) (lf 8117504237917893689392) (lf 598041)) (node (lf 11068532859376786292772) (lf 1134993975837835294) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535523106831) (lf 8855473085556978401338) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192074449) (lf 7969849200743446724620) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1140973581) (lf 131950321729582) (lf 1153030369411907652) (lf 1140973581)) (node (lf 101716973740181) (lf 927836086473179180) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 131948912312404) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436586065756268) (lf 103364831641620) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563877015) (lf 1144039658604183652) (lf 14563877015) (lf 14563877015)) (node (lf 516127) (lf 98961684070446) (lf 516127) (lf 516127)) (node (lf 12913153249393488019486) (lf 1022425977131155478) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178773) (lf 8560262110191096102934) (lf 3178773) (lf 3178773))) (node (node (lf 11476967587) (lf 102261024309276) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 9298077846437966217268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 127558584074344) (lf 909387) (lf 909387)) (node (lf 3342661) (lf 114361827065936) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646745) (lf 3383707) (lf 936853188446388286) (lf 1646745)) (node (lf 130304812884109) (lf 8486340030305348829214) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781587041621250719886) (lf 1080976068271833164) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9445818464107209818288) (lf 1153002877996924942) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1204243) (lf 102263641866298) (lf 990906273539784784) (lf 1204243)) (node (lf 9002857885867424645268) (lf 7600896322462261133356) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 1144031961552781398) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609204125884) (lf 990893083024130068) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12550660251) (lf 927828389891653660) (lf 12550660251) (lf 12550660251)) (node (lf 17047216314) (lf 112155823800366) (lf 17047216314) (lf 17047216314)) (node (lf 1892579) (lf 124807858618438) (lf 1892579) (lf 1892579)) (node (lf 3408159) (lf 103366442303514) (lf 3408159) (lf 3408159))) (node (node (lf 125905692598437) (lf 1026933971449659420) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564270279) (lf 8855401024664405458996) (lf 14564270279) (lf 14564270279)) (node (lf 1071986468854513834) (lf 1044959922079203408) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3424597) (lf 108862389338182) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204363) (lf 3391845) (lf 846773498109362214) (lf 1204363)) (node (lf 3288670245) (lf 138546787385372) (lf 3288670245) (lf 3288670245)) (node (lf 51132727140421) (lf 9371864826031473524794) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484269) (lf 7969669056758351577100) (lf 16980484269) (lf 16980484269))) (node (node (lf 42334217805837) (lf 1026907585385365534) (lf 17181376606) (lf 42334217805837)) (node (lf 3288719401) (lf 1026907583170641950) (lf 3288719401) (lf 3288719401)) (node (lf 132505178579089) (lf 9372081008709192351820) (lf 132505178579089) (lf 132505178579089)) (node (lf 1024117) (lf 140748226936846) (lf 1024117) (lf 1024117))) (node (node (lf 83417800140907063963435012) (lf 6443139077) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105016045559979) (lf 9371873825534146887724) (lf 105016045559979) (lf 105016045559979)) (node (lf 14765670602) (lf 9372026978707803340900) (lf 14765670602) (lf 14765670602)) (node (lf 141304291885296) (lf 8117261029244364079126) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 52228882882575) (lf 1135001672419213340) (lf 52228882882575) (lf 52228882882575)) (node (lf 46734412161093) (lf 1035945568885194798) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266394310) (lf 1044959919260631078) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375413) (lf 103365100175396) (lf 3375413) (lf 3375413)))) (node (node (node (lf 188423) (lf 3408241) (lf 855787295105073200) (lf 188423)) (node (lf 3959808043) (lf 774706003769131038) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323533) (lf 8486466146488078221370) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 846773496364531724) (lf 17114718439) (lf 17114718439))) (node (node (lf 81604190059559036492267526) (lf 1135001673023848492) (lf 17181409374) (lf 81604190059559036492267526)) (node (lf 483379) (lf 8855464062964560855070) (lf 483379) (lf 483379)) (node (lf 51133264076869) (lf 8855473096552094679118) (lf 51133264076869) (lf 51133264076869)) (node (lf 139654554501334) (lf 1153035863346249742) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 711652314142883974) (lf 1080981567373705302) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 139100905971885) (lf 1135001672419639340) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980353229) (lf 78071970119694) (lf 16980353229) (lf 16980353229)) (node (lf 3227913) (lf 103366442270742) (lf 3227913) (lf 3227913))) (node (node (lf 855771900802187414) (lf 98961684070428) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 98531217821732469624815622) (lf 1144046255204073518) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388489) (lf 17181376635) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522875) (lf 1044931881311469616) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1187975) (lf 3506553) (lf 972874282844225584) (lf 1187975)) (node (lf 97318390292621) (lf 7600869293167915466782) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465358) (lf 9372026955618059157562) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419347177) (lf 7969876222341210996748) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5435957261) (lf 837768495663366196) (lf 7969930297422576746566) (lf 5435957261)) (node (lf 134702859493557) (lf 1026915279751725100) (lf 134702859493557) (lf 134702859493557)) (node (lf 12617996333166656897046) (lf 1080989262411497556) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1711436585663037532) (lf 990879888884596756) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 12416458905) (lf 1144040758115811430) (lf 12416458905) (lf 12416458905)) (node (lf 8523341855) (lf 1144013269854748718) (lf 8523341855) (lf 8523341855)) (node (lf 53332690051153) (lf 103364428587034) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162391) (lf 792721505682587674) (lf 3162391) (lf 3162391))) (node (node (lf 12013887651) (lf 1135009369000722460) (lf 12013887651) (lf 12013887651)) (node (lf 4899528773) (lf 927840485727911988) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 1022431477776384068) (lf 614443) (lf 614443)) (node (lf 3342663) (lf 127555966599272) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1006739467) (lf 3506559) (lf 140750240546878) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 7600977379558972555294) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 8412679180088710447180) (lf 1712209) (lf 1712209)) (node (lf 958515) (lf 7969669057857863204878) (lf 958515) (lf 958515))) (node (node (lf 3422740499) (lf 1080966172666970119) (lf 990910671586295896) (lf 3422740499)) (node (lf 170428463464470) (lf 8412553061706957799468) (lf 170428463464470) (lf 170428463464470)) (node (lf 53332287348821) (lf 9298194958719975735382) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826438225983) (lf 103364025892884) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15944730714125) (lf 1026907583170199580) (lf 15944730714125) (lf 15944730714125)) (node (lf 21475344432) (lf 1144026463994478638) (lf 21475344432) (lf 21475344432)) (node (lf 57731139018789) (lf 15235022942) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227941) (lf 936852086921494554) (lf 3227941) (lf 3227941))) (node (node (lf 8412490009117514285188) (lf 1144027563506122780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012101) (lf 1035926877187604532) (lf 15638012101) (lf 15638012101)) (node (lf 7584194637) (lf 990910671921840216) (lf 7584194637) (lf 7584194637)) (node (lf 3359063) (lf 114359947477072) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 548875) (lf 3277145) (lf 120957017243740) (lf 548875)) (node (lf 3154436131) (lf 131948912214044) (lf 3154436131) (lf 3154436131)) (node (lf 5302231115) (lf 8855473082258443518004) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 140751984681048) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476770955) (lf 98964972404764) (lf 140750777417798) (lf 11476770955)) (node (lf 26941189316623) (lf 9298077834343338311710) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750395921) (lf 1026932871938179148) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007267) (lf 7969687072256372719630) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 112159246516300) (lf 14161191059) (lf 14161191059)) (node (lf 12416614552) (lf 7896125292435443646508) (lf 12416614552) (lf 12416614552)) (node (lf 103971162662587912732344344) (lf 1035953265466703968) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14093884496544365527102) (lf 855765299369590804) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1279072873654468620) (lf 94561087356956) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 2621488) (lf 1135020364117164078) (lf 2621488) (lf 2621488)) (node (lf 9003074085041039229124) (lf 124806919127076) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326247) (lf 7969849208440028119066) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597603) (lf 3408231) (lf 972878685722574886) (lf 1597603)) (node (lf 12416524455) (lf 1144039658134208540) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114947084) (lf 8855364999165921312826) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211023) (lf 1153006176397639692) (lf 7584211023) (lf 7584211023))) (node (node (lf 112711552868493) (lf 837764097616855084) (lf 140750240579646) (lf 112711552868493)) (node (lf 7583703057) (lf 963857188119035934) (lf 7583703057) (lf 7583703057)) (node (lf 1080978823225868432) (lf 1144027563506171982) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8389566549) (lf 7674638246268285353998) (lf 8389566549) (lf 8389566549))) (node (node (lf 810731505810817156) (lf 126452763508820) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911276715) (lf 1135001672419541036) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810525) (lf 9372081028500401651824) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 891800697216483350) (lf 3162371) (lf 3162371))) (node (node (lf 88521357615255) (lf 5637521436) (lf 88521357615255) (lf 88521357615255)) (node (lf 125907840311491) (lf 126450683084846) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 12617973859) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522869) (lf 103365234393126) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1368199) (lf 3539313) (lf 7969849220534656024624) (lf 1368199)) (node (lf 11611234443) (lf 810734797835321374) (lf 11611234443) (lf 11611234443)) (node (lf 8117504253868195217548) (lf 1035930175722487866) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454063665) (lf 140749837533196) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 113810124955787) (lf 113258623778862) (lf 1153035866567475262) (lf 113810124955787)) (node (lf 12550824083) (lf 9371981904228622581790) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632852) (lf 9372081009808703979598) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 25233784920) (lf 8117243013746342936596) (lf 25233784920) (lf 25233784920))) (node (node (lf 1253401) (lf 131950321729632) (lf 1253401) (lf 1253401)) (node (lf 138551150149804) (lf 9371972904725949218860) (lf 138551150149804) (lf 138551150149804)) (node (lf 69825498701903) (lf 1022424877485293588) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244301) (lf 7969849206241004863510) (lf 3244301) (lf 3244301))) (node (node (lf 88521290481808) (lf 1080962874132037660) (lf 88521290481808) (lf 88521290481808)) (node (lf 127008023060679) (lf 8855274923874838855732) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992019110232232) (lf 114361826566224) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3473729) (lf 114361558630480) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1253509) (lf 3391869) (lf 104466222612542) (lf 1253509)) (node (lf 97318390243469) (lf 9371756724247253647390) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967751) (lf 8855365009061525962828) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419314385) (lf 1153035863212032012) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14026940559) (lf 1035926879268028468) (lf 1153040265150922822) (lf 14026940559)) (node (lf 134702859460773) (lf 810742496564248620) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441649815) (lf 1144040757645852756) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224653501) (lf 8117315071340380995604) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 32437539397651) (lf 1144052852743716988) (lf 32437539397651) (lf 32437539397651)) (node (lf 69823216705583) (lf 102261024309294) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401457348688) (lf 12349341795) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326231) (lf 936836693758705690) (lf 3326231) (lf 3326231))) (node (node (lf 88255274378863047984037892) (lf 112156629106716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286981) (lf 98962489638964) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 1022431477910601798) (lf 1941675) (lf 1941675)) (node (lf 3457359) (lf 990896382364319806) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 828753601907441700) (lf 1204357)) (node (lf 1035920284480454790) (lf 1035945568885194780) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980235) (lf 7600977394952135344186) (lf 13758980235) (lf 13758980235)) (node (lf 16980517101) (lf 140753059471464) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624270987) (lf 8926167068) (lf 140751448506448) (lf 13624270987)) (node (lf 91277957880799342247591950) (lf 927828391100006430) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 101553901350691461164236816) (lf 1144026463994642508) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023635) (lf 103364831592462) (lf 2023635) (lf 2023635))) (node (node (lf 12013756563) (lf 963883579015348302) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 9298077842039919706156) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311374549144) (lf 1080990361923141728) (lf 119311374549144) (lf 119311374549144)) (node (lf 140754603131118) (lf 1153035863748902932) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 17044242358287) (lf 927836086473162780) (lf 17044242358287) (lf 17044242358287)) (node (lf 13624713411) (lf 125351037141038) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 1022425978070679588) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457325) (lf 8117540254620284813338) (lf 3457325) (lf 3457325)))) (node (node (node (lf 303109) (lf 3539303) (lf 140750106181670) (lf 303109)) (node (lf 15637749925) (lf 1144046255204073500) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082829) (lf 102261024522298) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 855771899526365196) (lf 7449927727) (lf 7449927727))) (node (node (lf 918828891447050372) (lf 94564442800133) (lf 1044949475376562256) (lf 918828891447050372)) (node (lf 131953275011240) (lf 9298122870339612098590) (lf 131953275011240) (lf 131953275011240)) (node (lf 1761491) (lf 8855401038958056620110) (lf 1761491) (lf 1761491)) (node (lf 7852433461) (lf 140749837549582) (lf 7852433461) (lf 7852433461))) (node (node (lf 98966248267908) (lf 138547525812308) (lf 98966248267908) (lf 98966248267908)) (node (lf 855787295844221082) (lf 8486466138791496826924) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725987057741) (lf 1022424876948422668) (lf 68725987057741) (lf 68725987057741)) (node (lf 3326211) (lf 87970997321750) (lf 3326211) (lf 3326211))) (node (node (lf 105014166282391) (lf 126450682675228) (lf 105014166282391) (lf 105014166282391)) (node (lf 1026930679425286276) (lf 1035953265466703918) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274537) (lf 118759604641880) (lf 7047274537) (lf 7047274537)) (node (lf 3473719) (lf 101166882226224) (lf 3473719) (lf 3473719)))) (node (node (node (lf 204817) (lf 3539315) (lf 7674737344151785357360) (lf 204817)) (node (lf 1417261) (lf 963857187447619614) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 8486529196882861523002) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488242360368) (lf 103363489021964) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 927828394321764486) (lf 8926265390) (lf 990896377935134782) (lf 927828394321764486)) (node (lf 1387172460461703188) (lf 810742494416715820) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 48934106587159) (lf 1144031961552699476) (lf 48934106587159) (lf 48934106587159)) (node (lf 1007675) (lf 1153006176934510612) (lf 1007675) (lf 1007675))) (node (node (lf 10268893333) (lf 1035953267547095140) (lf 10268893333) (lf 10268893333)) (node (lf 4228341791) (lf 9372080991117006307372) (lf 4228341791) (lf 4228341791)) (node (lf 52232641437727) (lf 124805308399638) (lf 52232641437727) (lf 52232641437727)) (node (lf 3244303) (lf 7969930271034297679894) (lf 3244303) (lf 3244303))) (node (node (lf 10805772432) (lf 927843783054671900) (lf 10805772432) (lf 10805772432)) (node (lf 127008023109831) (lf 7896125296833490157620) (lf 127008023109831) (lf 127008023109831)) (node (lf 1007725) (lf 120958896332892) (lf 1007725) (lf 1007725)) (node (lf 3195205) (lf 127555698163816) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384593) (lf 3506557) (lf 12617973854) (lf 1384593)) (node (lf 103915460010125) (lf 7896044219945569435678) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532684431) (lf 112156629172300) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464107210014928) (lf 1153042460281896972) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11879587985) (lf 1144013270459334708) (lf 972891875030270032) (lf 11879587985)) (node (lf 9002857885867424759956) (lf 8486313016404165951532) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108004270019068102) (lf 1026938369496318038) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 139104127525053) (lf 103366442254356) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10671579283) (lf 810734797835190300) (lf 10671579283) (lf 10671579283)) (node (lf 69823216607263) (lf 1135009369000722478) (lf 69823216607263) (lf 69823216607263)) (node (lf 811075) (lf 15235252384) (lf 811075) (lf 811075)) (node (lf 3473693) (lf 140748227035162) (lf 3473693) (lf 3473693))) (node (node (lf 125905692565667) (lf 113255335444508) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047159881) (lf 1135006070466052148) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 972891875365814352) (lf 1859787) (lf 1859787)) (node (lf 3244369) (lf 990899680899203140) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 7969876235535350530084) (lf 1204359)) (node (lf 2751782949) (lf 125351037239324) (lf 2751782949) (lf 2751782949)) (node (lf 1663171) (lf 8486421110491804434490) (lf 1663171) (lf 1663171)) (node (lf 15906676941) (lf 828743704692031500) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155085) (lf 131950321729564) (lf 140751985377368) (lf 1155085)) (node (lf 1450033) (lf 9371873817837565493278) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 9371981929517390020684) (lf 132505178595529) (lf 132505178595529)) (node (lf 1728691) (lf 972865489972428814) (lf 1728691) (lf 1728691))) (node (node (lf 46731190509587) (lf 1135020364721520718) (lf 46731190509587) (lf 46731190509587)) (node (lf 11585104749883086422042) (lf 8412643133699505373228) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832787611) (lf 1144046255204073568) (lf 14832787611) (lf 14832787611)) (node (lf 140204243271870) (lf 140747421237268) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 52228882915343) (lf 1026915279751708700) (lf 52228882915343) (lf 52228882915343)) (node (lf 8338874188302428700867) (lf 139646433132590) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208364209916567371814) (lf 124807187578918) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3457327) (lf 1153042461221421082) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1351813) (lf 3506539) (lf 972878686393663536) (lf 1351813)) (node (lf 1400875) (lf 6862963501421172195358) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 1135009369000935482) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194343) (lf 87970326233100) (lf 16175194343) (lf 16175194343))) (node (node (lf 43433863553039) (lf 1026915281966759980) (lf 1044953873423073368) (lf 43433863553039)) (node (lf 1466419) (lf 1134993975838244894) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 1135020364117311566) (lf 1728659) (lf 1728659)) (node (lf 17114783975) (lf 891790797853736974) (lf 17114783975) (lf 17114783975))) (node (node (lf 118207768879251) (lf 1035945570965700694) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916399665325) (lf 1026915279752134700) (lf 103916399665325) (lf 103916399665325)) (node (lf 51132995575837) (lf 103363623280654) (lf 51132995575837) (lf 51132995575837)) (node (lf 3383707) (lf 7674638250666331865110) (lf 3383707) (lf 3383707))) (node (node (lf 105014032031887) (lf 837768490630152220) (lf 105014032031887) (lf 105014032031887)) (node (lf 56630687948871) (lf 1080990361923141678) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404901) (lf 120958628094044) (lf 132506789404901) (lf 132506789404901)) (node (lf 3440955) (lf 972874287273410608) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598057) (lf 3424633) (lf 936845485825196080) (lf 598057)) (node (lf 11068532859376786292748) (lf 1144001175226794014) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232238784527) (lf 9298194943326812946490) (lf 52232238784527) (lf 52232238784527)) (node (lf 141303419363537) (lf 8117423153333391573004) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3288473615) (lf 138547391594542) (lf 1153035866970128452) (lf 3288473615)) (node (lf 103915996995749) (lf 94563637510188) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232641470487) (lf 138546787385428) (lf 52232641470487) (lf 52232641470487)) (node (lf 1711436586065756252) (lf 855771900063236116) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10805780629) (lf 1144039658738401380) (lf 10805780629) (lf 10805780629)) (node (lf 1040447) (lf 963869282075574318) (lf 1040447) (lf 1040447)) (node (lf 12913288357932668993566) (lf 1022435872735952918) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3195157) (lf 1153040261929697302) (lf 3195157) (lf 3195157))) (node (node (lf 12013838499) (lf 1026922976333217820) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 9371864822732938641460) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909355) (lf 17181728956) (lf 909355) (lf 909355)) (node (lf 3162439) (lf 118759873577048) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646761) (lf 3408255) (lf 972881985465417790) (lf 1646761)) (node (lf 6936768500368374268044) (lf 8855274911780210950174) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071971074416656526) (lf 1135019264605585484) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9445818464106941382832) (lf 720658413281001486) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1543675923) (lf 1026922978548154426) (lf 1153042464845299792) (lf 1543675923)) (node (lf 4228276247) (lf 837764094328520748) (lf 4228276247) (lf 4228276247)) (node (lf 1108004270018969750) (lf 8855464093750886432854) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153060608667254972) (lf 140749837598740) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 12550627475) (lf 86867055984668) (lf 12550627475) (lf 12550627475)) (node (lf 139650796044446) (lf 963882476215304238) (lf 139650796044446) (lf 139650796044446)) (node (lf 1859779) (lf 124808529707088) (lf 1859779) (lf 1859779)) (node (lf 3490079) (lf 972878684917268506) (lf 3490079) (lf 3490079))) (node (node (lf 125906229469349) (lf 1035941170838618140) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012103) (lf 9298122882434240004148) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 140751447810128) (lf 1941613) (lf 1941613)) (node (lf 3473749) (lf 140750777221190) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335435) (lf 3424613) (lf 7969786164642314584102) (lf 1335435)) (node (lf 7046766629) (lf 139646433230876) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 927843783457488954) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 8117243009348296425484) (lf 15906480301) (lf 15906480301))) (node (node (lf 80999653353768227677749252) (lf 1080950780913909790) (lf 140753059119208) (lf 80999653353768227677749252)) (node (lf 3288719377) (lf 1035914782559600670) (lf 3288719377) (lf 3288719377)) (node (lf 1080978823360118984) (lf 963883575726997582) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 958565) (lf 846767998940528654) (lf 958565) (lf 958565))) (node (node (lf 83418980732527781374738436) (lf 8926265428) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105016045559963) (lf 963864884029325356) (lf 105016045559963) (lf 105016045559963)) (node (lf 14765670554) (lf 9372081021903331885156) (lf 14765670554) (lf 14765670554)) (node (lf 17249059068) (lf 792721505414152214) (lf 17249059068) (lf 17249059068))) (node (node (lf 52231030431767) (lf 1144008871808172060) (lf 52231030431767) (lf 52231030431767)) (node (lf 55531042086981) (lf 1080981565829988398) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 124806919225392) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391797) (lf 936838893184614436) (lf 3391797) (lf 3391797)))) (node (node (node (lf 319495) (lf 3441009) (lf 972880885416919088) (lf 319495)) (node (lf 3959775267) (lf 8412490003615593103390) (lf 3959775267) (lf 3959775267)) (node (lf 121509793800333) (lf 8855401027962940342330) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 1153018271025725452) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370651179753903570950) (lf 1144008872278605868) (lf 140753059151976) (lf 81605370651179753903570950)) (node (lf 12550840499) (lf 9298185920734395400222) (lf 12550840499) (lf 12550840499)) (node (lf 51133264076821) (lf 9298194954321929224270) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852597337) (lf 972855591146553358) (lf 7852597337) (lf 7852597337))) (node (node (lf 7895918115861830975622) (lf 1135024762902249558) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916332548268) (lf 1144008871808598060) (lf 103916332548268) (lf 103916332548268)) (node (lf 16913244364) (lf 124805308383252) (lf 16913244364) (lf 16913244364)) (node (lf 3260681) (lf 855785094336987158) (lf 3260681) (lf 3260681))) (node (node (lf 855771900802187406) (lf 963869282075574300) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 98531217821735768226848774) (lf 1144052852273938478) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1080992019110461640) (lf 104466221916222) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3350935) (lf 140749300826160) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253511) (lf 3539321) (lf 1153040263674527792) (lf 1253511)) (node (lf 103915460059301) (lf 7896017198347805163550) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929432590) (lf 9372080998813587701818) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057856721) (lf 8117450174931155845132) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5436219409) (lf 98964972666932) (lf 8117504250012521594950) (lf 5436219409)) (node (lf 101716973625493) (lf 1035922479140683820) (lf 101716973625493) (lf 101716973625493)) (node (lf 12617996332616565440534) (lf 1135032458745249876) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141304224719085) (lf 87970863104020) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14563942553) (lf 1144040758250029158) (lf 14563942553) (lf 14563942553)) (node (lf 4228341807) (lf 918836583665713198) (lf 4228341807) (lf 4228341807)) (node (lf 53332690018385) (lf 1022424877887946778) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211543) (lf 101165808435226) (lf 3211543) (lf 3211543))) (node (node (lf 8338730055520019054755) (lf 1144016568389681180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416071) (lf 8855364995867386429492) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 1022435875822960708) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3375437) (lf 17181409440) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1812045835) (lf 3539327) (lf 972885284000301124) (lf 1812045835)) (node (lf 8707709974640019669132) (lf 918821191039942686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412365) (lf 8486466156383682871372) (lf 53331750412365) (lf 53331750412365)) (node (lf 811059) (lf 8117243010447808053262) (lf 811059) (lf 811059))) (node (node (lf 5570224147) (lf 1080966174210916410) (lf 1153042465382170712) (lf 5570224147)) (node (lf 170428463366166) (lf 8486340038001930223660) (lf 170428463366166) (lf 170428463366166)) (node (lf 5973401685) (lf 9371981935014948159574) (lf 5973401685) (lf 5973401685)) (node (lf 1720444884832075870) (lf 140750106034196) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 51129237069845) (lf 1035914782559158300) (lf 51129237069845) (lf 51129237069845)) (node (lf 21475344432) (lf 113255335444526) (lf 21475344432) (lf 21475344432)) (node (lf 107598678076773038304280644) (lf 127558583844968) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309861) (lf 972880883940524058) (lf 3309861) (lf 3309861))) (node (node (lf 8412526037914533249156) (lf 117653516222492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564335817) (lf 1080962874132398132) (lf 14564335817) (lf 14564335817)) (node (lf 7584194605) (lf 1022438076188426328) (lf 7584194605) (lf 7584194605)) (node (lf 3424599) (lf 140751448309840) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p37008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7a3a5c8610e954a1e41587b88e8b218c3a2528582be4a0e0778078a50303c403c527f807a1d7c09a527d8fe2131a93dd13f0f551cfe02c873f100d255e39e88510fdd1df6428877c92ab25544ab8078a4f3039c03c527782c201e293ac4af07260f42939c641082649c638b926f8d1e1472930c5210a3e17ac930526d848600a2935c0f1039a01d425246d98c121b62388c6b70c7a1c42934c0ef03991ffe42c87fe8fd3206c3f447bd8f961ef2933c7af1057210c415510d8d9e0d8c886487390e6476a932d17110c9498e29292618d1e1c5a92fc6cf0696443292ec6110e49496e07984a724b301dc15a52578de61a2c1965255a3da17d2929c869102547062b691c0a4a30db4381524f8c561bfa381c6cd0e0549360998300a4970edc2ca524983923f7a8aec5310c1602748ae5247892611d2922c3fd00f147de23e85a50cdd44568848333222a0b148fb52438c1e1c8a3b4c8610ed1490639f8058a21317cc124824b221148fe2018078a47b1844337523b8c4a1bfa41ac8350bbd48e631c870ea46f184c2099206a46b1a2428e52338d721c3a918c6cb0e0548be19a922d8d2e48ae16282c723e747cc29247318e62219a914c4810c99489e38b8691066948963488716a447401c910c6e9201544d60bc8419226a487a382c6cd0e09487e1258179066548763188704a437072480552198c721c5290bc6cb0c120a6436c92158706484e43388690f85206631d91ac8e671ccc40c521182120512286c3350d2e147a284c50900ea143239bc3710e2d0ac6439873710221592157c2b100de0aba907c209205d483636586d8a41702cc23b52098bd6473a27bc3570da513c627b868f09e11c0631986cd06d61c02903c63b0be9481620a841100511b4e36686d324071e6c8ff5201879e11ec23880e7019147fe366862b0e0116662b68598a3fb15d431f83cf0d76168a8fdc40923bd1b7635386dca3f308a4111858890631cdc41885de9067177c146883310d21e4a8fbc2c723e710648f951f5812605dc8f9c417005147c6207840b005147be151864a905320a443c51ed8aee15e401451eb8a9a1bfa3f0c8430fc147a62ff8481080e027421351e782da05c401451e58c96478e43388691079478688d883a8f2317fc8e6864b0f2221d441d51df8c3e46b28eec62523b71b3438051d9854619328ebc5730d6218542c451d58d9a0d5c38051d383b6084a8e8c5730c3246b28e7c17522511e6e8e188728e6b1cd43cd47078d9a08e438347958b2e1e54414c8591051473611c829b051947061db85988e0f0d6c14c870723820a328e5c23d057a0c628e4c5fb238f1b2c36a51c58956136a37fc6cd0dfd470e43a88648f2f210c3cb51c18f2e210c43d473f90721cfa8dfc38d07a50bd601b822303a607fa175c2eb0d160bd28dec0ef039d46ee0238225041902a601982690151041e257851e820b041c0828698a3730afc19651b78d221a5c27751b59f5e08847e751b3806a056403c459b8aea166c2fa51b183a607f21c8c049072210241e851af83b209328d6c2450be946ae31f84090be9464e0239192a353011c1138078824f040c09351a7881a17d28d2c07100de01748c9c20f004e0f527d2cfa5232a464c10e8f9aa347199c25351a1a01a191c7ff519f8aea1adc34c519d85b20c0a8cdc0e90389466601980a88ef7218c3bd5195844646528cbc15d0399465602381d3041d464e7d78fa50faf011c11282108f6b21843eb47758f6a21a43ba5191848a09fc13c8333010a03ac055518f8c2a1ac4379518d8d9a0db4383518ba3121b6c3d9c8650e6e1ecc42483110bb21a0a8c4c5cd0ba21a0c1889187909a21643db5185820204b2285c06d0a15460e25584fd09b5460627e8564a2ff1ecc39b917d8f820e028bdc3091fa145e60b78173005145de257912b0a4a45d620b83d2a2e321d43d944a38d9a0af418c91410e01127e24f80710945457623f8407084d44d634b8524a233092412581cb8396149265ed1351586348c8b887c10e6e1ecc439915d197a44628aec6cd02ea31541a8915ca2e70f240145171a2ce348a8b7c47f0acd45768ae85d70e0145b614c8382a2331b3488c516b83f209ea8b4c6cd06ce18cc11e870522820c528b3c3570701459615f82f2a2c713f42b145878ae6161a8b0c76110a21d3a8afc40d0a454576366831502c61c0c65ec5470a8632f48958cfaa2b7186c20686f922b31a24291515784760c528aac87f22a70e0c3e4c7350f91454688d8810a29f04cc0d1514d8db21744188514b874e00a28a4c4af228f104c28e5145882614928a1c6a90c121b52899c3130cfa44ca8a0c877227f21a43da513d85760c4289ad1350d42338a89acd2306da348c2a586cd0e0621cc39b8853226a1b1289dc1c922730c147e8513788fe158a89ac50319c544ce18a85d10da944c61fe85c68fd71d2c43087eaa25f140c362512d82ea44ae2099129895e1492893c6cd0c6608e4183c7010bbe21dc4348832860b0c1c0398304a24b1a7430386d4a2471404890c6a30d89447e14c863306b60dfc380911d8f82446e43a8872a2331c0c1b58bb6a22f027471651158a46444e34b8332a22302740c3510f895e1472886c2bd0621442e29484c4a213148c0e5c4b5096e00a20e4c1c900da072a883c39107b117060368073056916fe2df80770b81) (ReplayFast.packedGroup 6 0x215298ec22d06114c6e0a9813ca6330584289531789f604f427953158d3e16a43615313846a171a988c08b01a14c3e2d492898c064a22986c1f905d94c2e30486daa2170e7c27e84ab0d56442a984c7290e994c1e3ae872ea60b1ac42c353038c361bc2980c08b01954bfe2f286f0a5fb04240bd52fb881211c297cc52f25ef181c36d52f58c3614f437852f3a4ca0c52978c0e7019d4b9e3209232a5bb03c40e351638a56458a969c2330b854a56084813ca51b1a8428186c0a5130e7c2bf52838c3a0aba900c5010d81473611e8318a3970394067519d8472203a239c5eb08e5409e81385932109462e1c683d4a313190438751778e4e1cba8abc4ff0d81453631f9200a27b1b2c8c551338d96453288fc04325cd21d62b992d290d30054944479185361e42431c5cf23112186365913290b31b3488f47958ada1e5242bc5331fb11c1e319870690a301248bb44a386c6128a427c56d25b92126367913c908700f494648418ada4a5241cc231250520de36791568db31b2c36c48358c524732412c35f239504be019812e903b08b48ce43158d9e0c522bfc56b0afd0476016811c8b2b15b42ca41eb805e07aa0f3c02f03cd07a601781e883cb00bc0f243a180620e821d1c0310745028e01580a2813f00ac04f40a18056028209ac03d026904860168120817b00ec05e40c18076030205fc03b017d030e01d80c2841700fc1054123805a048a08fc02d023d0eee02083ba877b01041de43b980820ee21e0c04107810efe02083be8b2f15b42cb478b90d21e2a3f9c8690fe5206e434881c8e7721d439d47fd90ea20923edc8750ff91ea643a87a88e5720e4395474990721d223a8c8390ea11f4641c87da8f9721443e8478590a21e123b0c8510ec11ec63e587b08f4f1f2c3d347738f961dca3fcc81b0ff11f8e40d87e28eef206c3bb477190361dc2407c8431069203642188408feb216442b47a190b21e823eec8590fe91efe3df880e8fab1efc3ea47cf8f7e1f723bfc80d0efd1ca643187288e83218c3e7472790c21c9a341c84f0d051cee42486828bbf20dc2ef40598e82016239cc73b00b11cbe39c805880171cbc005472b8e56002a396c72d00151ca6394800aa5df0e7c30186ab0852025c13f81e10b054bb643f8704a43b1b3490e43118d9e0c4218cc6cf06310c4e3678312862f1b3c18b46db8d961b6a892c6cb224916062b585808b0715ac2c15175809245d296dc04925b54b6602192d8a59f184c967528b808a4a2a951c57525454b1624992c4a57b184495e5275809249d28e9c04723a502a607580a8a3f315cc8fc51bf809246fa908c045242147ae31891eaa363088c8d84127806a049a106c0470419083e023820e8427011c10943d580920f521ecc04907b10f4e02483d287a301241e843d780920f5a883c049220d0846023821083fb00dc0fe515b8a7a456a057c033015d02ae01980aa83bf15e40ef43978aee0e5a096c035025904a601a8128819b010c06640d1808603422d1c5750b45461601a9184827f011409f4141808a05020a2c0450289050e0228142819f010c06740c980860322065c043019502b601980ac816300cc058412b806a04aa09ec04502794bae01a812e8b1315cc2c4458d8ae616322d0c5750b41167e2ba859e8b3b15d42ce41fb806e07ea101c037040507fe01b81fe840300dc10043ad80720eb21d5c03907550ec601c83b0875f00e41d743b380720eca8a1c6cb2285162e2b9858a8b1f15cc2c752c3806e4b0a974c50122011c9e393800aa5cf032404692e5811e17d25a5c5ab213d2b865a582a105462b825a5cbbb05322d2a1c9c3d50aee0e4c34c52df8d32044c96f52e38be2092c124869925c312c42598028a5bf17c42f7809523d94b763158596a5b7118c8ba52d9811e032a96bc40d0a4a0cac2fa42558c0a078c12a52d5809213c2969c5790be207fc13d52d1880e11fc22e52cf85564aea966d2cd0a8e150c65852cd996e153467952898042105494452cb882a031c04a52c982be073a963c16106054b1631d840908ed4b0e030801903fd4b067178ed703063f9a95fcf6b1e5a063c74c52bd8c76124c33a52bb8c76126433a52b98ada18bc95d52538d4a0d9c95c4867a4a6219a95dc2090b2d4ae631986d58d961b5295bc6a50c02471a95ac24504f51e8e3d1878f90861e3a88ed11d07014ace3b48168a01f0d4c15c856b0c5e082480782fb0b4a1ec42cb87cb105d4ac611e925e8daf1b2c36b513d847a44f2957c25b0be9470e7708e3902fa3dba852c6370ce11b5636a8873a38621ca850d0a121491f9e42187e6a55b0d6c1a888c2a14315f485052ab9c5a05f47b052038d96480c36a52a989c21a623c6c1e30f194a9e15d82cca54b499c8c3481f8476497a3c6c6ad0ad6181414c82390b02095440f88590f194a6614c9298a30f0ae417d50298bda19d2812d1870d051e5631782090f2a0a4a807c0370072403c814857d20494a8e31b859ea54300dc01c8f9b253f3f3c2be8fc4a53b45c43e0529b8a52458a94cc23905194a5e29f91489043210c41052958c56165239ec8510e7a01624abc95700b14a4e40f885910d54a460a98078a51f200c3aec8610eb94a0e0ae9282909721a442586828eaf218c3ab528d81ee04d2945c15502794a261ea847a8f5b21643d6484d90b22134341479f90d2)) (q (ReplayFast.packedGroup 6 0x149c31d84930c22102423881e50ce608d41fb82670bea514c2e292e3046e1694a2783750e3251daa3dd265103d51dea3b869d0dae51e6a2b886aa8ef315c672925f0d4251caa2bc7f50d854b8e024840927a20c9c18294570d6a1c2c9718392a8a718ec249840908ee184413385f5011a11c40f2867307ee01249e883cb0b6e514c07080c9036e072ca3ac243233151ce9b886c2a8e3172c8ed546f8e76214a89ec2bd22790c0e949857e83cb18ec249840908ee11c413386110cd208c407294490bea090c0f291bb0e16167c181546182b20b6c18552fb810202fa133c409092618ec2ba857304ce08d42e283f708e1099e34685750af21a1c249861108124f4431d867325f64b1402180e5018e06e4238945d28c2099aa25c63b08ed4bee20492fb289611daa36c15905e5512e346857508120394a2580c92316020c224544f8926102431d944f08e151ae25f811ea8d3039488f546780ea01dc184545580de5152a30c611092618ec385830528c20c0c3395461a316012411a83f70b8a1ad4a34544f8092164430884930c76513c339823507ee1714a30870b060a1ad4a33918b28d30e4c169858ea8cf518ca32c4af09e5518e0a98308a8c3124c31d8611289e19cc2c883f7046a515c2e2545f8d421a8c5f847bf8f7e1d9aa2ed2e109e551668ff88291081515e20484770ae601249e8830506121ad4036815302b2515c1e4945928b71a4434b84f2a8b3516434785f5011a447c1ba81b70492044c01454598bea4b8c1ba5457860a1ad48c583d50892163c01081f92331513e118944f28ab01b4184544f8cd2164430884930c76513c181c23108121c2c23b94492896462c224825d010617d40648303289b01d4184518b87e2462aa25c231009210249e883c9078a01e40a984f30d121a5c349944b289a514e1d78448a89f08c42498611081218ec23b9449289e477c1ba544f8b22513aa28c7f510f1513e346868704cd07961ba91ad055907460e881e4a89b17d423b825d2891512e02485730b1217d434c81d508ee0234970544981ca0ab29e8c03900661122133c231009210241ba837b04ce0c0c2fa91df064e0c7419582ad072601949e843038aee1a4c1ea8477037213ca133c231009201ac038807507e20ab41818449235a091419b82bf014a099c8f682f302060ccaa23c705288b45442b35443857e51061bd832ea87f0914a1c9402a87b056c975543b848a0cc2a1cc68b066550de3cd920ca86b02740c55433858e0ccaa18c79b0dad50be27e811b285b12ac263542b81d202c2a14c1510285509e07180cea84b1d5c3af54238c7e17d2a10c6b306720afc37985e70665507e357941d8572506e08d82cea7f70d549fd541988fe3202a0bc7330ac9505634e86d6a8271a6c36b54118d4e4c2a2c1c6030b05503e15d8312a81b01b415944c982361322a05c63317514fee09993faa81320542b254078a02140c6655405860a3f0aa01c61d06761bca149c20505255006303920ca7ff042409f53fd86b2485a9fdc2b905f94fe6613847f18314fde35993f58c3a1bca8c8c2bf23214fce31f93f18d760f3c2ce53ef83c61ab42c053ed857221329f5c36f27d318cc38253e78d4e1b5a9f2c6b30de54f8e2e886daa7c3078c16653b98c0e4ee22c1c39f0b054f7e0fc82f2a32307e48c853dd97a611fc5ef53db857e4b8c8dc432386461a629ebd3d71fd54f6618f8fdea7af0c7c7b753d5a40a17d2986c6b526194f4e36d879b0e054f469718332a7271c4c38a869127254f3e35d8698a6ab18fc9aa53cd8c2e4f2e35a8586a7931aa4985479581761e529e3c6a90d4e2fb29e2c6a90db54f0e35d85a2a78307e417544dd826613fc26e53bf829e04f29dec1f90b114eee104828ca773182458653b790524ae29dac6bb0b3d4ece10492b924cf499c17d53b1857e0cba8cec63523394ebe31a8830a75b16942cf53ab8d521b5a9d4c7f50d894e9e39d8864a74b1cf43a753a380ee01cc28953a18d3a4be29cfc5f304f94e7615e8312a73705540a1539981d211229cbc22704214e560378073038d4e4e2f6832ca05b0824816525582f205dc1959254a72301c41d6538f82be144c9c6c07103994e2e28493898392400a9c3c15d06114e16399885ca70701b4253538182ca0c4a9bfc2bf05dd4df635c8716a6a3154c9a8427184e217d29bdc15102794de62f79366a6ef07e430c858ea6eb01b4289537386721be29b8c7f50f6d4dbe25584c4a6db13f49b5c2b10e054da6122832ca6cf0afc34c49578d4e13f436b88670ac912364ab848ca6cb21dc39886daa6c7180435286daa6c30234068535f845e163a9aec24523714d6e0439198a6b307b413c535790de1dc40c35355879e11c29a9d3470ac94d461ae921ca69f1adc31e870ea69b16942ce534b8c12471a9a4c5010ac94d1e40988110e62446c9a2c6db2687172c37f534183923faa3fbc39f0c061aac25584c50fee1fc441087db0afe136c99fc5a5076a167299bc11b030916862ce85a10bc247e499b820ca67b13ec360533b8f36471a99cc7f910dd4cde0e98588a66b0e341e85333a38e4cc69328312a65f180c27e86ab095614a41cf84c5084a1f843fb532d84520832995c6150d621bc2994c47f073e435a993d24b264b1b04991c7fd10a50ea630b83a90b0d4c1630a9304a643022c064531f8e62) (q (ReplayFast.packedGroup 6 0x540e2fd920caa0307e430c8278a9ff206c41e5457a8ae21e2a7ec40d0a3953ee2d8858129f353d436154f78b6215faa7ac81b10a953ae2fd86dd0d3a53ac36d54f38a664832a78c17506f553be8a886fea9db12bc34c53bd8c324ef2a75c533134d539e2939148a3c3478432446dd8a561b7265eccbd1a1d517624f84a701ce11ea09bc023003a04dca2e54e5820a2d2aa71c3d507a20e44a1154cb82824f0e086810b0d314d7e04180e1019148fe1dc87538f9e1d4a8bdc4c1089f03dc0904447889e17942234443888610cc2fa5105858a09241994b4b82ae04a200cc23500312b7e2c9820a8f0f164c10583bf0f9e1e1a3a5c5090a2601cc9e185c68cbf05740718266803300640088161247d195620084a70cbe19542fa44898d6a163a23cc7cf0ecd11ce2398478854b18f438b40c18912402c24480c1269e191488294e5054a3ffc8d0855f200a532c2e342a58182441415094e509124d3c5a5864123121c5434282a50a220a9e0b08fd0854b0a845a58645054a0a9ca7584a70812106c2288d81054640142ad9009087610e421a8e391fe200ac1f3935f0422171c8bd8fad15be051c01f91ad0e5e1ce41b9874b0e8a063406180a31d3a01fc0db8f6ea6bf1914a71935f0b7d538e7f8900505460a8414b900d15be161c7e88305045a0a047d182db0afa3b842608b8e969719141eb84a5296a01b42e385110612538c5a54f519ea21524a7354eb80de01b48bd54e79ea2150452754e580ee01d4244917aa9c740142688ff6a20b122432294e5220a1144060934f0c8a0f5ca7184a501e6039c82884591d51538e882848309123ffa882c4890c8a441420d848529c65396038807705663efaa71cfbf1ffe531607984a6a20b12240608645298a4412a6dc43b094d53167df80eb298a3ffc2af90050566536603b94cb80e61442a62cd8101d60abc15994b304ba01dc32094a7094d44162448645220a034c7df94c50565441624480c10c8a4414a658e391d3a5364a6d540d80e65032a6dc07d017e1d343a280a3049e0abaa6cc18d032e06747b792111e61532e0728645056608c42448fd0a20b12247df4f5197021514525449182ba073a244d1051ea212449a78645091201c403780ef0b8e532ca6c8647270e423a244d1051ea212449a78489039e1914039815d0b8e0acca6c94cb0c8e423a882c0c129bd3d4624880c10c8a3d44a66807100ee100c88282b320c93d467a88491018243e488084850c8a5304a6582a10a022dda7a8c49101823d4415094df29961914a604f518182142424880c1269e191420681c929b65304a6594e70a4a06ac0d381751ea24414a7494e29ea33d4432394e529b253a61fb83d69ea3431c8798f5109a60d2c5b254e7a69e1a3c25a871307b206c40d794e329ca43cc7a890e31d7a134c22c8b80a9cb120c2af8b8129aa439aa71d0f9220243ac7ad848309aa2e02a6dc6410812536aa70c1b108ed537e0af94cd29bb01c40e754db88ee06c438a4adf95b22b7c28085ab2205536687d855f2205535e2f085eb0895534e2a09100a997419482f855f20b11246060934f299619048c487150d0a1242a5fc5030a022c7a248c0f10c8a534c150849129ae1004a5f85c6a9af03c4a6b94cd039e057484b54d781e201d403b83f307fe073418490e7220206bc5a594d589b23d5a248c0f10c8a124424484a6892303c43228491081253542e385bf00e608bc30b81cd0b1e06c48c5847aa9ab03c4a5f93870a022d2e5a58b9ca9a703c4a6094d1839e057481d54cd82be1442a65c0f10c8a1294244c075039d030606092330bd61ae438981c9035644a2060c48901825334a655105a1f2191c88254cda34208d47e854cb818212249a786451ffe402c8d0855f200a100c2e354c982c20c22060c48905460a9c15086b925ce191424f841b2016532425280e701da3a7471c807d01461d0c3a580bd0a920302a64c3f307fe52f625784eea96b01dc03784a489131ae438992e70c8a1224a5994b520be0ffc25280f11f7d122632294bd29921224a6554c98d721c4ca5e94cd069248cc31094c9090a17f4a67c64d22a7454c42354cd8c8a120ca65d4c11ffd5326a5e86452982402c7ff864529820abc127855f200a531415980eb01ca38e474e807d01461d0c3a580bf031a065c0ce8f6f1e62531e084928aa98b08c47e854c3820204a2a60c0ef056652fe03981cea97b419482c8fbf0abe52e482f54bb81d24b22a5cc15f039e01c428954b78bf64792a5ac4fb1f7e49ac07881af094a0fcc27854b381e61294a58c077056552be1c09213295b17eca55c6a9238d52a630e86b30df1529e217843d0be95296206844aa94711a406654a19fd20674792410f821e1a62a4fc0f7023d5276111820ca937139c0a05499820604a2a4bc585075d525621a83aaa9271d4440554918e463faaa47c0850155523603e80bf0142522e3a2874ca9130e341d540c180fa0302a43c0fb02d604d43b0876aa90b020c07080caa907446c8ed43078d9e0c1ca40c67f28ff476ca3bd141062147968f286daa8eb4814a115453845a07f2a27c2b905994b8e35392458a561b5a133c03924890796249863b0c220794339823528c6102423883f7009211dc13393d10bea0234a2985c525c651dca27844b088a03848c5947528b951f626287f310a951de3858374a89f) (ReplayFast.packedGroup 6 0x15cc2bb83aea54b0d4c95c820925492216441888500f1567e0e78d80ab0b10d41fc83ac90eb5614374833d0c3a360443a8dba85530aa411a8670ab1300d4ac4559d80ca019c0e7559b82b24baaaccc877227e0c4a43ac87502ba01940e754db81da536aacbc0ed094156562a68a8e9c0705cc70155938aa632a2ac8c22d03fd380e0b791ec9ab337ac70184d51ab1563e0db847a90eb21d4248558d82c6562e2f786930a495626081808523d9561e2b9857500ea01cc2e155858bde1a4c28e487580de03bc0748874ab0701bc0e750c188064302ac0c719247155fe35886f8a77b1ad49de473f8e7e141aa4dc155293555ee0aa84e72af555f61c683aeaaf70fd42875579882611daabbc4eb09da1a62abac227041d55ce080814f028155c60e981faaadf03ac8cc501d85164072196c2c504920cb2ab6c5a3265a1672ab5c58f045e161aab4c13d239e05025b9c48509062dcaab3c617074e163aab2c15b024d53de34f94f6aac703ac0798448a73303c49cc55178c221274074844a874b184424d83a5089153be28194ef0ac9199607193208cb7199432d85f4a9fb011402181c2a49705d491689b0a25b1424801511982ea44524dac679066526c60ba83350cf317cc88c43c3878626d44d5912d0cf226a4a8b8501134926be07792c8934b0d5c38189a3a75221e21e1c67913520f0c4d895170c7226ac4d7873706e21a3c90c87190a0226cc36288550e624be44d189a50dad26be0e489ab12da26a42a28501200604cc7e68f4b02c2050a411c39f104519e64d58679134d269629394fc8cf3492c4d992e30cf226d4896951710d621943fa911b249e26bc28186ff0d8218c42d293f3134919e692589b30d720f0c4d886390e2e26ac1a483810f861cc433c524b878626c492589b526ab1c64a93524b8df64d52860c1550a253ade3a8876c935b183c19c93e48cf34b8c4d346778cf2178433b43d98ada492a1e1c9ad136a0f641b8896d078612bc4d48133096e051475b8f4b83923cba75bc54513550f661e184af135212dc25a868f0d2e26b44da8717054a17b432089af07b20cd44d283b702ea4c444b6854f21823adc0cd8f4b1fea55860a8813eaabf190439b555d8e4a4b9aaadc7312959556636d9557a63e1b02114c3cf27e6551427c85a3251608a4011820caaa754ac32450c582663cba1e1c9ab078626a44d689b50c8a545c44188850a0243144d2864108261474292852702ea25b42a29553135e188c2d586c110b6217441587330b2a158caaac3b508fa11c2aa9c6b7269e0a94aa8d2550dca1c92862c9ab078626a428089ad136a1914a8b84510906150499389af0d6e18f439b90c4a64f189c2b685ab264d553e7ad909d229b054c0a14987a63e1b123fec7fd10c90f0e1e189ad136a1ae444286210c46189c39b89af134a104c895817922990f0e1e189ad136a1ae432289870a4a17cc2f585ef06661c3c34c954d8dc61c92aa1c86d101a192298bc205230d4796036813c930f26b44da86b902f22214441817723da545c4d59317090612144d289a30c82104c8a4954323be14f438b92550a4e261c4d985f70546479298bc9ad136a1ae41e18179110a220c0bb91ed0d32545c98b89a50c82462420991492a861c5c92a85270dc217dc4d9864923c61b6a98bc9ab02ea25b432284510a924316862849f245707247fe50c5aa2e103428e85270a7a26cc2fd86db10de1ccc2b343c3935a26d435c86452a2e220c44282c5058e55244d2922b02ea05e419491f512da00a428e85271356152424190c5093e14f421a89b3072e17ec36d83c310de1294399806d262e158aaa5c4fb09e543161aa90c4aa931ae4320912b06521c5a4d6c9ad1355551e0f69504aa8b0f3c35d84eeaa8716949f985ab135d55068e781750be60cd2a88d33b0dfd53ae2d886c0a843186c9f8c53d0df126b6312912d0dfe21dc39894eb136621fc3e488790fea1bec3228723135a0cec4c382a3070d26b68c789ad0b6226aca8b95110d8144b62a1912d13514d564da8357135644b49aa90d3213a0dec1828175284144b62a3854b134a44b44b65355936a26ac391935510f21fd4a8893f0a35715d48d5553f8f7a21fc8ed553d881a44a2a9dc175228954e62098470aa6f1c6437953f1aa2e1b129aad1db23fe1c0c3108631135e150c4d289a926aa199c9f85355a3fe1c0c4d785431352104c9aa5535a9ea1b02a99c6c126461652a98c2c3020a0bcaa97d1db0bae0c4225dc7a10fea213416784bb0d8954b6361952b8fea20fa8f7c5ff23dd54a62d8864a861f1764187884aaa4f18e49195525a8a2476a411c57f084a1f8e3f18822aa470ff41d9552185721ceaa8fc4f30f5a04c417e551d8696207c94ed29d06fd546e3f18844aa330a8c1bf55178d42269aa8ac23b0621544e2d282970c95544628189a6aa1f08d418451e18c4a16c48f091daa2974adc2fd86252296483429385390a762d8c5ba840d06a2476c43b913f10c2058c290550d8d220bb28a5c5fb229648348e385270a7214ec3548b55066e18945ba8ad7081a0a8ca858a4d02ea1482a85c35d2a1345548ed514b8bf6540c29385390a76471c34d86a916aa0afc5c788cb11922dd488a8177243e185ca8281f903e2452ca845505857e5412a84c40d243e113422280ed2331541e3bb81a2aa0b459417681590251)))) (q (q (ReplayFast.packedGroup 6 0xfc499a52db87e64b6a8dfc3f1237d46c601b91b0a21b0d8ca9f910cadab1adcab656cb85425b2ab69c2a1242a52b29b2d36523b55a8616196a0ada30a84a8445cd8b9a33542fd8cd70bfa31bc29e96d0a54f1a8c95356d18b9a33542fc8cd10bfe2c842fd8cd72afe0cec617834b0b9a33542fd8cd70bfe2c84a548be70bf23344abf833b185e0aec2e8831122e21f041bf82a117195b3eb618cc8ad9b1c648c756cb869a4a74b0256c18f7a21c436b43a98b7a0ea29f6c6852b014f9619e93e48b9b1734b608b8c8b9b5b342e68cd90c724fb466b86010c0e3344637840d23a14fb6b6682450b9a33642fb833b0e321bcc92b86b306e24646182911583923f022e6c5cd185e0af41a896c88b9f59142ce45cdad9a172c2fb891f0b9a31bc303860319ae334419d835723b621e443f87a10f925b448c88be68b9b5b3412296cf19ae180466885732d3632842e785cd0b96248c48f869d2d9621e443b887d0e621ddc36b8527081a2e34b6991150a460cdc25493ed17cd5b4e1ad816302ea2a6c05d855303495b3eb6685cb06760d5c8ed887910fe1e843e496cf17ce5b4612285f70d460dfc14b827903c2513ab67c53d29515b36590860919ae5b3438c8cd910b22e32b66cb210c0a33443048cd70d62182c97a8c6ead971bfc8f5855319922a6c20691cead93172c2e8947ead8f10ec33a56c5852a177423056c3881a443ab60cc2f2d7f08f492f91710f820d341c056bd98b60d7c5dd5277846249dab5dc84b0f560beab5ac1592d6959a61d59669075d5ae61f580df0e5d5ade07680b0aca70ff4b2956b585c65892b59c4d108a60ee2b58c03d02961cf29e5c1fb279607f2972c0e5019a57dc972546b81f205340bf946aad5f184c339401782524bac00e801703e64662b56c0eb2ced1fae3f5848aad5717b42f9847aad5303c40e756a781da10eca4756a581e24b22b51c0e70199024e04980910be95976076965cad430b04014569f804e07f2a4ec1d329395a7607384a0ad3718ec20486110be95a6615d96052b5a0b3ab4bc1cb2d2b05dc014528182a24a0293dc2bd060249ec1885693a56e5a4698f9314ad1f0b041619204ad1b1844a3492c4a6df14d49b7568b880e1092b44c2a326965a1e8f1864cad0b0a84325568387e60f4ab40c15703890a463148290acff103430d851d0d121be2abfc6152afd59f625b851cacf7038c980567981d259de0429198aceb13fc99356738d2e26c2b38c0a5048e0252b37d66f140214d44f3566f8a7614e463744a3847a128ab36d11b23d51da60b587690ea959ae0d58520ac5f0f941c584532c5d527e0a4949e872311cc8c59645072218fc23b561d875659141c7847082230f44b0e83d4821f0444087558380e6560ab34c6170b11599e13085f4accb529c055566387ea01e2b0cc0812c3159860ca9618acbf1f3c02c565d886e02aaaecc0ed2bb10a060af851284ef09dc2f38280acb7100c289565988f20ef2b2bc15f2c1959561658304aca716142e2565183524d7a820c55f2081590e0be9642ac9f0ff41d7564d81d2592e21f80aaac9303a4055564781d24662b22c38d07e20eaaa49c4370941156606c84570aba02fca498558ac8701fc05056418d72581ab1fc3df077158f611a8078ac77038c0e653ff834e4ffab1cc07d01aa02fab1bd3c3027d58d61fa83d0ac6704240a0563181060384055562f89b20ee2b0ad1612c2958b63208714ac5708d4185562987fe1442afcc1032bf1005e007801700f1589e0eb82c8ac4b041409442e185c20b4c34c5623ab7e4b22b10c3ff01e212828d1c4012345587e11a85c4ac3b18fc2cf561b810e02242fa549787fa525aab8c28b0179088e1119570ac33115405f5617831e0a1c05e40ad80de01dc0568021075558560c792faac2706dc990561180fa107c05142ab8c260aaab07c0e12331583601980e900f1582e232846b0be958261ff84a6ac0f190438b5605869a2122b01c69d238d563e1a89482aa130d5ca8454a9867a52a2237c6412b1e1c52236c46d08de17d2b00c4d5026910be076842f011202b2affc253014557f60368075094a184425055fb8dd21c7aafcc15b0251142e038850aa71b057c9c694ccabef0234066549587f25252afac08101790b8e171959aabe709e413f80eb0155206e40d8826abe3022c8f655ef8d264512af6c34b189957ae3238d76abd316ac66d55e787fe144aaebd5d71bc60f946fa55e58cd216faaf1c037006609faaf0c07f013d577e0ad8512abbb04a417754dd80ea5372a61c14f2985576e07795d382ae073a43ad5d310ea36a2a26c5750ae608d4a2685c4abb310ec05555d38c3a17c443a95d31add51b6182946d0611575e1f683e91bb957560ac949882471ce43ab8122aba705740e780ef01d209f2ae8c43f0761573e00a805d015557360ac95cb84620c22ae4c0830199571e6bc8d7d0abe35daae2c1612b870fd428955c18ec604d2adfc06f00da0c2aadec07500ee0c2a8f0c5f923c128a62b98575145156ee0a895b9835e0712adbc15725d50c4e18981850ee21eeaadac135251e141aad9c103025928a651495b18b5616c451055af87f25682ac8c5730af25642ad6d1710f3956ae00e80aaab531ba46c055a78d1a1a4c2794a298ae615d4511ca290b52288aad2c0c508ed568e6f284c11c110aae1558674ab43) (q (ReplayFast.packedGroup 6 0x15fe2609000861f18142bf4241a8e6207a11fc34b2739059e35082bd06960dfc3e287c30f5a1fd489f82fd0d8a5d6c92f939d0a0a08fc120816502ce0c3c09a84ad0e561d8abebc6372d5d5f5635087a10fea12ec16786c5097e36d28abc6a122ad5d6e350975aafa7104c2fa57d18576506aa7bc39f29ed5f3e00e8128af9b06ac0e257cb8bf216c432457c989021922a7fc6270b6217e41cf848129ee53fc32457c78b82572abe2d0352eca3902be1c1f92f360084af957c18b4a1b0ab94c59f2e52168a8f7c6290f2e203441a97b923dd5efe15e97b6ae9f5d3cbdec34b07015eee09884f8af7308149d657b7847a0a8494e8310adfb0b04b7e57b58c7a1adc2cf57b389fe131abd8c237101d5ebead98eeeaf5b0e04ba7c2bb0d9e1f143e184bb227e176492f44bb8d4212ea83fc3fb075512f683f84bd2e9d5bf612196fcaf570a8ca8e57a9a2fe4e72bd3c037006609dabd2c6a1073e5c4ca7a94f6af4718f42cf57a1840a167abccc4892f321622bcfc5a52dc55e76010802502f55e6e9bb93bd2f330ff41d557978812112aa94c5f92a515e56bca8a79069a2952bcac34f06b22dba9efc6b527bd5d9e1cf9766af2720fc3fa86c8af230ae479651a78c22469abc7d6450b155e3635d92a2af1756fc8cb56bb8ada5aeabc4c3590705095e04e860b04ad5e1e039806d055909fe13f81ed23ea49527aecfbb1eba064c78f578584620ab2bc1cf2b033a3a5abc0ce8f1e4606747ed574b83063f6283fd74f097e130c83f4f2d8d5e5d2a778cac90542295274cce991e5a067480344bd9de212f4779577f9f9a3c840ce8e8caefb3d7c7e681931e41386e83584bf20d9384671b8e11033a386abbdc245057e0cdc19957798b564a929aec33726b948a63139228aeef3eec78f819d1d155cee104973aaeeb465c0379386aedb19e4bb657738a3e148434b97718be60cca931c3350bda17cc931576f8d1e1492220cac504122952218c431088217d2b5dc2092d755db69168332aed70b1c09683051ddd53ee2fc94faaed3586c055427fabe6021413f57678bf216c4a7b94ff0c955d9607580b0adf75bec1bf438f871e0ec2bb1c11b1ddd5d76bae8fb8aec318a4325573f83e200a2b9ad7352e7e0eaabafc38f075516362c4858d07e20e3430b83aaaebb3b440bf8f5caeb713fc36257598b4a07842c4574b82360b3c1c096fb8f3e1f0a7bcd6fb2e962d3277acef51ef205f4722575780920f34014450f80ee143abaac6910d2e1c5c2f58524aea703b4b3b575188fa111ab7dc2a305322ef2842d6fb0a393d068498f4109b2421268dc5ab1a355d3e8488ef509824202ba6d6450b0e0fdcab5450d82ea14342f98520ae970a8457157498bd61472ba3d1b72e8b4a2c27c574386aa5d061a98a56aad755ac2e38586ae7f5cd403b83fd2e7d47e68fc820eae7f07ec2c4573d86a60d5452a573b8c4616ac2cb93230d8517fe2ff8256ae730094b34573786120bc2b3ac6a12ce948be33c922eae6b163cab581faae6720ac2cc523186ba154491857318c2218ec20492c508e2583cabe8448ae5f0d5c8ee572d88121844962960f08955cae04280ae906320c441d55dd857e5774081916528a60bbaaeec2bf2a0a07f4039822d2bb95ca61fb85c8ae4f0bec14697258f2e1ebaa86c6852a194d661219358ae47054c09f572186960d5c61c49b582ea26d2b8fd31101a20234199571d820204fab8dd14d0286053c17757198d4a5c64a959712ae3316c4b0b45d7a23645c48ed85d724bd5c5e206861124a95c5695b886522e2446c18a85d723b55c4e2d886c2ae23103429051f38d2e0b0c8f9570f88264952b86c2bf243e05dc25791ed26cd5c2e34e87c30f821cc488d9471238d585e3149616ae13147c29084b72e0f10640145705896a105c28e5703881a477ab80c03700d200d4033830905d551b6a3682ecadff00a402496d4adfb07b40ef56fb8d2617d2b7cc5f90b62208440694f7083a192213cc613048a09e2b44c5b12d114a9e0f195152b5a4a9ab7bc6250546542212ac29904720952b7ac34b20cd5bce1a99066ade308f495b96efa4ca497ab76c20924ce5bae2d492b8add3471c432917106a2497c2eb86d4adcf0fdc1e848198c26104c40c56e58c660a848aa8704adc754b432556e1803e090caf956df8c0a1ab42d886c329ea4fba92bc61d048a495ab44c6c32d0b51448ee54aba9564994424538185764e02a8ac2bb2a2957a62d895e88e97100c3a554758aea51d29b2c5fb26c91e1e1f1878692af14ac4ab536d8a864db21c9c04907254dbe353936eacc317ecb4456178bf65a12a44c0d92cc115660408558a77f0204b0b413780ce04da2edc101277d0c3e2ed830ea9030fe4a4445d38ba652023c8c6290f215b5631e96d4ad670f84b595281808a4a02b3fc53d2cfd586606c9618abff036caff560182965802b08c0d92c210aa630982a8a91b0354a4656dd82ae4b7232fc2350cbd45ee0a5917a95bf086c56f56db8a964942b29c22f2ca559c60af9628842f103cb3841d1842e07421d2c40b074953de2fc94f687b318b41ec543f867650faa08c53928214ee62fd93b89087052442148258d9e2092097c157025d26861e189a0ac1f020cb0756d982ae5262afbc0e52bed55f61f8957cab930384ae456d787f65682152c6b705494dde35a9376a66b) (ReplayFast.packedGroup 6 0x312c67984ff060a36c48359703068d2ade6888639098e48cc284832124c6312c67984ff25ea628c55b52f5831a04cc0e48f2b229a3f22688c4c71a224a9e97a8685247134463678639098e48cc19086a119e612ac38a934f069234445d582bd2d75498e35992f499df2fcc67792a71655450e0b28f6e9c132094a078b588643131c31c86a1081a48cc28498a5305e62a427f8e09234e0c84c4f91428643142436886a10a7242e4c388325063a0c8493158a9a4662a9c61d98a386e21c52c17c639098e48cc350982f31461c3ac52c639098e48cc284818d311e13fc7abc133212e45347ab588f8d422834c06c5391f430d54c0649b18d4230ec4a6c4ff30e1252e85e8eb3033a3d12263c6390e323e8450e988f156e6294625988506e233cc25584ff1296300426385270a19252e7d08719311e2adc31c98a518960dc44a6894b057e26c2c52c6a1081a0d2cc4b8cf3095613fcbad946f10aa44fc33f58978d7244a425787173123058cc2bc1b530ad623e0c681c90e323e8431c86a1311e142467984ff1af261a462591a717563f5c1ac831d1fc9029e24980a6b11f1c647d0894d129618e435c988f1896103425787172e2e1492c47ca1d2f530d3c0b297a89f4318e4350840d1f42623cc4b9891228614e436b886b0fea621cc3d873706e205d43489262b1231a84c1785390dae21ac3d087f52fa25d6c5f9582fb05e2832c47cfa1081a1c6430886390d4206340e49897311e450c29c86d710d61fd4c3d83051f8235a48d68346b017602c19a5143938228344ea975b10aa1cc48a192b7132a474450b588f8a1206340e486a1061a0d0cc4785390dae3f5c43584ff0f426242c47c6a113822834255975b311e21527d0c6a1312e3e84c4f85390dae21ac3fa98a530f60afcc4398a786e205d493158a58d42625c7d0989f0a721b5c4329171305e4ac45cc58a38d4214e436b886522e21034347982d0a49627e448889312f6283425587b313aa0afcc12c37113613e86c4b87190c721a840c681c9304a14e436b886b10e21f743fa87c931363e84c4f98a186920e02c4fc2bf0a1218e49ae871724c61a348d38325312a13fc7eb4fa18a121a8461d84ab09fe455c6bc8fd7098a469c1a2839926ee097c622857d1f41626e1a78380b04b625c31c86a11122224c506989b13aa6094435934b132a4d74b8b977ab13b1a849d4589bb12e2834c4cc4ab0d421ecac2bc4f309f6615ac4bc40d0c721ae438b8349221e149c350980cb12b2cacc0d8b98b1270c942fa572d89265cb2c48d7d117e55bbe11e96eeb11f44fc36782bb069e623633f884ab11736bcc2658898b6e19cac43d75b154d621635c8736b107606c5285881b0362d9ac3fd82f154d61ee350987ab0fb18442499796b0f71b1427f8c3ab0f30e64a3e58779612606c5bc547d8d4251f4362587589261024224587387f20ecac38cc4b30df261c36b44c78d42046c26387f910ba1b12c35c33b048a5dac182986ab0db0a8c1508adab0d73bbcad983328bff08ec15183830f8e1f143e1878f0fba44fc2ff8837062205f434084c6b0d30d2cc33c6c52fdb5fb442f5865a60e04d2c31c3a726ed615ec2b823eb0c31ea43e0585fa8aa1242c2ed7572ad9616e19d9368b0b31a845759521aa420ae43ce941ab0af4dc43625843b08615a2c2ac8150ad1614e3629371103d6136c2686c4b0a3057c0e6584faa565d82c26d52110a551be36782bd28de1b12c25c63d0b395d861509760b09342b437490ecb08f0fec1d95845869a45fcb02527f8e52052493f5843901a205ac20c6150b1d60f6bd58adaaf3f0a84c1e55358a06341e35094f70b6254d25d2c5fd0d425e9467786b9174a0af41a5823d054218a4b9d97271a0e081431e979f0b3d60fe36197df2eb6308c2d28c4727e630eac1ec6290c9960ee01c80370b1d60e61aa8384ae7f5cfcbcc58378d7213bac1ad60907fe4dd2325c5fd2452192c61185a527e560ce62497a5188960c6ade9318b05f12ac3d9582d82c608fac15c5732c9d5ece25597b283a7074c13d58298a6a14e44f6582790d660963fa975ab0470d2cbf7582189fe455cc0fd801098944f61a5913cb03b1e9c438581b86a645b2c0cc1ed04f5029e204863b0c2211c4962957d014e1122c0bc6870ae65772053c0a5014e032212bc2390532095ac0ad61b015d218e361837f0b4a0a5c33947b38d960d2c15e88630f66471ac09d1f3302317bc34c580f8d4e14e4c06d7ef0dad602e1228346a3e70b048f95809ad421a62c03c165047d19fe2ec867f0621601619a8331057e0d1ac01c3771fcd38d60be8e34b00316941cc8586a9e353c4bbd57ff86f64d72a78d4f126b95ff60c78ec0addf5bbc36b57fb8c6a203abfcc6a70bf6471cbfbc8710f925fc2bfac0470092168abf9c5f304f55fc61508382afdf21c4bf6c7c9070140b61a9902cafd70d541c057e994820a6452957e7857212ea41ac20910695f8e8c584708b2f188c2d58596a97b1ae4a5e480ba696484ca8c46198c32162a404c80b10125f8c92057e585725f52bf1d6b1007e0bfab0bd52d2c2d5f8630b8586823b03e408e4bc5989e4ef45e242938c7a1adc152859f06920a4abefc5ab0d855f761a9837eafb72d845b293f316d55f661a482a4a8e70414096539d88261482812c10f02f51cae36782bd204a207a1d4c6b50751))) (q (ReplayFast.packedGroup 6 0x59548394cef99de632456d97bf1675632667797ab3191633e27f903eb19363245d456cd96125eac6454cef8c7233bab5dd6bb19e1552e55a97a9143533be35083212a961c64b66952324660b2c284988119dd552e58497ab0482547464585a5052e183c38c8670aa4718e438c9522a8f714245cc84ff21721c641578ba930da40fa4a6d47b2a960d244a695ed319b4df4c629852929b1a841a58c4b187614d44a658cba426606ac64c2992a39552ea3d86a12a963134c648d18aa971a84aa58c4b0a6a5fbc97b554b8d42552c28498cb167a33cc25584ff1b961caaaa5c6a10d7212bcc658b3d04760af492f87b70f5a1fd417e86c50262552ac65c6a1319314d4c1192f6b18b18e4392571d829e5c72a3dc3210d4230546468b0928f64d2ac61cb0910b22de2c5ccc890b4a4fcc6325877860a426a2e7c6370b9d20ce2b6862f041220ca921c6f524861be2bd8d34b10e21f24c3b52ef8fc220842b586032f624bbabf2c5b727e5548e8c7860f2a461bcc85486b3073e2fea2e7c5b70b9e161abd7cbd119165b2c5bc5523aa460ecc1fc866eaf1313fc87f508587320e7c9bb8c449dcb61b459d8db185322ea2431c0e909210c86bd786cd2f1236c429e840d0c36218c182832131720cec1ab908510f25f947725085a3b6188484283250a4162e68ad817506ae0dec83357af86425e246d88863060a300c50f811b2f5e0cec59f86a1283a1e843e2981b17595ebebd7915a9b635e2429e8863060a36c4366835731862f0c15c97d510f2476c3198b66a0f341f43749078af1362e4bc48863060a0c8438f8db91b7636f4350907306ae0d1cb81862123b621e443b97e70e622704c568c00b1731034bc483211a3262e450f578990c60c14190871f2f1162ce26684ff307b142484b4863b1664fc4c62835706421c7c20698c53166218cc648337307a4922c64d5951679218ec6288632e161894aca8d14ae1744748ed4863b1926314350861110b22eacc56970b311621ac31096c10fea124c43158c9b18a0d5c190871f318a62cc35098c931960cdc4ca58cb8d4262ccc6283210e3e632420690a706f660f60ba91cf2ef61424c1e8b2ab1932874b85988b10160dfc3188a1b052e4af44f958c784121662c62d8b30642103450f98b91a324fc630d86b306724fc2c5cc6a1315a21ac43887f50f925d6c67a91cf2fd62ae2c59c3210d4236c420698c313aa62cc29e926329521c8c8878c3b09fe62e44d258b386ae0c84350871f189662b429c98b310ca308c88d863123b5630e6d898c186a262fe2eb917cb17b18ec24986728d071b3434158bbad925ba2c59c3572e161b5c1bf8865052e446c95e972f189136c619086a1189a0af41a58a1f316633d42558db0b167103488791290a7a058c68c98b3047d36c66d8988d8d9e44fcc4658b98a9a5cb461158b78c66476aacad70b0701564eac985512b29564eac98aa6b16b33cc9a58b2ab1671ef443898acad8318ccb6058b193aa62a44e058af8c4a17ec36a58ad8a721b5ac55d8a306ba29c2772caeb10b22d62771cee50dd23b8a528c35d14a162a61a886cd0576174c25d85d98f6e1762341c5d30d0621343de85d990f254ba2e9c5d90ba529461ad8a50b14b07040de808b01995b063188b8290935b0442458a386a20d3c55c589f8c660d6ca1891dab12342e485484c11dfd622e30486d4814701f406a80a2b0f70fec28957958a264f6627984f109620f4a5d3d68d25792ade31886d486430c842068ba7060a5e54284987b156e14f49ec988b0a4256cc0ba8bc31876275408d84ff1de5622e5d397950a120c14c4584ff03923f22c47d84d1785622e5f98aa705720d547968a0ca7b32e9cbca987b0a124f64c40c3050d4212ac27f8daf28dd2ade28483050e4a36f46dc909709fe2fcc55b8cf2b0f75e542848ba7060a0c843508bff19e260be25584ff1b66622abcacba7060a103419084af221e149429e95b30e4a3bdcc299795305e473c5e1811b13a960be1b9831f20e55e56392830d2f130d0c83956178f925e229eccbf32d962e62953c093204936c642a975a974f103419086a1174e5e549ec96170e4a4a9c6d885271362609615f98a69b634d3c28e85210d1e05d48c48db0a54f14240e492a72ff13d5e7ab897aaff360bc67956178d420c845d3979527b214f430d86b329521be419c987b15f6217c3e49880a7b31034257910f0a4a14f43929853269e4f648e78c4b16ce311c2d59616a7b31c941b981c927b15e565d38321128e252462482bf2f2a142467884ff25ea609455a5795881a12bc88791cf0a4a14f40e4872527b2614ab3acc3b254f13fc8024db19876308cb3a8c46974f10343508db1254e498cbca8509174e0d24bfc987f895613fc703946e974f1c54c478641174d5e56bca86a10d7212bc894989130a55e5618686a106e6614cc479795069e61fac47c509219a13fcbfc58538d721c4ac1ec4ff217160bec478aa6a96301c4a5857f999e65fe45cc56bbaf562caa953cdb1081a0c84392853d295260f4c36834d0a42058c94e8824974f0d345cc8b832cea0a945d34db186421a8450d8db11a2a14e436b886522e24ac45d44db186421034350853d221e52a46788b3b09fe614a688d0971dee13048414ab7857252b425d886a898f13fc5954321898e4a9c55b8d110c72131c91985090642) (q (ReplayFast.packedGroup 6 0x14240c484b90a4e1ba41208557182a131c57d45578d420d443ef85568973142419084b9182a2bec4ea8c3b060f027429b830689731a841a884b90aaf2cac15e84ab0d0512e61a885d306421a8439598b90a6e1f7a0c4c50907860d1419081890dd212e460a8afb13aa131e61d809d09fe62ccc688e6a8973142435084b930fe2caa25cc81f0f6e45c43fa87c12eb662520c4c50907860d1419098c5098e14dc0c48afb18760274183c4ff1cd2634484841898a6e14243508189095613fc6fe946e831333d4c3896ba82cf0f0c1a281890dd2059c18398d315f50c1ec608166848322444ca4167864209040b38c1515f6313404e84b882cf0c8418388b3115e2cfc0b3952726350c1e183809d2f7e12e6a939233055e36c42f58e3f2e5644a2183cc8f2a4e5b32120c9d5132a287ca8e95271b6106261e183450d6612e41909149020e443cb82972b02de05cc2f285571162062447a8c1515f64eec29b809d188a0ec41cf8e5e83130c84083972b02c645241a88189162a08fc318953e83130d4408384cd031a0c84350823b048214dc305809d060e39b40c487bf0aa922c64ea83512ee5155e1e183450d6612e488785ef0bca041c0b9816f2e0a12bc19098c5098e2a9c2ab88b1116a2cfcb5085ff8d721a622abc5370642041cb9584cd031a027473685ff0f7e155a553c6b3064223d462693bb30e260ca2ffc3212e560d2c0c4c163031a395c41b81b50f76387c3b888430311131e4ea8995143e5474c388db089730f0c1a286a12ee21424c0b84c70dd26164be285ff06a2174c37d83770e5614dc25c90c88e571cac50644c7b02e0724b3a8f57098e0d2c55344c78a120c848a19005013a131a553c6a1310e2a9c15e8855095662328a1d1432e5638e27abc509141a13fc7ab45ffaee2605c0e483c3068a6164c5a85373006605c29b97c50d4261c41a596bb2a9613fc2ff577183920f0c1a297710df662ac1bb98c90dd23faac64c6fb06ee62ac0e4832122925dccc6785371fcd5dce4ea899513ce5dcc4f9577183920f0c1a298c90dd2635cbb883771fd5635e1b99852b19f3054bd48a82b19307241e18345064262d4c628537204a600ebb89802a04b1ae488781070bde106481258c5982a323cc3896ccb16b27544ca8a1f2f5661c4aa557898a1214fc50e8a0d2cde5e22be2c50903920c84be258a3943a26544bd89f32cde18241ae855327a5563e0e4853f1a3259bc8044789ab1e1e22c47d161017d59d628481c92ce9620ec4189e6b0b314240e4832130b1620e1cf8a16af8b2c244ca97c5165561c630787190de1616660a8c3b13aa5f1627f853720015dce11d860b060d5dc6c5198ab18995daec5a921331295cfe01c80350979548e6d98daf311d51ee038806d0756144c25e53bbb0765cfa4d8c321182a312c29a89b0a2331a8488c856b28dd44f619086a1182a312c29a9870a23344f4685511585ae1a626e6c3f908e133be38998c50e2d241e0338512912708e414c93ba8787241c1e1850911260c1483584ff16562ce667a894d90b22e62449c3c30a1225344838321057e5c0490f80af112622d459584ff136a6322449c5090642636444888591732635c5bc489190b226aa1e1c3c3060a44541e18305129a241c190817519123dd489a976b112205f40578e4091230c144488893143e0d5c833832924590f0e257894d19de241c19082bf2232487c35d80af19120f0c59f8dcd167132260ba9771239d0f0e19083c30392445c6478c891b9b0d5c51ed11d23fd0f0e50f88590785241e483894d19de5dcc28488b1116a265459584ab09fe37346e592f530b228f415f89b4920f253467797730a120c84483830531ba41ac38c84ff18f62834678809d05465f12483c94d19de5dcc284832105960afcb80921f28f602bc14c890702ea0724c0b9523222e0abcc678a0cb02f14241908c7b150613fc97a4907857e0c84197833306e219e40e48907222e224abb9c4af0d7256041579119060a3b9481a531bb0da2cea6d8c2a31b61446615f86b3302e1a62677c3210a7e33bc38f90bb1c3759bc6468537143933be190894d223214fc98d85091c3633ba88cc53f116222d488c98829c370afc1828e1b2ed533be98d8509064214fc4a686a1243e02bcbd88cef06e20724bfc911709fe287429a90b299df0cbcc6d817519de072488b531b864214fc4a684af0d72452489a97732e0a05d40bb80d131064c6cb2283ab07f660dac41c1c90a7e2c2459e85351fb14c6e0e484af064214fc350931b09f64a2c36284f910be57143e4977f31054c6e279931b298612f2c6ec30520e55ec6bd88c8cb1b714248518e4909fe027450658d98a12323c50f8cf531af027427f8e4cb02f15e42f89817066563561ad8633311533be4bd8359135525366778afb129a634e42c8b66b027604c89458d1a8aa02c23efc4b9057a1f7a9d4d6b72af11f7e1a886a1275112e6350832106a2174cc5c860b047613fc50682bd0bae443404e86830fbe175425c8428b17331ec395c4ab0e554ea69d485d8848308ec88682410c5618c4c5c58c983923f5ac1fc037006a0bca183c631080e0c1a677d8c1129b25346778c4d167e5efea8e8299175933be677834b06a62d9a677c3210d4233bc60a8afb2f7e60cc624957f0546149c1bf89d50f8e1f143f087f523d260fabdfc7192a46) (ReplayFast.packedGroup 6 0x2fcc25584ff2eb636bc6d992f510aa298442582b71369090600d82dd02ce192c19d82450c3a578c37d8321095e44d4af987a50ff2279c12089ab2f4a5de450b867f14311fe608d986a8f4b192c16e81670676091430e8321226a57cc35c9581095e006caf186a117a22ffc5ac97a52e762fec5fe867f8d6207bcb6a919f058e5d5a325c7a50036192c182850906421a8429f8e1b1b6a42446db97e709fe21ac33f8c7a8f4b0b7400d83210d7233bc182853f1c36041c18f906c85bb1e9416e8c3b09fe12ac00d85090d420c14a9147a585ba142400d98812e9e2fca33fc72b19e5192e00d83210d422f446008bf3304e1caa16ec2dd00360c141908c150c9631341ab8b6706ea19fcb79464b85ba006c5e18321182a1a8435c87a52b0231245b383532ef218a41508c470c7a192c41f87ad0fea461cbdc86c28f4b1ae400d82dd17860ae41908c15095e1a846258cef0e560d2489e886b09f6547a395c53525ed19fe00d830520fa1c7c83c85373162287a16ec2dd0f4a5eb400d98bf18050b7635c82dd2b020d2c37d801b095e1a84395867f2fa21e843e297bc85bb0d2c00d86a10ff25d3c600853505b91fe600d83212e9e2f423efc6e920d11cae190801b2f5e059c43a8b5917fe18a4bdb82a1056e5d9c34c86b117f519fe4e082412d9626aa16ec6cf16b2300411e92f70c0e21948b88e090cfe058c894912b080a4ebc5ee401b82ce0b74359861d10ea52a419e86f300364d74bbd81750a2e4d9c385837a80370b740b394a90a4e0c8400d872b182a30ec25584ff210a51f2395c7df00360b743598167067a187437994a90a4e0c8438c872b182a30ecc1984ab09fe61e49bb472b86960b743598167067a187437987190036142415e872b19e25edc5cc472b8d421caa00dc2dd02ce0cf430e94a90a4e0c8435084af00361fe460a8c4d0d9a0d5c5b3863323b621ec43c87f50d861b142d284fb277a311498a92ef188e101caa28c228ff3006c3efc7a506ea059c16e833d0e97419ca2a84911fa50ba6b2284f0803712bc16e86b302ce0cf430e86f310ea0c8435c87190d320b0400d8c1530664ddc9de97c32c8a17b4a5e96d523f21d2a00dc34b095e059c16e88750d661ae434c82c105860adc19e861d0de61c6426683210d421f7c00d87f9174a25246848ba905d25bb4c4b863d1a1d1fe6bcd97c3082e17b4c4b401b85ba1acc0b3861d0642552cbd2801b142e5ea4559401baf3660ec00d979d23e51f7e64597b716f10b760b3832105ba0cdcbbd81750a7e386c3ef85092ff213fc85947df8a7e0cdcb8087df0e3e42ea3efd1492ef605dc19b82bf243e091435c910f2e0a1794af981ed23ea5bfc3dfc063008a017cbca42dd864214fc70d82dd0e3e1efc28489b121fe13fcc608cf48f7f0b74190853f0d4245243df8c1518963134611860706ae2ada3dfc3210a7e0b7438f8e1b0f4a0dd486842dd8642386c35082dd189626c436b86b910e233bc2c4c7c931410b7616e83211c3614fc0b397052f361efc2c48cf28f7f12ac27f91188b131a84c1186d685bb0c8429f81670d4212bc35c8cef020e5c140b1979b07620b743df98570b111efe190853f020e058c35c8cef06921a8430382bd26650b7635c8cef06920b723d2c3512bd91cae25584ff1b9651ba2c4c1c90a7e28746468d0b0a6e155e1cf8fee8787443c2f5923285d317cc20b84192bc600a216ecc1516f2321c646856b047a1b3c95b860110da21948b8831502c644a489584052ff631920b3c16705ba0ba44ca8aeb0b122cfa191cdb31b5e1cea174c32305d20b740b3830531662ce2191c2e90aae059c18283c3068e0c843748323013a14dc72280b1015e01b401092eb28f50c8e16e83210e550ba6174832305ba059c18283c3067e0c842e991cf083202bc723809d0e57630c64745d383923f42191c2dd02ce0c1450f89c106ae1b3415c8db909761f141c042e9895e0b740b3830507860cfc1a383210dd2452425c83230ba6027429b82e91c89174e6478bd10b130d5cbc84323943e27044f9897b0d9a0ae49a897d510f10b760b383c3068e0c8435082dd161226545758537283a046c3d287a10ff21f1419197b316550c8e35c958115b62cec1a9986d06fd0b761e18167068e0cfc182832305ba62cc6dc8dbd17e65f9c3e298948aaf059c1828522898f1ac42c442dd8786059c19f83470dd20b740b383050a460f0c1a386e90392131cc0b45238a121a84506982f13810c8e35c9581055e36c46cf832330a648cc18f850d8bd644a2191c4af0dd21b8c1918106860f2ffc2408bdc85d302bcb9580890a45090650f935514350626b5b97650ce9059e1e183210d42059c19c853f03121bec38f82410a125e24bb584ff21fe59bc29b8c8c8483059c19083c3067214fc25c86a103124524c5183572e1618c4c078cb683130c841e18167067214fc0c48241167e5f1416ec3710a19090628483210a7e1a84120976b060e5ec2120c6a1143a2834c13934a83130c841e18167067214fc25c818905d21c7cac7418982ce0c841e183390a7e12e40e482dd0d6a09040c48b09098f14dc7e544b982ea041a174c4af0d724de4887424186420f0c0b383390a7e1a8417482dd0d6a0624bd8809d0a6e391405880af004251ea0c4c3210a7e2874c41966f221e0e3c840416787860c841a286b302ce))))) (q (q (q (ReplayFast.packedGroup 6 0x145c34c582f88365912c10c3fb0072010c0729276b03f417c77684c120995d6635187a10fea513cbac93ce824f055c0935817858e0cd2c07c6110e3e19c2c01d7ef256d60063cf8bf09b7338ac0c18ed28f3f1e7cbe58bc911de23b400d912f10be1f24bf5838114ce0d24925479f9b72600435097cb05721e7c2d2980f0676600ca0d944f133e07840f191d7144d603e15c86a113be506cc01c7a710be552a3cfc6a10d8621543cf82b92836217c3e497cb13be0cec4cf981b13414c7e98f86d69b731a846dc8c0d139614e436b97e790d636f63fa954a9b731c7c35083050572006c6de8db92fce44bc435885525c61e7ca0d8a30b0030c1400d850320d652e47e057fb80da04aabfcc55f20d15f561e586bca47b124c31d923ca3ef14042a0856323ee1b02be5c34b31824b0c1c087c3227e4ac45cb57c58b4a4f3abe1c5010d895efe34e86c510aa5ef689f873124be17448e357b9a63e4ada291c6050a455ece1b8924aa9131a9cc56543f810252222acc1970ab14efe06b93be826f017c09b46ab8c1a50fa2c1c6ab0b051cae353872aaf631844c3a52898d564a2292bc33b24ad197e021865eaf5f16942d4859d1a495eb603785c8af53180cb9857a5a00e3b7c0c18e36af4706ac8424d09857a342495857a18bc21794937870eaf2b0ffc25057918d6e612a87fc40d0c3643fabc6d60f231661d2bc4c49308e14c0e3599302aee704cc7a9577186e61c4a2c6d49d0b195dbe0ec821289bb151426e576b8fba1fd44d55675acea4d8abb3c61530755d8e2d896f2ae630e7cb98574f8b6e162aba1c06d09412a9e2d48aa729eb53d49464bfb8c7e2feab3ac5a92ce94dd60389374ae675cac057841922515cc623f968aae1714a464e45df8e66177aa95c5f90b624e9ca9596f2aaa7188c2d59552ae0f499495856f38c4e120c32456ed8c461922b66c5a52d771fd494647998fd21e62b3ad31f251946de35c869909f246dc0aa93c3027956d630a86b10a061a843ee87f52b6957ce1cc95ed8b4a4c12af1cac50b562b22aa9d553251956d6c0f928c862308f418852298bfa48a2ac7c62709065f2a998d3310dad4b0e00d85030d4261a2622c6bb25852fee5fd8c448e7f0fbc39f554ba25e006aaa0c5a52f1954fe121820caa5f0e341d65523999a04cc551551f8a023332a8eccdf225f1a8489755138a8e152c54a55058c7611d2a80c53f273953be241864ca9d712142fe864ca8ff1894324547b8a864d22a38c483193151be2a3916ea87f18dcc4447f990aa214c398911b0ff14f5631d93d4a7df052cada53e5a77a544ca8053e3ac6211da9edcce52dd62e5237ac6b30de94f3e35186c2a75f07b4b7053a78d3e53aa9bcc5290a5a27a29a8c48517954cfe2a3921ca66718c42a394eea6470dd40df531b8c3a4f92987c01b19a94bfe280856297f70f3c5fd43d98b560f6297ac29706fd4bce36292ef8a06006a89bc547226d4b0e1e784f8a573147c290868925fd4a1e318854d0e0949f635d84af22560f3c91ac1b509f1487e15e8363317547e62f285eb0ce1450e1e3859c894718cc25149ab8d4226aa286c50d246544f612282aca26b183435a93ba8f2316ac10487909c3b027470e4d0f8aea343a88cd43f0a3246b287fc53d246a1bc2864c6370d7616dc2ce481badd6206c55350b386661a54b4d508588265dbc8c4410b82160512840c5a5040a5e8a83cc63d0d6e5e82836c63705b93d5e35097b29cbf178472f4e6d8bf61b6a72fd4d7089a0fe42524e45846246ca70dc2bf05e6040ca824e098ad64e9c9b14dfd87920e5a6dac5b70c6e1834ab68db5254536de01c8033089936d6a4e978e9a1f12bc9e74d0b84764432684c2090f6e1eb417d4cf387e61282643c02302f5116e2038649267e116a626c60f0d62173a622c4af187729848954c03a7860512400d73310012ff62578525162a041a5fdc6bb095e13e4277859d17e704e4b2d4ba58a722ada59fd13f0e624f8c1884b39904a4a1c95c4b15881a14fa575c15302812b6e20084a0956f18949b24ab3881a14f48874aa78d424c3a530c6bb079e5514a6384f894a305d49169540943b16ac2ca4a198d660ce49ed4a1789265cc2506d323262926c629e8444935712acc1048f5810a5922265c7f50fba1a8426598010d81238e1b38633047a51fa45ac09302f51cee35084ab09fe1cec93e48b3a6fa17ac88748b1a292029c29f48af8a724eaa448c5ed04f9161e30685869097184c13d47f9a8e21b6a3dfc3a7072d1e96b8297070a3919fe88d91712a5d192e309827c8a4716a49f743318c561662190d2f30dad0b7627f84ab0ffe1fd426d933f22ad0906c1d807882cf038c065401b85ba006c0b382410c960cec3df801b060a090432582dd02ce0c840ba867e8643059c00d82dd0482192c43a833b10320c141908523048a0cc41998349056e0b1c09697630a121a846018bf30d9a5b048ed84ab09fe21dc6d7884a8643006c120864b05ba059c19d83210f4a1efe39198dc8f4b187419d8305048a578c3d2867f02ea32248e78419245a4b0caf9467f867619fa3d2c87510320cec122861d2bc61ac433f817519121a4491685cf0f7d19fe1bd906714a25d0a325c2410e3e006c190853f1c3661da183c30717a109060b382dd048a006c350864b0c3a0cecaf183050482142429187f911c6) (ReplayFast.packedGroup 6 0x633c00d4b8f971e63229a6c6310c662d822c0d8c1186d09e6309977b0d0e18dc049833712a61a6c342827926b20784bab934d0b01494635993d31546494443c87ad0fea1acc551835d12a61a6c34486852e2626943618ce909f64c542d28ce52546081417f813109e6548a9e9c9530d361804c69835727a5634e29389530c021a6c34498d32a22451c3188a8ab1a7254c5c79250b19f625cc675451a47651449d358d18a5a2772c67d8c112a61acc34d868706ae2694b4487030a062a8443c8877154629b43fa8731262a4e849a58a9f14fe28e431b9702a4db0f2493658cb90ca446cc64c3570e054fa61ad93e8a4930cdcbbd81752491631629f90dab10f180436e47e38fc65cc2a16c4fd285961e61ab91ff13b12e3e5c78876814f029c50b57bba28a2ecc0db92c4ae8b1ad435988b0ae5321ec9f550a1a1424052b8ad14503664b145d948018d121a14ba284ee86030c041da97ba89bf200426f563d8e56219488d972eab2b0d44b8a551d8c4a1c12a67c4830dba219c8b154318e4a1c3a9b5c72523114206b1e92f699b721bc399916e98631acc3448bb38a7e451a5c7c731256d2a761e5956c92a7254c35a869b0d0a2ecc5c7835326d6338454e8c31057a5ef468487ab10aa336c17d90810d852a7635a8bb30d36254c5c7941716464dac670935d06e22a7450197eb0f861cc436b853319a1505ec65934aa6d72ecc35a8b8f06a6254c34d86fb318218cc618988b29e22c8a997c3572b294c963fc801aa56705d4bbd52458bf61b7268fc40d0a492fce9f9954517e63112114c63f045133e6a4e81f32e5109fe195827e99bf21c43e497ea99770f2427c4755a5661d525d9cbb30035316696189d698ab50c48ff4c3d8a12433260bc54b182d30ce992884e8ff314ac89783570ff12ecec3a869b248a254a512c5fb0b5655622cbc5fb0b2e1ff436d49538d6a1acc66f801b12a6337c281951d10ba2894a0b49538d6a1acc5d98d1f19be006c4a989510d0a30f455f85450a9233e465d914925ce1904b03912b0e4a311c6194837906e0a6494e48b1a29214fc4588a16988f5c5c29f4c3d8d6a1acc5d98d1f19be1a14677837118652ece35a86b319be006c5d9870110f21fd4a8e4a258a5a2892619d2c318a53096a2b923a978b1a24342851d0bd61c5a53ac47f080e4cba4eccc471866621c4ec8c591866140c5e289b114ea305e1ae936a93b32f14c3c8c571866309461e84ab188e13f4c62871918aa276460b85290aca533c40a49d99362311cc3c8c57184a142461e8c3309fa14f44ec81c90a5a4002c62cc25187a30cc62384fd178a630a612cc250d722f14c3c8c571362311c5599581182e127c62a848524553096c3c8c5725ce311c619850313621c6462a8bc51566305c0e48485200660d47fe4bc5b0f2315c61989b114ea2f14c628c590e32311c62a85490a8a140c6128c3d0826443c5598527182e1214c36c56930da2052c62c9b114ea152c6234bc5988e26c453a85490a8a152c6128bc51879630e2849100b17f14ac353850326a562ee1b99640b173190423858b581164bf2c59c3f507a946062a29180a2df15248b758b1839262ae2a49006a4530a8491458a38a8a255ac4bc35d312b4474381587f81de0ad2b1ed1e32f3d341e2a9921c96d71004b1e49b1988e0a6e4d8987f053630f42808b6b18b2150c61985090a5243f48808c4f8dd242d25b5cb6b184a313c31d987f0e321c54c3f8c4f0e320a6c61e850116d63094842850903564012627c9b130fe0a6c61e8c55189e205461984ab09fa14a4a674c4f936231542428b6b184a106cc3f829b187a104c61984fd0a52158c2a18c590c82341c62786150d625d34238945d07f21004982588d854648a294dc47f0a824a6a5b5c9b1080e11fc14d8c3d0a8261fc5b58527186613f49978563189e205430a86b12ed52dae4d8829b187a30cc23f854108a2106c27e852921fa43d42859794936361fc14d8c3d182e14046198509136230942a0853d310e43f24d8cc1713622dac62a829b187a446cc448c59186661fc897885f0f9214f4c509272b113150c91d4b6b986626c488d829b0a12622462c870116d5622614d8c3d09fa61fc38c98b328aa124480256e586b65b924d8cc17186626c4c43c52d13b126c614d8c3d186613f425588110fe21a84262839930fe186c14d8c3d0ad2159423e8541184a104c4d85883890617ec2b188670db561e6c3c8c46b0d71cc49b1429bb0d630ccc3f8c47053631641ab91db310361b443c429b8d72560414d587f988e315cc3ccc3330ef4b8cc3ac86b30db1fd489755ed86d61b52a67c6a10fba1fd426293a70d820e64af68c4e978b4b9c62c484590ca446c380429ba99e3154623829b182e17f435c9607184a120c5b5979f108a1ccc459852718662bfe281856885370a6c2fd8ab318ad0a6e6238ab318ae2dac35c9607184a120cc35987510da21ac40687a10c9a192414d85a50b622bfc5e28c33283e2762a67d86b0692533cc368c16b0eb1b74619586d98aa311c0608ab30e49533e5b58c55054217f46238485299d61aec358c550c522daac35cb6b0c6618d462c8c250d725904ac08c4718ae44ac0db92c5182e4e8443587f5225e30cac34c6730cee183c38f5859844a615e0ec820cb0970f3cba644618fce1182c1dc07d01795ab613496acb067)) (q (ReplayFast.packedGroup 6 0x10a4359801b121a0c0c2498cc7078e10a43598505159a006c2a4847d25de0a3c2b196bb10290c3e0ea824c860710a43598505121a2b34181839925de006c56385f30c220a3c34d84450892149c9af86c110ba1ccc2b28549258a331a181c28f12a61a6c00d830f0c020c0c36e430fa5de006c5638505051e10a44a986b50d661a6c18c8b4f29ea0c3a18ccacd046e091462f8bbf14620d9429681650632204c8c085651a0a15244588cc6863344fc3f983190d021312563c68708521acc48691a70c6e34945df8d19051e254c50bd28d10b620acb75490d92a60a3c95b959510d5141600d92ef0a0a254c30086dd051e1a6caab47f78bda184404380a92d8d14163598429051e4b0ca998c5f10be05d43e4977b177e606c5a7445f84ba55ba173c50525110a3e4a985b108520b9c147845f193616a46918ceb0b4a4dbc68193f3121a3312173c45f12a60a3c30085a908521acc1738c9719ce14d468992ef0dba4a4c4368cff0fc25cc494b8cc084ff09fc9ae42e78d661fdc38f828f08be16042148cd90a5e1ad434286370b4a1674abe89530d6614fc86d857d20360b9c85d49698cde19c407984a08fef1ad434286370b4a1674abe845f0b02254c14786b30a6a5514359871e89b704e4279445f881a1a2429289530b6210a42d4845f1a46339c14786010b4a344c977852b0dba21bc39985650ad211f426d81750f334b0c4ec44db8c221a1c5638549198218ecb46867288bf254c14786010b62169421486b30d121a1422f859d0c7e18dc6628ceb1a3e345c38d92ef0a561b7443787330ad2159422b84530a923fdc75c81a91595117e4a985b10852117c51789530b6210a4675828f0a72180434d86db10d61fd48978d1688bf1acc2d286370d0a4a8c20686110b366164c07428f88521acc676801b051e0f1e2968a30851f1acc38f84290d66254c2d88d270b4a1a241478cc7247a2eca147c4290d6633b4977801b0d6a1a144a98a172afa0ed42d88d270b4a16a469292a30c6e136c1e683c7051e19bc308932919390a3e22884290d6633b4977801b12ce25a44a986b50d121a1c22f80f3051e12842a491a7081a149456681d922f1117e67686710c261844afe8b4f23623274acb8513073e39748258253202d0a3e23e8451040a259c4b4829701e612848d3823703b249445df8acd0c6a02ec22f8799051d136e1da86850c6e10a43598ced12a61a6c68284ab0a82136c3fb87ff0fb6160440a88530c2247da3fbc4ff0fed285e2d485b11a4e349431b97ae923306a4b3d490d8a6a254c300936310da1f84b98801a8e0f4b0c60e45818b02254c383890d18225bc45ba490d92a61c1c485c01b101361d4c4347f9a7a621aa383c5810d6631dc9618c1a8b6b16d49ba938f019e3a6a2dad003284e3afa2c1c7db10a61b122c0c6b30b0231dc3428429193a18f400d8737150e160c344853f228e62c463445838d66160463b89eb0035160621486850b02160c31e97f50852160c29389530d361c1c2da8bc48e0f14ac00d4583b05231e22c0c58108521c1c485890d12a61a6c5be97191936505c31b858316211606214870726ba2c442c089ed08521c1c63c8cdf282108a6344868504511c1e4a987072fce4d8a383c6850c7a5fd44a9869b054a16d64828b752e32505c63a8b050b070cdc309827f2ef50f3e31f83cf188a06cc23d4581921a242c9258a8888531c1c2c084290a96006a214c42906ae16d2214c4290b061acc2c087070d121fe48609459155d1fe62c186b308521c1c2c09513003516d62c184290b021c1c4a986b3158a4cf4a7b4429885216043838547003510a635986892bda10a42c185b502ea1fe46418c69183643041a8933d19291fe6af686fb0d661c7c3fc83570b021a2497789530d66202448c8d01267a5a1248cc5810d124bbc3598a172f7630f23fcc1750d66633a2dad1450a4a103463445b38a4a2c5428f45838d364c942c044298b021c1c4a9869b0c060e7c48c872b10da208494485830b6616d401787f908512466af698c106ae254c301856b0d661a2cb448917123230a465889b5239e0cdc5c38405224e2c6ab44c41b18615a166808cc321823482af6c58128b21c1aaa2c41b073e6312860d3f32a8a430462254f7a9ee16a48ff88792b2b1fd4a99d28d003553de55594598a86006a99ec9530b521a6c344868526794dbe27f9292a6730d4436a5293873e1cac99c936e90135a149d345d58b5254ca2aad4f70a0b4a4c39544298e56219488d886b0fea1eb443687e10a6a0d5c36291db2eb614142ea8631084a10a42aa80dd10114f46c608c2ea4db16c4be445818b021acc66b8b8d0b9a1a6c5c745818e0e254c34d86890a96151c2a185810c0251649369147228a149c0b1817526c6219488d870127a151665458a4d15321c048a488770a4e61aa2c0c7070a8e152c3598689154632948a281750b014f46aca8b62a67b51648ff83b510f213bc3fa933ca4db2dfc5c7c6332bd91c1e4a98b8f0d361c1c97789a4a4a310348bc9128942f1034894817302de184435a86b30d121a1c342971509265a6c31d9579142e13e49e8804324d91c1ec60925112a61acc34d8685186e0d5c381968910f233a43fa86c3262a169467292a3040a05d45ca977b0e0e2c9a4f5c52d0a5227aac67d8c11851548ec608c5aa7a71fd4b895251a4a2) (q (ReplayFast.packedGroup 6 0x149cb038c270a8230fcb038c27189244bc2818cef10ba2acc3998c1908fe15a2384d27b18920a944d888ff11f64a240c686850d1a1ae461f85010a82497461387090e4a49cc20991450a7a1b942938c35183217d42558aa728fa31441cc858f2e9a0e5c0ea9178a51349ec34784af2c0e30fc6138541189149ee0ba9755314d49b662e8acb12ca258c925525d8e261c5434785eb0c8214945498175184d3d6e26884d51eb549460249662a3ef08243168827227e4ac26dbc5f30bce36da8e2c61d0df1470639190f8a30314a4bd45157881a14f429050c188a2150423f849f21dd41b692697250529412e89485eb26f9411e35c84af297a13e40da94c6a07f127c23f922aa03756fc248501786a254527fbd1bf09e131a63198c689cbb187419d824528721be2692c64108f533fe3ee9854909f47fc414884e898f16dc2634ce5826649ea663c0a70bde1064c044cc1b022149265fc0a7095e1ae4c094ca590f21c0264ec415018e11ea64bc5750ae6171264ac6a52dd131a636a91db0cfa51da62fc34f2701315e11781fc988b0c147e04c3da6ae4f22618c1c91e492f1605382f305de08b49c3483384720a64419462d8c5a47025a7c417072d2c6e09695b328652c5638f8fea92a70a84b0b8870922f14ec30393c492174214320831f0e29217e19b977b057e4f7caea930c8fc720349f2427f866e09fa3ccc40d0a7a59aa359c4952b4918160538069006e00d403397368b430afc4da83390a7d138627085088b1b4b0c5374583814e0bb4b5a82f284ff029c15f983f04fd16061518a3289bb0a8414c8a40878f1ba47d8436586ca4b0cc1289d886cb006c897885f0f920b9ec5082a4851f40fc374905a845316dc2d0858d0b3d029e30282e7045213fc2558365051e254c35a86b30d361a142c084dd014e0f1a26ec58105ce08a427f84ab06ca254c359869b18620f1e00d83c70b0613722c0c2e7258608a427f84ab06ca0a3c4a986b50d661a2434386850f3216041cf947d0a52006a3ccc63d0036029c48b87170e1e497496b460585ce254c48582e7045213fc1b289530d661a6c34287e30c0a006c2a08799158a41b440a83650d660b9c00d8229130629d629693488f3308a4173801b14ea20543cc4a7589561ffc26e479985ce006c11484cd0a12150434d895309fe1f8c1b28689253615943cc852722be48440e48a1782663caa302c2e700361a6c4a982e7045213fc2288365051e1acc34285412a562b24302863d05ba205451687db8a5a46023ccc6b30b0232521b2c28f0d16629c1b246059a421f8c6614365851e1814320836504520b9c4a986b309fe133400d85090e4a534c50b460586ca0a3c359868528610d96147868505ce08a427f89530d661a6c34486390e2e006cbdd8a170a821f8c3ed8a7505ce1e6414786390d0e1a141b285a30c0a16023edc3b50fb5285e9618917901230a23edc4ff238a1f6c429912e84530b9c4a9801b101208a2302c1d9234d16d6392934e84530b9c961822888531024bc44229851e1acc342822908520dc46774429962a0a3c114895305ce10a400d82790d661a2434386851202315cc68863d054a2fcc9a7834918521c94897885b10be1f843e497a90b0254f48d3816f02e661748b68243160508a64a982e70852006c13c8b15051e1acc5a78229158e155e31c837326f909e62d48a1684530a3c4a986b30d0e08a42ab8279197e180c302863d18d25c0c58d455784520b9c977801b162a10a414789530d6a1acc34385b50c7a48cc9be872503922ff41958177234e20044f5853f0b0255f42ab45b5958a02ec2a485b484532c5435982292e8a348213cc2e700362c5421486b3122e32fc54a8cc3225e216c42f88210f9260e414b829916365dec0bb8278969f0b9c977842912a617e42d8984f274d2c5658a8b4e970f18d405d85492d892d3e35982e7119610a4147801b25de1424897835310be1f245a78b8706e25fac5574b87a6ba411c14c8b32969f10a4173801b225e217c3e4835325e910a62148b1592a6242c173442988520b9c14786b30d362e845dd92c30c722dbc97798852e7a619a563d2c318b5232e9618c4088531acc32282e70e4a0a3c060801a878f2a541e38a90814f4624053872485cf232c173895308520a3c3428ac7186a18e438b834930052b1e465869b141b0d2cbde87c3070124be43887c93135243639280c091971acc2148c372d7e2e52458d17f24bd1f8e1db862d0ba910a635987e30d0a0a3c1738ce919ae24bc49697b31546072431c8a0912a61a2434387170ff2469c214853f0b02451c29898ab19491fe619586788fc7254c3f18353300509fe13f977a8fc70a3c4a988cb11925ecc95b8cdf14990b9e35989530b6217e434d87e305ce2e523f1c9530d361fe495b471ba696484c8b6442999ca28349ed42e7aa5a5d82147c2e708521acc676828f12a61a6ca3c92b68a0b189c93643658c6e55b2181c603251214a43f142e78d6610a44868a3125de006c17386b30e36254c214890d1a4e17e42828acd051e14b41818d0506ca331cb7984833085158e399856886cb1ad45fd85bf22064e3c80643038a5a455c9c2918085cf0a3c4a9836505ce0c0a1e3c52b2ce90c0e21483030b02325c4a9836530525a449b143658d6610a434d8953051e0c0c64e94f925110c66a7a92888607) (ReplayFast.packedGroup 6 0x316c624811725c630d208bc86522361c045b640b9816e317462485430a96151c05c8a76818b0824380836b10f621e441587ad06020cc205ccc3f095e309c209912b079e276461a8ab31832276c8a4852711fa23e43508503154e3144358861516da08243808c3310f621e443e85ad0b5e20ac26595b50e660cc408c84ad0ad258fc243965e816f0bdc167837111f623fc0628c271892150461f84af0d7209e462d8ab313b6306424f853108fe02dc2f584172466331c18287df211502de1b88c3f156630644ed86b9095e23fc47e88fb11f22db40c691291c0606ac0b78173036e06d48238c351d2a13cc7949645016e02e4afc8fed1db20e7c1cd839d0236045c08c884318a22f1c3af87630d62185424493bb0e52490434c82d3079a081c7d2427985ee0b3c1b880c5184e31242a08c3f16da09e49a7923313b217ac1049129035606dc7d68e9d0422115ca5a8ffe84f31b4439240c585ee0b3c1b883c5187e104c32088ff11f62db41b2847108f632740db80c503964514842939d0af212a43478c3504f227642ce85a32346076421c960a84f3312427e8641082611ec06284710a4e3124392827928fa14f4628839923464c121b2c2f7059e0dc4624849509ba0bdc167837118920d9442a912f18690d962c882f7059e0dc43f98c350a4e0bdc1678371078a30fc4ed8f5706ca046c5e344dd86e231241e28c3f0826451cb3589db186a14b427e84e1200112561da8371078a19045b6834913b2462c31782090b32209c41787310e6a1ec494c918716022f1c9bb8c51092a4e74b8281b707aa0fccabc44958a4e4d8c62d853d186a2a9c60c43c5882619041b88b6d095e49f489486b922920f144ec81b7036a149c1da862f041255e4279859908fa13ec416856318910b3e17b82cf06e50f16823912a859f0bdc1678641078a228444f84dd092a2ad226ec4130bc61a4cb878524892b228444f87f9082619042fa88a1113e12545568a53154213f4384861d0392142415784dd1f6d1c2655085f715921b742c48870892b104c32092e72292554489543c5a61e151432083c5092a0c7c0bb81790392206c919870890370f143924709973e340449d893d1422215c29991ed0a7e4ff4b818b30892b104c320912b0a4a14845cf8d010d26149c9fe8b3123f614fa1e2c41303920f1489590850a4224ec49e86e92ed90f162098641063e59fc24a83c51256332c494870922910f1618f967f0656104c32093790a06206c8a490470dca01241e285f52e1e241c6bc481b8a1224ec49e90010e131b9492a4495a69e463c9198cfb19ee2e7c665881b19010b3e17b8709059e12542a4930e892b1c24450889f15922ad40e48981092a12bc35c8ab3150a127c298847f1ff6135c4d8c31f1fa9135ebb6922d0dda3302167c2f70e1226c4450889f09ae48b45ef8c31095e041ca9e8cbf1982149c5428a630d36181c15c86db10d61e84167898102362a825efca530d1e1ae438586b70a4a2ab4561910704120edc8199397210d135e529889f11421b2c18f832902ee05e45ef9211155a1a74a0b8a4109ae382438586b720e62b0c9cb920e89af298c1828da71e7a134c26b984c9c1347b40538699096a551c0144bdf914205e444f817723da0ca435c94ed014e0c7c36883050e4a41ca4d8c2f70e12153c36889b117be1ae489485eb28612f7e384854f0a9233c24d8c31f262226c45cf80bb17bd26c6194831f0da21c944d84bdf9d1e5dd475549b18d7248cc2f494ed014e6372384c9f915260d243848cc313622f7c354980d194526c61a4870919862a4c5c28cb5014e244c48a85450a664ff46578b190d7232fc19b970c8e13244c48a8a93196a151465786b90e12029c19c970d197d1c265ef82b917be3cb465142f78e1226c417b9853116659047048e1d0a922e147518cc30dd207241ac8fd29d470bdc36898cc9d43157c7f14e1d85ee412c529964106a6294c5499311054a387422c845703923f847f183f3296a52cc1e98fb3004e0a1c1078fa89c3b07247484e09956a0bdc8259641262232d45d480bb03920d6474842f785ee1254704854f19e1382617b8c31956a12562a4854115590bde98782f71526151465742f7a61e0a94320960708261a3c2928c31155a3a8470e82f909ae0bdc24a8e09264255e2704d6070d1e104c29286410d0a49cc1528e09264211ea704c52723160fcc253853d08722b2434e956b0d96382455e4495955a140420980710a163ccc24a80e701e651748d28a531d460a2480f4f33882655e423880e3234a3eaa70ec641261e49ccb03868f082614946188aad0a0226041528ac324223ccc038806f0a16171c7aa85a9157a47445208e1d2af2038c7954e1d892a5a9c70e8a849e673a8498796070d1e104c2928c31155a14041528ac3242214245299321041239f479982890fae3ce2750d30f2c0e1a3c209852518622ab428092111d4214247a34ea1a61e581c34784130a4a30c455684d90c822ab428082a51586581c34784130a4a49cc2938a530c5e08242cc882d0e6615a423e95790cca4c842858fe498634844152854506aa30c40ce8ea0a4bb1ba43924ea199f62e7c1048ea1042201bc9ca93211d213a867d486651d4126c63848a77136230fc2a28c4893631c2453b9641184e15246244709a4f630d493d8c4925121c2438b85eb0a3a)))) (q (q (ReplayFast.packedGroup 6 0x80438f4bb581c65a024aec0350af215dc04581030051236e18f834284032574100891511b636aa571d7cb1855236e19c8374840315cc43a89150af208046c388db30022ed40f18ae292bb24546d448db91b60dd448a8daa91b7562c2ba85790426236c6cc831f1b2d236e48a857511b608244ae8bbd06f636aa5a6d7cb13bd24f649e8d74922b2454a3395a094ef15cc2bb958492c705748de493d9ac6164c6bf49159866245416c9590922b30cc5e98bdf127a15cc48a8c3319c234344b185031a92130cafd8dfe92c7140c6ef49158aea2d34628896318662454a308a7718aa164ca648c30922b2d34628896318662454a2685e90bc615d4118867118ce31542c983050e3e0ce4be589d898cf01dc61985750aee571453b83d505b64614ad34c518aea15e4aba4a77ab8a2d342ba8a771863339c6288ddf0a06344a53bc5a91699287e53b8a0b146214ac50f4a7794ee336429c8d1894ef14cc2968cec927b24f46188a7698ab376c2be8d8e927b24f45a64c518afa36442608d40986751542488d6e927b15cc2ba893d19c130c60b08915289a17a42f195cb0ce12d365a68bdf82c20c2403b8512969b2f7ca268dd5289a089c6ce8de31c0a15d45e98d4b09822d345cb4bdfa89a4e1c6bf495faf9630e246dc95f0412236a48ac5790ae6245411681fd10ea564416c87211bad2f4e16d959a922b1c8ca2685731c1e37946c9857d122a34725dec16d02e247b25a6c20919cd2b2e1aa8a56866b17c434a85790aee236446d834b16e2479c19a47078e0e31e2561c403155920ce11a8832955b08cc64b4aa79a5a370c20f8dc894ef568c6a64a619a5235941298d6094a707f416c827c948301a403282ac94231ed41dc4965886e0eb24b1cd830afa366a4a4c52b0a5e31e24a3c151038924f62d48ce69277485495b492b9bce376c20f8d30923f1a3434986950d0e06bc0d592de8b8715cc2ba807100de170a48ac5730aea346a323c6471b49244e11581fc920f35fcaf58d6491ff17bc2b985e30aee0fe422583b091fb114406748f9821257c2450d375113f0ffc25245b98b72450a419c401192d209e2f385ed0ce1206e00d8cd88fbf3dbc0c08e388e131c24770479387fe49e23c5cfa31c72094c7df4709830638e22d7c6092c0516b63c587928b43602c19745918036247a27bc3e9260d138614c82a311a90ff61fe961c89bb3f9c3748fd289af43d4760845521d1132e75e845921c512ee34e8a24895b43e487584551d85125602f80630a21121e35c84af05890f362098d24878b1904204847a873b017c0318512873718ec02480430812491a1b2c6310dfd0cc631e86b72fe90c061fa83ff08e10bde31d953885a717ec34e94792c0509e6b8291792e11081e15091532f3d045e1fa949b09ce00941e840b986ae461a05bc0b70172045c103827905a634042a18d1485a70b4c180817505ed0c061808543127624f4bb64301928e2524bb642d38d9a0cec19c82f702ea0b4c2a1854d14362cec5ff8cd5196a1abc08d84ab228a1a243478693055e36c4a398d432a410b4e5988859173d09e61038d271a0609e456585451a2d09e64b28963145e05d4925976d069233ac19d8339177a2d3460582990d5e5beca0e4207840e25944b18d2704f205d425c953d0b420b4a13cc279014e0b4e3cf8cea84f30b4c565896312ca12bc68b8549198a44ac0bb817923da09e434c42d38d76348c3428acb1a2e1524662912b2292149c29e8ceb19360b4c5538d1c85a733ac9778d170c2a5d34169847d30d90b4e67592ef1a4611cc3329321177a01bc9ba820904223eaa103c2070826473c987854b15424bbcc4e88790e02294a103c6cd040e0b4c2a3930e85a7473c20281752a7a12e425784cd1226330c48a8c672eda135c528833b0d760d241698b19197a182c4194207840e2ad42a38a92840f152c2a98cb4822f02e405b8117040e0c02162c045009213e2103c4af040e0cc455a8547152644ac1628a6115850b161038331156a151c54991490a4e1a741b28a63058a21dc398930b26c6290442f8abc86cb15b436593ab057221ac25d8aa0858b0d5c8ff4279858a45cc13c4331840e152c9874301816e045c10382f785ee2ab42a58cf085ef150c2a88ab4859f1a9cc4f42798d225d1a103ca2f19d61a9cc068aca822f02e405b818d022e49b41a4820718160ae45178ceb0d52506cc0e98ac840f05d45de977b169a28bc90b853919d5045e05c80b7022e05d465e82cf10ee1cc41038947129209e2103c1750a8e081c48a891304f348b413c42cf859e150c2a3870105a72e7c8958b84859f1c045d4427982ea09e41038cb50a9a33c425c8d0f0a4e504a103c175273a149c10342798a86151c9718ccb2256328a08cd309017d045e0ba81170232147c2928527081a0b3c13c89150a8e2522167c5271212181c49486a709ed09e6bb6922f069247fc43b87310dae4834354860727720cdc5e94119822e1644257864304f20b3c08c86a71946153466542cf927a153448a4279927615344894119895e1a4c08b862b2ce61fe41a486d50bee181c2fa840d18ce1534640411782ea4e7429381170a8604641a491ff10ee1cc4103c6d7241a4f1c35386092ef62c9208cc175228a53f44a39672822f05d48a2939d0a4e44ac49d893d199659cc353834918a902e605b8c5d0172) (q (ReplayFast.packedGroup 6 0x15f486c431990461bac37089d10d62275c34289d50a120c642d485b113b2276c9f986370b7214f44b448238d6216944e889d70632006a301c60310450c6618c853d1399241e68f853e91f309a41a347efacb2210a3bec5750aee5a0a335c4010cd50ec61c583b8843f0854110821f0762367a247c5730aea2b7a1d8c5f10ae6178c2bc8d8514a65642072c0e52c250eb611a8266844b19b439240e1b182274a05ac0b5145203820e8c0fb27dd03861d680b50ae615dc69a964f2b5e35fc6338d61043e00bc02180390aea15e46bb83ed01c25b5c6bc82251aca241c6b480df07621df4b588d4f020247b40418a612aea358c61581d08763037c4ae8d5b0e8e1fbc1d8848f1af50ec62b985772ba20ec4694841b00fe57fa247d6d71af21584247841b084258c4694422581c257346b440e19afe35dc1f68d3f01c234a406e8b49044a05346b498211af108966338d61044a358c01f8d7f043e00bc01c85730aee1ce43a288f91ab62594b2148f9844a358c072804311f2353c17c96131ae12d260708d7f18ce17a42f885730bc615d4483867314c209ec5a185a91691259620d83b081c334fc070814d195103866bb896501be359402185770af200e4041802901c21a4c34a95c9019233dc08996ad1add33de2f485ef0aea04ecbf14965ac6235fc6338d61043e00bc6bb83ed12ca1cf43f7841b087e5b5c6bd8d3f07da15cc2ba8d790ac212fcaf4848e92cb15cc020896499535b5c6bc4c679ad2564416c8d6e94ef08d48d943ad816a15d41d68451237e56841fc8c6694535374ad048ffb18226da1d6c8ff016a33dc1d6857312cb55f46ba43ad816a15cc2bb8ca907f203c44b283ad083628a4698948d031a29da514c5730aee0fe41d68575237e124c20d896501e229dc0c6948d0b7e28a46994ca98ae615dc05a964f016617a42f78ca908ea37b42b985751a2d33de47f80b3016a17a42f785730aea0ed467b8d0d2b5e11d46fa8d1793ee16a44fa4d1389b2521a686c577305529de53b81c68cd715cc2ba866b25a533de1da88ff016617a42f7847d08ea33dc05a83b50ae615dcb27857513ee15cc4fa85e90bc635fc49e85a713f208943394cf7816a23fc2f783b50bd202cc23e84752b165b5c346869309de331467d89f0996b180435292028c8f383c3238df89957017c0e74ca98bd217bc2ba8477237d29de03a95a091ff23fcac549658ae615dc1fc896491ff32d447f8693016a17bc67b851c91ff02d453b88ff2b4129de05980b50bd217bc2ba8a7708ee46fc6548c6798ce37cc22a8dea995302d4b6b8575237e1a4c34684ef198a33ec2b98cab195a32a42d480b52dae15cc53b85772c9e382c6fa855f1c0933ee6ac8cfb09a2134c6aa4cfb9bd213646ab4cc582a24ffa65accb5016602d434685e90bde1a4c2ba8d7d1a7e331423b8d77237e115c6ba96d71af2571c27784d1195133de2b98577010a10fc9c8964a998b15cc2bb83f914ee0eb46bd8437030634a265ac0b50206568403a81289937069c0e34c6788ae11646f3409fa916027a0b5ceb702d5314621d853e9867056cb144c31af9e4662615c2cb23092b7e33385be928f10ecb5b40b5816a351c4a38d731597055cb54495d80862572525c68d0d261a543438a4a928f35cc5658ddd1bc202d46a3868d0bd217bc34985750aee055c0e481cf031a01c4071958d1a7211dc6af845707a6251c6ed84f91aa613646544acb9bba378405a8d470d1a1a4c34a86870abe377c525d5f91981251e6ee8de1016a351c01a85e90bde011447c81a71a7211dc22b8a8e923f06b4b1d48fda5de141a3c1c1ab039102d605a8dac8ccb03c44a345938352199205ac0b51ae50cd613d833e816b02d40788490816b02d46b941c58dd20d1205ac49115be368c6288d9b038a376414280b50b261d14032805d01d2038c6978d390f0601f404f817d1abe380c69c8ddd0bd217bc6f084770342115c52541c5822a0714032805d01d2038c48f81c8838b05746288d9b15be368c10c8593007e0cd401697cd038a357c0d781b11aa634e40a493a5277d20ce0ae97cc8f0715cc2bc824f04a6514c6c645939bba037c06c80dd1596368a19ac3db18cd02d6628875f005a366c01f83351aa6052461588330e7202d46198ddc816b1e0c6cd83351aa60524615802d007e1d7c419873901a603dc61880d30ebe1f641ff83f30802377c6ed8de32c0213542c9818d016a0efc47e8d388f07366c19a8d53029230ac016803f0ebe20cc39c80d318661e0c6ee4c3381be368c56fc9631ae51e0e3af83351066354c6cd87830fb230c41ff83f30802377c6ed8de309aa2b7c2c98009077930c619a8d530ebe03dc34686950aea1a1c6198ddf2b4e0e4c6ed9601031a30c2619c3351aa61d7c61981611086063464d48339aa615d42bb83db18ce20cc6f183e31bb60f4c1ea8469099a378469c819d1085319e2b9857518cd30ce6198de0993707346b9433599360cd46ec81532b7235ca64dc15300de0c22633d61f2bad31561189462866b0d2419a4c2b8432086c6d18c2b1bc530ce26685750aee134c26c8ddf3166376a618d1971ae530ae2b985752bca3792565cdc31a7234bc04180a8866b1a342f4871706ae0806100835304020d2419a8aca97bf0d541a58a7a922b5624ac54201840224546dd42258aea15e4112820e8403) (ReplayFast.packedGroup 6 0x12f63c6806900ce0c2c25e88c711e723ec9618928918f01ac13380690b8a427c4638c24897b01a43c68067061601ac3748513097a5cfc46488df2d9624a23c6c06900ce0c2c3c58267002201ac19d88f30e321ba42e48513041a5ed43c6973f2bd224a2479c06700ca073c19d8a4100d20c2c13386d1006600dc01c806b11e6171484f8faf1f3638ac7e282530afa34ba479d34f0f151e36b9f88c9124a237c3c688aa91331ab49f0478b91e6016c44c806700ca073c3c588d9006a00cc45f8a4105323b447148fb1030624163748fb891e7016c47988ed067a5c02479c05b11320b2c0338065039e1e2c01a803300d20c2c7698e2b1f82060c471c6e91f951e2e033806500d21e2c18581cf1fa11e2e02d931b117e019c0328033006e29040e7878a919f082431648c78b6216a44ac48c58c1e18e4338488d82fa3dca2bfc52d0afd12f60348067061600d401c84bd11e5221615d88e280b7016c1b1c35b223a1c0202dc05b11ae0d8cb80833d1146016c46b8363110a093c00680110672230c1268d0b00b6235c30786210c6218ac46388d30aea5f4a442c36300b6235c46a8625110a228c46283391119231602d88d706c6221445188d50c4a029c01a803722ca223668588c2910b0194034833d05665e9a1b1c3631192019c034806b0616144c977906a86c7230402d88d700ce0194034806b06c6228c44288c904ce23440f18035006e046c771852d119d0d8e02d88d706763504464405b918a2234634805b120a23244618363174a220a482c88d18d2241402d48c5911a31a402d88c5120b0a844824c698d361a9c3528d2512492416446805b0bf6189401980390e020dac43d8ab7101a149cba8864c918b016c322888d116e189446488a30d4e0d5cc4548b780ca00cc01b80690c3e0914447c2b304f5223645b835b111e1a7402d8625174a4d9429a888c911f1a7402d8625120a223c9b248b780b62314b1e88c891530d9c634405b9a9222a43038d3f00b6350c5c788c880b73254454841b116e016c007800d002644d245bc8b711a20d5cc0148b79a72216445b4d3986b634fc49d82991155325601a80371a72029c64a833722c9325669c803926ee22a43038c95118623dc319835b0d4a1b5264ac03926ee22a430392ad18d232544684d399a7e350c69c863306ae22a430386d49a871aa446f4d399a7e2322454cd3f1a9635346a488a906b62322454c8a9006e00e46a18601119224942c58d390b4a249c9db91fe9a87237c354933b1a8535366a58d3f1a9200dc01c88a9091222acb8083371a9a17442e58601221a23da6a6c8c9124a494c4794c69847a31a26a5cd3f10b223226a4cd3f1251351e3068d389a8700cc01c98b723b6231431897b1118d350646198a9118134fe35393249a7300dc01c974e8173082405c48a98c22184c4544d33a47634c63cd8e6c9a5f22f413388b69a5b4554b974d25806e00e430b858e9a47446c3ce488f8a76223a68ec925258623da68dc60d0b15113630d80330072113268bd11b18cd1136206853d08993436633879b274133de15f8604995344dc8a8836498cf151c1b24c2b8a8e18c4a884c258b56253a5f9c3452e012d2676d8e3302fa3da259fc197031e3cba56fce9b032639da530c2bd06aa1a7459f87c33135294e2a290c48db717ec36d457f806a00e42bf4a299dba38d47b54a258a8a400a2bfcfef0afe3b724d1c3491015259635c946492bb3da42608ec88db71504a6746c9a58624022eac8f704ce240227fc93109fe1e7a2dec07d01aa027cc1d459d8d3e175227fc6052f960afc48142b5a5de2892133c6b12ecd0906053826726ee0ad430685bd04810f3e1f8952e832b0654afa4319a87a029cb1242f580e601dc9758129014e5ce216ec01b1401031617a86c9139e27542ce89df08260b744e986890a9625c489583cf13b2029c4db868513420ae406242f585ba274c36489cf0632277417a914886331b244e7831913b627542ce869b0da213fc43b86db0e62169497c89cd10471c7c91e44ff8632276c2ce89df05ba274c36489cf249e2764bf284ff13ad1b6e34d9456863316744ef869b063227642d58c25063227642d5859d13be18944ea82dd13a61b244e7869b2292149c17a89dd0bf6289436d855f2a850c6616e89d30d92273c2ce89df13aa1a2418c854b17e625c218cc2dd13a61b244e793f30b4a16744ef869b18490b764ea85010b3a277c4ea85430d92273c34d831913b6622443c87f528a21b044eb85ab13b218fc16e43198b3a277c4ea85430d360c644ec924f10f21fd436085a913ae1ac44ee98bf13a10c662ce89df0d92273c31d80a7136e1a6c16e89d70ad60c644e842dd93aa16744ef85430d0a1ac44ee89d105ba21ac43c93430db91bae12e935a8d931b244ea859d13be151c34d89a306c91b2697789d08b3b27444ea859d30ee27722cec59d27da276a2dcd3f313b1167632286850b3a273c4e885b913ae1ac49b545b9a5de1a6c2fc85b10d92216c4069761134116764e889d50c8a1a6c977859d13ae1ac4486459d8bf216c4bc9976286331b34255831889ff13fc4ed85b105a513fe05389b70d361a14b4992b713b221ac3d687f50d861694951820501710c6627f984c85eb0c6441189d125de1b8435889d7014e1a1488185a90b6227644ed86372546167417a957d2032))) (q (ReplayFast.packedGroup 6 0x19e246fc00d1c052366006922c91af0034a3a48d5801a4b82469c00d24a9234600692de9073003441c48c9801a4422463c00d2409231600691f4918700348f841cb801a072a460c00d235100a6006802880f3003403c48bf96ee0a645834829841220a245ec63906f520a63168829250d22ee2859608916f1ec417f41f58d261a3c3448c02815b01dc21b80ad03ea0eca17ac2f500e601dc09492eb004a07dc1d748ab88364302114c6370451229e3039080914b1a9cc06403587d600d2002c21d000914162fc85049147006c9e8478d90ea1e322c8c52d0b2112f604884bc913b054464d489786ae2f7a359c4090d65225629589ea8b2f1a742cb48898d5e5f42065c0e701950ec61ee83b0910f1c6446244b1896237f2441c0a726fd2206053936685db029c17642f3814e0bca177c0a705dd2126351984c906f029caee479d8bd6397a3c6c61d22311e2e053971a8f0f18ecb4646c9814e386a2e7c60d0b9d1ad634f94fa8d5b1ad4bcc46ab8d3e5c4a2ebc3570bad19a605395308c33086c3c34605801a100c11992848bab06740a480f709b2001cae040358abe00d223acfeb2016068474e40a98c76124c308840d0a7a4524c3e8445073202d49af961b08ea462cabe86ab015255fa2ddc84525ed1646357942e8aff1c8c995457b8036248a288cffd1d3611547fa44ff8ac23ff2270d2450f36622225ec00d04925a52244d23d257a08cc249863b081211c45d383f7192d116e08491e526410bc605382f0889b4bbc54d850115310c665388a690a5e29e2173c5bb21490b360419648856700345b5400584a657fc00281e6800f1d443e880bf000e0ee2065c46901950a6e2a594452a39099e016802b1c2507fe0ad831883c7189c40687e70902116a0e6c7f50f5a4f3c17d85a520f102961868ce103c602943ce91712e425452052cce10d5a513a035c0e7294501a630f8247014a09ea033c0a705860bca02dc14b026900e62428481184500de30e827704fa07540ff4035829a134c0ce88fd251e210a019c00d008a4a42008d2b124ca4492006c06b00220034468401180661a9403580690022083402d88c3089a5ef442a86c2801b00cc0e6800d006e00e424493770bee183401a8066839b016c035834b118501ae1a981cd00b600e4006806b114e4ddc47b98030065073602d8033001a00e41a681cd26ee181415b83110f7a21c495b8d1c839b016c006826717e501ae1a9829900661824033d2152c05016e67b800c806b138446388ba8067003467b82670d9224b2006c00d00b613fa009c37124f5003600986a3001a00d4133801100d20a8446b94ad10d61fd4bef88d3041a5f14bda400d806a0a5c006826712c2019c27088bb006623ec45b89092fde4492019c013001a099c4b086a911aa00cc01b94ab109217dc303852704f636dc4844067801a0d4c46a406593b21694bda403580d2019c1858065001a0acc13387252075004e0068267006e00e447588c111d217ec31482a106a61a74b8c880b2dc6239445285a50c310036133800d11d61a740099479001a099c47586d7110e14e446f4013801a169400988e500b623b400880690b521e34473400d84ce016c033806500d201ac185800d11b2259c01a85a50026255425e92b7117e219430991712c0a240c0e6829706a624ea01ac26700b6259c354805b04ce259c01a803912621b0c38f885521063bdc39884c30dad073601980372569004e01b80391a350036034806706160b34034806b001a15ec95b88710f92004c17385c48027003495b886b0fea4c54432917100ce019400981cd2541004e31c806700d617544a288d32c0a0a6cc428511126e5674007c5011f91003601b80390afe346c2bf863900ce0044009806900d6250c00685d5041e253c00783d50a2224d428090272129003e468988511ba23da006c06700ca003c00680c9039a227409e977e8aff16442d286a90afe232435485a50afe24946a392a5124d15fe977955725c50b3613380370072235c16689510c1a351c2c5895b0b4a4a92166c2670d4601a4033830b11ae12f445e82cd0afe2404b0287b70fea099c98a895b2f82175635b801100d20834951457f84ce235c25e88bd0c2600cc01b8039048a09ec2bf86692b3a4a7a2bfc26711ae0044034820d201e4d3c4ad42cd8c26099c46b8067006600dc1668901048a09ec8de8f9a859b0aecb0295ad059912f601b824f0532078c5209012889b016c46c85a50b525ed44694267889a099c03380692e020c2c8394267889a1e2c13386d100ce0194019803700d201ac38c97010b920acc1858277097a34bc45188bb054216c481c44bd889a01a43c5871900ca0accb8084e100ce0c2c81a444d8f16099c033806500d612f419e81cf089a175438c86e90a2616445208035110215fc46488ab069a0a6441b81632eb92206034806b0b92220c44a8881112e16c414c8fbc889b019c03284bd039e0cf452083390066230c4538889053238a404e844d11e123761a58d08918f138415088a28f1b0834bda45d5897a0ce43c586050d2248e447980c10b2112f63c58267002201a4035820d097a1adcbda95810b9112f63c6806900ce0c2c3c582670da201ac2e284bd0c1e1c6431c8671052e24a446385d511ba27642d492a4925301ac13380690b8a234446985a9213d231e1a5929d2561) (q (ReplayFast.packedGroup 6 0xe9e96189ee85af019416b92c3140d0b5e03286912b025f2a149c6cf047a18a4418979e83c30a4c03292c303c2281cbd589910d6a07e4501429385ae1a2c30786f30e325f2c032c2bf00ca27742d389db0d220a4c26389df0e320e9a149c2bf00ca27742d389db0c1e27546a4868b05ae1bcc38c89df0526165c43c44c7857e01944ee85a713b627546a486970d220adc149887b10f220ac3d687f505fa0bec0988205106a13ec28089d309ea0ed426389d70d3e4c54361954113b1131e30784c723ae27642d28840906b1b14363869f0b4a475c4eb45a7857e27542d389cd090a17f44e8912f10b62034bcf89a08b4f0afc4ea806513ba352429e94a913160a8c1bf87c50b2f1fd489789d0874f35544ea40658d2e0afc1608d4900ca277c14988770e6221e43fa82c30b4e1b649b1898b13ae4ef42d2869d0d850a4ec5b89a080cb0afc4ea8293139e268403289db0bf6120cbcf883d0e6249144e840658b2e268415f869705860b044ea8d570b4e1c344458d490d2a0adc34e8065106a21ac4c592f926c6184c4e689d711864ddc2fa83a71a99355e15f89d50d22355691c80c113b50a4e34b82bf05860b042d38641111623ac6a48695056e0a4c4ed869d106a262c30989a10bea091c014806510d64bdc9b189cd30c6275a032c7ad0fea0bec36182050412019241ad41713410a4e34b82bf05860b042d386411a921a44149898b0db221b43cb89a123de20d44ec4293857e0a4c6a9c6a713a1353612388e885271a5c15f82c30582169c44588eb052626822d3c88b0a4e1e92149c2a10c5217ec32094b71cda169443693bd0f2e20ac40689d70b4e5e7c4ec847d24160a4a230c2090a9e0edc230459793420afc348888b05820b0c34b82a50e2e1e944ec86390a4e08242cb89da9a930d2c1a989a092db0fe4253435f86c20d7c4b64b4f969e00a269cd00902fe3b82698c8b918cd34be0b1939c97070a8c56b4b478a022122212c5fd101a1f8421295f30c91132635784c88567057407882b28b4f188c2d386492aaa16523d7c0a72229177638c931a88c302ec31a924d20da1ebc2ee8460801b010c00641fb83aa07ea5a2c3eb25de07425a1c25b04d611b25a0c455287e1d4c1dd4b3781da0fe4a494b2d82125c8a591c0a726e52c5e58092c31649083e011801d0499076e0ed820e879f05f476b43aba9fa070c0de80e300f1075e56e97350756075a1d9c3cf1b9a0eca58acba909022e0a585c48508fe27e250dca1b13ce12044f9403980724fe46244039807230542418c0e814b2fc459480a51871075e0eb858e95fb15242a28cb295db2a3454b8ab90a822ac2546d5930a96151c2a18a8c95bb009401382c8878f0f1c59b4a3f9a8621e24cbc5510e050f1e1e38b22924f18ecabc48b990fa1ccca374795890a51121e3c997078e2d1456e8a3f124e21dc3989488878f265c29688b9161614f43ca8349078e2d1c9b68b2d22924ccc58b4add8a5a22e4585840d1a622bf43ca8349078e2d1c8e7936d165922e62948d3115fa1e541a483c7168e4db459688b910fa1ccca378b170826473c6978a3e924f0f1cb6d8b4691730f1c5a391ff0e062d042a38bfb162d229616081fc8f2b1e5457682b9078e2d1c1ab89971e5a2c8a3cacd39057e0f1c5a383570f2a2d1419c832d106e0cba3cacb37078e2d1c45c86d11a922cb449681c916290f1e59b8add0f2a229438c8b4305420abc6a68d3115fa22e449381c9078e3ee2452cb451a622bf445c8927147e2c8c45289969a9f12bc2ff4d4d932e14b45914d4b840a5c9a45bc0d1019e007c037820c8f2b1e5457e934f1682237456e47958f2a2c5c32092e70e2a2cb41b88a3f210a242c09992111e891e5656e8795002628fa3cac353269e2d0410487951686549c596862d026622dc41747958b561e521b3c23d06ce0c526a4cd4910ee1cc49718b229a93150cc644d47814e0ce49214d438f42507a6a0c54b2015254620b89509a7f159c433920c914f1a9c4534d3995fa34c69618b2290e721cca444d2f80364bbc60b4d25840a47f2163c2c702da0cba68ec62f318d346e3ee94088baf0d5c15e85d72d9221949064d0b80ea4e0a684d1b10b0e465267bc5fd090a5bb2670c60b23b1331e6989888997f150c88d923a8b0f16dc2c34ca9846208b413b4c9b886e0eaa130c0ed04c23256b0d966498d30354af04c478056036c9204c2586ae6252601c547195110ce2f285eb0866586cb244b7b85460a645bd40c388ae030a5f9c37127252f7e20991492d4e4f8a5dec37503792e9e1f984692d392e9633e91c896d718dc30785f489331264ad24a71a2c258e2528c401094d29062fd82a1242a483250cc40b072d27ae2fd9437311126d6042817a92cf0d448ed8877227e1cc436b867d2265258624088a692b70d34bdb482986e248623cac35505421e523c9c36b10510036006879292b300345de4955801a32fa4a8c00d198d253e0069250928b00349174279801a09e23fcc00d0ff1250e0068c46927700349ea4937801a617249ac00d2ed924c600691788f4b00343d2492d801a2942494c00d1431249e00697b2924b0034bab4909801a492a481c00d23e52406006971691f70034b8748f7801a5bfa479c00d136923c6006970c91db003494048eb801a5a3a474c00d2d41239e006969691cb003493b4679801a) (ReplayFast.packedGroup 6 0x3af63548be69d77070418f81ba9d7310b433a4eb78c2262f2188c34d0621321e1e484289527007c6434a85950a11fc5494eab8c6254543de92ec9d4714fc8874e93879200a26e6c5c126ea496428941fb83f61914a0694b10a25191e0aa987a8b87115c2298e92863740247ff855d201507ee322831b24ba07ec2e186472d4a36022e1c1fb0c8a561c2e1959e83f737340af965b03f51fbe1ef87ee96830f7c5a04e5b9e12396c0be8f8c89eb13d47764e9d9f0a394c0be8f009ad335a46874dcd8636191492e8dcc9bb7006c6374dcd83f60a9cb2d4abba25244ac20c80cc88730e2c1ee83bc84db1ebcb13426789063ffa0fdc26d063637341ff95df0c8a536c26693750502144c2538155086a07ec0c682671e6107ee18d8dcd0c8a0ffc9ba84a70a26055403988a104da0a0471c8435087210249f98e0b15764f342c597e10d0a376c23385f504e207ea55dcabb201938e6990912a9c27583cb3b81c29b9b09b49ba92c91b9909b6136831a9bb712bc27c44f7831a0722133c267007a38e4770900d1f7e3fc40a488430442036c27b44e3881262e220ed53d0a7d0cd69808e0a86370c6c0aa8335252a0c6c271851e8637376c20e833503920c6c0ad965b1b99376e20e833506365b0c0e493751ffe376ca478dd92292286a6edd1491bb5103e718840f1f690c6e18d85ef221d0c6e19a8645095e1c8caa69025063622ca6d8c01b153533e64c298c112e1118629b846085370d7414d4c9ba72e384a57ec54b15f9126631d849897bf2f7c89540c381b2030a5b5c5fb2de5255604691ae889f0524227489f81d2227a3dfc3f9193512c62ba8b6a8817102c3df44298c7610a222dc1b308b507fe34781fe890f121c4aa4411882212c24eac1f919f10ad635082b4848308cc12049378d7624da478c0a711e125ee4e889d50a562772230c98312f614ac4bb441d8c8a4524b61849e866b0cd408343af81e2129219ad6c3066a4dd4a474335a2925b0c8878db10bca12bcafc8335083a1bc41d78685034e057cae184f8883b4dd4322849f25921072223c8a310350ebe32288a1066a0ebc22395f908c129c653888429d0b19143914335a21e17bc2f985e52e0a5b0c25c817302de19149ba948f2a9a1c8c6a7848711d2589c19a4e79972e150c5c54df59e1205fc7c645379bea2a1c29b8aa2875f4cac1fd83af308d39be4e696cb137139869af90071eda060471b4e5f85420a8c56c4e3592de5b2c4b84e21a00e3db40bf8ede83c30bac0f082ee9c27527410982c105d937961948376887b10f46f24a299452384c71081831d91384e0c0817f1c2538a645282029c3b3dbc7988193201537ce07393208fbf1f7c804489fab562d2a2d3cdf321bd132e078889e810b0214b3e817a895b169c26584ac9c370d141a1826f05e1385606c80df1d51383e1f18c469c173cc4805819d1d39382632095389c0b462434791469c07380c0b082ee9c070bbc98e82f29bff004c1a14dfd8bf65a1c8e44df9836e4c426fac53b0a7229fa6f9c4591d7537ae7cb8f1502fa39ba6cccf671b323b623ced4d701e21e724f3c8e905e5118680487091bd51076804841d0e12278c44a89e686d30da42304deb94363ffa6f4c977258625c21d7c4470c364cac225840b075d379e0a48f429bcb586c8cc4d399a723dba6f1c17d1ca1378630f824304f5377ea9f949d04f5130e8318eed098641326eec2692ec9376e5418a1b1bb252142114dd98e1240226ebd805068937368d08fbe881f094c7cf4095881e02520edd19503b60bc2452c2ef114a0baa6e4c31f0689370e12182789b6f23a41774a8f85de0bac34a8272950735cc5418481151d36c61fd975e9b5b0b041784dab808200f4793450f82c2143ca644d9bac36366a6d2c2430395368e13592ae84db191492e425d84ba09b42fa4d9f8bca4e7a448c5e111213676716974b1da932462d885ab1921366e20680aa9437191450d8b0b09062782138c25f04e136660be8e309b2f3cf483382f9204509ce13996668b7b1794bf9428385422c52128c251050616f26c9cffd1d2a11647f94d918bf6550ca564a839ae62a0a183c645060e120c9a84d8f87aa62e26bacd7501be036c7184d8d805a00bc0158e149b0f0ca434c4abb8b6216ac55d4d719ae23a526bec03d1af9160615085809b0b171c2df822f3081360e320847708e610441ea431b8e160c6c34c4d7d807e00ec73c4d7b807a00ec73b4123805a048a6bcc3cb2da935de02380789a27064c6894d759c5203747da4d73890a120c53e4d719e5206747fe465183fa0bc2327c22b04620bc22e5c6510b96193a6b4c2c1058623a4492839696e70a8c1508ad495a70a845694b158c8a2dcc58a8b789ac70f7c8724d6180920fc403c4d5f845a0bca6adc253078d027e04f96389ab3054cb194d57829a05247954d558af2178c34a93cb05e13536073896c967f06d49084adf871a00a2461c61d2c9209ea446c41b2c85222e4219425293d21060af883d81c6073a41ac5e30bde11223a9c4552c321d4c1d84831a056086481d4479835e55821dfc4d52c0211e41df46b585fa052c36245d5a5563b52211c423167e2b7a211ce851e3206747b6442187be114c2ea441d88461084737841d1cc1108620f842121b5108e86b8e67084643da2d3c4ad08ae114c75c44f5911a38fa263d8c1145d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x452a267c11b0e750cbe1a587b32f7a133c3d582fc84530cbc00982288b5b0d4c3c843d986a616b2114c229065e244438c801b269e0f624adc719269d25369d9867d2e75244600d8cd5185e22be5c6881b857a256a316d7b1231610a2114c32f0452004c00d83d9985e2e3446e8cd28453006c66b832f00260cbc1ec862d014e006c35b8c2f171a08a4b788cd08c5b1a7400d832f054a0d2431685cd238d18b6435886522e2073486d8bc2839b0ae40e6459584120d4c933862c87b30cbc00d8cd51992335c34e91c910da20ac406801b0b9a33542da8cd30c4616ac1ec85950c9232841da847d1c1115ee1a68a40865f0b74197881a8a776234a8d91e8865f14ec58d80a7088e0cbc19c9420865f111c58d81752ef614ec197857b115e1bfc43b8731122221645d594891719244659e9489164122be31888ae8af722bc2a6857a915f05d420685250d26438c1a488af063a19e45ee8910915f469cb4d8621196e21cc650453b865e2c6c29d84468af72534595453b82ea5dec29d857b16b114ee0ba9501115e21ec43b878f0e6226545cc86d910b214ec5bc4995967a2c244ca940096372c6c59d4b59915e21ec3c7801b21b92cee00d8d428af705d4307863b0826451434985f50af619e258dc44702ea2c6c19d824500360ccc49188d896370cbc2238b59068e2f445ee88af10f221dc3d0873116762c6c29c8d4297bb05d41cd893497a305d4a8088af175321fc3e491669733323412b8baa96b3111c19786d5115e21e443b87a10e622cec75e8b1b238e14e42e64b3b9802507c66b4b1b9d7a1b5a457d6c121d2476a36ac1752bde20622ddc6a90b750cbe223830d0daa22bc19780b721061bfc43d878f06722ea4053817528425dec645825716750cbe22386d5065e22ba3f5c0d90fd64bea197c339057e05d4bbd832f1dca0d2469648af915e33c431296d1173122be223830d115e02dc5ff8cd5283e348cc6448af888e1b54457801b2dee2c82457c1750d9a0cec122908722b62c6c1998349056e1a5c8ee914510f621e440688af095643145e88b5924522f72862c6af0236351442648af971a31bc9148ca08dab22bc22392b321ca111c45792b3218a18942fd8d430d4e1b526a1cb8d147f216459048af947e345466a8bff115e350c4354a3f888e43d46008a3f19ad43d63128ebd0bf61b5636a90e98692438a872cb3b10b22ea2871c17529fa242286fd0b91e8a134c85e45ad84ae16b44494a3f947e5cba86ecb8d18de095c59050dba5622d620f1c5fd03c5435e30892c52f1a10a2862c01b19ad3af63538ebc8d7b24c48a244458e4a58b2218c0b1233210f422184310c22022422243938d7a0e4a860c42d1e6942961ba8feaa14328a437485d4a13f007405587dea12b1a44a655087867650ea841c6252815420619d91c49eeb0d44acc8704879f3d8c1e78e2e9e330d0c1a282c103da0bc246fc6930d1a237a769ced31c5605f47af4367b16e45041b348df8d2a237c6604d5b9ab640f2720ce411dde05f47ba4d9b8bca17ac6cd419183223fa26d2cda51ec6067c78c506d8a06327a823cfb90ab63eea81cd4690c1e4a0a819cd571db520d605a83991069409e1a9834b149138a6281951e840738a41708202a047140464f4a37869628da80ac50115f13c9665485290a5e547a654c5011951129603a806d094935ce2808c2c9953140c6364a858a0614045f2430b9ae62a1213bcca904ee0b7c1854e499e4a40126add0a1202a356c724432787f25d7a089d105064e092c0898028a03f17942f58672a0334c842395013a18e15848684f25a016157c7ff4da5832606647924cf5882636947b5409f80fa027a65cc90305dd2ae65468cf51572153c65c4f619c5a06047b04fef82963c827b6c5030a0227fa21ec0ed087a5ada797c501132506467b681911e5d2c2e50d8b0a9f7b3fbc7f4435f86be3ef2808c61b29493ef67de89a0a01f1034209849ea01b14cc2968b949ffb03b4a474ff580e25eb27f9cbf109fa2fe27f8c3e321b93fbe7f2855b1fcd2a6662192c3199d16362c68a9892932524b858cec9fdb140c2808b8a97d31a9c35286a917d13f862fa961b061d3f1611398569f3313fc7cc4fbd86b60d644c24c038a52140c6014f979f2e3f627d7d2ef0a02333a7cdc53119053e567cd90089b873e548044c658826370c7b549f398ca14ec4f94995961214ec4ca4fa98e3e42f27ccd001200e157c7fd44ff9f3213fa7d2c49d093601e27d1c0752e853e7e12180289f2f3e5c7ed4f9ba00a15847ff44ff89fe400a7cacf9520153e662ad855d1ff13e5e2ad8fd69f2b156c802419b9d36066c7974f358cae3cd27c4ca9722ba29127c2ca7b1edf4b0c5524f6b8c26481a6b4c0a7095e35a27b3d8c1258633aa7acca4d258629227abc5e50bd619d27aacf8b1e0e05f472c4f47ac1e4ea2158c5470562319a263c4c713b53c5e8e592f10ce939c67cc8e7102fa3c5a72bcf051f1205f472b4b0b961627a271bcedf1c6e05f47b64ee98442087410c90109ceb39d41438ee89e7b112c32b85f49e733d64bfe8f94885f10bc79ac6610be93cce20183ff0ce53a0e74182871e693cb631d847a9bdb02d41f483dd1bd93ca62f788df22513c9e021804908e53c561ae8fe89e1318e4c424ee386e2614a768c9e30e623b0e29993aa9d83181c297847f1a7d) (ReplayFast.packedGroup 6 0x6140c58163012e451434484a90d1e1a4ca3984c91dfe0e64bd887208b77308480b8b12859f309410382290a862212158c2b1040e08a40ba82cf2a0230942a38543259a318c5c086830b750b3e2ec86d5184a151c2a192cd1702327c25882ce8bb330942068175061a150c05b85250962189434784b50f4e438c5e183490bb221cc5d0977919f91e9e96690e30d520d2455b42b1840e0d0c114871f1fbe0ac43d392cf092241ca3d3cfa90a8e150c33f8c208d0714cc7cd45658a6222e2258c5330a5a3332158c20704520d0c39090bd0a863f7cadb8c011dfe14cc08d8c2d199615ec5c5420784520ac4c0082b1040e1e7c66742078d060ac4103860f02ea12c429e8faf0a121e9c2b286e90dda2e641828e431f923ddc0be95b71de51e9e19d8565860a41aa258c68302ea0ac472e84b10ac91e2602e8caa8acb32347d785091f1e4004a1595b71cd205f478844b1840e183c341894102ea0ac420685650b2a24cc46484b08e0718bc56346cfaf0e46f22cacb97194e339c15c85948d070ac434186cf17911a0e1588a9905623ebc341879518711a0ea2f8683172e1b149b896048d0716443fd87a711111596296811b25de14247328f1086cf14247eb42b1840e15941b387890c1e25041588bcf0d062f6a158ccb70e0614041ad82b116a51e2626783678aca081c4d5890917ba2f044708bcf16ae14c4319878929062ba4408887528de2f6c91b824719ea058c1b34bdd921232dc381c5430e0621f45e8c733269126ae2b282071356151c2a1967f17b6319419f49ab8a7a26ac5e08b5722d2058c9ce8be517b614b499949ab9dba24261ad835116a1159610385650c1e250461285470a8624224a0c4132a7618ec8718bd10d261fe42fa490986c62e022b2cc250a86159433fc2bb06a219fc8be48b9917247aa40acca9013a52fa341c5311a6115961b18b6486270d4c1c04207862615943418d03099e32142fe8485102a0d241038ba2902b2504484468386260c3434180b718491a0e2b28313102a133c5e785fd090a1a0c5ab48158c4a159418984cf184a151c40a8e5f2a11205619d8bdd204630122ecc6252da22e2a2b2c31321661594605830d016e346c6754565862642cc2ec856517ae17f424288150692081c5ae4815a16623bc48445d9862642cc2b285d90f2b16443fd87a7283d176663c85fd090a438c1a48207172d159618984cf82ea455a189c4cf0bb21594267831317ea2f045e783510bfa12141038b56862715942678313187e304c2fe84850d062d92357c54718491a0e1ad820686271594267879506a220544d582bb19961abc08d831302c6451425486829357408c65785470c62511a40ac62506a25b2c4d594470a8e0aec40a8c4318ba104c5c5811b0626058c29286890d1e1a4ca398f0f183a3b8262ec49f193e3ffc08d95b71e1d310e15d86e10dd230142098b8b02360c4c0b185250d1e1a4ca398ef91daa307668596a8980b127c64f8fd5023656dc77c49ab890a2dda40ad6cb0c4a0d4415d88150a8e26ac9ce81630626046c5c549ab893e408c64f811b1e1920561a894471eea34bc81147958aca133c8414565899e15942eccbf91a06310cb658ba28acb133c2b28bc106a2455c0b1836716ad15962678565185a0d5c2ec456586a217642b28cca8bb314f4296811b1cca33fa2b2d6cb1cf20d4488e951c899f1c8c2b290ff191a133c6058bf11fe62f5c2428569102a1f743fa910b180a185435889aa899f1c8c2b290ff191a176464685010a12381c2678cbf1915176662e8c1d187212143ca45658e4643fc2ec8cb70ac9176639190ff0a8617647828c190a62448c9c293489e0b622478288788bb30aec1a885d91e0b1fd48914edd8a86625268dc52d1a3533fe76e87991e0932feb658485172e1e562c884fd19fd15962a1879509fa4db42b28351102232fc5e3479597da1e545e64d1b8b2213f468d47958a861e54c4450b38a863092786cf0d2b6e3fea843d84921e5420e298852d18d9408e8118c63090a32ba811c48328313e4e0be8f929ccf150424192fe9ccb56cc09684b722bd382627e902296d716ac73691e316d535e623f947086630cc432084130bea091c12181cb1af224c26dcc68f228934b61b8955f0d22616a61ed62d122f06ac7ef4317b182304a0c3cc3d057608ec18b87bb0f7a1dc44388187122e02746414c3d9826310404e8c3c9a47399c3748e6498cb0e6c43a853d18c909a6249839b0c7609148fd8959106a09a48594cb78a5a14c45e64c8d8a5a14c463c46cfa5862fc2267c6cf099e31e2645c6cf099e33aa600cbf7110b2e844428c4097ff05d433c4bdd848a05d4a9d833b22252f4602180491e592f0e30f84130c7e46acbfa824704861eca5ccc0af01625adc6ee81890042007c038806f0cee18dcb9a85c496b33f2c5ac8f5e96f336e47e54b59830238aa586cb7b16192cc614c8b30967b06b423b4b3b82ea4e724a6c5ab06a62532595c63b2c1e4b147a34b1b804e0f52584c6d5068e23ca563c20906a60ae4b934a418d3a505a4cac3530c5e224a48bc91727922c1a488c35b22d923ce0ba88d911e51e26319878904ad232e4658ccc8f6724c40e543b3a58631b21c7c38f07651b0634e86c08f37054ca65436586ca1e6ca0a44cf8576133a3c8cac719d10cbe34e82bd065e5efa39dc8770e62)) (q (ReplayFast.packedGroup 6 0x3a7a3d3cf7d1df205f472546d590ea1b523bec77d10691e8612188d4830f06140c387191e121ae4677830506862ff43cec1ab1f811e6632096412256104c0da81b708ee25943928ab330691e4e5ca92c316dd13265b692c3172509b62d585b1175d061e0c381850d721c9409b84c90f261e641b881b50f3a1b8c373833f10ea043c4b284af221e353c9ba93a304da17cc6cd888e8f3b36744b293751566523a3ccc4c9116606123c9c4c9020e0612264c7250dd2061c6224137a5d604b4a1e813686cf157c7ea4187830a061cb2081ab2255061e0c28367035e061a1b3c1850d720a94a6e94b927b2069c8254187a97225920c2c185030e0d9c114879309922a143cac5092009132691c868f24324d3c0d58525228a103488384c88f270d9c0c28013045203049a78187178e2d6c46e8c06899348640d781b129be406c16784ad17b613247a046d5848a18744488d9f0be90d9e1b38229030e2a142848445860a3f221b3c6d506ce1ba40c287190452061c80d94df088a30743c981ab273a0c1c65b908a8f2749cc1838cb7150a421a222c1850daa560c3c483670dd21c64009840d0f3209e419f92710a3a0a943c943678452061c1b38795030a1b5438c8229030e307480d94df2b6e2a1485683070c8255e4b1881a908891e56b3f86d5830a37fc36a46eba03a3a9236ac229030e0d9c1148305030e537c542906a8c0f3e0477e817d1c9d0c1e18393dc86cf2a141b345bb81d61bac2214187830a16ec0c3830504523f4406081ab29be1b520c3c229030e181c28483050ee33f34103855b1f91181e0c381851bfe31120c3c185002606140c385bb0c0e1dc438c86e92b0606ac1528789067e103493882790a3a1e4e93985ed0d2e08440ef826f0f391dc63038dff0309181e0c285bb0452406c0d594df2b6e3bbc009906b02365bd46b945bb860a181c11485bb1fa11b5690c9407212d1a0e5658157237a19d2303c305030e061411485bb1f82455c3928343068e18e41b88245244d16ee0c381850b760dc430387990685181eadb85bb29be0c140c3840d2cd641bc720906b08765fe22ddc187030a455c677868f1a3d16568c28157107a070a2bdcef71ef605f47234445a9be5304222906b280e0a847f644459dd638f40be8f70830f08a40c28187018214241828fd1212e42742af9407211e4864bd182ce830f06140c387190af6127c2ca94df203611142dd85d9a11a156c84445bb8ac2157484944458e3211122cac50909fd15ee0c281870e321904182857b183a55e40d881a91b72581a2bdc509088a14c46548fc889ff159c27f85648acf11f47cc86e91fb6157c7eb45659ff61ba47ea44c9a43242740d784d31e85111610394df183a111437484b1a0de5fe48354445a13242442af908a840f238c7e0418b8e4a43da0c3c187045206140c5801306860c147e0906f040e320c658847f20d20b3e7d196a8840f1504614912306965fb20c5c185045214cc9d5886b10e21fd43e4801322460e041a5835316c9061e0c28187088a0dc41a195010e4a30f20c3c185060a004ca808413068612647e081cf035606a4662807500e60a941e691931b2d06161038229030a061c5fc8c0d0962061c0c282cf1792081c1148c0d0a66062c605857b16b9062e0c58187030a0b3c5e482070452303429988ef0402124c31d8927234e2fc4063823716ba1a9c1a68321242e058c67a8af08317081c1148185030e30345fc8bd70316081c1148185030e30342998bd7280221948b882cf179260b4a8042cf840e08a40c28187181a2fe416784b197c6150425842cf840e08a40c28187059d12c64ab8bf0859f303447790e316120d245f88c0b16ba5fdc971418b97c615047604187840e08a40c281871a0a14cc9d5886b0f42507c66741878452062c29993ab10e21f240c382b1b142438a0c3c229030e062c29993ab10d61f742c8886522e2061461c96051cf1061e1038229031614cc9d5886b0fba16444378733030a159c23e818705623c9c8718b09069252bc67542b18a664eac43787330ace21ac3ee859110e21f2415882cf1d820c4c5be42cf8a664eac43887c906262e22158cca7090633ac5cb82b130362ca2158c2012e0618dc2ca418b830a081c114879519d906160c282070452062c15881752a020b3c2a3854317b50b3e103822903160ac40ba9501030a0b3c5fb8bcf1d822f6a167c1752a020b3c29983651796632ca0042cf97aa15945f042b1831606141038229030e150c5fb8bcf1782181c4548b568317061410382290316151c2a18bdb17ee23845f284b125c6219488d85d71782438c584834923ba02da0c5c185040e08a40c3818b17ee62fc5f2418b831614cc206895713d62fb4308894116aa2f6442c989f15ce2fa48e886370f262faa0c5cbef0a5a0d5c9b64187840e0d0c7d44185830a081c15883470452061c0ba9501184a151c2a1890f11e5061e0c28207056208a40c58533275621948b88c250a8e150c2dd950102c6061c57c8351281d062e0c58543259a1a0c599950102c6061a0c5c18b0d0631045998351030e3aac0b195011961062e68d867f186d06161038229184a150c15883470962061487188f3069222b449f9217119906161038229184a150c258854705620d1c16793ab10d6219443787dd22e21dc42dd8185185a405c58f41858236) (q (ReplayFast.packedGroup 6 0x1ba42f185e9091e1c9433985770be209ec34686930d2a1a1c38f834519de0c7c660448f9ade3604374848f16aa2e542b9857916652e5634a944d05e22e2e3468d810dd21c7c67786930d2a1a1c5c4c8db1981234605a83990d2a0d1c32788d11aa92df60ab80e918612daea6e9583192d2346118868d0d261a54343946328922342553d5cb05d915f641a80b5073215cc2ba8aa70afa37546488c9296bb5ab4ac54b5b8462518258fc687163d15f605a8d8b0afa37525aac8350a7d2d4e6b280db1a512d26020803b1a752d0e5468e0c966709bc62b4b1f91be0722090c4c1024115de6288875128d05e62f785790aee05e4473406380c601742534b0984e63f82578d5730ba92b9e9778b6295bf183ca9b4ac7a5de35ca55bc06300c2325a55ace6b1f263c4a45cce571d3a158445c4a99a93a36b41064969a09e135479b4187881a061a2c0c0f312d201dc15644338b025fa2185c30b08652a0ea6c94c91fa129c6a12844e93d71a745b545bb8b763d0a4d5ca6b31822a5a4acc6390c223ae42fa4941814e425249fc30f1b5a0932470c5e711c124ee704906c802b007c00a801d048e24ea155c6130c725da407682aa8cb319646d14933a2b21bc2492c44d2009243ea03930e921310ecacb48f9a0264332470c1d902d922e67c38e5502fa3c0a375c4131f45190e33a86770c6e17122cac3ed07d6358a26dcfef1f9112c62ba8413284510ce5418ab4850b07ec284426b81de5a020c2c2850dd5049ea9286c4806f0c143218037030a09ac2288433099a063425881a7024e06a4b3c88b884d7190c219826b006e0614266818d2b6e12c40d381a92cf243fc167909d1dee3d0c7578e47211e210c22b807d01b2623a258c1850c8656dc2584433830a00dc1358643297223840d384f108661654c29925709b643fcb228d1091c3061432184330b2a12c63c484b101d22422461c55f211d22e677b8e471e8629c47574595824e1652219c26b10ea00dc0c286430356214495c9129086612c2447c02d00623c2a428d1852b6650f4975807510a116ee17c902a89b75c8483e43d38cee19d41fb863707a509ae26d8185006e09ac09c91bd1fa109ae26d826b0b760d0c47c8175096300dc2bd426b89b6576c0c284db09620d0c1a38ebb04d650f409b84f10d1a2d0c90492e490e7426c77b81831c8d198e7c18eff02fe42ea2d0c4372c89136e2dd834302ea16ec1a383430cc6190ca6e95830f1200dc0c2909d1ef640ec43985950b4215ec348869709b521ce6dd94dd099a06340d781b11e863abc06b8873211e3074b5283af111e47ea439c0fb08ae4bec3a7876100b6210c84b943d1ded198e2dd834302ea16ec1a1866321c5136ea5d84db2c19198e32194dd0b760d0c01b8185035e12bca9e953b239e2144b108f568c8700dc7e845bb806e41ca258c0371fbd11b686990cd0abe431a134c26920b1119e72489471b85111e4a38d3885cf119c3214269a0a23aa482687531ee505b60b6820c83a7179c81441879eae2b6c8fc41718c26074c6ef816d85ce084a075c3e107ce435201bc305006e061413480eb135e069c278816d095e4524b8284f30d7653741e9416d830a21cc01b80eb135e09a40d384f1035606a407786630cda19640c395fb29ba560c0b684b1088d05b6024816d02e22564196913d11c224948ba85f481d709a423680eb2b662de2075c46d04d200dc0c280eb2d86523a236c1870e3e1ba47e04269830a041c0c2803704d203bc4d795830f12537403c813910a109a6236818704d2428438f4269830e21cc01b8269008a198c32c85bb0d0e237a2ddc0eb0b7509a60de8269037511b60c2818710e600dc8c281bd037650f427886630cb20dd409b868d25ca11b4122978725d509a6ae4960f2c6209a41ba45bb8b765da20e9c1d903a500de01b8873030e0614499860f156645248878107097217cc2f5841902de243c3c4958329ba069c1678279117261a4371833f1186589c0f78d0f0b89243e0c28037020e56cc1828b79030a00dc4998107221e106425c8ab3030e02ac7fe9375121d22e637c94b91171249e2ae8fc6921f3e6422347fba65a5f5c109460781da3252052c657087900de30387fb10e6061c0c281750a32243c31d8bdf12661ba41828375188a560ca6e81a9050211dc79686672c8a4c1401b906720d60d5c052490f8c0e05d43fd818712661ba41828447188a537416782810961181e0c2912b2252243c3fd8873030e24cc374892721421e24a6e82cf050223cc3034851895e13c442884f2924f56dc49392eb1f46407a499c1870e3d214635d8850924f4614a1e81bb09e20fdc09b86bb07a6008401297fb0199243e0c395fb0ff6573c0c3818511e644a4794912b08661e9a303c607088d1fee0c2818715661c7a142c2850ff524268948f291b350d9e7eb83671fb523be2af8b4891c701241c6893084eb098c13a85f491ab00a446a8cba91c33c9c749847291731a1434484f2915b036422b92fa91533bd4454818102fe385a454ce2303063b2a447c46709e122267b08fd8910b3d8c0bf8ed690e7061c39145a789ca4aa2229c5a708a6115c75a45c38b86364a41ec55f1f6d16f66ab903302963b12034c5bd0c3e01a46f08adf0891029697780a490230334126846c8f4f572499146078f4e181c2af8f7f1c9a05f477d47fb8512) (ReplayFast.packedGroup 6 0x21fc3e4916d25662c1a1d9c3b313ca420c63d43b3876617e454043b380260eca2fcc5f90af2320a2fcc5f916ed137626e8fea8f5706acbbd45f98bf218e438c860f17c21eac609834d308a2f3c2ee88bf0d9e27940c481c90d0641240d584f48f5717e45f08719135a0c141a9907d06e207222fccc810c520a845e18c010bf21eac5408359129a2fe4c1c8c7f179e301e0e687c48bf3463c63e85f90d3e16c4b714c019902320c1a98bf92da62f3a5e1cc0119020a845e18c830bf6580c602c8710f925f725e1c33917862f3a600cc8118265b2c5e78bf997f2206c6094bf9929a31fc31e86b706a60a841c287c70f8a47bc3fa8b070d56217c63e4be187661c644d69138978732041508353129a31fc0e687c506fd2e9689f8731174a0c421d9c3b318251eae5e187ab0026304a5e1c9e50e32320401b8bc318260dc49ae833916ee397c157835320792f0e38c8c8110362dda3d5cb7719061a741a682bd2f7a206cb7888dd0f56320463e8c7f05f616dc83c4b83a6c22e0c0684b85847a08246724b19a5862812586d4b129890a0e1418ee5161a11fc58c829917091ab601286ac976f0d4c5f04bb18a661b622d4c18d17863882136c26d0b5216c45db426d84da2ec25fbc2a52c820f525f0c35717c12fd61238f9e97e33b7c73981971d91001e06c8455000d2fbe293915f08c12fae06681ba97d31a74aac4bc9979238725f2c3570696277a352c6a70d4a3372553c0a728d91e26309878892275e1c4898aa697c30d2c5b8467b8cf6449a148c2370bda17cc905829097bf55cc1774bdd93b625344ec4b83811e17d22dcc5a50b5616e25bdcb7b15a62c32155c2a11705062631c82ab03112d0e5a191c297b3046c76a49b3a932220a4d4ce2d2eca3ec24d0c9b313520cbc4d043a7874e273a4d3c9a7258626824e9c9ff2586274a5ebca7925862a8a5eac3d507991926a96864897934c847054bc7af3a105a5e1d71d08452f06406877c8be33f4c2f88fda808f039c9804015808e0052303c0470c0d256602389588557011c1554941808e25025d7c0472181196602386589733011cc4945a7808e169a408c047102109d60238274814b011c052479b808e1e6a198c047066110c60238430972b011c81c4b8b808e33d2101c04704050976023825c887b011c21e4b89808e3cd25bec047246d2dae0238f6a9613011c58448b5808e22d2217c047085d2d760238f3c96b7011cb1b4b55808e5da25a9c0471b452d2602392a69687011cc0a4b33808e532a139c04704e509c602382708f5f011c3d74b1f808e353a130c04704c117fe02385fe83ff011c0ff4ac3808e53b22c1c0470b052ade0239832955b011c8db4a4b808e47ea049c0470125287602391a69033011c40c495d808e5c0a49ec0472d6924e6023969a8f0f011c3c34881808e2202495c0472c352456023960a821f011c08748e1808e5892170c04705c1196e023865a91bf011cabb48d1808e4f0a334c0470cd1224e02394e490eb011ca714655808e1952221c047088520d602394a68ff7011c88f4105808e04123c5c04723bd1e2602391ac8beb011c2fa4699808e1a623bec5fb28fd1a561048fac8d272d849618b7e8d1b217c59246878c4a18ac69046818c1a5d62335c19f1e41188e023870b1b0d105e0108027082e072a2f8c19f1e450efe1df8fd289bf1a0426f40b1ae5602c22f7c5d730f104fe309813e8bd325747b2413fa6ba22f413f40b1ac6202bc0588423003a01b409f45e3ac624d848e5864a8afb519c98945798d3a3e822bbc35505f915d61aa914e8ae73d9c61a44ef8c46287224ad7832005123e3cf8a0a877f0efc7ed41919b4a06421dfc1a11d1d05b68dd816c864f46ec3fd42c58a864ba213dc54b1e2909ae1a988928217042c3c5421fb0b2238204fc0d5013d080629e901083e710ac19341d78d16075a0bcc3e1077d028e6388cb518e5011e2f786930a3a011c3c480a2808f028c55b8049008e011434686930aea0b1424a8cfb127a24e205ac66d055d028e0bc80b5014657346d44179816a028caed80b502f256a43be4179816a028c5ad868d0bd236ec374871f0e2e05e46e4958a82f302d40518b5b02f21a342f48dbb0dd21c7c38b8687091e0cdc46f837282f307cc05a80a30bd217bc2b985750d0e57943358aad07ee11c40bc95c711be09aa0bcc68d0d2613bc2f4870f040208a45a140b5814605e456580b510ea028c0bc827b16fa178c10f85e90ce615cc2bc958303fa15f213dc0a302f202d43748dbb2b06518210fcb6b02f107ce52580a282f335bcad480b5963e35bc05185e91b021a3434986950d0e1c7c38b80b505ca2e2205ac68d0bd21c5c05a85e30d2617c434a868704f607ca05ac91501472c7c6b780a30aee087cad480b511a205e41a240b5816a0e6434685e90bde1a4c2ba8ac30cd62ab4ae3883507ee006c6698ddb09de11c44958cc9076e3282247c8750d1a17a42f786930bc6123c337871f0a4a236c6774577814621d42bb877d844a36022bbc87516aa087e10f8d6e891f1c946c0421f96ba028e6b78d810dd21a3434986950d0e1c7c67780a303e7372466040a3971636042478b33049e07ccac586e90bc617a439286730aee1a1c29f841b1d6e12747d288df26021df40a38ded16922d4c05a80311afe087c39c87451a52028c69a4b339b02)))) (q (q (ReplayFast.packedGroup 6 0x24fa486c9d5067a19a23d0c06311d2160c3d0830e84674b142048641247a4af497382332892097431645cd8b9a58123d1c53f0f4618b216ed48925c60b723ccc6410f3216d448480130f222424009890d12a662646788b9f2e0e4b8a4a9cce311ba2e4a486cc3f186a312405b84fd0e4a630a1e2c4091219018e05388e90d31012630f82430be9010e02180491e4e0f14031492f8c821e663cc9232921b187c2fa47a18c3e17d412387a09213243448448758c3e21d2271c3b508fa138c5af492b8a664854a8149298b4a5f6a484c72525ce08a2468d4ad039a21aa466c9c52246283a462c6391439228e309801517151dd67f2926b21850a6e242829a8d9b38d44c0457582ca601c3ba85748b5308a41be450b855e0032274ce610b51130e19c94428843108c2ed8bf087734deca14838b8d722342171c6cd09d24e6a134cae1001905ae16f8222801b3efc00681c882434dd4bca410580fe521a050d23f25f500367df800d20c900d601b89a6801b05ac79d83b9031a00d482f815f01423aa402180e3001a06c44a7807920b2412482883fb09b24134b1787cf0ece210c81d8eed05f22d2c171902100460414aba86bb0a11028601a905f02d63cec05084cd09b241441fa94cc814302cc050803520be063409083ff07f60fd4134412182d63cec0508f73006a417c0af83b9031a048403c96a501a6416422b92fb0e9e1d84421838a82430174a6840a1921206a475480a120b2115c70a803520be057c0b58f3b077206340a480f70842414402483f5129e595c71f96390e9e1d8409a84cd0a1502860d59049006a417c0af816b1e760ee407883ff1aee0be4810403582d63cec0c684d3119a3dcc0d481ab1d5204840ab815d1dda210c01a875f0ec641643a28751014238fc45196a7118a130a050d0491e760ee40c6807d01aa58e417c845120423e8c20d80a1153200da090c8cd02423dca466c16b1e760634145905901e25342145c4d30abe2d12090d6d9035641240d48ea902d63cec26984fb07723bb407b803520b203c409080791aee0114810828b11991cfe9ce873e87b701fc0c08d128773560c7df438babbe3bb2090ceed07b60ffc1fc83f320be4134c0f9051029a0e2c22c84d107721f643ab811f0242248e165803689eb27042a589ca82d705440e481cf12423bb40d38f7301f2419407480f109ea05ac82c491f82a2247a490c101169505ae0c681ad1d5238540408457017f05ac05f491d8212069c9bd4909adb23bb2462c43711e9128e4db84a31395228e03a88bf1146418a45fd5d9128e536c48488af8c260052451d0650ab608ea04fce47013e3aba44cc5091c910df61be8db08f471844204863b257a24ac12e956e8e7f49d428f46cd91a24a2a35ac4a50285178e1f9979086fb006c1be45cda6e24f3a240ca711085011602292d488e323440a2445d88f63534238429d803608ee491823b185e117466c829d06fa2a6c5008371006e24a4114437d88ba336411d8c2f053a2e340c6848116420a640e4857706fa0ce45f3437d88ba33642408b21171a0a6411c83590e060df466988bf0f8915de7d882af0aa74fb456f425584aa1e8c44c4481853a08ec617833b048a063422e8cd90392120405391b92ef64c6ca5485170c45120611d8c2f053a0a7e19d8c44853b2e3411d8c2f19ae154c590829d26ba2f9c14f8cd509022a6c4a994ac8903154c590823b185e0a749ae8b76853f08ec617845d19b2120414f8a9a89033c24114429f890221c43e48b8d06b20e0214ec5531642335c22e8cd9171a08ec6178923123a24841a48371153615dc14b82a1053e0a7466a869d0b9a2f9c15c848110d61eb43fa912127f61ad439f86c28b9b18e412286130bea0cdcbbd9359118912062a98b2119ae08ec617848110be4adc668457799ae173434e91c7180a2e322a9ccd714822e3222ec45d153608ec617817508ba2a6c11d8c2f140200dc5c6977b147d12062e68ebd238d117622e857719ad11762a9845d0a7a12042a896ce8aa711740c6857719ae02a46508553312d15de5c6836f047630bc2e68859132e2c8443b8731238e4adc75e885f19a1117611d8c2f08ba15dc40c8d428aef2e343198cd50542542a240ccd52dca2e3222ecc6f171a18cc65085530176101c2bb8cd5090211743f397288aef31bc6508407171a02ec2a9818d0d9a08ec61785cd0aee335c451887b115e334c2b6919d16420cec2f18eb0915f183c6508b8d047630bc2e68637170634f48ce8b2106763ac2451d3eb171915deb378364847708ec4578cd4847708ec2e698232c0508ee66b892f17ce228c66c85dd0e322c8411d9527199208a454d82bd24be04cc3db87ad0aed24be165892f19b20d4450080371536317c3de887f132d24be5e782cb125e2ddc54d492f978624bc66b4bc397c21c6466a86a317861edc3fa8bf897c30d3c66c899717c221da5fcd7df117e334a5e7cbcf15360c345e187b70f5a4fecc6b8cc897c344fc5e14bcf85962dda5e1cc5f1401265e8ff8d0719a632845fd8997199124be2e6892e92531ae449448a3861a228a5bbc03714012c3e587832f15e52b4e1518ad2960f12bc4a8912895031c8c8c749e5857e2b0a497c92f2c0522fe1aa81cc87671a74c57431798f60ecc6428317150217e62a59896862f0ecc642831713ca00dc5bb835b0e02) (q (ReplayFast.packedGroup 6 0xe161ec8b6118460a841c287c50fea44bc60f43d990361a4a136c26d07b10fdeac194dd0b8d0f2e7dd883d1f6909b600980370c8a0f2ca54833d0a4e10a440d826d08a6029c2df857d07ee4ddc0fc91312a1a01cc47044539fba560c9c3907084db16949de826c885325345b08b6715ce16ac363885b10ba20ac406873309de33dc2718568879700441e597ab0b5a2d821fbc5bf0afa4f021ecc01313b20f649618b9087b3004c40d89d88797253456a439d890634fa154c5332011017e15f8c8880bb14e411d404580be01740e7804480c314042a09002808b0e74022806100be0c242d482a91f910f1627d84f0873f18e42fa439ba2023d6c8754387854237f21bfc48321f50d0629a823a85534bbc280891a84e71a8409342338c4e53ba10fc45309ad05c61578f790019027e00c86410e2a4b9c00a801102e2184c9678b55013e3f4434181ab0af505c600c80130c821c5400892e7002a269c30992cf16aa0d2404f821f11ba08244e689dd07b20a5c0b8902a843f283c515832f13b1027e1549387299208a43d18dc28033190400887190aa634b42ee934f25ce006401b89a7002a184c9678b550e2a0d24182824f013e0a5c3eb829d20560dfc10487c50fea233204fc18d08a219d4232809e803300dc4d3830516d62d4c10f88270b4a40ac10489c50b9a276200ac4290736190420480110092184c00a8233003210a41cd8011081219043c58049078a184c00a827304c60d041c3918b071a1ae43d043878022184c00a864108120124214801904e60f14131834104ba3adc1fb93772c3e17141768a8f00e60b0c09443418d6e0f2c33488f68033004432083c50682098c00c434188520e6c00884090c820124309801504675ec41c687b283cb16dcbda40198c821024962849300220124193830504650046320801108121acc02192c50926184449c8429018e079438c801312aa20440ee8019070e0d04119cfc103622cf46cb40198022010c96280c70c821acc214861103ca004c40880272f0a519c00c8eb683cb010c008934f046500665fb801903c90e1e187834505d9010e0088799099e010c1c396410692132423d837f0f8a1f0c3fa913f2a964ac461a43878f320e1c1cf86e90022190435980430a12243c98782af08f640dc248858e873f010c973890f0a120abc23d905e870f0044b3f879880230e7c008804308de12a41578561006e0e1c3e3878f0b9e0ce481a985f0aed173e5b68b0104ae30622b0c4a908de010c00989da89530e7c0088719001a1b3cbc395cb1fa10e7e1cf846f8696004494e881f256219521ecc37f242644921cfd297073e004c23783d9045111be34e801315f2505c5b243d98d3a140436288550e6216bc892846e873f004c008864118362c0c625839f2c8231042808f4713ba0d1404e8e3d1c9a26bc4d4439f8026306c58185610e160e7c053803713b90e7e0098b6f18360e7c1ec89d8873f004c625879918362fec7148bb3186e173c254852928fa0e7c629459b980e5f722b0c013269e27645b783d98c5e0f644ee44b18a0212c2237cb0f062d004623780130ac2178c0088b0f099a1a742cd91248023178c2b0801300222bcc892886b15f61fd48978af68023178c2b086e7062e004456c46e78bc6158432a92b10f7a21c4a7394148cab4b0c56b45e38ac2004c30482990bc6207c3de88712c05178e2d7886b0fea552c5b1459b90d61fd436285010451158623780130ac20a643c9456188de004c58192c3164d12c64c392f888df12c414b86410e32183c44386752576190438a837108024b9c9a78413210a05cc32a846f16360932258c043002611ee2648299162d118e14c899a867f2cc45cf41d78542269a021c645125e19040eb80432af10a4682a829120ad0a362af856120c1010e0eb8043054a14240d8828d1f3208a2146c043054a06c40eb86450f324d3c28486e906ce08a20ebc64500860a3423d80e70c8a1e641468043269e11eca2a80f100e2342c15283710d6e118c7fa86b1166606ec19f86e90c2a190404986b10d6e2adc25881d711c2254a19fc6450f320a34021847b08c63fd430a80f10d6e342c3588b330376515437c864101260a941b8833f0961163e8238fb688c719143cc828d00864d3c23d80f100de1adc28486410b3e5e44c2b84630b361b943738f97045111ee2538a510bc50a462ad90528087104c148804324e50cfe107833f025224fa021c6410c8a0a341488e0508ba08a402185090e161cdc7cc89970bea5dbc28e970504f2148434481d5036e163c23d85bf07e604424cbc6450f320a341488e0504521424320873711631b9c7cb42918c8a1e6414886850dc24622148c4130c8a0a3411486410f320abc28482912312581c37487371f623f5c2808e5e8e6f3074a704291851a19143cc86410452117414886e5018111768c5845c852319042fa82290d1e0a347a386450f320abc009914502e60c3c2c786450b7e1424060870b0dd20a441a98d5a852316fc1368fed216d0a3632287990a7a102493786410c8a1e6430d84090bea1cdcb03834905220a34bd58b672f560a8c1bf87c50b971fd48978b628523581c1a486450f32190439b861b081217d411b829111622b42148c61b081217d4146c94d054218a411b881b06fe27643e38797101a0a44146847d040a4eb42e549539106) (ReplayFast.packedGroup 6 0x49a413340b9895e173475140a398ea028c31c8b7503de31cc09f871918ee1a74b5f941718222c143098353041202e48c39861070104fe0f78c7316ea08ec63a80a30c7204fc630825524660c5a12ac3530412233c1db91f7105a20bc60887e90e6a1ec44ca8b87230e2c1453f8bcd06e24d7209fc1ef014631d404f92e714fe31b4099813f18224b9c4858f4528523f7a09fca7f16ea0d4c0f78b8518e502e613f8bcc814707bc6398b750c5e31e41ad91db10f21eb405c81ef16ea31e409f8c77318230441ad825501462c1212ac1ef16ea31e4639862f06b6476c43d879704d5028e42f80a2827f2dd463c835b03de31cc8ff88790f5a04fc05cc0b91799088e06f848c827f2dd463c835b03de31cc8ff887f0f9221f439998c1182231d43078339164608ec293947b062e0afc8b68c89027e2c120f7cc750ac207bc63c881114fe17e411d41ef979a07bc582822318e20ae412a8b7483df16bc35d8bcd2b0231dc0f78c71256e21acbec81cc83df184c2db90c92c8a162c0f786bb1b6916be5e68c6d0b5e31e435b87f918e2313463b823b22463b4442a47f98b5e31e45e68c6d0ff20c1411d85091952425a3fcc71918ee1fe411d42238b6e18340f2979104465e3a2d7cc6d102229fc2a898968ac331d42b08c770c1e16bc41c8c793182304419c8b230476149c6548c170d2629fa41cc56112b631da2d7c56118ee216c9aa8c788ac316bc2b0885b18f23c2441c485b8d76029cc6089e51821158642d8c1114fe029c2d786bb15861a5c16182c114c2149c2b0485b814e16bc35d89e48b5f1a7431b8c6d10b631e4c608c11118e29fc91888770e6216bc582861304fd231e0ba977b16ea6354582485b814e1adc11d8ca90a1231b442d8a7f0a8a29fc63688a388e25dca42dc01310733044413d6bf16e9207e053833d0e464fd2408c03713c50d3e1a7917f18bd1f0e1a682a1174a1f0c1c147f9af72448a3ebcd252e4d15565178555144d1ece1a488d08f4b0fac1f790e08f4717b42f3870581ce1fea354c4b722890dae1c2898506fa269c35489750a8e0dac90e88790fea552c4bb46a9870a26144d386330f4a0df41b5870510f21fd4354896f279e448c2d2897927e61e8a3d2c37d070a26142a1897917f61e8e1c2898512fe269c354896f06d647fc43c87ad01711aa6354896b070a5ffc67c46a9870a261442c89a6870b269c354896b070a29044c146a9870a260c6f486a910be25f44d386cd2e322602366c095027d1aa64b7838513061aa46f482450d9a21ac3fa92f312ed1b361c28983224a47244b988c513011856150800c870b0e144c0871906fa185435c89790a0214246f49097135a0c1230ac3852b0226021c2c97706fa4bbc3508615070a25d424186270f4625fc31e86cd12e614a4a9a840712fa109442d86c48f47120c35093272aa625e42fe8ab312e51b36322853d12ba52a4366461592d61854bd589708c2b1e8c186861512de029c032919f134e25344bf461585465b7c4be86b10c2a5d643e297dd134d1b3636689a68f471a5c3448b1f12f214247b68977134e0a84322838512ea120c2a090ef296641721d4c5091f310e166f489a70c820df431482a106a625344bf86b7225e216c40691ef29d625ac525897280c70ea41c2806287530ea4031c46114fe5f9ca0a4045808a018a3d0c04511451e4e0228b068f1701145fa4737808a2f1a09fc045027d105e02284168dcf011465c42b3808a0aca363c04511a901a602280688d7b01145ff46b3808a1eca349c04511e51a0e02286bc8cf301147224671808a35a2337c0451b6d19a602289e68cab01145a743ad808a0eb225ec0450979181602296568bc7011430245cf808a29da120c0450481173602289508b8f01144a24279808a09e213fc04504fd16fe02287f88b5b01144a1457d808a24d22bdc0451261158602287a48a73011449644ef808a240a271c0451201135e02288fa899f011447844a9808a23aa24ec04511d111ee02288e488df0114b064453808a19e2225c04511b110b602288d28853011441c440b808a2322204c045118d072e02281ca87b301148d94029808a00a203cc04500f10ea61be93a110d61fd4aa58a4c870b0df49d088710f920c4a04ac0950c721c5c115c0450ff2287204ac639143a011404a86b90b521424115870b26ba1adc34787190c2209241c290d7120e0c9425e883707520f5c2054385849617cc2258f9926ba591a115c0950d6e1ae4347849309360f5c1158045086a10b45d7839704960924473422b8d1e23142f9851c812b0254206838482db0afc089c0a7163d02560b682bf014e2c7c90c80450c724af430886710cea100424e82bf014e0dc40858f170456467ca7483d9012a08d49c38a772c3e102c1be8dc312b20cac0894095808a100415f861105de0bb411796531f4a17149bb8a19024a07c4014843d0126092c04a43d98a1e30cc177422b8d1e48e20b6c045057e18e430883d9220a5dec199816d2f0e244c2f995cb03ca0bb411582ad1f4a558cb29866e87b3011490c863912010e1631c86110bea0c7490c426d8c8a1c94024c26d054a0d241b8863d0d6e00dc024801116e60f641c287c707050f6656a881b15e90e168f797ab16c1012602286450c3a0cf44ea890d070a0124b7083d911ad01260228409235601241ecca9d17e9))) (q (ReplayFast.packedGroup 6 0x21ec43b880d0e6214143be872b0b4a280c9de87b113790a6eb9788770e621cac31242918316282c0c5869d0c8a073431387e90bfa106c2aa98290e5621b43f0968b073259844cf93770f3d08ce1b481330a9e0edc26f418b83c6106c29f87e9039a078c11986270836062c5048a032e0a1a74b3089912f3626f4a568d9110d616942d587ad140a0a94bda8349262d062e0f187e908361914148849f03150a4620d8895053908ce119862729fe5be4504886d224908ce2d8869f080e180c504936323c614120f1c1cd0fd208cc148829d03c61a7c2d8952d2b1d078e14e85fd0536280caa9852914421adc31e831106d615240f1916e8623004c62c429b853a101c31386b12afe149c21287b9102e399c57f89ff22de2c7c1b58693056e274418889a6852308cc3228a81053a07341488a031806289a148d5352b1e282c68b883a846707343f4841b0c8a08cc34286b10dc61bb424f8291053a19141428f9529ba560c2e4870f0c7a56c41bf42918d620a4451394ff14150a4635880a72dee5cbc148887b018a203419d8505078d0a461a891e1140662a44e1423385221ba429381cd0fd2106c322849f053a37ec6fb84270bb207ec84392ef0c92500c5a6972f0a8e0a6c119887a8c93282c312d6f713211766293829d1eda14248434427853a1ba406042918fd2106c322849f053a0a141488427050a176487692ef1321176614e852913210a46142829d0c8a093c1518f992b0661fc1484427a9520c142ec908a84a31fcc4b24233880e189c2fe87e10fce2034407842725a2094411942d392d2414a0e6c1cd13fa5cbc43c87f52a9627ba0e6c2d313f61fa42fe841b0c8a0e9c31281ef13760c143248349134e5e7c4a6883f039a27da324c49f1a9241d2312c6250fd2263c67082a3108e1f24324983906d5192600983a685a70b4c312c629134d0b4e31285b105a627d2312c7e90d3a17f432442d38fd21a74b30898f0bfa0b4c4fe85a50b564ef44fb89bb0f660a92169c69d0c4a0b4cb7b972f0f624ce42d8898f10f626ec4e789f5066e09143f1444b82ea112a3f9c1a7035e412a3f4c41b14351f5e88d91dc8f8712fc0c1949e84ff190452541ef867a4c6c30e81ef12ba09fa3d8d72f2ab621da39dc48f2f964fc44ef41718e4205c239ad517039d03360e181bd01c6033233ac8591319172e20897d48b6f30b42a28a6c8ac344ac8a486e10dca2d2209bc60f172a1c1433a411b96ce04dc08d8b6516e22d8c2a185010d42269209bc56116ce046c5b2850116c612ac350813716de14ac897947d101221541cc8b690e624ddc9a58ad0826f2d8c2b080a7026e2d9c08d8b650a0216dc5af926328421c6419e89a716da2b4429685ca8b6f2d8c350811b16ce2d9428086c516ce14a4350811b16ca12ac280885510ba1fcc39984c522164a6c1cc8b6916c24ddc0084561806a04de5b38a4902362d942a28501026e4e2215ac69d130e4d2a09bcb671492046c5b28545271a143c7e6411b96ce16dc5b882b516de4d545b68b630a06269c2db8b710d720ad45b7856116a200dc08d81c9026e030412a98311db515864d3873529720ad45b785b716e2140c29685cb15a20cf4a5480a70c8a158429e803911423f5239ac2b516de16dc5b889a70a0614b42e58ad1067a4c6c3228fd729ba0724136845109060ebc84345cb8c8a093c2c582a3055e0a3c14294b90aed16de5b3873516c2172c31585b68b971bec5db91db0b9621e239acb6316ce620463345b797f6276215ac4cd0b6e2db42fd8b6716c614ac36e82b510d621943fa911b0e6a2dc4633892925191cd62db8b6d16c62d9c29582b513b21b442da45b796ce16dc5b8863926fa0d24bf793a116be5b0c29394148b6f16dc43b873125c62d8a2dbc6fb18ce2d845fd89d9176e47fa2d7c73b3111162e32282a30a151586a108bfb16be27642fe84852aa510867308e21022a1082279cf6d0b5112364428fe6882b091c20a85f483c7078c40b426b9f464b72133cfc91f8e157c7e642559f820a143b841ef8bda1c348dc413f806e486a021c04318f2028c31291d510fe1f240218c7916ea0d6cbf880a28087028c0f78a7f00860dc45ba881b1821010e021813f047632a4284907706a62dd20f7c043027e08ec6548c6d0a1215148494043827e08ec6548c6d0a1251540218a7f229a465c50b4043a8aa028c3229467094e0c1409f823b195207bc392850900860cf42488fd6808704fc65480a30a12191456980432f8e3184241905283df028c5ba934f03dd04fe11d80a3027e29fc5ba825518ee1f0c0098c1084ab028c09f8a7f0c8a099c6308483093e0952133c0a316ea0a8431486b92abe0d4c4a68c1118e608f415e87d684ab0954051813f14fe2dd415086b90c8a004c2578c11298252e4279834d035e411212ac0a301822dd415086451f6a5034a58851309fd04fe5ba818d027e02ec63084af014630ec0f7c94d18e504fe09f835901460a840c6864503de318412a8c771256278a12ac641031a099c12a8d0b2bce4b74586858f1d161b943824267831a099c0e4818d1f763a2c41e93751c71099ea0694b124d22e542898e970abe3a6a12ac18d04aa50349348b951d2909560c681c91f6907be32284510906127c0f78fb5284e3a9a0f7d40d24d2472c74a413f81460a840c6864525ce0034630849f281a) (q (ReplayFast.packedGroup 6 0xc46e080011b960fec6e3800b1aa200f402585710ade057c0028d5d01f6001c695802b01ba01fc39487270e8600fc69b80e300f2085400b87391a8a0f7cb21982f1b8900fe0058d5101f6063c04d40178ade15c40058d51000a357407d80071a5600ac01e807f0e52371c06e80311b8200046e583fb009601bc10a8739007e0fb46e94007800252ec6e54005806237040008dcb07f6001426694cc800b002c6a880311b8200046e596d91a8a03dc0168dc7007a15c42b784f710861d7c3b18729000e005c6e2957d2c8a185c00280411a565e5c03e89191a6d01060188dc10002372cb6c8d45005a0fec6e3800b1aa200f402586052ca2085469b80d9248100160188dc1001635446e380011b965b646a284f7002e3714b22841b071a210c3af87450eca1dfc2b8856b00ae0fb46e985e3292e36846c481e7000a093cb3c8d2a802f15bc2b687ee800f057c02a8d3701c606a40e340019ada13dc6b68dc7009e35140058d51000203ec03d40019b8e35b40278d4502ae0fac0188dc10016354401e804b000e34dc071803b00b6005c3b1875d00021f44b6c80411aba371403f8d612afa34ac10a812f2d720bd41208da0802f055c0188dc10016354401e85710ade016c3af87630e521f44017802b0082362400b8d2a800f371c6b6804f1a8a055c1f580311b82002c6a88099013600bc0158d891a5603a401d805b0ec6001c00bc01707e2371201dc00b0076354204dc0d9006237040058d51007a012c2b8856f0e5201643af845108aa04d46e284cd266902660278d45010201eeb6c8d5c809f013c6e840598ae215bc08c40558062370403d807d2c9a34aa027c00b1aa203dc1f584d30abe4bbc9f740418ade15b426a83bc806315bc2b580310082372c1f380550742351420d804f1b8e107c6958053913e35b2027c0411b9600c402a8d45159635b2020c0411b8e0ffc1408d6c808315bc2b5803107ca0e8420f8d2b297635b2018c0311ad900fe2e78da68077134c6e840318062010401f804f1b9613046a28157293256dc01d8d5c809f01043e587470faa1f34018800b1aa200f402585710ade5a946e3805301a603bc07180e900b2368469b8d2b009e0874b08807d1b2a369c6c4824f0e4e05ac07b8d4480a75a946e3815f00821f343da8031001635440298dc52c5e3742029c7d50016354401e804b07ea253c10a805901be368423d8da680830f941f48dc71ba60acc6d3403f8faa1d6c3a087ed0f9a1ed4018800b1aa200f42b8856f0ada00fc6a280f7293e113c39382cb00f600dc0208d5d00a634ac03e809b013234dc48c80e308a20eec6e280cb1ba2371c245855f30a2372a029c03f0faa1d6c0058d511a8a527c22782cb006e466c0ae8da6808335140be80811a564d7c69b403f8f9a1d74018800b1aa200f402585710ade055c5a580f502061c9c6ae808100fe34dc69580e326be06340d881351ba236fc26c82f909a637146d38d951b96089c4a7403b85961f343e9877f0016354401e85710ade15ac07d8727010201fc69b8d2b2c1e093c0f58d8905be369a005cd6d001624846a2400b9ada24746ae8151007e370401885710ade03e4020818d035a34dc01d80810e4e1ca43e6874d00aa372c00594cd2c520fd46e396191b89002e01f8dc10ade00c46b6891d1aba03e402081ad1a6e00ec2b880810e4e1f3402a8dcb00161f3c2b684cd09ce10e46e240419ada37440a8803f1b82012c2b69429099a01043ec8805087237142738dcb07ce1304283855f25ba371a020cd6d123a357407c803f1b8200c42b8856f0ad61d0402a8dcb09ce371402083dd0e520e84040807f083634dc1668d2a807f35b406185db02a250a49bd803f0192374a01fc0c328520a742ed8d45005a02846d0803f1b8e037c11080531b96157c6e840c99b4e12ccb15806705c21aecb2940c3818624746b640c39ba2357401f8dc70186372c1f5818d0abe03246e28d6d035a34dc22b982f0fd5032601f8dc70186372c2af83eb009615bcb5984d10f6a200c47e40c39ada063401f8dc7014236842b8856f0ada24740d781ad1aba36fc6e88d3716820a2401d80811b8a030ca4d874d01ea0404394802d1a8900fe01f86471b9500fe6b683f90142368402585710ade0544476891d01e208546ae814b26f6176c00e80f51a8a00b46d383ad1182374c6ca83ef007e032469b80d7010245da0a5c91d1aba08540508da10ae215b40d781ad1b7e34dc06b8289032a1d3c3c2820b1b2a089c6d340a198aa369a02ac3e70ade15ac26083a280a7139c6e280410096014c1f1965e80a715bc2b684cd09ce37141f183bc809f086410d8da10bc6374a025cd6d009624746a881492db23512025c04b1b4d013622c80a08097357402a8d45060a05246a8814d1b9603e4027804d0096014c2b8856f0ad60b2c05382e3031a06bc0d68dbf1a6e0204394872d0e9a1dfcab881e91b2a52746c4405580aa15bc2b6829b0fb2052c6a89573230a133405382d5077a237c6e2414b809a012c02a8053028e15c42b7856b029603ec6e5962305221de43c087270faa020403f8d371a56038cb18841b074237041fd865f05ea01e214dc0530ef6566c148c5710ad60b2c16f81e91b11078e83d819d1d5907360f1818b052207343f485fd14625cbc313887b101a075c3264291839a1fa4148829b2e5e) (ReplayFast.packedGroup 6 0x2fe5db88f8815b029c37885e10e2902862499872813703ac86c83dd21cd0266067863b0ff5025e25a839680ff397c19f407d8662004203dc657085d01661f087a480af06ccc5a40558c8a2422029c4ff1c9101460ac8276809f09d4547404d91025dc2025c2610879011e2dd907c8083463c98d88a4807f4d6c218403da586273201dc0a711261b9a017c13d0716050a004c0092e2258c2004c009005e22245e9802f16b100c63d18914805f002407195d2805b1c7c67786b90281005e34788928013005c51480e3123e00bc00481b11cae0be4454815d005a38ec0be8ee6805f3b1c0be8e1e802f3b3400b8e24805b519c4604017802e045404b985f1451005e08a8097115100260e48a28800f3f7c00380091d66035c821896320e50026003805101a600c485c80091e8a005c77f80f7005a5944041935f2c623e0c0c690bd21be016c3af875728d642ec21d964b216262442af81d0805b00c40048f45002e3bfc0a48e5121be07240c681a91f06378c0824007806242e414e8007008242c2003c007053a00c485c80091e8a005c77f90bd21be252c2ad8fdf217603c4017888b09020b2c01b919720e5001e14e8031217242f42af90b10076001c1f0803f25e1001e01d803121720a7485e855f2162039c2ad90bb1fbe002486f8f45002e3bfc0a4802d007a001cc488435292a012c978964507121cbc2288a112155001e01890b9053a42f42af90b10076156c85d8fdf0012437c7a280171dfe0524026845108d242ac02383b121520fe421a80070b263e0a023c0310012437c85c8f45002e3bfc07b87cf0ece016c0239072809b005c77f80091e8a2464a428f831bc6064c445403b806242e414e90bd0abe42c40738fdf0012437c7a280171dfe03dc0a4802d007a063402d875f0ec61d5c01d9241009642a4c48917b1246047a025c3f9042a41cc0ae8078808f3f7c0048f45217a252c0c9819f01c63e0c41990a6807700c485c83eb07de42c485f803b1fbd00c67ef84f7008e00247a280171dfe00c41fd83f52156012c42184d92179012e85490b100123d143b187d12c5e42f2023c3ff0063144c0af8fde802f3f7c0188fdf008e005c7c180d301c63acc02590b900123d140c780fb217a437c22b961500b5012e02380712bbd011eae98fde8083157c85e4031959642c2015c1930515005eb6c8fde80133f7c00490b9002e42c485e855f0539005e00b8009217203c40158f83008219940c681ad02763acc5a580811dfe00bc0a680f90062378c01b841d27ee251a020c02b020e005a01fc469215500ae078889c802f50a46628f83001242e485e818d035a3acc04095731dfe005c01590b101e200bc01f8de3006e10ec4a380a727ea14fa01fceff01f242e40a68081031a00c63b4811e805f62440f983f9086a25b425096451e5900ae2af8228802f3e0c77f80f92176198c3b4946a8013054400b802b001204ec96e400980560ffc476891d1f06005c27384cd02a242f409e81ad035e3acc853802f1d6606348558031001a035c00483e3217e00ee1599072806308c483940099d6601340049073046a08c411390bf030a1864817402b923a3e0c00b84e72156133485e90b107be00ac0c681ad02763acc06c96190ea601343a690a907121d145a594bb1dfe3944446907e80570b8c053978b20e5005e0a88141273633147c180171ca201fc0808eff1bc603d485e818d035a06bc1638eb301aa00aa017d0bd08a2116408b90aa80570a744e98541017d005e0748151039d002e127858a800f58c47288469215642f426c803d01f6064c09a876320e60acc21490bf001a08847074005845e1614b4f9496800335b40e4818d001635440038d4501ee005c6e5803b00b61d7c0188dc1000215b4002845102f237146e8802f0b4234aa002c56f0ae2002c6a880071a8a03dc002803d0e521d5c00b8dcb0062370400083f9166e34ac3e1807d1b9e34dc21a969c802f35b4020802b1a6e00fc6e280171a5600c46e08001001635440259621123210d46ae8dcf07b63742020c001005634dc01f8dc5002e34ac0058d51000e351407b8005007a15c42b7856d08a2374426c83c10fb21f3c394876700fe210c6ae818d1be500ae0058d51000a001c6a280f7002e34ac01f8dc51ba2035422c802a807f005c695800b1aa2001c6a280f7000a00c46e0803d0ae215bc1c68dd1005e58d4266803f1a6e01f40ce927e807f01040188dc1071a005c69580011ba200bcb1a84cd00163544a40841b007e06340c980471ab9010600b8d2b000200c46e08dd1005e036c06a94811ada368469b842b099657dc32d403f800e35140058d5110861d7c3a28d6d2c8624646ae402b807a00aa017c00b1aa2001c6a280f7000a000401e845108d234dc06a802b80fa067402c40178062370400087bf00420004018965d1b81001e003815b2bce0002003c001006237046e580171a56001c6e79495004a00aa00bc0010062370421b8052800f001c6c480171b4d00ae5a58d6c802f0b7cacd40078062370400083f9000e08746d08da701e619e2003c0070ab63742003c03b0096001c6e983ef1b4e005c40388fc802f00140188dc100020fe40058d51007a012c9208c4701a619e46d040079b4e00041598d6c800b00c46e08001005a35140178d89005634ac07683f9015a0f646d340019ada))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0c780855f1e0d086e23b85ed2595086603f800c842b0b04b7e81ed05da089c55341dfa72e077a105cb9305322c920ffce8d032e3f320fdc193032e39fa0fbc2bf178907ce41a8ffc83d7108c0dd836a83d307fc2d941e7814e0b4434c41e38a2e22020e8c8b50656071e28c85f4830f1c3445e872282b357e4701412580ea519c4d940ff88ce470a07ec5310a5a209a07dcb0b0539039e2a0831681af09b46134029883200a205ec94117bd02860c38524813314cc9a48867282901de76f855f1db5017e329865d0be9012e003800381421984333866d00ee017c0e3804b11061a4cb8e80991fb65e0407384db1af646d47e48f211ace3a346b58fcf07de134c06b889b1562619439e86bf000603fc07e874f109a329405e40e78cda012c81a409981ce0262025c077057e012c349815929325102025c6930cc2195c15f82f3009608b403b871f01420494850870528c603ea092c1c70142017c5968df32f02042e2268fd681430afc0788acb09220bba03bc0770026028438581248143028403b801300be1adc0858c9b03a1075ea508e9083a33c8c7d382f91fa5028600982bf014104960928095014e2b7c0e3837d0a7e370a092c2bf17e60286b6e8bc480ef0afc0538699096a48e42be84bd0cc2146c1cf405f857e029c58f805f00ee0dec8dc407780be0dec02f8125057e4ec40e88077029e01bc12582490052049405081ac83a34b741848fc081434ec4053942101421b220a7c10300ce08b417740a180f212840fb80a10821049600381c7057e195c3338661024a05640a982f3029e07445c4949d276a079a0e8c15300e609141248fc527964ed47fb414f824a0afc0ac82f302a6124c3308657038e44ac26b8177065a078a092c6610cce195c03981c7057e029c44182ed029e049402581d103ae4fcc0f181d51712079e96d84f083c71984333865700e610243c482e92795074633086570096199c33680a70e3e1be436a81d083af1984333866d0cae01cc09784f12c8a4f2c6848027276a5a0a0e8cbaf086a09249e541c787fe0afcaef8e02836703a45aa41ad8e3e001a0cac345000d061644087370089037eaa480de830321ac43c934482f31fc43ee911b10d64d120b5c03701b1031e063824c829b1204491888a829706040bf8e1882933a240ce8f1c827b425c461909c825f0914325812f0daa1c740034135ab62288a097c891025e04d409dc70b000d01c699093111be601c46c7413591221c3c36a82450c961c92097d22526d10466a6482ea822f184422441059fca3a847f4410183c63cfa07dc42306d503de1a28095068d03ce1578fba81db0ed468e40d981b2036c06e86d10d3a0a7407689c701e645244df80f710f221dc3fa873124024e842d28823137103de06c89cb053a036c0799149137e150c37f8633134d03ce14e80dd0d3a03644e5852701e626fc280854326a503ce293829d01ba1a7406c89cb01ee03cc1b584f526a503ce06c89cb01b6104c07940f7853a140c4de40f3a39e23fa076c29d01ba1a7406c89cb01b603b48a48bfb0a4e27146998e6d097616ac436855f178103b614e80dd01b2272c4df84e1137903764e480d581b2272c06d8413053a035429389bd0a0603748958163182e0dac8e784a3134d03ae1e4868281bb03644e580d5137a0a744df85430a12140c62782c481ab036c20980dd138e18ec06c89cb053a45244df85430a0226f428490fd0a5226e424980d52e59037606c89cb053a036c8a489bf0a86140432294510afe270a06dc9bb053a03644e58c6710f21fd489789bc81b326f406c89bf053a13f496189b70a12004c1b581c91449027e8c486b7013d036614e80d901b603044e340dbaa4e036614e80d91376036c1b581c90a9203744e480eb01da26e42978cdb274103b631c937d2a7a236c7ed40eb8e4a037606c80dc81b7004c06d89b681bb2acc38c89b9039a271a06dd6bf134d0366b2083490c8244ac8a481630a4e03644dc8ab3139226f435380db04fe138c4c4880b138d036e4de89a701b61ef443893e681b3036406e80dfa5ce190435c8719125e158206ec0d92292149c8958163139250044329171134e036e41289b681b32fec4e284af22564b9cb2086410d72557c26b862302ee1b7c4d3869b1002272414e83b525f21ff468e40d5853a269c100870104ba21e4b6696ae81a70abc13440cb8b465b9c2cf40ab815643fc02140ab8836032c30e80d301aa23d407480ab011224ca06ac0ad006e035418d837c81ab032c30e86f701a6098c20d8ffd0c0e17ac49940d3815a00dc0698dd92f1621ca069c41b015a56dcad992eb025a01b484f40cf806e370c1be40cb815a00dc0e492b9015a56cc20d92b92e561c2480480ad006e0722056c0ad014e1bc430785e50dea0ce498180cf06ee59ac88780cb0451033e05397a10de102fe15780c3001902b6a5480a70de2183c05685c1017e46f437a93031bba1f7ca4c8dd8815b02fc05680a70de2183c37a8339260652a40068bb71dca43442988b7a8187269c0eb8462817f1bd4a5493030672029c378860f015a0a7405f84c7018607ec6e1829c8187131c14e80c315063e5492d81d70019032e6e188bb063502fe05386f10c1e4c0c05685e50dea0ce405f40c98b26002205fcc1d221e537c05f40c3ab0661fca6f9387098e003484b82a31e5d) (ReplayFast.packedGroup 6 0xcf440f93af0c8a18ec24c87a10af60b5c03e8ab7071e172c04b406b80ce01ac03380b50032149c5a68375058e269a035c0b5003202ac0b580a70a7a104ca6e958300d61914307863b09320b5c2fa81cf0922055c17881d503fa031cb5596450b0e037c25780ea81bf05ac053839280d71c8c05f4067816a0a7400c853d00ce01ac39180df2b0652e460e987f001a3de4162807f225606a410840df803201ac39180d5976e4292035c067016a02ac0b580190a4e104c307863b093217d403580d5012605bc1688bb706ea137206ac0b5053a02ac0b58019082644a48a284ef0a121a3c25b80d5061e0b442c186e904ee03fa06ac08d193a21a41f9847680d7104c307863b0bea019c05a8b2b093202ac0b5853d17f6142410780d5228a13bc3478c4d00d6007c04680df2b062d2c248865081bf142414e81bb2986428407f406b841e0a74187824d05a2160c0ec86e90b46014c07f806b298606ea06ac4130bea083c05a8bfb0a120a7400c853d01260b445db83751c5e20547f24067815605ac00c806680fb4ddc9de91a307f9019e19e8bb706ea1d2a00cc0b50a7a02ac209845101be1904284806702d6006400880130c3a0cf420a821500fa072c22e816326ee033c06a804909923f5c1a981ab30be41da06ac9a7026a2f7459c8b18819f13cc024890e80cf037c284829d015607240338a850889019e32080df016a14f420980a700ce0ce40f7857d0aa60354092845d1b0a4c1441b802700e22f52033c1c901be142414e86410e6e019c38c81371c924d3c1e6849707a9019e05a853d0c821cdc0678f47014e072414e80df0826044437286e90bea019c8a284ef0d1e12dc2c181d50396023423b8d0b16b604a485081ea80cf02d406f829d0392044437486e50e6e033c05386410a7a104c54980d5116a117403341118a120304487900480cf040c161801d0cde053c033946726264f2a06ac641016a104c35b934f054a09a437281d0819f029c32080df016a14f4209861d067a10542ee85f5275e12743c581cb096e040c8cf82ef00e25154a3384a71b0502d60558413016a033c08882d50a42147425b89b503920de444b8fe901aa52a41578fb308663b942a58f7881ab0354ad992c085ab044406784130c1e18ec166c5210a3a12dc45a4111819e02d48a480ab082605ac8a3939d04f208a40b99705015a52a434784b7059a183c31d84990bea14240ec82d11f32125c33381112d56584c5db8fbc85a32d2c248893e859b02d4055816b0e4602b2067cb3b019e104c307863b0bea102cb8284bc819f072405a914901561c8c6a38509019e035205ad1490156104c702914724e614842d485090e321a2416881c9059a3e64840831f016a37cc908858f2f0210ca168c16b29520042166d147096e38148a485090b52104c2908641039222c445a42c786b6137215dc2690f150a7ec66871e852314bc29580a282cb1eec099854502ca541a055c0ab053e004c14e82cb015600dc14889d30a020acc28483051b5e36cc42484ab13a10a4615d82b3059602ac01b89db0d46046c15086290522273c2dc8bdd05720d4cb7191fd0ba2352a148c11b006e1144559829085770b1c165829f053a140415d42c781560a7c38c9527059600dc4e9829f002602aa159c2b305390aee38c9527060a60f2159d2c3059602ac01b82b32246215489f9605134d0ace15d82cb015600dc0c686a3134e0d34b4c9605029a1edc3d682fc853f0a7416580ab006e0a7c24780ab02ea0b2c01b82b3239e2acc25c912b0bd6269c2be86e90f1a216433a89911806263a159c0ab059600dc7b6912110a6446c38089a6853f0a7c16580ab006e5f2c4e8954b10a6446c380811a853f0b2c0558037169902ae1be80a9815202ac14f82b3058e191455980df093e286c0e6922b0a922782163c50901560b2c0e483051eda3f22159d6550566149c0e48206856702a42e98719015607245038fcb25de4de47e48ab30a110a7e055836a84ab4d5422640ab85960c1405480ab0392081c7e8852d0e32095455040df81be452497386e1163d02ae16381c90596149c29685310156108404280432b665b0cb3f97a50a120cecba98052810b072421080432b66103404297a4815702a42a48545015614c4296852700865b0c1a785b6815714c4296852700865b0cb3f9711193e0c7c93940a9814a0a7c15982c70a5a149c0558c8d0e4602a4b618faf15fa4e2a163c1c905960c14103c2071fa10ace05282cb0f3e2a9214fc0a50596123a052c5f90cfe0a7c1b582cb0392093c1599191060a3f447e682070ee21ba449380a516f255945ac429f8cfe0a7c1b1811a853f0b2c0e48363053e28ca159c03703920df4391813f000e3f4487f80b72b7a56fc25382851c910a6e84b909b097e3bda148c1cd1cdd0a2e50381cd00850a2664f92c3184109dea618bbc84eb04a417286ac84e70abc30a42698046007408781ca84c33d5c0e9860f073d0976988800884934c44748831f1d1d01ce0a1814500e60094011820d01950906a918d2684632de41af422f9532011a116d00b033e3cc2093c357024d089e1ab827284370df429685331545084601b94dd2b06086c2098bfb08ee512c32087232256560c0d5985f0422011a10dc4730792029c275813911be13b40d3804508de12a410d42219cb2394c2af8e54843b)) (q (ReplayFast.packedGroup 6 0x1c6402092390d1e1a449a793551f4658a43078037014e02442008adb29d201bca2a85c504ea03fc178817302de07c4002865481230064a108adf093d01f602080370082004c7ea80530a120a142578ab326aa1ae4b9987af055e103c58b406b808200dc053942101d2227c47a84910dcd019e02080370032019c127806b15665ccc646804b0e0e2b8c04e847f22ba1f943b99111286a058c08a810709de01f43748091059e348a048ce31024203fa03ecbc5222d01ae033824f008200dc05380190a123ebc03594211fae50ac85a8e4d013a039c635406b808200dc00c833915c63ebc284806b191a01f437487950a123ebc0358041006e0ce4033824f003250ac1678707013a11fc731407d80325c1480094dd059e03241e8821e80d7010401b83391f5e1424033824f0a7a1034931872322ae05cc0b7806b200640042a0852d199d01ae30d96470e6a2d2c5ae815d127d019e02080370032019c29e8ab3295214247d78b29163a2cd4296854121f9019e020803700ce2c4419e86930e0d019e6468041006e00640258ae312be11fc977986c809701ac020c04106fa07240338019009602ac06d807d200e5b0c042c5310a5a010a03ec04b039248847ed404b80960df42a58549008207240338019015626ec5f18ab326aa2f2c24f83070a6215947ff404186fa019c0258019008215142a480ab17b5010603386d1008202ac06e404180ce07241be8fdb00823fa4025813f0dd213a4803831f0a6214b4042406780ce029c02580410032072403e8097014a12bc55984870d720a74812849f021e05ec026809101161ba43729781038e4a2c3868104814b012c03381c900fa025c02080190152455c90880a48153019c0e4837d0032031a052c3732622075a04bc0a700320ce415f81ef0afa59fc58f82af2e3e484424f9777050635c203ec1c900ce006403e8339057e15f4b3f849f0e460df40ac8e4880fb019c1bb81c900825242033c60f0096010400c80670e3207241be807d06ee22f419c8d470afa05dc0e8407d9fd209ec2a48ca713fa14b426e40678c1e012c00c9263263626b40e4837d00ce18e49aa8189026e14240298fa30286384424a881509e5019e0258d410082006457183770a92434a030cafd1571012e030804b00ce01f404b80ad00fa025c0e4837d00820064052861b081a113428485670eea2c8c38682cc814b025c0e4837d0032127c1d440978392006429e849f0616142404b407d814e07240208019095e2acc24386b9093e0c2c026818511023f8c04890250e1a1b940e3406186d60724055804b06fa006452e806714c6030424180611566127c52d85310ac9018652f850900c1019e0e4804b0e3209549aa879480970df400c836b0096019c54b80a914ce029ca1092431512149c23f8aa525de15a440b87e11f124604560979b10be1cda033c1c9016a012c0e48041003215f403e8067151a1134896407d857e0ca4a0240678392012c7ed837d0032151c0528a8b14ba4bbc35080a71a1e2a44315812680970724020801900fa037c025853d081a148418f96c3151a3fa2025c37d01be01f41b58019009614c43578a7c80970cec19c81c90082006426e831f0096019c2578851020e149437485eb1685037e03e83390156299a03ec0df1ede01f206fc1c9016b0df402080b50a8e0ddc7f440b5803226aa03ec37d003229ec3578a6a80cf2a34911404b8bca1bbc29040418082464403e8041016a012c15f857d0392019c1be40b5808201f42a9889680fb01f405a8896818f127c2848052816b07241a4807d0082006405a850926ea412c98083bf204d02d6020837d003259fc24f8052812f11347fc407d80320104b3f849f0afa07241be9191057e019e0ac8052808301040e4834900ce0df403e9853022101f603e8339060a07241a4837d0dd222cc284877080fb0d5481340678692019c44b87192431019e30780670692171c192839f0081019e03380a70dc644ea033c5e50692019c19c85c703920df418285190de21dc42f2834900ce171c28c86f1067201f438c83050392103419d972b2aca08c203ec5c70a320df40e485eb201e1c8c7cc937d0a11019e2f58349112e1c549be86e90e32403c0e483a906f901061aa83572e81006605a80972256142414e80410dda1ba437780670392006429e8413228a3924347807d0bea18ec6858b5b1c3a249203ec45300f9025e05a80410dda1ba437780670392006429e8413012e4dd4284828517f6031c18082a70a25031e28484fb0c4218ecb048cbd20320ed4abd984b0b3a2f2455e4097816a0a7402086e900ce072400c853d1c92031c68580970c7e0b9c23592951c1613c449240c78c76025e05a80410826019c3778b990dd2072400c807d86ee225c7f54041816a019c0e480190a7a104c020829d00fa56ccafc94990206029c03680970dca1c8c31d88b500964c84a2540978de639243078d0a80fb019c00c807d098644ac28480412986019c0e4801906ee0644085407d80821aa4096404180fa019c0e4804130623f02020c07d2746142403380192992220c17780410d221c8c31d856080fb006403381c900fa025c622806703920064025837b112e3f4a04bc7231fbd01f6033829d0392014a033c067015605ac035c3390d25019e05580b502d6029c00c853d0826019c035931b0c3a) (q (ReplayFast.packedGroup 6 0x1f2417a42578d72264a09dc6b705da326c35c813b000e095c3858b2f205a2b62176c6b9066e00f404a83170a5e505443887c905ea0bb41898ad885eb0b1cc0d899285db01f412bcbb110e21f24436878f0fc21ae401e8095062e095c8ae8b8100225fac527403d83c200f209dd35d066e04ea172c33701b108e635385470a5634ca119c2090c5e08ca067c9cd019e3054299811b06a60656bf79414823f1ae416a8011115e2df48959641048605bc0da86c68073104c2068039184608ec08d811f182a1a9c29a896080730b94209840d0c8a00e40ca854914da08e40888a690d4e258408d4195832a303c60f811b0a5e229a172c645201e104c20680392455002600482e5145109ee3d5935c824f09ec6478341024d07a6afc81e880d701ac6f542eb83e2142a174c19d1d210586201816100f10b960c685db257d0af615e80e081871c8c170888105ca16fc28b82af0e1a0f2c22180c305cf36644778e3685cb220428b85c685c307641b3429fadee0562000c001053d07a600081e884830004120421b8002086a07bc00101ed06b600081ac805b000401642d780021e42031c00100c502e600080b882e300040b842d580021e6202ac00100a90b4e0008bee85a30004a9142cd80022f5a163c00113410b1600086868587000429b42b380023142153c0011af10a8600088ca85270004a80428f80023c62146c0010b650a2e0008e2885070004792427d8002403213dc00112910896000822484ef0004af14275800225ea136c00108c109860008e1a84ab00046eb425180023722123c00111b508e600083188463000448342278002287a10fc0012ab9086600085b4842b00042d6421180022ff2107c00119dd081e0008ef084030004b9e41fd80025af20f8c00115c107be00092cc83d7000438f41e180021c920efc0010e4107660008344839b00045dc41c780022aba0d4c001174106560008c2883170004658418980022a520c1c00114a905ee0008d1482b300044ce414f8002284a0a5c00113b9050e0008a08827f00044fd4137800228b209ac001181104b60008cec82530004551412780023462092c001159904860008a30823f00046254111800229e2085c001158904160008baa8207000456440ff80022efa07ec0011a0103ee0008cc281d700045dd40e78002349a070c00118b5037e0008d2081bb000453240db800214fa06bc0011931034e0008a86819f000460d40c78002290a05fc001157d02d60008ce8815b000466640ab80020d0a054c6591095029613c851f0e7e148434b97910be6077a04fc3ed07de3fc204bd129239e2b742bd4029872a12dc014408783a6021c22f40918002110203ec001068d01ae0a58ecf0306389a029d35d2ef60cdc48b404b80020652024c001013e1e62020c0010e42034a01ec2af043100c607c8755023d006601892f0800b0dc49b440038e46001a000c00331820002001c003000a012c05580d8800b000c14e8001003200144e789cd18062742002cab300060a740008019139e03843188501044e2742001c041006e000400c83570006476c025934c80072ea4000c29d000200145a6804102ea00040028a0b0006267cbbd879e80070004002801913fa010401e89ed039a28bc4d38635080e11fc505860b0472012416b8339135a32240018a151f5e14246f88def0bbe4a6a024c001000a123a01ec0010e76001600c8005007a0b3ca6e853d2cfe43fc1d786e330e100f600280410026006401e90ff093e3e8c9aa962913a613cca6983a6807b0014020801300321c6424f88a1296614f4b3f858f134e030c150833d13b60acc06d4005800a02940208013003202a414580ab25de05ac053803d13f20b5c4f48b1f13a61424455403d8026062c01e40058032001405580da800b014c002931b017d0016a5c958329ba010402980a700260064002987f0122012437482792e0a0b0458f89d307a201f40d7806a80fb61fc93081a700d7030c16940498082560ca6e804900ce617c0f0406782ae530cb6c83aa800b560c0208053014e006419e942101f60014024c70b03564e1c01d4005867a0a941fb93bd026a42ba000c041003200dc053806700260014ac194b900920004029807d0122187419e942100d64ebc01c94c104fa367c12381cb03564e1cb7a4091ab060064056987f0506024429386e920820a3a048c28d20b6157482e407d8032498c98d987f012d014e38c85dd00a50126a6e8019059e0ebc38c9262800300140208251000a0004024871900a71b3c1304049800a010400080ad0026012448790ef210e03f405b40498092024403e908300a502b68ab96790401024607e9087297e14ec6544001808200dc053833d0bba50840488001215a033c4878ca9080e17f41498fec8123010401b94a90a4e4c6c053833d28421774009801901ae01f40298c3e80fb150487784fd1ae5014e18b8ac70236610c9144005808200dc002833d014e52a4293809100a64e8ca648206800b001423e80a500fa02a629e8ab30751029638c93551131025e141800c80fb001400c8041002600e407e847d00a637341418577120a0032002c041006e029c00c807d000a14f4559926322ae61c4284816f2ea61294a59858f025201fcbd285010a824004136852d1945001600c849f0c1e1c6431c80050b02221a002c019093e) (ReplayFast.packedGroup 6 0xc0c05f416b859a04a497786a10d8a214c26684ab0a1205ac04a826d01b60724800416b81ba0c1415c8322829f2a2c1be81890a564bbc0a7986f0311053e0c486a71515052610881490df606b40f5831f06ae4d020a5c21b06d505261be814910ee44fc39892e314da0d444308163095e0b4c2eb414986fa1bec44b91ff267e0524353852b0296487c535414b97f617ba0a4ca9f17f62a2a085c18301ba1c0c0854143845a3faa076c0a70d12091c292406580ca1a74076834906ee0cdc01c97ef269503b6032812d0d3a3e14552833701da505c52b412d86aa4d02032c125025a0d541c08dbd0f8900e603281ad03b200e40a1835d00ca07240a4816303d64f5a0a4c07d03b2002401c414381da019459440ed85ba21c43e497eb0071026604c81d881b3337c9d54099910201f201cc039013102f603e81ac81334cbc5224039807201961be8065018a14cca0a8065013228dcbf7409980ca07640e4835506e63f4a032c1c900ca0b2c03e8c4480cb01941c28a35014e0afc58f8a3b1472609ca44406586fa072405e809900fa0194572409986fa03642a289570132264206cc2bf014e2c7c0e48b1315b202ec1ac8249001102f61be81c9000a19042099607017a05dc18f842d06523f6c2fb854501b2078c26788571325036606c8acf15d253cc25785ff17f621b44008aef105603b209dc31f000d02f62be80b9801201f201cc29d002603cc01c8013009607640f0863901721c5c152811f1f82543405e91951b2d02f60a880bc823f0764c2f850f1fa63f5c1a590148173004c025803903b21c2c05c985f0a1e52fc7eb40b99f8206ac01d4039802600e40538487163e05cc02582c1049a1ae40f088c5017100e60098037007103ce01b80c4816301f400340a5800a462204ec1c9201101fe0ae881d2a1e519c05240439e7207ec0a44009853a08440c681c900121424145828d1ed2400c25b8193028a3caa004c5f9008608440c681c92ef614cc146868f00fe063406d80b1001101febbd80a7031a03cc04a82af08e23d7404e98a300fd03ce0798b3527fa2e8a079c54512ae2ca49fe8b968087010c2fc829c80870a740c681c92ef6029c021812102b2050c0028487029e269c27e829908e204cc7958f1f26ea53641564043853a06340e4977b134e047c113852b0a5e121c4c889ff00860a642a2809501e5047e14e977b27fa267c4c884873146264a067c6130cc20b82062c03905c5025e30982bb073d01962a48fda807302b401c40558a56264201cc29d00aa133401c836b0a8a05aa01cc0550072276c0bc8097019e277c0a580150962273202ac0cf13be025c4e9811f019e277cc5d80968073033c4ef8097018a015401c813b13a61ae48958ac304d22a4c03282c88277033c4ef809700aa0dac06284cd0a021514284813b114500e604b80cf13be015401c41799aa6052a04bc14b012e27349d0859710d5025e4e780cf13be031420681790a9215041b589d304ea2c7c0328181012e23120c0c0cf13be052c4ed821913d627620b5c16b13a505e60bc89d30a02052c36589d104ea14242558e0110122d1ca3e89d701b20ad41cc9377131505e6206814b0d3a033c4ef80c50d722c7c887953d04d2019429389d125de620c4ed86390c2223149be81d1012f077404b40cf8296274413a86a705da274c2a18cc7095613f49a3817922c606044ed84c508fa1ffc1cc9183076a0bd40678611081a08e4224898b2c1e4c2ca8288652cda273a17ac9d105da274c2a1814b0d4e09d40c087ff23060ed49a3916308fa331c4ed929b05ee273a176c14b13a21a9c13a82ed139e343463380cf10ee08e4398930b13150bb64e8814b0d4e09d437d8bfb2292276406d8239131618245f286d28473052c4e8827505da4bbc4ed85fb09c208e45f489d30b72273a176c14b13a2269c17689d7108a621a176c14b13a209d430f80c505da273c49c88af04860bd443592e285eb10343fa976b251a274c2d28eb7190e1acc3c342ed8a8e0d92171c14b2586050a11cc23913a10aae00281e12311095e06d85208467029c171420b84161c5438b8001000a16341be823302220d2c28090cb0a1e41ea119c37d01320daa105c71506fa1c5c00080050b1a15040c4832f14d502b634e8a0c813f08d49c340598b2a027c02c90f0813b0aac105406381fa040c07580fb0466037a002c06300260274002850104ad027600280ad013a0b1e299931f2f85095e35c81c906d604ec9cd8a52815b1a7404ec0050d6e1ae405682570a8a150400981c906d606242808819018e435c59580d3013a38ac2878e3284af001435c801302d70724280912c815b001435c80ad0a121404009813b8d0a0dac2a281331ea60ee480140ad800a078417580ad0392402c2a280c1020502b61b8935d006d001600280638d7216a201ec2091959001635c80050026071cbf587c50fea44bc05640058d6e1ae434280050d3a04ec01e816b00260dac55580630a661b5cb49861f10d65d64554416b82d6297a01ec6b9000a1a7401e8ae9282e2d5a01ec6b9007a1a7435b868504ae4d2ca0b886d10d62e7441085230d022e6a12bc6b90276004c51d413b831a0014182835503923f443858fc2800b1adc35c869105da326c09d825726ba001438582c7141e072434a425782761ae401e8095062e14bc12b86d910e2)))) (q (q (ReplayFast.packedGroup 6 0x596115801a82c3196400d414f87a6006a0a6c1d30035052e193801a826f18b400d403f807e006a09ad01f003504ce322900e824b3d5c00d41239712006a08fcb7d00350456799801a80f701ec00d410f8fee006a082c5570035040e10a801a81ff122400d40fd943a006a07dc939003503ae1d2801a81cf4af400d40e1a432006a06fc64503c10366333801a81af198400d40d38cba006a068c6570035032e31c801a818718dc00d40bb8c26006a05cc611003502de306801a816b126c00d40a58ce6006a02ec677003500e60ba863b00b900d601a89a70072004c5d6869d0a661b5c43887c905610176871822b052500e69978035806a004c0d480ff0452150c28081eb318500d601a80391e1203fc1ab82bf014e343c51e81cc807300e429c8039016a002402e80a502e102d69ae8034814b00d4004803900364d744d382290b5e077c0058ad88073002401a80390005017601a92b300b900e6004833702e20cdc01c805d83c20baa01cc01b0692269c8a587d710c90026009803900120a4c05280090036127c58a81e103923ffa01cc0b505560024052801b162a127c1b881c913610026009829d00360304004953d016a0c7c386895d00710026004829d014a006c2fd801300ba142405d80b9149a151405b8d3f09062dfa05dc009053a029400d85fb0026017452780b71ea20e745c040b7853a004c002801b016e030205cc0090d4e017400d950310de1ccc43587dd053a029400989a7000a03040e487db0db613f42c8942d029e40042b48a47022a1904525847d018502de3209607149600e404cc70d063e257405c4009814a041402e801b0012257405a870d0181002600981c90df6024400282af03e23ee47d8809900fa145c004405d814a269c13e805d020902d6002820e807307241578fb1003607c4151803880ab0a7402a8158814b078400980cb014a02dc37d80b50a12001438980bb0392387435a8e48817748446fc80ba819716a405bcee325ce001437d850d0786614c0bb83291bf214640e4829d158602d44008e0b09ce55a42528e48816b006c3148091029e1a742418386816707b46f040a3833e0ba2039c517039501a60cb88ac80c706340a64041846a058200ac01505a9006e00d80410d3a018c4878073154201a41868013016e26946754069803601a40204073803608ec0318ccb00e630d41b080a280e7006c0318ccb0476151400d804100e6281c437853317a1028e0628165300d01ce00d8041140e14cc9d593630db22fb43468cdc80c7018c03980a3015b05d410840a3803615ca039c0630082006c0098069815a30d2031c041003608ec550807300d22fb403180d880d31ae400d8aa106aa010425780a7090e17344408aad0bfe043c0b1910f186a0adc11f85270f7a45c499888710f821a9436c940107062c94051829726ee07e421f843500d101ce00d823b0bf233aa031c5272d860a4200dc04130ee006a020c041016e0c3416b404180e6018c25780b501f605ec0208525081a403c15391c08083058c03980e7016a03ec31880410206463443e877706da06940d180b30262077c05dc1c91c1502d607580632256058c020810300e6039c5fd80df27d621f43bb887b10560dbc16291490a4e34740bd83b5034a02cc239847d288d01ce0bd806300e6087c07d407380e6035c0208063039204dc05a953d02060d547f480bb026a21441238bd88177010403184af0392040c1aa8fe90d7222041b9407388a2010420d903e808304dc01b807301ce0104168407380c612bc053807300261ae424385ff01c20af408780eb03fa058c0b982c1239a1ee441580bb0c7a24da05dc0eb00c6037c8e982091a3a40c41da923480e704dc05b806300e603ac11e82d501f618d435c830d006e1e4c0b181fd104a1ee43cb882b0432037c1048d1d08b20a52039c0b7061a0902031c07300c6040c05d801301cd02ee03980630206010401b813680831bec959804080e70904031810305aa03ec07080fd02f6150406280eb25621eec3998a750169018e07e817b0a8a047c07e818d02f6151409980730176018a039c0fd0266048c0738073031a05ec2a280bb81a63d2a039c63d01d6001407e818d02f6151407d807301763a0406888b70042032a091c0fd0aa204cc0c681e12a9d047e0708575026d047687180c480ef01dc76c411182a6515418294671abe01e2085c231031a12dc108810b028a0642085c18d06e50396072812e81bb175406240d3a42207d48a240c7a482048c3ac811d0bd101860308aec81230244092405180a235247e940bf8072031a028cfc1060a001c7e0800100a2356457840519f823ec400381eb0002143c7eb820f000a3f6c1658e2d1e4617c426985a925de120476a82df00a23e74129811e8123024410380d3101a040c0c1862901ba54a405f40dd8122078406e934f04ed037604881030306034c40697610ba2078417582070222217c100810b0b360372088c0910206060c40d811081a70df406987b902d5034e0488103029612140698483029e1f1c13f80c7040254620a5c7b9029605ae08892b10305052e002814b02520dac40b876f0ad213f40e384af042222040b1933701b9024609486a125de0b34002837d0c721b1442987a902d6071c257937d110208ac1a480dd01a6461c10280912f6a2fec0f285a5029e) (q (ReplayFast.packedGroup 6 0x3fc06480db012614640bd80a3008a24fc1c6804f0891032655d81ba816f12bc00580b7228a44a496c8422816f12bc35c80d301964df404980b7063e061405140b78016032c9be96132f0102c60538b4880f3142425780cb26fa1ae403c85cd010501e628486b901964df403c80fd01620324068938f095e4e8c0bc95f9016e02ec1018119258e3f02068c509095e034406d851c81a30c7c07985088193084428440b1819601e407e850926fa0dc406d80fe80f3032c055850926fa0d2425786b9053a13ec11b85e70be616fc28e85250a4e058c04980b100f207140768b5301b6028c1218269014a10d4338865508fa0ed42b48817102620ac89f8315023634744ec40b183564e3a03cc5e70196142425785f30a4a4df49d19375016204540528079263205543ce800b00325e02058c509095e17cc29295f901964df42df93a326ea0ab412c8119014502ae06592330a1100b6016957302a60bc2038c0050d721adc00592fd2f3a0724038809481331c5c041c0a3002601a40e48247188900ae04c80db000301a404c80ab0386038c871840d0146031411880a709de1a3c44980010056431c1598e5a8057028c24882ef05e2076413782711d0a034474e4001a1c6028c27780010452031405581c301c611f410e802b0abe3e1c0be849121460984110402ba1c6028c27780c50156070c07180991eaa12440418e1305e207b403940018156000403488410385000603484f10386000486990cd1f1a3d2401590c72a7a2e9a04cc0b11f16433c05580990016070c07180c902fe574c78340c98b8e0312058c10724c202c4b88939d024e07bc06483170a5e0d02064c5430a9a27ca058c0ab0132002c0e180c9023a002a04cc18d00d1020601880b080b71a2c053805b066500be053802e80d301a429284af03ea07240058e1d010215f403481c9001602ac12b809906f5020603481c90016042c290406980d2072420985eb0bca002c5c1842280d301a4086828c80d308440a2405b80fa00c602d803121c5016e0188131060a052400580690392016a034c245029204c4182803100d2002c48f80810332116c7af4081848a05240988305006201a448f8fc280d3002c03480811f8606847464081923a605c9bd4069820206840cf8e7a80b719ac7e1403182620c14018918500b6002c0348bb501ca5df2034c05b001604c40189185060a0724bbf405b826200c48c2830502920c340c68037002605b407c81ab02ae04ac07a81eb1ef63abc7a1808102d21dac3b687610ea201a484796a5212e134c02d4031825e00c40b6c1b101f3004c098830503d63f4204ec08f08ca5a8a018c12f0306052404e8131060a093c009818d061a07ac7bd8ef71d5e03e404081690eda1d443a4806918d2423c7238fd1035e5374ac186051bce22fc14d8030825f02740988305001607240b68131060a09140e48fd101be07ac0c380bb02f2104c5c1409d813a06dc072409d8262091c349800b0262091c1828245053a0724bbf9211298e099c04e812f044a3f4204ec4af0139060e0988305006e07240c182471f81060e0058ed326be05b60ff8f5e829305240b68177802607aa0b6c131060a42720a4c1c902620c147e640e5863e4d7c0724131a492037c1228337237204c41b881ea8263091419b91b902ee0dea094c0bb0301044e74b8fab050e3eda07fc6b9221e03ce25785cd014502fe00480c4815706440de800a814703cc0e480a280af002c1df80570be1028e18280ab1f8102560eb8095033502760f996a72e91025605181a11ced0196005806180c201947428095031200d204ac18902350196030830d1d0a012a030c009025100e61da8f5b29aa0e6a005c37d0016018401c8a4706a60dac299819480c30184032800500720dac107834906fa5fbc761406580160c140f585d280c30df40c18a6d0016060c52c803925c6140c43587f52241002e0c1800b00ca29ec01c80610bf61a74b0180df10d61fd436186ab2fbe169453989d9277a1c444d180be80cb1bec030800b0072225c1d9406180c200e40c1800b265e29ea030c061019600e4b0188710f920194c50813080cb018401c960310d61fd434e837d0306002cbe18a6e80c3002c0c180390c02182453980bf277a0dac53685a5291221ac3fa92ef0d81002e005803906d6018404a837d039207ac154406180160dac15f80a7058607240308b1f0a121134800406180160dac161804d83d60272005c00b009a05b401c81ad03d60182026c04d03d6013400585270d7200e406f9415019621c42c48716809b002c03286b902261a5c026406586ee225c9a0406182920192005c183001629bc1be836b00721a74163400b80c253c40054061812a036a005c0bf00c23a140054061839207ac805806101fe036a04ac0090129060e1b5818300720c3410d96ef1eb1060e34e803882635904105412981be012a01cc03910f21fd4aa58128812318ac43c87f50f5a21ec415835705f60bfc2cc867d02620ed41e286c4807302441ab98b70305006e01c801a8013191400441979052006a067c0cf0035025e04b801a815302a400d41898c8a09ca043c08700350606321801a81ef03dc00d417b918a006a02fc05f003505e61cf801a822f045c00d40a18142006a001c645000505de366801a812b025400d41718f42006a0b5d0d70035) (ReplayFast.packedGroup 6 0x4ddc2248fdf27465ab41428180802b003c000801508fa002c0348517053a392428493750052029c119801b09ca169c0c2808b1bca025200dc00b20320cd2000c01503d6009ca6e94cd005a072401b818d002a11f40008349035606c40d78417051a00742df827b006a019436780b90036053c07e80c300ba00cc2568cad0b4a32cc01e884e803b12dc20b804b0f1621d40198473095a0a22000c015003a072401394dd299a08a4206852708fa438c025861f000233142c980232732124409e402387224cd401984ad184224ec0c58cb32202433437e896680030724871804b29ba533401680370452560c277802301c6247c2488001005e098455a85032e41008e146802d006e10340e1821702a201cc8de846f016500760e4840d16960094011801d0d6500be017828c807363045634027881a11f4a5c8027005a0724ac194dd225206ac01b81a700ce516c5e24027881a0724ac194dd015a44a40d581a700ce0764a2d84f10c3e617c01388e304c21122016c0410086048401c800b06da00e40348043007200ec0f581c9005a4d0201cc0c50082010c09089a70072006c01d8159053a04fc2a393e910fe1f244884041809203140208039053a00c40268543009e015400d8365131d013e304869d053a01040268543134e18cca88404d80820a7402680c5006200e44c9869d0c1230ac00d89f0809b013402480c5008205d435e844b134e016c6878701006226641048090809b01041ab8609009203148e78405134e19ec5c740498082002c1ae86fb001e0dec9a040418082010c024822700990126020800b0a4e15e2021c0390009010601c8041000a07aa020c69d018a00e40cb804100a6267c6a4871b134d010606280310072001405e4039807202fc090829f007700c406240398bf60a7405f803914165f9c36e4039818a17ec14e80392e5e21dc39886dd0c4a1ec41728006807302fc742403380720e6c7a684d321cd00b61288fde805302040514015800a004600780c10539003e0f580df000b001403480050196003c00a802900223f0200cc68f0519004601480050022005414e8041019600640dd8267013a5a8c292808d0d1e048c3874019800a00440658015053a06e400c86890d1e12bc25b870f166601d493a802d127600cc0028011082e032c06b8fa3009e1e2c07b40338b861442016c041002a3f24014c00500220c14a2a9467014e121c277802905b600b4575879b00660434385864f014100b6065830505b60b64a338005090e105c00883d1014e0b2ca2a8015053a01040dd828d17d616f4ae4868f003e023c0468d8d0e1e55b4054812300be4e5cbc28dab00ee0b9c02c9669079635d477480c68053001418284ef090e0044014802c802305c4008402d800a0054146868f0376004cae4893d01b900a6ab98110802b001402086fb002a00b49ce851f0a425c4408384b7083211e4021802906e200ec0ae945528ce027cae584a1026900ee28f802f8d1e00ec0514029802a1bec0208005005a4e74b8881070a42106428f84b708f2010c34780290d1200bc03f8893051d010e14e800b04d6059c021828300923c6c743819d1f2101260248f531cfa15647a74049831e064c75f402d800a00b4017c01300d100b60028417005a08c40ec86890d1e145404b402d80321a3c25b8b4b0d2e2f140658098803300141464015800a032c007c71724c21a3c11840058082032c007871701c21a44002801524e649c42f285f3081a0064016802f2db22f14051402f9f2e0a72016c29d005a09e4062800b0392021412e8094805b0a740138f99044a028c0f9981903b1009eb6c985f051d006600780cb002a49c42f985e5005e0a740208109198a05040278f98802b032c0078717000a1a44070802f00320424ab9814102a6036c0bd80a3005a005417740198196003c07087170d22001400c85190d1e0a94017829d0082036c05180cf02f6024c013804900a20754170816b00ae10d405a86b307ae2862028c0cb0e2e001405180e1019e009c024817b0a322c2412c805080931a44a8695d505e5009e065809302f6146438b80050d0a038415281c504c6058412f8243026e01c435981c1314a03acab396a300de17140524019adb2036c051985f178a05ec178801584be0712007c78300820a7400c80cb02060124387800f0146033c058400f81960124020829d005e006408185170a4e0d240b180db036e05cc0bd80150146011411b8027049a01b40a5800f05421a741908367158e046c12d8112801f145c051800f03ce0d9a036c23701961c3c14e85270692058c23e80d9086a02d450c83d72f6a3f14007829d0542505434e832110de2b1c2b1404980820a7401780190196040c28c85170d6e1c2c72483730092036c0b9816f02f610d405a80a307ae0e5c32a878b03aa03dca8695d50cd100663c18018809f03f437585f480335c14027802f053a01040658dc31f321c2c06b809300320dc413c80a30582029c022851b0246025c0ea82510b0500666e18f9901ae002c00c84951d320a2c141853302ca0312027cb3f005f0104065937d12ca06d4027806d005e020a027c0cb26fa01044b281b5095e60dc14e95bb009e14740818104809f1464206841319e63e62020c0cb015614249ba86b926fa12bc03c80d301b20104b2d815502b6057c27c80b706e2))) (q (ReplayFast.packedGroup 5 0x14a9e840d06ea2edca6680012732004c0e74001801a003c0e4803704f6000c0028bb706ea005c0038001002210fc21a8e9c802f5c44003401382a200aa003c0db0026003400781c9006e09ec00380110006001408f810706ea2edc167822929be22e2009c00d001e072401b827b2b06537400180bb08de06ccb18815101960dd40e1400f801e00240068069006e5dec06d8012801f00240068069006e5dec003800301f61e9c007401380222edc1ba848c801b005c00380110006004c03e81d904aa0afc00480192c1e50ac0749647007e106c05c80fb2b7600c4010801f0112030c1098d7d0a4257ec4a3843f029e218ca5d81cf111e026c847800d106212b40a382228033005c0ec800900fa001c12a8013002201a40f5985f29ba560c0d781b11ce22a643678035001a39d4741802705022ad2009c0110012007400480070022000c009807b088d004e009801103d634e2009c01703b201a400981eb0036036a00bc003000a06b2007c01106ea2edc1e740078006003c00380170032008c01281d900520044034801303d601aa014c02503b2092c00c800f005200ba018c64f055900be0ec800300d2073c367801301b60544afd80e7019900a600c800301de03c40a6817700d100960348019001e004401b8bc50d2217b438b81ac804703a49ad4019801e004400c80230baa583c0df8068804700642f6800303b2092c01180af087a03dc0f58086804700440348013003b07ac8e14019801e001c0018017806200145db400f8006001400881eb0052003c00b8fdf03ee012a00bc03106e9003e18e8374800f003c00380170022000c06d810f1cb5005e0088df521a100460348019006e00440f487930452000c00281eb200a0a2c9978fae8023055c8de8acb006e029c0018005002207ac0924011802e1492004c005000700440048025003a5b640ba81ab034e3a14001985f051e008c0234025804a0a74017801d006e029c74280090266148489480db0a4a10ecb38868f11262ad401c8fae805f00bc0128374805f00945db80091d0a0a74a5c846c804b00bc00ec1c9001300cc034800b004a00247428031003a3f7a019c025005f00c40304025853a037c012402789a64bbc031402581820352011d583041900760ec825100123a14096401588de02ec0a6916b02510006000847d001e005400dc29d1c924e8ca64829d1c92006c7ef8509042205bc0b984af26ea4e8c0f4802d006e0a1400e987b027213e434886bb05e2594c02e826505590076257840d0ce2195408b81db2dfa59da00dc29d1c9214241088173005a00dc05684af081a13941fa8045071a0a74724804b0c3e) (q (ReplayFast.packedGroup 2 0x14003400b800200240ba81c88013000c002800b0012055c051800329ba560c0f58acb237a0054025400b83d60004004891d01460724ac1985f035608ba004c00903d60352003c0070016225c0f58fea80170ddc003c1eb000204ec000800b08ea116c0a140018006001c006800f039200dc13d94dd0176) (ReplayFast.packedGroup 0 0x2d001200040ba800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37008 : (runProg 6 (evenMask 217) (s37008,get4 s37008 0) p37008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6551 := (m.poolC false [29, 43] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h60 h64 h78 h87 h91 h96 h106 h109 h111 h112 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u28 := (R u60 (R u32 (R u27 Z1401 27) 32) 60)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s37008 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3721,(R Z7479 u16 16),(R u1 Z4 1)⟩,⟨Z915,(R (R (R Z4861 u78 78) u106 106) u112 112),Z915,Z915⟩,⟨(R u68 Z1863 68),(R Z5401 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2758 53),(R Z6677 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z3978 u78 78),(R Z7708 u28 28),(R u1 Z186 1)⟩,⟨Z1128,Z4993,Z1128,Z1128⟩,⟨Z2033,Z5676,Z2033,Z2033⟩,⟨(R u57 Z2928 57),(R Z6914 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4414,(R (R Z7847 u64 64) u111 111),(R u65 Z415 65)⟩,⟨(R (R u27 Z1367 27) u59 59),Z5111,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨(R u60 Z2248 60),Z5812,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3233 u59 59) u64 64),Z7139,(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨Z661,(R Z4747 u78 78),Z661,Z661⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R Z5259 u87 87),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64)⟩,⟨Z2582,(R (R Z6346 u16 16) u64 64),Z2582,Z2582⟩,⟨Z3496,(R (R Z7359 u30 30) u111 111),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,(R Z7577 u64 64),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R Z4889 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1939,Z5533,Z1939,Z1939⟩,⟨Z2806,(R Z6764 u16 16),Z2806,Z2806⟩⟩,⟨⟨Z250,Z4108,(R Z7733 u30 30),Z250⟩,⟨(R u32 Z1191 32),(R Z5017 u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2078 u112 112),(R (R Z5710 u106 106) u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u60 (R u57 Z2949 57) 60),Z6962,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨Z464,(R (R Z4563 u106 106) u112 112),Z464,Z464⟩,⟨Z1478,(R (R Z5150 u106 106) u112 112),Z1478,Z1478⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z5864,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R (R Z3314 u96 96) u112 112),(R (R Z7191 u16 16) u28 28),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z725,(R (R Z4770 u78 78) u87 87),Z725,Z725⟩,⟨Z1735,(R Z5283 u87 87),Z1735,Z1735⟩,⟨Z2663,(R Z6453 u30 30),Z2663,Z2663⟩,⟨Z3566,(R Z7406 u16 16),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3829,(R (R Z7649 u30 30) u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),Z4917,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1969,Z5557,Z1969,Z1969⟩,⟨(R u117 Z2846 117),(R (R Z6829 u28 28) u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z304,(R Z4190 u87 87),(R Z7779 u111 111),Z304⟩,⟨(R u121 Z1270 121),Z5046,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,Z5746,Z2151,Z2151⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z7031 u111 111),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z543 u91 91),Z4620,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1548 u96 96),Z5178,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2406,Z6114,Z2406,Z2406⟩,⟨Z3359,(R Z7243 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4792 u78 78) u112 112),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1791,Z5331,Z1791,Z1791⟩,⟨(R Z2714 u124 124),(R Z6537 u30 30),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3614,(R (R (R Z7434 u16 16) u28 28) u30 30),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3866,(R Z7682 u111 111),(R u68 Z162 68)⟩,⟨Z1108,(R Z4945 u112 112),Z1108,Z1108⟩,⟨Z2003,(R Z5653 u106 106),Z2003,Z2003⟩,⟨Z2899,(R Z6862 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u68 Z361 68),Z4280,Z7821,(R u68 Z361 68)⟩,⟨Z1329,(R Z5071 u87 87),Z1329,Z1329⟩,⟨Z2217,(R Z5778 u106 106),Z2217,Z2217⟩,⟨Z3196,(R (R Z7081 u16 16) u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u68 Z592 68),Z4714,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u27 Z1565 27),(R Z5224 u87 87),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2465,(R Z6294 u16 16),Z2465,Z2465⟩,⟨Z3425,(R (R Z7297 u16 16) u30 30),Z3425,Z3425⟩⟩,⟨⟨Z864,(R Z4838 u78 78),Z864,Z864⟩,⟨(R u4 Z1827 4),Z5371,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),(R Z6618 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3675,(R Z7454 u16 16),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3753,(R (R Z7485 u16 16) u64 64),(R u1 Z17 1)⟩,⟨(R u27 Z935 27),(R (R Z4866 u78 78) u106 106),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u117 Z1900 117),Z5413,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2762 53),(R Z6686 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3994 u78 78),(R Z7718 u28 28),(R u65 Z208 65)⟩,⟨Z1137,Z5001,Z1137,Z1137⟩,⟨Z2050,(R Z5688 u112 112),Z2050,Z2050⟩,⟨(R u121 Z2933 121),Z6928,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4498,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5131 u112 112),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z5839 u112 112),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3242,(R Z7144 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R Z677 u30 30),(R Z4752 u78 78),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1659,(R Z5267 u87 87),Z1659,Z1659⟩,⟨Z2608,(R Z6361 u30 30),Z2608,Z2608⟩,⟨Z3527,Z7366,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,(R Z7586 u28 28),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),(R Z4894 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1949,Z5540,Z1949,Z1949⟩,⟨(R u53 Z2810 53),(R Z6781 u16 16),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4142,(R (R Z7747 u30 30) u64 64),(R Z275 u78 78)⟩,⟨Z1221,Z5023,Z1221,Z1221⟩,⟨Z2083,(R Z5718 u112 112),Z2083,Z2083⟩,⟨(R u57 Z2953 57),(R Z6981 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4574 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1485,(R Z5156 u106 106),Z1485,Z1485⟩,⟨Z2359,(R Z5970 u16 16),Z2359,Z2359⟩,⟨Z3319,(R Z7196 u16 16),Z3319,Z3319⟩⟩,⟨⟨Z733,(R (R Z4775 u78 78) u87 87),Z733,Z733⟩,⟨Z1750,(R (R Z5294 u87 87) u112 112),Z1750,Z1750⟩,⟨(R u60 Z2668 60),(R (R Z6494 u28 28) u30 30),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3572,(R Z7414 u16 16),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3833,(R Z7659 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4923 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,(R Z5568 u112 112),Z1973,Z1973⟩,⟨(R Z2880 u64 64),(R Z6839 u30 30),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z328 u87 87),(R (R Z4214 u87 87) u106 106),Z7787,(R Z328 u87 87)⟩,⟨(R Z1282 u91 91),Z5052,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2161,(R (R Z5754 u106 106) u112 112),Z2161,Z2161⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7053 u16 16),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4660 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1553,Z5183,Z1553,Z1553⟩,⟨Z2410,Z6150,Z2410,Z2410⟩,⟨Z3376,(R Z7264 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4797 u78 78),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1802,Z5339,Z1802,Z1802⟩,⟨(R Z2718 u124 124),(R Z6546 u30 30),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3619,(R (R Z7439 u16 16) u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3875,(R (R Z7691 u28 28) u30 30),(R u68 Z166 68)⟩,⟨Z1116,Z4967,Z1116,Z1116⟩,⟨Z2010,Z5661,Z2010,Z2010⟩,⟨Z2903,Z6874,Z2903,Z2903⟩⟩,⟨⟨(R u68 Z371 68),Z4298,(R Z7827 u111 111),(R u68 Z371 68)⟩,⟨Z1333,Z5079,Z1333,Z1333⟩,⟨Z2225,(R Z5784 u106 106),Z2225,Z2225⟩,⟨Z3200,(R Z7106 u64 64),Z3200,Z3200⟩⟩,⟨⟨Z620,Z4732,Z620,Z620⟩,⟨(R u27 Z1570 27),(R Z5229 u87 87),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R Z6306 u16 16) u28 28),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3441,(R Z7302 u16 16),Z3441,Z3441⟩⟩,⟨⟨Z888,(R Z4845 u78 78),Z888,Z888⟩,⟨(R u4 Z1834 4),(R Z5376 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),Z6634,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3686,(R (R Z7458 u16 16) u111 111),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,Z7499,(R u65 Z22 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z4872 u78 78),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u117 Z1909 117),(R Z5522 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2782 117),(R Z6716 u16 16),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4022 u78 78) u112 112),(R Z7723 u28 28),(R u65 Z218 65)⟩,⟨Z1153,Z5007,Z1153,Z1153⟩,⟨Z2057,Z5693,Z2057,Z2057⟩,⟨(R u121 Z2938 121),(R Z6937 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4528 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u30 30),Z5137,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z5845 u112 112),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3259 u125 125),Z7163,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z717,(R (R Z4758 u78 78) u106 106),Z717,Z717⟩,⟨(R u65 Z1698 65),(R (R Z5272 u87 87) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6382,Z2613,Z2613⟩,⟨Z3536,(R Z7389 u111 111),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3801,(R Z7602 u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4903 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1957,(R Z5545 u106 106),Z1957,Z1957⟩,⟨(R u53 Z2820 53),(R Z6787 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4162 u112 112),(R (R Z7758 u30 30) u64 64),(R Z280 u78 78)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5028,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u121 Z2123 121),Z5723,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2977 121),(R (R Z6998 u30 30) u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z493,(R Z4586 u106 106),Z493,Z493⟩,⟨(R Z1497 u125 125),Z5161,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2363,Z6002,Z2363,Z2363⟩,⟨Z3331,(R (R Z7201 u16 16) u64 64),Z3331,Z3331⟩⟩,⟨⟨Z739,(R (R Z4780 u78 78) u87 87),Z739,Z739⟩,⟨(R Z1763 u106 106),(R Z5299 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u60 Z2677 60),(R Z6514 u28 28),(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3579,(R (R Z7424 u16 16) u30 30),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3854,(R Z7672 u64 64),(R u4 Z154 4)⟩,⟨Z1079,(R (R Z4930 u87 87) u112 112),Z1079,Z1079⟩,⟨Z1977,Z5573,Z1977,Z1977⟩,⟨(R Z2885 u64 64),(R (R Z6847 u30 30) u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z333 u87 87),(R Z4230 u87 87),(R Z7793 u64 64),(R Z333 u87 87)⟩,⟨Z1315,(R Z5059 u87 87),Z1315,Z1315⟩,⟨Z2194,(R (R Z5768 u106 106) u112 112),Z2194,Z2194⟩,⟨Z3158,(R Z7070 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z577 68),Z4686,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1557 32),(R Z5194 u87 87),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2420,(R Z6193 u30 30),Z2420,Z2420⟩,⟨Z3386,(R Z7282 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4816 u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,(R Z5356 u112 112),Z1813,Z1813⟩,⟨(R u53 Z2725 53),(R (R Z6557 u30 30) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3635,(R (R (R Z7443 u16 16) u28 28) u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3879,(R (R Z7695 u28 28) u30 30),(R u68 Z170 68)⟩,⟨Z1120,(R Z4972 u112 112),Z1120,Z1120⟩,⟨(R Z2024 u111 111),(R Z5666 u106 106),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2907,(R (R Z6882 u64 64) u111 111),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z378 68),Z4374,Z7835,(R u68 Z378 68)⟩,⟨Z1338,Z5087,Z1338,Z1338⟩,⟨(R Z2237 u111 111),(R Z5798 u112 112),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3205 u125 125),(R Z7120 u28 28),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z639,(R Z4737 u78 78),Z639,Z639⟩,⟨Z1595,(R Z5234 u87 87),Z1595,Z1595⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6314 u16 16),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3456,(R Z7333 u30 30),Z3456,Z3456⟩⟩,⟨⟨Z899,(R Z4850 u78 78),Z899,Z899⟩,⟨(R u68 Z1848 68),(R Z5381 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),Z6655,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3707,(R (R Z7467 u16 16) u64 64),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R Z7560 u64 64),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),(R (R Z4884 u78 78) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5528,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2786 117),(R Z6747 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z230,(R Z4046 u78 78),(R (R Z7727 u28 28) u111 111),Z230⟩,⟨(R u32 Z1184 32),(R Z5012 u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2066,Z5703,Z2066,Z2066⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z6942 u16 16),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z453,Z4548,Z453,Z453⟩,⟨Z1473,Z5144,Z1473,Z1473⟩,⟨(R u109 Z2330 109),(R Z5852 u112 112),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3292,(R Z7173 u16 16),Z3292,Z3292⟩⟩,⟨⟨Z721,(R Z4763 u78 78),Z721,Z721⟩,⟨Z1712,(R (R Z5278 u87 87) u112 112),Z1712,Z1712⟩,⟨(R Z2639 u59 59),Z6414,(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3542,(R (R Z7396 u64 64) u111 111),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3823,(R Z7641 u28 28),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4911 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1964,(R Z5550 u106 106),Z1964,Z1964⟩,⟨(R u117 Z2834 117),(R (R Z6792 u16 16) u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z297,Z4168,(R (R Z7762 u30 30) u64 64),Z297⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5041 u112 112),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2138,(R Z5737 u112 112),Z2138,Z2138⟩,⟨(R u121 Z3037 121),(R Z7021 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z526,Z4604,Z526,Z526⟩,⟨Z1533,(R Z5173 u112 112),Z1533,Z1533⟩,⟨Z2367,Z6070,Z2367,Z2367⟩,⟨Z3351,Z7233,Z3351,Z3351⟩⟩,⟨⟨Z748,(R Z4787 u78 78),Z748,Z748⟩,⟨Z1787,(R Z5305 u87 87),Z1787,Z1787⟩,⟨Z2698,(R (R Z6529 u28 28) u64 64),Z2698,Z2698⟩,⟨Z3594,(R Z7430 u16 16),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3861,(R Z7677 u64 64),(R u4 Z158 4)⟩,⟨Z1103,Z4938,Z1103,Z1103⟩,⟨Z1995,Z5580,Z1995,Z1995⟩,⟨Z2894,(R Z6853 u111 111),Z2894,Z2894⟩⟩,⟨⟨(R u4 Z341 4),(R Z4250 u87 87),(R Z7811 u64 64),(R u4 Z341 4)⟩,⟨Z1325,(R Z5064 u87 87),Z1325,Z1325⟩,⟨Z2207,(R (R Z5773 u106 106) u112 112),Z2207,Z2207⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7076 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4694,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1561 32),(R (R Z5201 u87 87) u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R Z2425 u45 45),(R Z6222 u111 111),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3417,(R Z7287 u111 111),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z849 65),(R Z4821 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R Z5363 u106 106),Z1817,Z1817⟩,⟨(R u53 Z2732 53),Z6570,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3644,(R (R Z7449 u16 16) u30 30),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3883,(R Z7701 u28 28),(R u68 Z174 68)⟩,⟨Z1124,Z4977,Z1124,Z1124⟩,⟨(R Z2028 u111 111),(R Z5671 u106 106),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2911,Z6904,Z2911,Z2911⟩⟩,⟨⟨(R u1 Z392 1),Z4405,(R (R Z7841 u64 64) u111 111),(R u1 Z392 1)⟩,⟨(R u27 Z1358 27),Z5106,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2241 u111 111),Z5805,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3209 u125 125),(R Z7131 u30 30),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4742 u78 78),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R Z5251 u87 87) u112 112),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6330 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3488,(R Z7349 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z908,(R Z4855 u78 78),Z908,Z908⟩,⟨(R u68 Z1857 68),Z5389,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2754 53),(R Z6670 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3713,(R Z7474 u16 16),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3725,(R (R Z7480 u16 16) u111 111),(R u1 Z12 1)⟩,⟨Z916,(R (R Z4862 u78 78) u106 106),Z916,Z916⟩,⟨(R u68 Z1864 68),(R Z5402 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2759 53),(R Z6678 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z3982 u78 78) u87 87),(R (R Z7711 u28 28) u64 64),(R u65 Z202 65)⟩,⟨Z1132,(R Z4995 u112 112),Z1132,Z1132⟩,⟨Z2038,Z5678,Z2038,Z2038⟩,⟨(R (R u57 Z2929 57) u59 59),(R Z6916 u64 64),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨(R u65 Z418 65),Z4418,(R Z7848 u64 64),(R u65 Z418 65)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5113,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u60 Z2254 60),Z5813,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3234 u59 59) u64 64),Z7140,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨Z670,(R Z4749 u78 78),Z670,Z670⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R Z5261 u87 87) u112 112),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2585,Z6350,Z2585,Z2585⟩,⟨Z3500,(R (R Z7361 u30 30) u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3782,(R (R Z7578 u28 28) u30 30),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),(R Z4890 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1942,(R Z5535 u112 112),Z1942,Z1942⟩,⟨(R u53 Z2807 53),(R Z6768 u28 28),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z251,(R Z4122 u87 87),(R Z7736 u30 30),Z251⟩,⟨(R u32 Z1197 32),(R Z5019 u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2080 u112 112),(R Z5713 u106 106),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u60 (R u57 Z2950 57) 60),Z6966,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨Z466,(R (R Z4564 u106 106) u112 112),Z466,Z466⟩,⟨Z1479,(R Z5151 u106 106),Z1479,Z1479⟩,⟨(R (R u109 Z2346 109) u125 125),Z5865,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R Z7192 u16 16) u30 30),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R Z728 u16 16),(R (R Z4772 u78 78) u87 87),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨Z1736,(R Z5284 u87 87),Z1736,Z1736⟩,⟨Z2665,Z6462,Z2665,Z2665⟩,⟨Z3568,(R (R Z7410 u16 16) u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3830,(R (R Z7651 u30 30) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),Z4919,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1970,Z5558,Z1970,Z1970⟩,⟨(R Z2857 u87 87),(R Z6834 u28 28),(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨Z306,(R Z4198 u87 87),Z7782,Z306⟩,⟨(R u121 Z1271 121),Z5047,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2154,Z5748,Z2154,Z2154⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R Z7035 u64 64) u111 111),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4650 u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5179,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2407,Z6121,Z2407,Z2407⟩,⟨Z3372,(R (R Z7247 u28 28) u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z757 u111 111),(R Z4793 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1793,(R Z5333 u112 112),Z1793,Z1793⟩,⟨Z2715,(R Z6538 u30 30),Z2715,Z2715⟩,⟨Z3615,(R (R Z7435 u16 16) u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3868,(R Z7684 u64 64),(R u68 Z163 68)⟩,⟨Z1110,Z4948,Z1110,Z1110⟩,⟨Z2004,Z5654,Z2004,Z2004⟩,⟨Z2900,Z6869,Z2900,Z2900⟩⟩,⟨⟨(R u68 Z365 68),(R Z4288 u112 112),(R Z7822 u64 64),(R u68 Z365 68)⟩,⟨Z1330,(R Z5072 u87 87),Z1330,Z1330⟩,⟨Z2219,(R Z5779 u106 106),Z2219,Z2219⟩,⟨Z3197,Z7091,Z3197,Z3197⟩⟩,⟨⟨Z599,Z4718,Z599,Z599⟩,⟨(R u27 Z1566 27),(R (R Z5225 u87 87) u106 106),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2475 u64 64),(R Z6298 u16 16),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3427,(R Z7298 u16 16),Z3427,Z3427⟩⟩,⟨⟨Z882,(R (R Z4839 u78 78) u106 106),Z882,Z882⟩,⟨(R u4 Z1828 4),Z5372,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),Z6622,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3677,(R Z7455 u16 16),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,(R (R (R Z7487 u16 16) u64 64) u111 111),(R u1 Z18 1)⟩,⟨Z940,(R (R Z4867 u78 78) u106 106),Z940,Z940⟩,⟨(R u117 Z1903 117),Z5414,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2763 53),(R Z6702 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3996 u78 78),(R Z7719 u28 28),(R u65 Z212 65)⟩,⟨Z1146,(R Z5002 u106 106),Z1146,Z1146⟩,⟨Z2052,(R Z5689 u112 112),Z2052,Z2052⟩,⟨(R u121 Z2934 121),(R Z6934 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4510,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5132,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z5841 u112 112),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3244,(R Z7151 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4754 u78 78),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u1 Z1663 1),(R (R Z5268 u87 87) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2609,(R Z6362 u30 30),Z2609,Z2609⟩,⟨Z3528,(R Z7367 u111 111),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3789,(R (R Z7587 u28 28) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4896 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1951,Z5541,Z1951,Z1951⟩,⟨(R u53 Z2817 53),(R (R Z6782 u16 16) u28 28),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4150 u106 106),(R (R Z7753 u30 30) u64 64),(R Z276 u78 78)⟩,⟨Z1224,Z5024,Z1224,Z1224⟩,⟨(R u57 Z2086 57),Z5719,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2954 57),(R (R Z6982 u28 28) u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4576 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1487,(R Z5158 u112 112),Z1487,Z1487⟩,⟨Z2360,(R Z5989 u30 30),Z2360,Z2360⟩,⟨Z3323,(R Z7197 u16 16),Z3323,Z3323⟩⟩,⟨⟨Z734,(R (R (R Z4777 u78 78) u87 87) u112 112),Z734,Z734⟩,⟨(R Z1760 u106 106),(R (R Z5296 u87 87) u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u60 Z2671 60),(R Z6498 u28 28),(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3574,(R Z7418 u16 16),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3835,Z7662,(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),(R Z4926 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1974,(R Z5570 u112 112),Z1974,Z1974⟩,⟨(R Z2881 u64 64),(R Z6842 u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z329,(R (R Z4216 u87 87) u106 106),(R Z7788 u111 111),Z329⟩,⟨Z1288,Z5053,Z1288,Z1288⟩,⟨Z2162,(R Z5757 u106 106),Z2162,Z2162⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7057 u28 28),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4666 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z5188,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2411,Z6162,Z2411,Z2411⟩,⟨Z3382,(R Z7275 u111 111),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4798 u78 78),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1803,Z5352,Z1803,Z1803⟩,⟨(R u53 Z2721 53),(R Z6549 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3620,(R (R Z7440 u16 16) u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3876,(R (R Z7692 u28 28) u30 30),(R u68 Z167 68)⟩,⟨Z1117,Z4968,Z1117,Z1117⟩,⟨Z2013,Z5662,Z2013,Z2013⟩,⟨Z2904,(R Z6877 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z372 68),Z4306,(R (R Z7831 u64 64) u111 111),(R u68 Z372 68)⟩,⟨Z1335,(R Z5081 u112 112),Z1335,Z1335⟩,⟨Z2230,(R Z5785 u106 106),Z2230,Z2230⟩,⟨Z3201,(R Z7108 u30 30),Z3201,Z3201⟩⟩,⟨⟨(R Z621 u45 45),(R Z4733 u78 78),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u27 Z1571 27),(R Z5230 u87 87),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6307 u16 16) u28 28),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3445,(R Z7303 u16 16),Z3445,Z3445⟩⟩,⟨⟨Z889,(R Z4847 u78 78),Z889,Z889⟩,⟨(R u4 Z1836 4),(R Z5377 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),(R Z6642 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3689,(R (R Z7460 u16 16) u64 64),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R Z7501 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4874 u78 78),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5523,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2783 117),(R Z6733 u16 16),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4024 u78 78) u112 112),(R (R Z7724 u28 28) u111 111),(R u65 Z219 65)⟩,⟨Z1154,Z5008,Z1154,Z1154⟩,⟨Z2059,Z5694,Z2059,Z2059⟩,⟨(R u121 Z2942 121),(R Z6939 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z436,Z4538,Z436,Z436⟩,⟨(R Z1470 u30 30),Z5139,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z5846 u112 112),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7166 u64 64),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨Z718,(R Z4759 u78 78),Z718,Z718⟩,⟨(R u65 Z1700 65),(R (R Z5273 u87 87) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,(R Z6398 u64 64),Z2623,Z2623⟩,⟨Z3538,(R Z7391 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3803,(R Z7617 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4904 u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1959,(R Z5546 u106 106),Z1959,Z1959⟩,⟨(R u53 Z2821 53),(R Z6788 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z281,(R Z4163 u112 112),(R Z7759 u30 30),Z281⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5036 u112 112),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u121 Z2125 121),Z5724,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2979 121),(R (R Z7000 u30 30) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u27 Z512 27),(R Z4588 u106 106),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R Z1498 u125 125),Z5163,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2364,Z6022,Z2364,Z2364⟩,⟨Z3337,Z7222,Z3337,Z3337⟩⟩,⟨⟨Z742,(R (R Z4782 u78 78) u87 87),Z742,Z742⟩,⟨(R Z1764 u106 106),(R Z5301 u87 87),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u60 Z2680 60),(R Z6515 u28 28),(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3589,(R Z7425 u16 16),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3858,Z7673,(R u4 Z155 4)⟩,⟨Z1088,(R Z4933 u87 87),Z1088,Z1088⟩,⟨Z1982,Z5575,Z1982,Z1982⟩,⟨Z2890,Z6850,Z2890,Z2890⟩⟩,⟨⟨Z334,(R Z4234 u87 87),(R (R Z7795 u64 64) u111 111),Z334⟩,⟨Z1316,(R Z5061 u87 87),Z1316,Z1316⟩,⟨Z2196,(R (R Z5769 u106 106) u112 112),Z2196,Z2196⟩,⟨(R Z3179 u64 64),(R (R Z7071 u16 16) u28 28),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4688,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u27 Z1558 27) 32),(R Z5197 u87 87),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2421,Z6202,Z2421,Z2421⟩,⟨Z3390,(R Z7284 u111 111),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z840 65),(R Z4817 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z5359,Z1814,Z1814⟩,⟨(R u53 Z2726 53),(R Z6561 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3639,(R (R Z7444 u16 16) u30 30),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3880,(R (R (R Z7696 u28 28) u30 30) u64 64),(R u68 Z171 68)⟩,⟨Z1121,Z4973,Z1121,Z1121⟩,⟨(R Z2025 u111 111),(R Z5667 u106 106),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2908,(R Z6886 u16 16),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z379 68),(R Z4382 u106 106),(R Z7836 u64 64),(R u68 Z379 68)⟩,⟨Z1339,Z5103,Z1339,Z1339⟩,⟨(R Z2238 u111 111),(R Z5800 u112 112),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3206 u125 125),(R Z7123 u28 28),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u109 Z640 109),(R Z4739 u78 78),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R Z5247 u87 87),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6318 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3458,(R Z7342 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z901,(R (R Z4852 u78 78) u112 112),Z901,Z901⟩,⟨(R u68 Z1851 68),(R Z5383 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),(R Z6662 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3708,(R Z7468 u16 16),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R Z7563 u64 64),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R (R Z4885 u78 78) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1924,Z5530,Z1924,Z1924⟩,⟨(R u117 Z2787 117),(R Z6749 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z237,Z4085,(R (R Z7729 u28 28) u64 64),Z237⟩,⟨Z1186,(R (R Z5014 u106 106) u112 112),Z1186,Z1186⟩,⟨Z2068,Z5704,Z2068,Z2068⟩,⟨Z2946,(R (R Z6943 u16 16) u111 111),Z2946,Z2946⟩⟩,⟨⟨Z459,(R Z4556 u106 106),Z459,Z459⟩,⟨Z1474,Z5146,Z1474,Z1474⟩,⟨(R u109 Z2339 109),Z5856,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R (R Z3311 u112 112) u124 124),Z7183,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨Z722,(R Z4764 u78 78),Z722,Z722⟩,⟨Z1717,(R Z5279 u87 87),Z1717,Z1717⟩,⟨Z2658,Z6418,Z2658,Z2658⟩,⟨Z3543,(R (R Z7400 u16 16) u28 28),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3826,(R (R Z7642 u28 28) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),Z4912,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1965,(R Z5552 u112 112),Z1965,Z1965⟩,⟨(R u117 Z2835 117),Z6814,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z301,Z4174,(R (R Z7765 u30 30) u64 64),Z301⟩,⟨(R u57 Z1242 57),Z5042,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2140,Z5741,Z2140,Z2140⟩,⟨(R u121 Z3039 121),Z7023,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z532,Z4606,Z532,Z532⟩,⟨Z1535,(R Z5174 u112 112),Z1535,Z1535⟩,⟨Z2368,Z6074,Z2368,Z2368⟩,⟨Z3352,(R Z7237 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z753 u111 111),(R Z4788 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1788,(R Z5308 u87 87),Z1788,Z1788⟩,⟨Z2699,(R (R Z6530 u28 28) u64 64),Z2699,Z2699⟩,⟨Z3595,(R (R Z7431 u16 16) u111 111),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3862,Z7678,(R u68 Z159 68)⟩,⟨Z1104,Z4940,Z1104,Z1104⟩,⟨Z1998,Z5582,Z1998,Z1998⟩,⟨Z2895,(R Z6855 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z346 4),(R Z4252 u87 87),(R Z7814 u64 64),(R u4 Z346 4)⟩,⟨Z1326,(R (R Z5066 u87 87) u112 112),Z1326,Z1326⟩,⟨(R Z2210 u59 59),(R Z5774 u106 106),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R Z3183 u30 30),(R Z7077 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u68 Z587 68),Z4702,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1562 32),(R Z5204 u87 87),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2455,(R Z6234 u16 16),Z2455,Z2455⟩,⟨Z3420,(R (R Z7291 u64 64) u111 111),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z851 65),(R Z4822 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z5364,Z1818,Z1818⟩,⟨(R u53 Z2734 53),Z6602,(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3647,(R (R (R Z7450 u16 16) u30 30) u111 111),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z175,Z3884,(R (R Z7702 u28 28) u111 111),Z175⟩,⟨Z1125,Z4978,Z1125,Z1125⟩,⟨(R Z2029 u111 111),(R Z5673 u112 112),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2916 57),(R Z6906 u28 28),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4406,(R Z7842 u64 64),(R u1 Z398 1)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z5108 u112 112),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨Z2242,Z5807,Z2242,Z2242⟩,⟨Z3211,(R Z7132 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4744 u78 78) u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R Z5254 u87 87),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨Z2560,(R Z6334 u16 16),Z2560,Z2560⟩,⟨Z3489,(R (R Z7352 u28 28) u64 64),Z3489,Z3489⟩⟩,⟨⟨Z911,(R Z4857 u78 78),Z911,Z911⟩,⟨(R u68 Z1859 68),(R Z5397 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2755 53),(R Z6671 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3715,(R Z7475 u16 16),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3726,(R (R Z7482 u16 16) u64 64),(R u1 Z13 1)⟩,⟨Z917,(R (R Z4863 u78 78) u106 106),Z917,Z917⟩,⟨Z1871,Z5407,Z1871,Z1871⟩,⟨(R u53 Z2760 53),Z6682,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z3984 u78 78) u87 87),(R Z7713 u28 28),(R u65 Z206 65)⟩,⟨Z1134,Z4998,Z1134,Z1134⟩,⟨Z2044,Z5679,Z2044,Z2044⟩,⟨(R u121 Z2930 121),(R Z6917 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4474 u106 106),(R (R Z7852 u64 64) u111 111),(R u65 Z421 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5128 u106 106),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u60 Z2258 60),Z5816,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R Z3235 u64 64),Z7141,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4750 u78 78),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z5264 u87 87),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64)⟩,⟨Z2602,Z6354,Z2602,Z2602⟩,⟨Z3501,Z7364,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R Z7580 u28 28),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),(R Z4892 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1945,Z5537,Z1945,Z1945⟩,⟨(R u53 Z2808 53),Z6775,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z264,Z4126,(R Z7739 u30 30),Z264⟩,⟨(R u32 Z1200 32),(R Z5020 u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2081 u112 112),(R Z5715 u106 106),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z2951 57),(R Z6972 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z469,(R Z4566 u106 106),Z469,Z469⟩,⟨Z1481,(R Z5153 u106 106),Z1481,Z1481⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z5868,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7193 u16 16),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R Z729 u16 16),(R (R Z4773 u78 78) u87 87),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨Z1739,(R (R Z5292 u87 87) u112 112),Z1739,Z1739⟩,⟨Z2666,(R Z6490 u64 64),Z2666,Z2666⟩,⟨Z3569,(R (R Z7412 u16 16) u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3831,Z7654,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),Z4920,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1971,(R Z5566 u112 112),Z1971,Z1971⟩,⟨Z2859,(R Z6835 u28 28),Z2859,Z2859⟩⟩,⟨⟨Z316,(R Z4206 u87 87),(R Z7784 u111 111),Z316⟩,⟨(R u121 Z1279 121),Z5049,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2157,Z5749,Z2157,Z2157⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R Z7038 u16 16),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4654 u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5181,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2408,(R Z6129 u30 30),Z2408,Z2408⟩,⟨Z3373,(R (R Z7256 u30 30) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4794 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1796,Z5335,Z1796,Z1796⟩,⟨(R Z2716 u124 124),(R Z6541 u30 30),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3616,(R (R Z7436 u16 16) u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3873,(R (R Z7686 u64 64) u111 111),(R u68 Z164 68)⟩,⟨Z1113,Z4950,Z1113,Z1113⟩,⟨Z2007,(R Z5656 u112 112),Z2007,Z2007⟩,⟨Z2901,Z6870,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z366 68),Z4290,Z7825,(R u68 Z366 68)⟩,⟨Z1331,Z5077,Z1331,Z1331⟩,⟨Z2223,(R Z5781 u106 106),Z2223,Z2223⟩,⟨Z3198,(R Z7094 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z602,Z4720,Z602,Z602⟩,⟨Z1567,(R Z5226 u87 87),Z1567,Z1567⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6302 u16 16),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3428,(R Z7299 u16 16),Z3428,Z3428⟩⟩,⟨⟨Z885,(R Z4840 u78 78),Z885,Z885⟩,⟨(R u4 Z1831 4),(R Z5373 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),(R Z6626 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3679,(R Z7456 u16 16),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R (R Z7488 u16 16) u64 64),(R u65 Z20 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z4869 u78 78) u112 112),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5417,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2780 117),(R (R Z6706 u64 64) u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4002 u78 78),(R (R Z7720 u28 28) u111 111),(R u65 Z213 65)⟩,⟨Z1151,Z5003,Z1151,Z1151⟩,⟨Z2053,(R Z5691 u112 112),Z2053,Z2053⟩,⟨(R u121 Z2936 121),(R (R Z6935 u16 16) u28 28),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4512,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,Z5134,Z1447,Z1447⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z5842 u112 112),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3246,Z7159,Z3246,Z3246⟩⟩,⟨⟨Z705,(R Z4756 u78 78),Z705,Z705⟩,⟨(R u65 Z1689 65),(R (R (R Z5270 u87 87) u106 106) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,Z6370,Z2610,Z2610⟩,⟨Z3530,(R Z7369 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3791,(R Z7588 u30 30),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4899 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1952,(R Z5542 u106 106),Z1952,Z1952⟩,⟨(R u53 Z2818 53),(R (R Z6783 u16 16) u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z277,Z4156,(R Z7754 u30 30),Z277⟩,⟨(R (R Z1229 u87 87) u96 96),Z5025,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u57 Z2091 57),Z5720,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2955 57),(R Z6983 u28 28),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4582 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1495 u125 125),Z5159,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2361,(R Z5990 u30 30),Z2361,Z2361⟩,⟨Z3325,(R Z7198 u16 16),Z3325,Z3325⟩⟩,⟨⟨Z736,(R (R Z4778 u78 78) u87 87),Z736,Z736⟩,⟨Z1761,(R (R Z5297 u87 87) u112 112),Z1761,Z1761⟩,⟨(R u60 Z2674 60),(R Z6502 u28 28),(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3575,(R (R Z7422 u16 16) u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3837,(R Z7666 u64 64),(R u4 Z149 4)⟩,⟨(R Z1070 u87 87),(R (R Z4927 u87 87) u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1975,(R Z5571 u112 112),Z1975,Z1975⟩,⟨(R Z2883 u64 64),(R Z6843 u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4220 u87 87),(R Z7790 u64 64),(R Z330 u87 87)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5056,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2189,(R Z5759 u106 106),Z2189,Z2189⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7064,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4668 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1555 32),Z5189,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2418,(R Z6166 u64 64),Z2418,Z2418⟩,⟨Z3384,(R Z7277 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4814 u78 78),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1805,(R Z5353 u106 106),Z1805,Z1805⟩,⟨(R u53 Z2722 53),(R Z6551 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3632,(R (R (R Z7441 u16 16) u28 28) u111 111),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3877,(R (R Z7693 u28 28) u30 30),(R u68 Z168 68)⟩,⟨Z1118,(R Z4969 u106 106),Z1118,Z1118⟩,⟨Z2016,(R Z5663 u106 106),Z2016,Z2016⟩,⟨Z2905,(R Z6878 u111 111),Z2905,Z2905⟩⟩,⟨⟨(R u68 Z373 68),Z4310,Z7833,(R u68 Z373 68)⟩,⟨Z1336,Z5082,Z1336,Z1336⟩,⟨Z2235,(R Z5788 u106 106),Z2235,Z2235⟩,⟨Z3203,(R Z7117 u64 64),Z3203,Z3203⟩⟩,⟨⟨Z637,(R (R Z4734 u78 78) u87 87),Z637,Z637⟩,⟨(R u27 Z1572 27),(R Z5231 u87 87),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6309 u16 16) u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3446,(R (R Z7304 u16 16) u111 111),Z3446,Z3446⟩⟩,⟨⟨Z895,(R Z4848 u78 78),Z895,Z895⟩,⟨(R u4 Z1837 4),(R Z5378 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),Z6646,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3690,(R Z7462 u16 16),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R Z7522 u30 30),(R u65 Z24 65)⟩,⟨Z970,(R Z4875 u78 78),Z970,Z970⟩,⟨(R u117 Z1913 117),(R Z5525 u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2784 117),Z6734,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z225,(R Z4026 u78 78),(R Z7725 u28 28),Z225⟩,⟨Z1155,Z5010,Z1155,Z1155⟩,⟨Z2060,Z5700,Z2060,Z2060⟩,⟨(R u121 Z2943 121),(R Z6940 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z440,Z4540,Z440,Z440⟩,⟨(R Z1471 u30 30),(R Z5141 u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u109 Z2326 109),(R Z5848 u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7169 u64 64),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨Z719,(R (R Z4761 u78 78) u112 112),Z719,Z719⟩,⟨(R u65 Z1703 65),(R (R Z5275 u87 87) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u59 59),(R Z6409 u30 30),(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3539,(R Z7392 u111 111),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3806,(R (R Z7633 u28 28) u30 30),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),Z4905,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1961,(R Z5547 u106 106),Z1961,Z1961⟩,⟨(R u53 Z2822 53),(R Z6789 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z289,(R Z4164 u112 112),(R (R Z7760 u30 30) u111 111),Z289⟩,⟨(R Z1234 u96 96),(R Z5038 u112 112),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5734 u112 112),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2981 121),Z7018,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z515,Z4598,Z515,Z515⟩,⟨(R Z1499 u125 125),Z5164,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2365,(R Z6042 u16 16),Z2365,Z2365⟩,⟨Z3339,(R Z7226 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z743,(R (R Z4783 u78 78) u87 87),Z743,Z743⟩,⟨Z1765,(R Z5302 u87 87),Z1765,Z1765⟩,⟨(R u60 Z2681 60),(R Z6517 u28 28),(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3591,(R Z7428 u16 16),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3859,Z7674,(R u4 Z156 4)⟩,⟨(R Z1098 u30 30),(R Z4935 u87 87),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1984,Z5577,Z1984,Z1984⟩,⟨Z2891,Z6851,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z335 4),(R Z4238 u87 87),(R Z7802 u64 64),(R u4 Z335 4)⟩,⟨Z1317,(R Z5062 u87 87),Z1317,Z1317⟩,⟨Z2198,(R (R Z5770 u106 106) u112 112),Z2198,Z2198⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7072 u16 16) u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4690,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u27 Z1559 27) 32),(R (R Z5198 u87 87) u106 106),(R u32 (R u27 Z1559 27) 32),(R u32 (R u27 Z1559 27) 32)⟩,⟨(R Z2423 u45 45),Z6206,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3412,Z7285,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4819 u78 78) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,Z5361,Z1815,Z1815⟩,⟨(R u53 Z2728 53),(R Z6562 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3641,(R (R Z7447 u16 16) u30 30),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3881,(R Z7699 u28 28),(R u68 Z172 68)⟩,⟨Z1122,Z4974,Z1122,Z1122⟩,⟨Z2026,(R Z5668 u106 106),Z2026,Z2026⟩,⟨Z2909,(R Z6900 u64 64),Z2909,Z2909⟩⟩,⟨⟨Z387,(R Z4396 u112 112),(R Z7837 u111 111),Z387⟩,⟨Z1340,Z5104,Z1340,Z1340⟩,⟨Z2239,(R Z5801 u112 112),Z2239,Z2239⟩,⟨(R Z3207 u125 125),(R Z7124 u28 28),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4740 u78 78),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R Z5248 u87 87) u106 106),(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6322 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3462,(R (R Z7343 u28 28) u30 30),Z3462,Z3462⟩⟩,⟨⟨Z903,(R Z4853 u78 78),Z903,Z903⟩,⟨(R u68 Z1853 68),Z5386,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6666,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3710,(R (R Z7471 u16 16) u111 111),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3776,(R Z7568 u30 30),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R (R Z4887 u78 78) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1935,Z5531,Z1935,Z1935⟩,⟨(R u117 Z2788 117),Z6759,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z248,Z4098,(R (R (R Z7731 u28 28) u64 64) u111 111),Z248⟩,⟨(R u32 Z1187 32),(R Z5015 u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2072,Z5707,Z2072,Z2072⟩,⟨(R u60 (R u57 Z2947 57) 60),(R (R Z6945 u16 16) u64 64),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨Z461,(R (R Z4561 u106 106) u112 112),Z461,Z461⟩,⟨Z1475,Z5147,Z1475,Z1475⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z5859,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7184,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z723,(R Z4766 u78 78),Z723,Z723⟩,⟨Z1723,(R Z5280 u87 87),Z1723,Z1723⟩,⟨Z2660,Z6442,Z2660,Z2660⟩,⟨Z3563,(R (R Z7401 u16 16) u30 30),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3827,(R Z7643 u30 30),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4914 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1966,Z5554,Z1966,Z1966⟩,⟨(R u117 Z2843 117),(R Z6819 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z302,Z4182,(R (R (R Z7767 u30 30) u64 64) u111 111),Z302⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5043,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2147,Z5743,Z2147,Z2147⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7026 u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R Z540 u91 91),Z4608,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1544,(R Z5176 u112 112),Z1544,Z1544⟩,⟨(R u109 Z2382 109),(R Z6089 u111 111),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3353,(R (R Z7238 u28 28) u30 30),Z3353,Z3353⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4789 u78 78) u106 106),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1789,(R Z5309 u87 87),Z1789,Z1789⟩,⟨Z2704,(R (R Z6531 u28 28) u64 64),Z2704,Z2704⟩,⟨Z3596,(R Z7432 u16 16),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3863,(R Z7679 u111 111),(R u68 Z160 68)⟩,⟨Z1105,Z4941,Z1105,Z1105⟩,⟨Z2001,Z5583,Z2001,Z2001⟩,⟨Z2896,Z6858,Z2896,Z2896⟩⟩,⟨⟨(R u4 Z347 4),Z4258,Z7818,(R u4 Z347 4)⟩,⟨Z1327,(R Z5067 u87 87),Z1327,Z1327⟩,⟨(R Z2212 u59 59),(R Z5775 u106 106),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7078 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4706,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1563 32),(R Z5207 u87 87),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2456,(R Z6253 u30 30),Z2456,Z2456⟩,⟨Z3422,(R Z7295 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z854 65),(R Z4824 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1822 4),(R Z5366 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z6606,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3651,(R (R Z7451 u16 16) u30 30),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3885,(R (R Z7704 u28 28) u64 64),(R u1 Z176 1)⟩,⟨Z1126,Z4991,Z1126,Z1126⟩,⟨Z2030,Z5674,Z2030,Z2030⟩,⟨(R u57 Z2918 57),Z6912,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4407,(R Z7843 u111 111),(R u1 Z401 1)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z5109,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨Z2243,Z5809,Z2243,Z2243⟩,⟨Z3231,(R (R Z7134 u30 30) u111 111),Z3231,Z3231⟩⟩,⟨⟨Z657,(R Z4745 u78 78),Z657,Z657⟩,⟨(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R Z5257 u87 87),(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32)⟩,⟨Z2576,(R (R Z6338 u16 16) u111 111),Z2576,Z2576⟩,⟨Z3491,(R Z7356 u30 30),Z3491,Z3491⟩⟩,⟨⟨Z913,(R Z4858 u78 78),Z913,Z913⟩,⟨(R u68 Z1860 68),(R Z5398 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2756 53),Z6673,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3716,(R (R Z7476 u16 16) u111 111),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R (R Z7483 u16 16) u111 111),(R u1 Z14 1)⟩,⟨(R u27 Z928 27),(R (R Z4864 u78 78) u106 106),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R u53 Z1874 53),Z5408,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2761 53),(R Z6685 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3986 u78 78),(R (R Z7717 u28 28) u64 64),(R u65 Z207 65)⟩,⟨Z1135,Z5000,Z1135,Z1135⟩,⟨Z2045,(R Z5687 u112 112),Z2045,Z2045⟩,⟨(R u121 Z2932 121),Z6927,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4488 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5129,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2264,(R Z5838 u112 112),Z2264,Z2264⟩,⟨(R Z3237 u59 59),(R Z7142 u111 111),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4751 u78 78) u87 87),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R Z5266 u87 87),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64)⟩,⟨Z2607,(R Z6358 u28 28),Z2607,Z2607⟩,⟨Z3506,Z7365,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R Z7583 u28 28),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),(R Z4893 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1948,Z5538,Z1948,Z1948⟩,⟨(R u53 Z2809 53),(R Z6778 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z270,Z4134,(R (R Z7740 u30 30) u64 64),Z270⟩,⟨(R u32 Z1202 32),(R Z5022 u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2082 u112 112),(R Z5716 u106 106),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2952 57),Z6976,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4570 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1484,(R Z5155 u106 106),Z1484,Z1484⟩,⟨Z2348,Z5871,Z2348,Z2348⟩,⟨Z3317,(R Z7195 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z732,(R (R (R Z4774 u78 78) u87 87) u106 106),Z732,Z732⟩,⟨Z1744,(R (R Z5293 u87 87) u112 112),Z1744,Z1744⟩,⟨Z2667,(R (R Z6493 u28 28) u30 30),Z2667,Z2667⟩,⟨Z3570,(R (R Z7413 u16 16) u30 30),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3832,Z7655,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4921 u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1972,(R Z5567 u112 112),Z1972,Z1972⟩,⟨Z2878,(R (R Z6838 u28 28) u64 64),Z2878,Z2878⟩⟩,⟨⟨Z322,(R Z4210 u87 87),(R Z7786 u64 64),Z322⟩,⟨(R u121 Z1280 121),Z5050,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2159,Z5752,Z2159,Z2159⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),Z7049,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z546,(R Z4658 u112 112),Z546,Z546⟩,⟨(R (R Z1552 u78 78) u96 96),Z5182,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2409,Z6138,Z2409,Z2409⟩,⟨Z3375,Z7260,Z3375,Z3375⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4795 u78 78),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1799,Z5336,Z1799,Z1799⟩,⟨(R Z2717 u124 124),(R Z6545 u30 30),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3617,(R (R Z7438 u16 16) u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3874,(R (R Z7688 u28 28) u30 30),(R u68 Z165 68)⟩,⟨Z1114,Z4951,Z1114,Z1114⟩,⟨Z2009,Z5659,Z2009,Z2009⟩,⟨Z2902,(R Z6873 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u68 Z367 68),Z4294,(R Z7826 u64 64),(R u68 Z367 68)⟩,⟨Z1332,(R Z5078 u106 106),Z1332,Z1332⟩,⟨Z2224,(R Z5782 u106 106),Z2224,Z2224⟩,⟨Z3199,Z7103,Z3199,Z3199⟩⟩,⟨⟨Z605,Z4730,Z605,Z605⟩,⟨Z1568,(R (R Z5228 u87 87) u112 112),Z1568,Z1568⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z6305 u16 16) u28 28),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3430,(R Z7301 u16 16),Z3430,Z3430⟩⟩,⟨⟨Z887,(R (R Z4842 u78 78) u112 112),Z887,Z887⟩,⟨(R u4 Z1833 4),(R (R Z5375 u106 106) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),Z6630,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3684,(R Z7457 u16 16),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R Z7490 u28 28),(R u65 Z21 65)⟩,⟨(R Z967 u91 91),(R Z4871 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1907 117),Z5521,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2781 117),(R Z6710 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4010 u78 78) u106 106),(R (R Z7722 u28 28) u64 64),(R u65 Z214 65)⟩,⟨Z1152,(R Z5005 u112 112),Z1152,Z1152⟩,⟨Z2056,(R Z5692 u112 112),Z2056,Z2056⟩,⟨(R u121 Z2937 121),(R (R Z6936 u16 16) u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4520,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1464,Z5136,Z1464,Z1464⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5843 u112 112),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7162 u64 64),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z716,(R Z4757 u78 78),Z716,Z716⟩,⟨(R u65 Z1692 65),(R (R Z5271 u87 87) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,Z6374,Z2611,Z2611⟩,⟨Z3531,Z7388,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3792,(R (R Z7596 u30 30) u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4900 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1954,(R (R Z5544 u106 106) u112 112),Z1954,Z1954⟩,⟨(R u53 Z2819 53),(R Z6784 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4161 u112 112),(R Z7757 u30 30),(R Z279 u78 78)⟩,⟨(R (R Z1230 u87 87) u96 96),Z5027,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5721,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2956 57),(R (R Z6991 u28 28) u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4584 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1496 u125 125),Z5160,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2362,Z5998,Z2362,Z2362⟩,⟨Z3327,(R (R Z7199 u16 16) u111 111),Z3327,Z3327⟩⟩,⟨⟨Z737,(R (R Z4779 u78 78) u87 87),Z737,Z737⟩,⟨(R Z1762 u106 106),(R Z5298 u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u60 Z2675 60),(R Z6513 u28 28),(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3577,(R (R Z7423 u16 16) u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3841,Z7667,(R u4 Z152 4)⟩,⟨Z1076,(R Z4928 u87 87),Z1076,Z1076⟩,⟨Z1976,Z5572,Z1976,Z1976⟩,⟨(R Z2884 u64 64),(R (R Z6845 u30 30) u111 111),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z332 u87 87),(R (R Z4226 u87 87) u112 112),(R Z7791 u111 111),(R Z332 u87 87)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5057 u87 87),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2193,(R Z5760 u106 106),Z2193,Z2193⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7067 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4674,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1556 32),Z5192,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2419,(R Z6174 u16 16),Z2419,Z2419⟩,⟨Z3385,Z7278,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4815 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1808,Z5354,Z1808,Z1808⟩,⟨(R u53 Z2723 53),(R Z6553 u30 30),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3633,(R (R Z7442 u16 16) u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3878,(R (R (R Z7694 u28 28) u30 30) u111 111),(R u68 Z169 68)⟩,⟨Z1119,Z4970,Z1119,Z1119⟩,⟨Z2022,(R (R Z5665 u106 106) u112 112),Z2022,Z2022⟩,⟨Z2906,(R Z6880 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z377 68),Z4312,(R Z7834 u111 111),(R u68 Z377 68)⟩,⟨Z1337,Z5083,Z1337,Z1337⟩,⟨(R Z2236 u111 111),(R Z5796 u112 112),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3204,(R (R Z7118 u28 28) u30 30),Z3204,Z3204⟩⟩,⟨⟨(R u109 Z638 109),(R Z4735 u78 78),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1573,(R Z5233 u87 87),Z1573,Z1573⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6310 u16 16) u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3455,(R (R Z7306 u16 16) u64 64),Z3455,Z3455⟩⟩,⟨⟨Z897,(R (R Z4849 u78 78) u106 106),Z897,Z897⟩,⟨(R u4 Z1838 4),(R Z5380 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),Z6653,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3691,(R Z7464 u16 16),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,Z7541,(R u65 Z25 65)⟩,⟨(R u4 Z973 4),(R (R Z4883 u78 78) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5527,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2785 117),(R Z6737 u28 28),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z228,(R Z4034 u78 78),(R (R Z7726 u28 28) u64 64),Z228⟩,⟨Z1182,Z5011,Z1182,Z1182⟩,⟨Z2062,Z5701,Z2062,Z2062⟩,⟨(R u121 Z2944 121),(R Z6941 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z447,Z4546,Z447,Z447⟩,⟨(R Z1472 u30 30),Z5142,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u109 Z2328 109),(R Z5849 u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7171 u64 64) u111 111),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z720,(R Z4762 u78 78),Z720,Z720⟩,⟨Z1706,(R (R Z5276 u87 87) u106 106),Z1706,Z1706⟩,⟨(R Z2635 u59 59),(R Z6410 u30 30),(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3540,(R Z7394 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3808,(R Z7638 u28 28),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,Z4907,Z1023,Z1023⟩,⟨Z1963,(R Z5549 u106 106),Z1963,Z1963⟩,⟨(R u117 Z2833 117),(R (R Z6790 u16 16) u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z291,Z4166,(R Z7761 u30 30),Z291⟩,⟨Z1235,(R Z5040 u112 112),Z1235,Z1235⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5736 u112 112),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z3036 121),(R Z7019 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z523,Z4602,Z523,Z523⟩,⟨Z1531,(R Z5172 u112 112),Z1531,Z1531⟩,⟨Z2366,(R Z6061 u30 30),Z2366,Z2366⟩,⟨Z3341,Z7232,Z3341,Z3341⟩⟩,⟨⟨Z745,(R Z4785 u78 78),Z745,Z745⟩,⟨Z1782,(R Z5303 u87 87),Z1782,Z1782⟩,⟨Z2693,(R Z6519 u28 28),Z2693,Z2693⟩,⟨Z3593,(R Z7429 u16 16),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3860,(R Z7675 u111 111),(R u4 Z157 4)⟩,⟨(R Z1100 u30 30),(R Z4936 u87 87),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1986,Z5579,Z1986,Z1986⟩,⟨Z2893,Z6852,Z2893,Z2893⟩⟩,⟨⟨(R u4 Z340 4),(R Z4246 u87 87),(R Z7807 u64 64),(R u4 Z340 4)⟩,⟨Z1319,(R (R Z5063 u87 87) u106 106),Z1319,Z1319⟩,⟨Z2202,(R (R Z5772 u106 106) u112 112),Z2202,Z2202⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7073 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4692,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z5199 u87 87),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R Z2424 u45 45),Z6214,(R Z2424 u45 45),(R Z2424 u45 45)⟩,⟨Z3413,(R Z7286 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z845 65),(R Z4820 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,Z5362,Z1816,Z1816⟩,⟨(R u53 Z2729 53),(R (R Z6566 u30 30) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3642,(R (R Z7448 u16 16) u30 30),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3882,(R Z7700 u28 28),(R u68 Z173 68)⟩,⟨Z1123,Z4975,Z1123,Z1123⟩,⟨(R Z2027 u111 111),(R Z5670 u106 106),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2910,(R Z6902 u16 16),Z2910,Z2910⟩⟩,⟨⟨(R u1 Z389 1),Z4398,(R Z7839 u64 64),(R u1 Z389 1)⟩,⟨(R u27 Z1353 27),(R Z5105 u106 106),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R Z2240 u111 111),Z5803,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3208 u125 125),(R (R Z7127 u28 28) u64 64),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4741 u78 78) u106 106),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5249 u87 87),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6326 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3465,(R Z7348 u28 28),Z3465,Z3465⟩⟩,⟨⟨Z905,(R Z4854 u78 78),Z905,Z905⟩,⟨(R u68 Z1854 68),Z5388,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2753,(R Z6669 u64 64),Z2753,Z2753⟩,⟨Z3712,(R (R Z7473 u16 16) u64 64),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3778,Z7573,(R u65 Z29 65)⟩,⟨(R u4 Z986 4),(R (R Z4888 u78 78) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1937,(R Z5532 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2789 117),Z6760,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z249,Z4106,(R (R Z7732 u28 28) u64 64),Z249⟩,⟨(R u32 Z1190 32),(R Z5016 u106 106),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2077 u112 112),(R Z5708 u106 106),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z6961 u30 30),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨Z462,(R (R Z4562 u106 106) u112 112),Z462,Z462⟩,⟨Z1476,(R Z5148 u106 106),Z1476,Z1476⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z5862,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7190 u16 16),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z724,(R Z4767 u78 78),Z724,Z724⟩,⟨Z1729,(R Z5281 u87 87),Z1729,Z1729⟩,⟨Z2661,(R Z6450 u28 28),Z2661,Z2661⟩,⟨Z3564,(R Z7405 u16 16),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3828,(R Z7647 u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1041 53),Z4915,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1968,Z5555,Z1968,Z1968⟩,⟨(R u117 Z2844 117),(R Z6828 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z303,Z4186,(R (R Z7768 u30 30) u64 64),Z303⟩,⟨(R u121 Z1268 121),Z5045,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2149,Z5745,Z2149,Z2149⟩,⟨(R u60 Z3066 60),(R Z7028 u111 111),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z541,Z4616,Z541,Z541⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5177 u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z6110 u16 16),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3355,(R Z7239 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z755 u111 111),(R Z4790 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1790,(R Z5312 u87 87),Z1790,Z1790⟩,⟨(R Z2713 u124 124),(R Z6533 u30 30),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3613,(R (R Z7433 u16 16) u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3864,(R Z7681 u64 64),(R u68 Z161 68)⟩,⟨Z1107,Z4943,Z1107,Z1107⟩,⟨Z2002,Z5586,Z2002,Z2002⟩,⟨Z2897,Z6859,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z353 4),(R Z4274 u106 106),Z7819,(R u4 Z353 4)⟩,⟨Z1328,(R Z5068 u87 87),Z1328,Z1328⟩,⟨(R Z2215 u59 59),(R Z5777 u106 106),(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨Z3195,(R (R Z7079 u16 16) u111 111),Z3195,Z3195⟩⟩,⟨⟨(R u68 Z590 68),Z4708,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u27 Z1564 27),(R Z5223 u87 87),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2459,Z6262,Z2459,Z2459⟩,⟨Z3424,(R (R Z7296 u16 16) u28 28),Z3424,Z3424⟩⟩,⟨⟨Z859,(R Z4825 u78 78),Z859,Z859⟩,⟨(R u4 Z1825 4),Z5369,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),Z6610,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3671,(R (R (R Z7452 u16 16) u30 30) u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3886,(R Z7707 u28 28),(R u1 Z180 1)⟩,⟨Z1127,(R Z4992 u106 106),Z1127,Z1127⟩,⟨Z2032,Z5675,Z2032,Z2032⟩,⟨(R u57 Z2927 57),Z6913,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4408,(R Z7845 u64 64),(R u1 Z402 1)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z5110,(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,⟨(R u60 Z2245 60),Z5810,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3232 u59 59) u64 64),(R (R Z7136 u30 30) u64 64),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨Z659,(R Z4746 u78 78),Z659,Z659⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R Z5258 u87 87) u106 106),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64)⟩,⟨Z2581,(R Z6342 u16 16),Z2581,Z2581⟩,⟨Z3495,(R Z7357 u30 30),Z3495,Z3495⟩⟩,⟨⟨Z914,(R (R Z4859 u78 78) u106 106),Z914,Z914⟩,⟨(R u68 Z1862 68),(R Z5399 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2757 53),Z6674,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3719,(R (R Z7478 u16 16) u64 64),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37008 ok37008)
