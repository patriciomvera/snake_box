import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s43075 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3244337) (lf 7674737348549831868472) (lf 155659)) (node (lf 10847144907794660253730) (lf 7896134300734210031662) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 15369609413) (lf 1130522266342981692) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563847118798918) (lf 6789122477532624715798) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9961593105864873598986) (lf 3424613) (lf 972891875030270032) (lf 9961593105864873598986)) (node (lf 103915460059277) (lf 8486529212276024311894) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301325) (lf 7674512144379207122956) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693645) (lf 6789194537325686030362) (lf 7315693645) (lf 7315693645))) (node (node (lf 118207768879251) (lf 1409068) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550824099) (lf 1022401787874983958) (lf 12550824099) (lf 12550824099)) (node (lf 14564352149) (lf 7969669057857863204878) (lf 14564352149) (lf 14564352149)) (node (lf 8121147479) (lf 8560136014899087638560) (lf 8121147479) (lf 8121147479))) (node (node (lf 34636696870927) (lf 139654889193596) (lf 34636696870927) (lf 34636696870927)) (node (lf 105015911276715) (lf 1022421580024102948) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853197) (lf 675621314274443284) (lf 14832853197) (lf 14832853197)) (node (lf 17249042680) (lf 7010609516003201613862) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 598033) (lf 3440955) (lf 1153025970828460092) (lf 598033)) (node (lf 3825541157) (lf 9298140896832749518900) (lf 3825541157) (lf 3825541157)) (node (lf 126458200121538) (lf 1022425980218163268) (lf 126458200121538) (lf 126458200121538)) (node (lf 8121032807) (lf 1153011674626949142) (lf 8121032807) (lf 8121032807))) (node (node (lf 1140973581) (lf 3375473) (lf 1140973581) (lf 1140973581)) (node (lf 8707709976289488437388) (lf 1022408384273760268) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929465414) (lf 7305631306099873546252) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 909359) (lf 936833391197290522) (lf 909359) (lf 909359))) (node (node (lf 3825475609) (lf 117659824472116) (lf 3825475609) (lf 3825475609)) (node (lf 99517816152213) (lf 140752723296278) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641470535) (lf 6789122473134578204686) (lf 52232641470535) (lf 52232641470535)) (node (lf 136904835801273) (lf 8117504229121800667168) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 105014031999119) (lf 138549069316126) (lf 105014031999119) (lf 105014031999119)) (node (lf 139100906021045) (lf 1022425978204897318) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364451415) (lf 6789140490831622602772) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 7674674293757002055728) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10403029131) (lf 3211591) (lf 1044938474623057980) (lf 10403029131)) (node (lf 1400875) (lf 117661435084876) (lf 1400875) (lf 1400875)) (node (lf 6107537483) (lf 1022435876628267088) (lf 6107537483) (lf 6107537483)) (node (lf 136355080077480) (lf 1153022669743390742) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 14026940557) (lf 3187075) (lf 14026940557) (lf 14026940557)) (node (lf 105015105904807) (lf 1022399588314824718) (lf 105015105904807) (lf 105015105904807)) (node (lf 1712209) (lf 7674692288364302270476) (lf 1712209) (lf 1712209)) (node (lf 7047094321) (lf 1153011675298037792) (lf 7047094321) (lf 7047094321))) (node (node (lf 10404224882845061103626) (lf 1884262) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11437512784544570687510) (lf 1130517866014703642) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 5973401625) (lf 1153018271159943182) (lf 5973401625) (lf 5973401625)) (node (lf 14020088513050675347516) (lf 6936768495413189017636) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11208532131) (lf 95669054717996) (lf 11208532131) (lf 11208532131)) (node (lf 4228243487) (lf 1022435874480783408) (lf 4228243487) (lf 4228243487)) (node (lf 6241787937) (lf 1153022669609173012) (lf 6241787937) (lf 6241787937)) (node (lf 3326229) (lf 1153025970023153712) (lf 3326229) (lf 3326229)))) (node (node (node (lf 112709673787531) (lf 3293529) (lf 8560181070686570725444) (lf 112709673787531)) (node (lf 1417261) (lf 136354072559706) (lf 1417261) (lf 1417261)) (node (lf 51132458639373) (lf 127558583386206) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958115) (lf 990874387702579222) (lf 1958115) (lf 1958115))) (node (node (lf 12013756563) (lf 94568603549726) (lf 12013756563) (lf 12013756563)) (node (lf 11215841098488869093392) (lf 1022401787740766228) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107619411) (lf 1153049057351761932) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 8560081971703559094304) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981886983751221386) (lf 119861129461846) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1531963) (lf 1022424878290599968) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 1153030365788028942) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544902529086) (lf 8560226089090658467876) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 95119098552483) (lf 8043699245025388494892) (lf 95119098552483) (lf 95119098552483)) (node (lf 13356277955) (lf 1022435875017654328) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 1153042460818767892) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 990888681353740336) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 936849883871707192) (lf 548883)) (node (lf 127005338427555) (lf 8043744282121173909550) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687948871) (lf 124807186989116) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777063) (lf 7305631311597431685142) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 96217938927759) (lf 3424615) (lf 8560280156475442823248) (lf 96217938927759)) (node (lf 103915728511117) (lf 9150621013826612281444) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960629901) (lf 6493929530858903093260) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315497005) (lf 792718203121172506) (lf 7315497005) (lf 7315497005))) (node (node (lf 963857191877664914) (lf 126455380754476) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 33538930286629) (lf 792716004433461270) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832836757) (lf 1153003977508569102) (lf 14832836757) (lf 14832836757)) (node (lf 1040503) (lf 855771896439357472) (lf 1040503) (lf 1040503))) (node (node (lf 52228882882575) (lf 7527082316872943042590) (lf 52228882882575) (lf 52228882882575)) (node (lf 9224227824150620029098) (lf 1022435873675477028) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553297944780) (lf 7674539170375017906196) (lf 138553297944780) (lf 138553297944780)) (node (lf 3293443) (lf 7674701309857208188966) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1188989886728962064) (lf 3195197) (lf 1153030368875036732) (lf 1188989886728962064)) (node (lf 7046897705) (lf 113262180548666) (lf 7046897705) (lf 7046897705)) (node (lf 5436416071) (lf 124807723860036) (lf 5436416071) (lf 5436416071)) (node (lf 7047258153) (lf 7010555464011580047382) (lf 7047258153) (lf 7047258153))) (node (node (lf 2214731789) (lf 3482023) (lf 2214731789) (lf 2214731789)) (node (lf 26941189316623) (lf 1022420478901846028) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300559) (lf 8560009903114404757516) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735119) (lf 990876586725834778) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805780631) (lf 136351522422836) (lf 10805780631) (lf 10805780631)) (node (lf 103915996881045) (lf 1022407285701640218) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 7969714093854136991758) (lf 119311441748167) (lf 119311441748167)) (node (lf 136904768684216) (lf 8117540257918819696672) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 855771900802154638) (lf 8043708244528061857822) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1135011022429913260) (lf 1022438072832983078) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825364451359) (lf 6789194534027151147028) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326221) (lf 1153022671488221232) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11476787339) (lf 3342663) (lf 891817186132803646) (lf 11476787339)) (node (lf 3959808043) (lf 117661569302606) (lf 3959808043) (lf 3959808043)) (node (lf 14698520779) (lf 1044959922079203408) (lf 14698520779) (lf 14698520779)) (node (lf 892971) (lf 7674701301061115166742) (lf 892971) (lf 892971))) (node (node (lf 7674638256168252850316) (lf 3416479) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 131404458745999) (lf 1022413881966198798) (lf 131404458745999) (lf 131404458745999)) (node (lf 663631) (lf 1153025967607234572) (lf 663631) (lf 663631)) (node (lf 1657385142991847472) (lf 7231871362397781671968) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10404369013426299748362) (lf 113263388508236) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 8120639541) (lf 137999044821018) (lf 8120639541) (lf 8120639541)) (node (lf 16711885015) (lf 8560117990604973473806) (lf 16711885015) (lf 16711885015)) (node (lf 141304224653533) (lf 6936804524210208047140) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12013854883) (lf 7896017206044386557996) (lf 12013854883) (lf 12013854883)) (node (lf 105015911243935) (lf 140749300326448) (lf 105015911243935) (lf 105015911243935)) (node (lf 1585318752055590944) (lf 1153024868632461332) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3277079) (lf 1153029268558086192) (lf 3277079) (lf 3277079)))) (node (node (node (lf 112159850864778) (lf 3440987) (lf 1153035866970128452) (lf 112159850864778)) (node (lf 26941055082509) (lf 138553766936676) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 140754334580840) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859787) (lf 1153049058022850582) (lf 1859787) (lf 1859787))) (node (node (lf 1243022086067363858) (lf 1294366) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 97318457409704) (lf 1022413882368851988) (lf 97318457409704) (lf 97318457409704)) (node (lf 6107586579) (lf 7010429358823966933006) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 7231952427191074488352) (lf 1859795) (lf 1859795))) (node (node (lf 18144022454287) (lf 139652339056726) (lf 18144022454287) (lf 18144022454287)) (node (lf 34638576115739) (lf 1022435873407041568) (lf 34638576115739) (lf 34638576115739)) (node (lf 121510733439131) (lf 1153035863346249742) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304358887615) (lf 1153042461892509732) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 99517413531813) (lf 8412526041208705155118) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161633475) (lf 1044959920468590648) (lf 14161633475) (lf 14161633475)) (node (lf 107598382910851810972958756) (lf 5903651740395191353366) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3326245) (lf 140749300285488) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335435) (lf 3424567) (lf 1153040264211398712) (lf 1335435)) (node (lf 126455515512999) (lf 117659824472116) (lf 126455515512999) (lf 126455515512999)) (node (lf 12027736550504854519879) (lf 140754334220348) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1071984270166999206) (lf 720658410059857942) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 113811198697611) (lf 3211625) (lf 1153049061915164752) (lf 113811198697611)) (node (lf 130304812884133) (lf 138001326563388) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 675616916227932172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484301) (lf 7010609509406131847194) (lf 16980484301) (lf 16980484301))) (node (node (lf 1253401) (lf 112161863598126) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 1022424877619511318) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 120960776290452) (lf 7674539167076483022862) (lf 120960776290452) (lf 120960776290452)) (node (lf 2039929) (lf 7674728328156437577760) (lf 2039929) (lf 2039929))) (node (node (lf 88521357615247) (lf 102265185058846) (lf 88521357615247) (lf 88521357615247)) (node (lf 9224227823600260169882) (lf 140752723410980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376087583) (lf 6936696429023057936404) (lf 6376087583) (lf 6376087583)) (node (lf 3383707) (lf 8117504232420335550502) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11275534480) (lf 3424579) (lf 8560226102284798001212) (lf 11275534480)) (node (lf 15637749927) (lf 126456320278586) (lf 15637749927) (lf 15637749927)) (node (lf 5973286981) (lf 1022431477910601798) (lf 5973286981) (lf 5973286981)) (node (lf 136904835916005) (lf 792716004097916950) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5436088337) (lf 3424627) (lf 5436088337) (lf 5436088337)) (node (lf 91277957943850287122169870) (lf 1022425976460066828) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 113813078204559) (lf 1153011673955860492) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 1153049058291286042) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416393365) (lf 113262180548666) (lf 12416393365) (lf 12416393365)) (node (lf 846776247694688404) (lf 846761398985261082) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 118761685926086) (lf 1153009475066789902) (lf 118761685926086) (lf 118761685926086)) (node (lf 1007675) (lf 8560280130087163756576) (lf 1007675) (lf 1007675))) (node (node (lf 1297054836638023696) (lf 9371909846634584522782) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 138551150149804) (lf 828759095103651888) (lf 138551150149804) (lf 138551150149804)) (node (lf 6376104025) (lf 8117360107336654782484) (lf 6376104025) (lf 6376104025)) (node (lf 3260687) (lf 7674692308155511570480) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7453250302387237781643) (lf 3359055) (lf 8560226103384309628990) (lf 7453250302387237781643)) (node (lf 12550774955) (lf 136353267253326) (lf 12550774955) (lf 12550774955)) (node (lf 13893197963) (lf 124809066037336) (lf 13893197963) (lf 13893197963)) (node (lf 811051) (lf 1153025968278323222) (lf 811051) (lf 811051))) (node (node (lf 1812127763) (lf 3539325) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651726) (lf 1022424877082640398) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 663569) (lf 1153030365653811212) (lf 663569) (lf 663569)) (node (lf 958547) (lf 6789194540624220913696) (lf 958547) (lf 958547))) (node (node (lf 120407194820747) (lf 136353133035596) (lf 120407194820747) (lf 120407194820747)) (node (lf 136901614280873) (lf 1022408385615937568) (lf 136901614280873) (lf 136901614280873)) (node (lf 136354006220952) (lf 846754801579950094) (lf 136354006220952) (lf 136354006220952)) (node (lf 1153060609606910172) (lf 7674692301558441803812) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 29140078338083) (lf 112161729380396) (lf 29140078338083) (lf 29140078338083)) (node (lf 105015844126878) (lf 846777891659677752) (lf 105015844126878) (lf 105015844126878)) (node (lf 843875) (lf 1153029266679037972) (lf 843875) (lf 843875)) (node (lf 3195163) (lf 8117504237917893689392) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1171471) (lf 3318163) (lf 140750642462788) (lf 1171471)) (node (lf 90673421238059478307651620) (lf 8412643151291691417676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082829) (lf 6936615359831718608908) (lf 114912724082829) (lf 114912724082829)) (node (lf 1663147) (lf 7010483408616565243930) (lf 1663147) (lf 1663147))) (node (node (lf 10268876947) (lf 119857371365406) (lf 10268876947) (lf 10268876947)) (node (lf 97318323159184) (lf 1022424877485293588) (lf 97318323159184) (lf 97318323159184)) (node (lf 1728659) (lf 5682272792713718054926) (lf 1728659) (lf 1728659)) (node (lf 8389599349) (lf 828750298675085344) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636831121431) (lf 126459138850916) (lf 34636831121431) (lf 34636831121431)) (node (lf 94905178115550791936065562) (lf 1044959918857977888) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126020867820175514) (lf 1044913185855619086) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1153061709118554302) (lf 7674638259462424887334) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 810742502202319010) (lf 113261375242286) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1459208065542299714) (lf 1022424880169648188) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 128108474179749) (lf 7010456384819777716246) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309863) (lf 846777891324133432) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597603) (lf 3277113) (lf 1153049060304551992) (lf 1597603)) (node (lf 3288670247) (lf 138550545711156) (lf 3288670247) (lf 3288670247)) (node (lf 127008023044291) (lf 1022438074443595838) (lf 127008023044291) (lf 127008023044291)) (node (lf 1908841) (lf 6789140491931134230550) (lf 1908841) (lf 1908841))) (node (node (lf 927837190414786698) (lf 3359083) (lf 1044956066809102428) (lf 927837190414786698)) (node (lf 8707709976289488486564) (lf 1022399588180606988) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784583) (lf 6051252709085342334988) (lf 52232238784583) (lf 52232238784583)) (node (lf 1957999) (lf 8560145018799807512602) (lf 1957999) (lf 1957999))) (node (node (lf 5972893719) (lf 126455514972206) (lf 5972893719) (lf 5972893719)) (node (lf 101716973740197) (lf 1022435872735952918) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 1153006176531857422) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466033208) (lf 7674737335355692335136) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 105014166282383) (lf 119857371365406) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860077) (lf 1022420480646676518) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523604047) (lf 720657310548230164) (lf 8523604047) (lf 8523604047)) (node (lf 3260681) (lf 1153042462026727462) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1812062219) (lf 3260741) (lf 1153040264479834172) (lf 1812062219)) (node (lf 12416589993) (lf 9371909862027747311674) (lf 12416589993) (lf 12416589993)) (node (lf 7047159881) (lf 1044959921408114758) (lf 7047159881) (lf 7047159881)) (node (lf 136355080093924) (lf 7674674279463350894614) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11879456911) (lf 3375481) (lf 11879456911) (lf 11879456911)) (node (lf 97318524477583) (lf 124803965763596) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781587041621250719886) (lf 6936804511016068513804) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16040714415) (lf 7231862355198526914592) (lf 16040714415) (lf 16040714415))) (node (node (lf 14564139161) (lf 1687630) (lf 14564139161) (lf 14564139161)) (node (lf 3825524759) (lf 1130507970409906202) (lf 3825524759) (lf 3825524759)) (node (lf 118211594469526) (lf 6936768483318561112078) (lf 118211594469526) (lf 118211594469526)) (node (lf 2056379) (lf 1153049058693939232) (lf 2056379) (lf 2056379))) (node (node (lf 10805821584) (lf 8486529181489698734110) (lf 10805821584) (lf 10805821584)) (node (lf 8523341883) (lf 1130506872374657072) (lf 8523341883) (lf 8523341883)) (node (lf 6376071201) (lf 6936804515414115024916) (lf 6376071201) (lf 6376071201)) (node (lf 3195157) (lf 8560136023695180660784) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9887797121270329483274) (lf 3490127) (lf 1044939574134685758) (lf 9887797121270329483274)) (node (lf 11745452171) (lf 125358687682646) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 124809334472796) (lf 1679437) (lf 1679437)) (node (lf 1941731) (lf 8117504223624242528278) (lf 1941731) (lf 1941731))) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (node (lf 3288719405) (lf 1022438071222370318) (lf 3288719405) (lf 3288719405)) (node (lf 114912791199888) (lf 8560280119092047478796) (lf 114912791199888) (lf 114912791199888)) (node (lf 974899) (lf 7674638256163890004000) (lf 974899) (lf 974899))) (node (node (lf 837756402512576650) (lf 125358150811726) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 136351858458776) (lf 1022420480244023328) (lf 136351858458776) (lf 136351858458776)) (node (lf 51133398212635) (lf 8560145012202737745934) (lf 51133398212635) (lf 51133398212635)) (node (lf 2089087) (lf 855774095462613028) (lf 2089087) (lf 2089087))) (node (node (lf 10773348923201055662114) (lf 125355869110316) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 139650795946142) (lf 1022424879901212728) (lf 139650795946142) (lf 139650795946142)) (node (lf 1892579) (lf 936830092662407188) (lf 1892579) (lf 1892579)) (node (lf 3211553) (lf 8117540266714912718896) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9961448981879765196810) (lf 3490145) (lf 1153035867104346182) (lf 9961448981879765196810)) (node (lf 103915728511147) (lf 8486466157483194499150) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510062301381) (lf 5682263784414951669772) (lf 121510062301381) (lf 121510062301381)) (node (lf 1024109) (lf 8560009910810986151962) (lf 1024109) (lf 1024109))) (node (node (lf 1237015) (lf 138549069316126) (lf 1237015) (lf 1237015)) (node (lf 483379) (lf 1022438071625023508) (lf 483379) (lf 483379)) (node (lf 14698569923) (lf 6789077437138304417806) (lf 14698569923) (lf 14698569923)) (node (lf 8389566517) (lf 7674692299359418548256) (lf 8389566517) (lf 8389566517))) (node (node (lf 52231030448159) (lf 136354877866086) (lf 52231030448159) (lf 52231030448159)) (node (lf 105016045559963) (lf 1022413883442593828) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241869901) (lf 5903633724897170210836) (lf 6241869901) (lf 6241869901)) (node (lf 141304291885304) (lf 6936804525309719674918) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 1026919682631073957) (lf 126455514972206) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1459221259950293061) (lf 936852083230507068) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 1044961022799544484) (lf 8559982887014198624278) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3359023) (lf 8117423177522647384120) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 286731) (lf 3260721) (lf 1153030368606601272) (lf 286731)) (node (lf 96218610196643) (lf 8043708253324154880046) (lf 96218610196643) (lf 96218610196643)) (node (lf 125358017388738) (lf 990895278759051324) (lf 125358017388738) (lf 125358017388738)) (node (lf 108203214782563847118798886) (lf 6936696430122569564182) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 87420906365067) (lf 3457381) (lf 8560262142076933308496) (lf 87420906365067)) (node (lf 103915728511141) (lf 9150611998930776129622) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323533) (lf 1153002877862707212) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693613) (lf 6936768489915630878746) (lf 7315693613) (lf 7315693613))) (node (node (lf 118208171548823) (lf 112161729380396) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824083) (lf 1022405086409916438) (lf 12550824083) (lf 12550824083)) (node (lf 14832787653) (lf 8117243010447808053262) (lf 14832787653) (lf 14832787653)) (node (lf 991351) (lf 1153024869437767712) (lf 991351) (lf 991351))) (node (node (lf 52228882915343) (lf 94568603549726) (lf 52228882915343) (lf 52228882915343)) (node (lf 105015911276699) (lf 1022424878559035428) (lf 105015911276699) (lf 105015911276699)) (node (lf 16980353243) (lf 1153003977911222292) (lf 16980353243) (lf 16980353243)) (node (lf 3162371) (lf 846767995719483430) (lf 3162371) (lf 3162371)))) (node (node (node (lf 335897) (lf 3473723) (lf 7674728343549600366652) (lf 335897)) (node (lf 7046766629) (lf 8486529193584326639668) (lf 7046766629) (lf 7046766629)) (node (lf 126458200178887) (lf 1022431477776384068) (lf 126458200178887) (lf 126458200178887)) (node (lf 7047274569) (lf 7010510428015306260502) (lf 7047274569) (lf 7047274569))) (node (node (lf 2214731791) (lf 3408241) (lf 2214731791) (lf 2214731791)) (node (lf 1433647) (lf 1022413881831981068) (lf 1433647) (lf 1433647)) (node (lf 100949364581849158054887438) (lf 7674566187574735667212) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735143) (lf 8560226083593100328986) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972959257) (lf 119858847760436) (lf 5972959257) (lf 5972959257)) (node (lf 103916265447589) (lf 140754333909014) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 6936696425724523053070) (lf 52232641372183) (lf 52232641372183)) (node (lf 140754200363224) (lf 936836689732173856) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 720663361889681550) (lf 139648580960286) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 139100906021037) (lf 1022431475763118118) (lf 139100906021037) (lf 139100906021037)) (node (lf 52232909938719) (lf 7674584206371291693076) (lf 52232909938719) (lf 52232909938719)) (node (lf 3244301) (lf 8117396151526836600880) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11476770955) (lf 3227975) (lf 140750105591868) (lf 11476770955)) (node (lf 3154485291) (lf 125358016593996) (lf 3154485291) (lf 3154485291)) (node (lf 6107553867) (lf 1022438075651555408) (lf 6107553867) (lf 6107553867)) (node (lf 909421) (lf 7674692293861860409366) (lf 909421) (lf 909421))) (node (node (lf 11879587985) (lf 3219847) (lf 11879587985) (lf 11879587985)) (node (lf 96218744414351) (lf 1022401787338113038) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465229) (lf 1153024868095590412) (lf 5436465229) (lf 5436465229)) (node (lf 1657385143260479568) (lf 6494001599448057430048) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10404368998033136959498) (lf 2031736) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11437512784544167936022) (lf 1022435873004388378) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 8120901705) (lf 7010591488410552565774) (lf 8120901705) (lf 8120901705)) (node (lf 14020088513050675216444) (lf 7674638258362913259556) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11476967587) (lf 98967589650476) (lf 11476967587) (lf 11476967587)) (node (lf 8523341871) (lf 1022438073504071728) (lf 8523341871) (lf 8523341871)) (node (lf 5973352481) (lf 7010609506107596963860) (lf 5973352481) (lf 5973352481)) (node (lf 3162391) (lf 7674728336952530599984) (lf 3162391) (lf 3162391)))) (node (node (node (lf 112711552835723) (lf 3342681) (lf 1153030369411907652) (lf 112711552835723)) (node (lf 26941055131661) (lf 139652607492186) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 17181728862) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056431) (lf 1153042460952985622) (lf 2056431) (lf 2056431))) (node (node (lf 14161240211) (lf 95668115193886) (lf 14161240211) (lf 14161240211)) (node (lf 97318524526761) (lf 1022405086275698708) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839151171) (lf 5534689832924518449166) (lf 5839151171) (lf 5839151171)) (node (lf 2056419) (lf 1153018272367902752) (lf 2056419) (lf 2056419))) (node (node (lf 8043618172539877081226) (lf 126458199326806) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638710399019) (lf 1022425977802244128) (lf 34638710399019) (lf 34638710399019)) (node (lf 104576584825608357357895706) (lf 8117504219226196017166) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093884496544902398014) (lf 1153035864822644772) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 99517413499043) (lf 9298077842039919706156) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624713411) (lf 1022438074040942648) (lf 13624713411) (lf 13624713411)) (node (lf 64328208785445) (lf 1044916484390502420) (lf 64328208785445) (lf 64328208785445)) (node (lf 3227941) (lf 8560280138883256778800) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548899) (lf 3473717) (lf 8560226100085774745656) (lf 548899)) (node (lf 95668787273890) (lf 102266661453876) (lf 95668787273890) (lf 95668787273890)) (node (lf 12027664488512367419458) (lf 1044938474623098940) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 128108608413863) (lf 7674566193072293806102) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 113810124972175) (lf 3457383) (lf 1153042464845299792) (lf 113810124972175)) (node (lf 130304812916909) (lf 9298194966416557129828) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854109071898132676) (lf 6789077436038792790028) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484325) (lf 1153018271965249562) (lf 16980484325) (lf 16980484325))) (node (node (lf 117657945956498) (lf 136350985551916) (lf 117657945956498) (lf 117657945956498)) (node (lf 33538930286613) (lf 1022413882503069718) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564237461) (lf 5903651735997144842254) (lf 14564237461) (lf 14564237461)) (node (lf 7986798679) (lf 8560145022098342395936) (lf 7986798679) (lf 7986798679))) (node (node (lf 52231030431767) (lf 7600869293167915466782) (lf 52231030431767) (lf 52231030431767)) (node (lf 9224227824150620029082) (lf 1022438072698765348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087639) (lf 6051252713483388846100) (lf 6376087639) (lf 6376087639)) (node (lf 3326211) (lf 855775194974240806) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1253521) (lf 3277117) (lf 7969930291925018607676) (lf 1253521)) (node (lf 11342766245) (lf 117660227125306) (lf 11342766245) (lf 11342766245)) (node (lf 5973286983) (lf 1044959921273897028) (lf 5973286983) (lf 5973286983)) (node (lf 8121032777) (lf 7231916392896497319958) (lf 8121032777) (lf 8121032777))) (node (node (lf 3288473613) (lf 3506545) (lf 3288473613) (lf 3288473613)) (node (lf 34637904994319) (lf 1130506869958737932) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967751) (lf 1153009474932572172) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735087) (lf 1153042461221421082) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416393367) (lf 138550545711156) (lf 12416393367) (lf 12416393367)) (node (lf 846777897163571364) (lf 1022408385213284378) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 119311441748119) (lf 8117288046444081840142) (lf 119311441748119) (lf 119311441748119)) (node (lf 1024123) (lf 972865486751203360) (lf 1024123) (lf 1024123))) (node (node (lf 855771350710796430) (lf 9298086841542593069086) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 138551150198964) (lf 124805710594086) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364418639) (lf 6936768486617095995412) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162383) (lf 7010609521500759752752) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13624270987) (lf 3391821) (lf 7969930293024530235454) (lf 13624270987)) (node (lf 3959775243) (lf 119860592590926) (lf 3959775243) (lf 3959775243)) (node (lf 13758980235) (lf 140752723771472) (lf 13758980235) (lf 13758980235)) (node (lf 909411) (lf 7969849206241004863510) (lf 909411) (lf 909411))) (node (node (lf 1204243) (lf 3441021) (lf 1204243) (lf 1204243)) (node (lf 7010555477762724118670) (lf 1022418280012775438) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448841) (lf 7674728317161321299980) (lf 5436448841) (lf 5436448841)) (node (lf 1657384043480219696) (lf 7674593220167616217120) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 102815008776339) (lf 119860458373196) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639529) (lf 1044959918455324698) (lf 8120639529) (lf 8120639529)) (node (lf 14564384921) (lf 1153022669206519822) (lf 14564384921) (lf 14564384921)) (node (lf 141304224653501) (lf 7674674287159932289060) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12013887651) (lf 8043591158634331406380) (lf 12013887651) (lf 12013887651)) (node (lf 140200551866543) (lf 140752723509296) (lf 140200551866543) (lf 140200551866543)) (node (lf 1585317652275527712) (lf 7674701299961603538964) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3293463) (lf 7674737344151785357360) (lf 3293463) (lf 3293463)))) (node (node (node (lf 918828891648401546) (lf 3473755) (lf 8560262135479863541828) (lf 918828891648401546)) (node (lf 33538393350157) (lf 136354877866086) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114897932) (lf 5534662810227242549260) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859755) (lf 6493974574551758274586) (lf 1859755) (lf 1859755))) (node (node (lf 151734215417874) (lf 112160789856286) (lf 151734215417874) (lf 151734215417874)) (node (lf 797232803100295312) (lf 1022418280415428628) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761491) (lf 7674512145478718750734) (lf 1761491) (lf 1761491)) (node (lf 1859763) (lf 7674674284960909033504) (lf 1859763) (lf 1859763))) (node (node (lf 34636831121435) (lf 126458467762266) (lf 34636831121435) (lf 34636831121435)) (node (lf 94905178124558541550665770) (lf 1022438072430329888) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733373595) (lf 972855591146553358) (lf 121510733373595) (lf 121510733373595)) (node (lf 140754603163886) (lf 140748494979108) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 125905692598437) (lf 102266258800686) (lf 125905692598437) (lf 125905692598437)) (node (lf 8338874188302428700867) (lf 140752723574840) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 6493947550754970746902) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162407) (lf 1153049059767681072) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597579) (lf 3522871) (lf 1153042463234687032) (lf 1597579)) (node (lf 126455515504802) (lf 119858847760436) (lf 126455515504802) (lf 126455515504802)) (node (lf 12027736550504854511682) (lf 1022424880303865918) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8781695141208057757862) (lf 8560009908611962896406) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 113811198828687) (lf 3228009) (lf 990910671586295896) (lf 113811198828687)) (node (lf 130303739076749) (lf 127558583541864) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 1153003977374351372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484269) (lf 846761398649716762) (lf 16980484269) (lf 16980484269))) (node (node (lf 1677910037) (lf 113261375242286) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025198314593337364) (lf 1022425977131155478) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118761350267028) (lf 8117261024846317568014) (lf 118761350267028) (lf 118761350267028)) (node (lf 66527500640313) (lf 8117450185926272122912) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 105014166282395) (lf 7527109338470707314718) (lf 105014166282395) (lf 105014166282395)) (node (lf 1548349) (lf 1022413883576811558) (lf 1548349) (lf 1548349)) (node (lf 6376054863) (lf 7010483405318030360596) (lf 6376054863) (lf 6376054863)) (node (lf 3178761) (lf 936839988267057190) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1138699) (lf 3178821) (lf 1153035866433257532) (lf 1138699)) (node (lf 11879653541) (lf 138550948364346) (lf 11879653541) (lf 11879653541)) (node (lf 7047028805) (lf 1022435875957178438) (lf 7047028805) (lf 7047028805)) (node (lf 128108608659625) (lf 1153018271696814102) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5436219409) (lf 3473779) (lf 5436219409) (lf 5436219409)) (node (lf 105015240155307) (lf 1022431474018287628) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405532684431) (lf 6936768482219049484300) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911023) (lf 6789140497428692369440) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563877013) (lf 125356808634426) (lf 14563877013) (lf 14563877013)) (node (lf 846777897163456660) (lf 1022420479841370138) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 118761685926038) (lf 6789140487533087719438) (lf 118761685926038) (lf 118761685926038)) (node (lf 2072827) (lf 1153042461624074272) (lf 2072827) (lf 2072827))) (node (node (lf 88521290481808) (lf 8412697169198452523038) (lf 88521290481808) (lf 88521290481808)) (node (lf 1564735) (lf 1022418282294476848) (lf 1564735) (lf 1564735)) (node (lf 6376104017) (lf 792714904586289172) (lf 6376104017) (lf 6376104017)) (node (lf 3293455) (lf 7969840213335401267248) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1155085) (lf 3408207) (lf 1153035866567475262) (lf 1155085)) (node (lf 11611234443) (lf 138552290541646) (lf 11611234443) (lf 11611234443)) (node (lf 14698504387) (lf 1044959922616074328) (lf 14698504387) (lf 14698504387)) (node (lf 614443) (lf 7674728322658879438870) (lf 614443) (lf 614443))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 1022431474152505358) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858316945) (lf 8117504218126684389388) (lf 114912858316945) (lf 114912858316945)) (node (lf 958515) (lf 6936768493214165762080) (lf 958515) (lf 958515))) (node (node (lf 120409073901723) (lf 139651667968076) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614280857) (lf 1022413883174158368) (lf 136901614280857) (lf 136901614280857)) (node (lf 1794139) (lf 1153024868229808142) (lf 1794139) (lf 1794139)) (node (lf 1153060609606910140) (lf 8560136017098110894116) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 55528894308389) (lf 113261241024556) (lf 55528894308389) (lf 55528894308389)) (node (lf 139650796044462) (lf 1022420481854636088) (lf 139650796044462) (lf 139650796044462)) (node (lf 811075) (lf 7674737328758622568468) (lf 811075) (lf 811075)) (node (lf 3244315) (lf 936845485825196080) (lf 3244315) (lf 3244315)))) (node (node (node (lf 43432789811215) (lf 3375457) (lf 1153049061109858372) (lf 43432789811215)) (node (lf 90673421238059478307651596) (lf 9298185946023162839116) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793849541) (lf 7674485122781442850828) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224444023323630321834) (lf 7674566195271317061658) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12147925139) (lf 125354929586206) (lf 12147925139) (lf 12147925139)) (node (lf 1466419) (lf 1022425976996937748) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 5903633721598635327502) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 8560118000500578123808) (lf 8121131109) (lf 8121131109))) (node (node (lf 52229017165847) (lf 136354743648356) (lf 52229017165847) (lf 52229017165847)) (node (lf 94905178124557991190806554) (lf 140752723378208) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224362949183415074970) (lf 140747018584078) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204511707326) (lf 792724800190939174) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 1026915284316102818) (lf 117659421818926) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 11953940561512800755778) (lf 1130511271226540092) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1062977070778040516) (lf 7674539171474529533974) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3326247) (lf 8560136028093227171896) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 106663500726410) (lf 3309881) (lf 7231979464182001549372) (lf 106663500726410)) (node (lf 3825541159) (lf 7600977391653600460852) (lf 3825541159) (lf 3825541159)) (node (lf 127008023109831) (lf 124807321206846) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274597) (lf 6936714444521079078934) (lf 7047274597) (lf 7047274597))) (node (node (lf 927837191354318991) (lf 3391851) (lf 140752253075548) (lf 927837191354318991)) (node (lf 8707655931444491223180) (lf 1022401787203895308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523106831) (lf 6493974566855176880140) (lf 44535523106831) (lf 44535523106831)) (node (lf 909415) (lf 882790195668746266) (lf 909415) (lf 909415))) (node (node (lf 2214797333) (lf 1474612) (lf 2214797333) (lf 2214797333)) (node (lf 101716973740181) (lf 1022438071759241238) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775721031) (lf 6051252710184853962766) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956185305) (lf 8560181050895361425440) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 87421577519247) (lf 125354929586206) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810925) (lf 1130506871703568422) (lf 68723570810925) (lf 68723570810925)) (node (lf 6375989279) (lf 8560009907512451268628) (lf 6375989279) (lf 6375989279)) (node (lf 3293449) (lf 140748629196838) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2885902347) (lf 3293509) (lf 990895278423507004) (lf 2885902347)) (node (lf 15637815465) (lf 9371927876426256826426) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 140752723689542) (lf 1663051) (lf 1663051)) (node (lf 128108541542568) (lf 8117396137233185439766) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 14026940559) (lf 3408249) (lf 14026940559) (lf 14026940559)) (node (lf 105015240155279) (lf 1044959917515800588) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071971074416656526) (lf 7674674273965792755724) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1144045712428351662) (lf 7674584212968361459744) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1269787) (lf 1753174) (lf 1269787) (lf 1269787)) (node (lf 4228177943) (lf 1022424877887946778) (lf 4228177943) (lf 4228177943)) (node (lf 1777753) (lf 7010555459613533536270) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 6936723459416915230756) (lf 2072701) (lf 2072701))) (node (node (lf 88521290481808) (lf 9150611968144450551838) (lf 88521290481808) (lf 88521290481808)) (node (lf 34638576082975) (lf 1022424879364341808) (lf 34638576082975) (lf 34638576082975)) (node (lf 6376005665) (lf 7674674278363839266836) (lf 6376005665) (lf 6376005665)) (node (lf 3227925) (lf 1153024870511509552) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1207006484530044938) (lf 3424599) (lf 140750239809598) (lf 1207006484530044938)) (node (lf 12550758563) (lf 139652339056726) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140421) (lf 1044959922884509788) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056429) (lf 936831192174034966) (lf 2056429) (lf 2056429))) (node (node (lf 10403111059) (lf 3473791) (lf 10403111059) (lf 10403111059)) (node (lf 3288719401) (lf 124804099981326) (lf 3288719401) (lf 3288719401)) (node (lf 14027440272) (lf 1153042460281896972) (lf 14027440272) (lf 14027440272)) (node (lf 811091) (lf 7969786161343779700768) (lf 811091) (lf 811091))) (node (node (lf 981871590588432522) (lf 126457662455886) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1116994424494424216) (lf 1130506871300915232) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 52232909905947) (lf 1153025967741452302) (lf 52232909905947) (lf 52232909905947)) (node (lf 69826975096895) (lf 8560145024297365651492) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10773348927599102173218) (lf 126455380754476) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1597507) (lf 1022425979412856888) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 8560226080294565445652) (lf 1859779) (lf 1859779)) (node (lf 3244321) (lf 972874282844225584) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9961593097067841052682) (lf 3514795) (lf 140750776680518) (lf 9961593097067841052682)) (node (lf 97318390292621) (lf 9371909873022863589454) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 5903624713299868942348) (lf 130306155323589) (lf 130306155323589)) (node (lf 893005) (lf 1153009475872096282) (lf 893005) (lf 893005))) (node (node (lf 5838675991) (lf 139648580960286) (lf 5838675991) (lf 5838675991)) (node (lf 12550840499) (lf 124804502634516) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 6936651389728249266190) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 7969840204539308245024) (lf 7852564533) (lf 7852564533))) (node (node (lf 17044242358287) (lf 138553901154406) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399648939) (lf 1022418281489170468) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369947) (lf 6789077440436839301140) (lf 8389369947) (lf 8389369947)) (node (lf 141304291885304) (lf 7674674288259443916838) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 1368103) (lf 138550143057966) (lf 1368103) (lf 1368103)) (node (lf 13758931139) (lf 1022431477239513148) (lf 13758931139) (lf 13758931139)) (node (lf 1062975421309026468) (lf 1153006177068728342) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3440943) (lf 855785090578890808) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 548875) (lf 3309873) (lf 7969930289725995352120) (lf 548875)) (node (lf 127004935774371) (lf 8486430111093989425198) (lf 127004935774371) (lf 127004935774371)) (node (lf 1630279) (lf 1022438074309378108) (lf 1630279) (lf 1630279)) (node (lf 108203214782563297027211302) (lf 7010483406417541988374) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 96216999387275) (lf 3359079) (lf 1153040265822011472) (lf 96216999387275)) (node (lf 97318390243469) (lf 8486529214475047567450) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 5903633720499123699724) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501005) (lf 7010555466210603302938) (lf 8389501005) (lf 8389501005))) (node (node (lf 118208171532435) (lf 113261241024556) (lf 118208171532435) (lf 118208171532435)) (node (lf 837768498751226002) (lf 1022407285433204758) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14832787605) (lf 675618015739559950) (lf 14832787605) (lf 14832787605)) (node (lf 8523800679) (lf 7674701306558673305632) (lf 8523800679) (lf 8523800679))) (node (node (lf 52231030431771) (lf 95668115193886) (lf 52231030431771) (lf 52231030431771)) (node (lf 105015911211163) (lf 1022425978070679588) (lf 105015911211163) (lf 105015911211163)) (node (lf 139103053766861) (lf 5903651739295679725588) (lf 139103053766861) (lf 139103053766861)) (node (lf 3195139) (lf 8560136018197622521894) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598041) (lf 3506491) (lf 1153029269363392572) (lf 598041)) (node (lf 3825606697) (lf 9298194940028278063156) (lf 3825606697) (lf 3825606697)) (node (lf 1035945575865442498) (lf 1022435875822960708) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121032805) (lf 7674593214670058078230) (lf 8121032805) (lf 8121032805))) (node (node (lf 3288473615) (lf 3441009) (lf 3288473615) (lf 3288473615)) (node (lf 26941189349391) (lf 1022418279878557708) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465358) (lf 8117288045344570212364) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927759) (lf 1153035864151556122) (lf 7449927759) (lf 7449927759))) (node (node (lf 5973155865) (lf 125356405981236) (lf 5973155865) (lf 5973155865)) (node (lf 103916265447573) (lf 1022405086678351898) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 7010483402019495477262) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140754200363192) (lf 8560226086891635212320) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 855771900802187414) (lf 7600977379558972555294) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 139100905971885) (lf 1130517866820010022) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364451407) (lf 6936723450620822208532) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260685) (lf 828759094768107568) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13624254603) (lf 3260743) (lf 1153049060572987452) (lf 13624254603)) (node (lf 3959791659) (lf 126457528238156) (lf 3959791659) (lf 3959791659)) (node (lf 13893214411) (lf 124808529166416) (lf 13893214411) (lf 13893214411)) (node (lf 893027) (lf 846759199626461206) (lf 893027) (lf 893027))) (node (node (lf 14027071633) (lf 3375485) (lf 14027071633) (lf 14027071633)) (node (lf 105015105904783) (lf 1022405085873045518) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436465229) (lf 855760901323079692) (lf 5436465229) (lf 5436465229)) (node (lf 1657385143260479536) (lf 6789149504627947126816) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10404369013426501148690) (lf 2064508) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1515577) (lf 1022438072027676698) (lf 1515577) (lf 1515577)) (node (lf 8120901657) (lf 7674674275065304383502) (lf 8120901657) (lf 8120901657)) (node (lf 14020088513050138345532) (lf 8560081973902582349860) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12013838499) (lf 7527082324569524437036) (lf 12013838499) (lf 12013838499)) (node (lf 8523341855) (lf 124806381682736) (lf 8523341855) (lf 8523341855)) (node (lf 1585318752055656528) (lf 7674692292762348781588) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3211543) (lf 7969876242132420296752) (lf 3211543) (lf 3211543)))) (node (node (node (lf 112711552868493) (lf 3359067) (lf 7969930296323065118788) (lf 112711552868493)) (node (lf 24741897609229) (lf 126459138850916) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344237589254090412032012) (lf 17181925470) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958091) (lf 1044917583902130198) (lf 1958091) (lf 1958091))) (node (node (lf 7748434236364146507923) (lf 98966650126366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318524526737) (lf 1022407285298987028) (lf 97318524526737) (lf 97318524526737)) (node (lf 5839151123) (lf 5682263785514463297550) (lf 5839151123) (lf 5839151123)) (node (lf 2056403) (lf 6936804522011184791584) (lf 2056403) (lf 2056403))) (node (node (lf 1302559) (lf 136353804124246) (lf 1302559) (lf 1302559)) (node (lf 34638710399003) (lf 936836690067718176) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825607806998102042) (lf 936826794127523854) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544365527102) (lf 990882084283973668) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125905692565667) (lf 9150620983040286703660) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624729795) (lf 101161714303032) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 140747421237268) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260709) (lf 1153042462697816112) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1161964990027153418) (lf 3359031) (lf 1153035866164822072) (lf 1161964990027153418)) (node (lf 1035923583082487970) (lf 112162266251316) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 12027736546106405347394) (lf 1044959920737026108) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 131407143297191) (lf 7969714098252183502870) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 113811198713999) (lf 3539303) (lf 1044949469739335760) (lf 113811198713999)) (node (lf 130304007577741) (lf 9298276031209849946212) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 7305586270103599759372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 828747000140202010) (lf 15906676941) (lf 15906676941))) (node (node (lf 117658348617879) (lf 139649520484396) (lf 117658348617879) (lf 117658348617879)) (node (lf 31339638464533) (lf 1022418280549646358) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832672917) (lf 6493947546356924235790) (lf 14832672917) (lf 14832672917)) (node (lf 974951) (lf 1153025968949411872) (lf 974951) (lf 974951))) (node (node (lf 52231030431759) (lf 8412526032412612132894) (lf 52231030431759) (lf 52231030431759)) (node (lf 9224227824150619963546) (lf 124805576376356) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376087631) (lf 6493974571253223391252) (lf 6376087631) (lf 6376087631)) (node (lf 3416479) (lf 8560145025396877279270) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384593) (lf 3350935) (lf 8117504244514963456060) (lf 1384593)) (node (lf 11879653543) (lf 119859250413626) (lf 11879653543) (lf 11879653543)) (node (lf 7047028807) (lf 140752723673156) (lf 7047028807) (lf 7047028807)) (node (lf 8121032745) (lf 7674638250666331865110) (lf 8121032745) (lf 8121032745))) (node (node (lf 5435957261) (lf 3359091) (lf 5435957261) (lf 5435957261)) (node (lf 34637770711055) (lf 1022421578413490188) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 6936714439023520940044) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 1044919782925385754) (lf 7449731119) (lf 7449731119))) (node (node (lf 14563877015) (lf 139650057355316) (lf 14563877015) (lf 14563877015)) (node (lf 846777897163571348) (lf 1022413882771505178) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 119311441649815) (lf 720654012013346830) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040507) (lf 1153040262600785952) (lf 1040507) (lf 1040507))) (node (node (lf 1318945) (lf 9371873817837565493278) (lf 1318945) (lf 1318945)) (node (lf 138551150198956) (lf 1044959919260631078) (lf 138551150198956) (lf 138551150198956)) (node (lf 52232641437727) (lf 7231916391796985692180) (lf 52232641437727) (lf 52232641437727)) (node (lf 3211535) (lf 7231970450385677025328) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11476885643) (lf 3440973) (lf 8117504245614475083838) (lf 11476885643)) (node (lf 11745468587) (lf 125358150811726) (lf 11745468587) (lf 11745468587)) (node (lf 13893198019) (lf 140754334384208) (lf 13893198019) (lf 13893198019)) (node (lf 909387) (lf 855766398881218582) (lf 909387) (lf 909387))) (node (node (lf 1543675923) (lf 3473789) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 846754801915494414) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 663629) (lf 1153029266142167052) (lf 663629) (lf 663629)) (node (lf 974965) (lf 8560036935707285307424) (lf 974965) (lf 974965))) (node (node (lf 120407194820755) (lf 125358016593996) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120639513) (lf 140754333941786) (lf 8120639513) (lf 8120639513)) (node (lf 136903762043033) (lf 7010609502809062080526) (lf 136903762043033) (lf 136903762043033)) (node (lf 141304224522429) (lf 8560118002699601379364) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8338730055520019054755) (lf 8486313016404165951532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551866527) (lf 140749300523056) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859683) (lf 855765299369590804) (lf 1859683) (lf 1859683)) (node (lf 3326231) (lf 1153030368069730352) (lf 3326231) (lf 3326231)))) (node (node (node (lf 112161729912970) (lf 3490139) (lf 990899676470018116) (lf 112161729912970)) (node (lf 33538124849165) (lf 138553901154406) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082885) (lf 5903597691702104670220) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056395) (lf 6789122479731647971354) (lf 2056395) (lf 2056395))) (node (node (lf 1243022086067363858) (lf 113260301500446) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 97318457409680) (lf 846758100450377748) (lf 97318457409680) (lf 97318457409680)) (node (lf 1794259) (lf 666610816484802574) (lf 1794259) (lf 1794259)) (node (lf 1728691) (lf 7969822190140798730272) (lf 1728691) (lf 1728691))) (node (node (lf 52229017165851) (lf 138553095848026) (lf 52229017165851) (lf 52229017165851)) (node (lf 94905178124558541550665754) (lf 124805307940896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126020867820241098) (lf 990869989656068110) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1153061709118554302) (lf 6789194543922755797030) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 125906229469349) (lf 8043618181331607306286) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 855787289937690684) (lf 1613893) (lf 1613893)) (node (lf 130307766132933) (lf 6789095455934860443670) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211559) (lf 7010609525898806263864) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335443) (lf 3211577) (lf 1044936275599802424) (lf 1335443)) (node (lf 1384489) (lf 125356405981236) (lf 1384489) (lf 1384489)) (node (lf 118211393151171) (lf 1022431477373730878) (lf 118211393151171) (lf 118211393151171)) (node (lf 1044962122311188646) (lf 1153009475603660822) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 783713206245908618) (lf 3309929) (lf 1153042465382170712) (lf 783713206245908618)) (node (lf 130304812884109) (lf 1022395190134030348) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898083468) (lf 693631314737446924) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 1153024869035114522) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214797335) (lf 117659421818926) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025196665124454420) (lf 1022431474689376278) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 120960373522580) (lf 693632414249074702) (lf 120960373522580) (lf 120960373522580)) (node (lf 13872496543863466164312) (lf 8560172043696106668064) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88521357582479) (lf 7600896314765679738910) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504365) (lf 1022418281623388198) (lf 33539064504365) (lf 33539064504365)) (node (lf 8523604055) (lf 7674566191972782178324) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 8560226090190170095654) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006739467) (lf 3195205) (lf 8117540273311982485564) (lf 1006739467)) (node (lf 12416524453) (lf 139650460008506) (lf 12416524453) (lf 12416524453)) (node (lf 5973352521) (lf 1022438074980466758) (lf 5973352521) (lf 5973352521)) (node (lf 136904835915945) (lf 6936804516513626652694) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9731956877) (lf 3539315) (lf 9731956877) (lf 9731956877)) (node (lf 97318524510351) (lf 1022435872064864268) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071971074416656582) (lf 7674638245168773726220) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17114718415) (lf 6936714450018637217824) (lf 17114718415) (lf 17114718415))) (node (node (lf 12416458905) (lf 139650460008506) (lf 12416458905) (lf 12416458905)) (node (lf 4228325415) (lf 1130506870898262042) (lf 4228325415) (lf 4228325415)) (node (lf 972895731106496662) (lf 6936723447322287325198) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2089211) (lf 1044923081460269088) (lf 2089211) (lf 2089211))) (node (node (lf 88521290481808) (lf 9298140884738121613342) (lf 88521290481808) (lf 88521290481808)) (node (lf 4228341807) (lf 846773493613166640) (lf 4228341807) (lf 4228341807)) (node (lf 6376103969) (lf 8560081965106489327636) (lf 6376103969) (lf 6376103969)) (node (lf 3326223) (lf 8117414165925346115632) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1206988890464952330) (lf 3440975) (lf 972881979425620030) (lf 1206988890464952330)) (node (lf 11745452195) (lf 139651802185806) (lf 11745452195) (lf 11745452195)) (node (lf 14698504331) (lf 140752723837016) (lf 14698504331) (lf 14698504331)) (node (lf 109412288176133264657432618) (lf 1153029266813255702) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959233624260750) (lf 1130517865209397262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027440332) (lf 8560226075896518934540) (lf 14027440332) (lf 14027440332)) (node (lf 974947) (lf 7010555469509138186272) (lf 974947) (lf 974947))) (node (node (lf 120409073868947) (lf 117661569302606) (lf 120409073868947) (lf 120409073868947)) (node (lf 101716906541208) (lf 1022418281220735008) (lf 101716906541208) (lf 101716906541208)) (node (lf 52233044189211) (lf 7674701296663068655630) (lf 52233044189211) (lf 52233044189211)) (node (lf 1153060609606779068) (lf 1153024869706203172) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 55528894341157) (lf 117659287601196) (lf 55528894341157) (lf 55528894341157)) (node (lf 139650796044446) (lf 1130506872911527992) (lf 139650796044446) (lf 139650796044446)) (node (lf 811043) (lf 1153030366190682132) (lf 811043) (lf 811043)) (node (lf 3277083) (lf 8560226095687728234544) (lf 3277083) (lf 3277083)))) (node (node (node (lf 43433863553039) (lf 3408225) (lf 936857580453101638) (lf 43433863553039)) (node (lf 90673421238057828838834188) (lf 8043744299713359953998) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713566560397) (lf 639588119208902668) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 8117288053041151606810) (lf 1941613) (lf 1941613))) (node (node (lf 12147957909) (lf 126454441230366) (lf 12147957909) (lf 12147957909)) (node (lf 434227) (lf 1022431474555158548) (lf 434227) (lf 434227)) (node (lf 14430134467) (lf 6124994650483552600078) (lf 14430134467) (lf 14430134467)) (node (lf 8121131061) (lf 1153022670414479392) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636831121423) (lf 138553766936676) (lf 34636831121423) (lf 34636831121423)) (node (lf 105016045559987) (lf 140754333990944) (lf 105016045559987) (lf 105016045559987)) (node (lf 1126020317460381850) (lf 1153049057485979662) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304359002361) (lf 8560081975002093977638) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1026919682362613922) (lf 119858445107246) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1459221259681833026) (lf 891816086956720188) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1062977070778040484) (lf 8117261029244364079126) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3375405) (lf 1153024871048380472) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 204817) (lf 3359035) (lf 855787289602146364) (lf 204817)) (node (lf 7046766631) (lf 9298086853637220974644) (lf 7046766631) (lf 7046766631)) (node (lf 117661570228418) (lf 138001460740158) (lf 117661570228418) (lf 117661570228418)) (node (lf 66527500755045) (lf 7674584207470803320854) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 927837191354310794) (lf 3457387) (lf 1153049062720471132) (lf 927837191354310794)) (node (lf 8707709976289488486540) (lf 1022405085738827788) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232238784527) (lf 6789122472035066576908) (lf 52232238784527) (lf 52232238784527)) (node (lf 1040495) (lf 1153030366593335322) (lf 1040495) (lf 1040495))) (node (node (lf 3825410069) (lf 112162266251316) (lf 3825410069) (lf 3825410069)) (node (lf 103915996995749) (lf 124804636852246) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232775720983) (lf 6125039686479826386958) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303956185273) (lf 1153030366995988512) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 105014032031895) (lf 126454441230366) (lf 105014032031895) (lf 105014032031895)) (node (lf 1423205656064065580) (lf 1022421580158320678) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 8523603999) (lf 1153009475469443092) (lf 8523603999) (lf 8523603999)) (node (lf 3326217) (lf 1153049059096592422) (lf 3326217) (lf 3326217)))) (node (node (node (lf 5033385995) (lf 3342661) (lf 8560280145480326545468) (lf 5033385995)) (node (lf 15637881001) (lf 8486529196882861523002) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 140754334302278) (lf 5302231115) (lf 5302231115)) (node (lf 1117020816129425576) (lf 828744801116946454) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10805715085) (lf 3424633) (lf 10805715085) (lf 10805715085)) (node (lf 131404458762415) (lf 140752723214348) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071971074416623758) (lf 8117396131735627300876) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7449944113) (lf 738678306127511584) (lf 7449944113) (lf 7449944113))) (node (node (lf 50031738740763) (lf 1785946) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437260579666500304918) (lf 1022425977399590938) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 5973401673) (lf 7674638246268285353998) (lf 5973401673) (lf 5973401673)) (node (lf 68727329366077) (lf 7674593222366639472676) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10805772432) (lf 9298185920734395400222) (lf 10805772432) (lf 10805772432)) (node (lf 69823216705583) (lf 1022425978875985968) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241853521) (lf 8117396136133673811988) (lf 6241853521) (lf 6241853521)) (node (lf 3277077) (lf 855780692532379696) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1207006484530069517) (lf 3211609) (lf 1153049060707205182) (lf 1207006484530069517)) (node (lf 12550758539) (lf 125358956118106) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 140752723869788) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 1153035863883120662) (lf 1941707) (lf 1941707))) (node (node (lf 12013723795) (lf 3506559) (lf 12013723795) (lf 12013723795)) (node (lf 3288719377) (lf 1044959917650018318) (lf 3288719377) (lf 3288719377)) (node (lf 14027423888) (lf 1044912086343991308) (lf 14027423888) (lf 14027423888)) (node (lf 811059) (lf 8117360113933724549152) (lf 811059) (lf 811059))) (node (node (lf 981886983952621714) (lf 136353267253326) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 136351858360472) (lf 1022421579755667488) (lf 136351858360472) (lf 136351858360472)) (node (lf 50033349713947) (lf 7674728318260832927758) (lf 50033349713947) (lf 50033349713947)) (node (lf 69826438225983) (lf 7674728330355460833316) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10773348927599370608674) (lf 138550008840236) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4765294659) (lf 1022431476971077688) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 1153035863748902932) (lf 1859747) (lf 1859747)) (node (lf 3277089) (lf 8560262124484747264048) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9961593105863934074890) (lf 3375461) (lf 1153049061244076102) (lf 9961593105863934074890)) (node (lf 103915460059301) (lf 9371927887421373104206) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724033677) (lf 6493920523659648335884) (lf 114912724033677) (lf 114912724033677)) (node (lf 892973) (lf 6936714446720102334490) (lf 892973) (lf 892973))) (node (node (lf 5838725143) (lf 95669054717996) (lf 5838725143) (lf 5838725143)) (node (lf 12148170915) (lf 1044959918052671508) (lf 12148170915) (lf 12148170915)) (node (lf 14832836819) (lf 7010438366023221690382) (lf 14832836819) (lf 14832836819)) (node (lf 8523817079) (lf 8117414157129253093408) (lf 8523817079) (lf 8523817079))) (node (node (lf 34636696870935) (lf 139653412798566) (lf 34636696870935) (lf 34636696870935)) (node (lf 103916399648923) (lf 846766896543399972) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605901) (lf 7010438369321756573716) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249059068) (lf 8560118003799113007142) (lf 17249059068) (lf 17249059068))) (node (node (lf 6912548903) (lf 139649654702126) (lf 6912548903) (lf 6912548903)) (node (lf 125907840311491) (lf 972880880249536572) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 6051252714582900473878) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 1153025970560024632) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 286739) (lf 3391797) (lf 8117504242315940200504) (lf 286739)) (node (lf 127005338443943) (lf 9371873826633658515502) (lf 127005338443943) (lf 127005338443943)) (node (lf 47834058006599) (lf 103360737558588) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407277777095) (lf 7231844335302459260950) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 113809185431691) (lf 3408231) (lf 990906273539784784) (lf 113809185431691)) (node (lf 130304007577765) (lf 9298185953719744233562) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 6051207673089068548108) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389500973) (lf 7674638252865355120666) (lf 8389500973) (lf 8389500973))) (node (node (lf 86871620378770) (lf 119858310889516) (lf 86871620378770) (lf 86871620378770)) (node (lf 1482805) (lf 1022408384944848918) (lf 1482805) (lf 1482805)) (node (lf 14832836805) (lf 8559964868217642598414) (lf 14832836805) (lf 14832836805)) (node (lf 8523800663) (lf 7969849211738563002400) (lf 8523800663) (lf 8523800663))) (node (node (lf 34636696838159) (lf 7527055295275178770462) (lf 34636696838159) (lf 34636696838159)) (node (lf 102816351084699) (lf 1022431475628900388) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353229) (lf 7305604288900155785236) (lf 16980353229) (lf 16980353229)) (node (lf 3260675) (lf 1153024869840420902) (lf 3260675) (lf 3260675)))) (node (node (node (lf 598057) (lf 3522875) (lf 7674737350748855124028) (lf 598057)) (node (lf 7046832169) (lf 112162668904506) (lf 7046832169) (lf 7046832169)) (node (lf 4899528773) (lf 1022438074846249028) (lf 4899528773) (lf 4899528773)) (node (lf 7047258185) (lf 6936768487716607623190) (lf 7047258185) (lf 7047258185))) (node (node (lf 5435957263) (lf 3457393) (lf 5435957263) (lf 5435957263)) (node (lf 34637904994343) (lf 846753702403866636) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300615) (lf 720652912501719052) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449927727) (lf 972862188216320026) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268893333) (lf 126455917625396) (lf 10268893333) (lf 10268893333)) (node (lf 101716973625493) (lf 1130491477735243802) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 7674566188674247294990) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754200232120) (lf 1153035864554209312) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 855771900802187406) (lf 9298077834343338311710) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 103916332548268) (lf 1022435873809694758) (lf 103916332548268) (lf 103916332548268)) (node (lf 52232909873183) (lf 7674593213570546450452) (lf 52232909873183) (lf 52232909873183)) (node (lf 3293453) (lf 8560118009296671146032) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10403045515) (lf 3293511) (lf 7674728344649111994430) (lf 10403045515)) (node (lf 3154468899) (lf 138552156323916) (lf 3154468899) (lf 3154468899)) (node (lf 13758980291) (lf 138002668699728) (lf 13758980291) (lf 13758980291)) (node (lf 893003) (lf 1153024868766679062) (lf 893003) (lf 893003))) (node (node (lf 14027202705) (lf 3391869) (lf 14027202705) (lf 14027202705)) (node (lf 105015105872015) (lf 1022408384407977998) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465225) (lf 8560145011103226118156) (lf 5436465225) (lf 5436465225)) (node (lf 1657385143260282928) (lf 6936723457217891975200) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10404369013426501148682) (lf 2080894) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 3825639465) (lf 124804905287706) (lf 3825639465) (lf 3825639465)) (node (lf 12691900403601495359512) (lf 828740403070435342) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 114852565098911132447113276) (lf 1153018272636338212) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11476983971) (lf 7600869300864496861228) (lf 11476983971) (lf 11476983971)) (node (lf 69823216607263) (lf 1044959919931719728) (lf 69823216607263) (lf 69823216607263)) (node (lf 1585318752055656480) (lf 8560136008302017871892) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3227927) (lf 8560172052492199690288) (lf 3227927) (lf 3227927)))) (node (node (node (lf 94567664820362) (lf 3391835) (lf 8560226106682844512324) (lf 94567664820362)) (node (lf 33538393350181) (lf 136354743648356) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827885064449117683724) (lf 140753059471464) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958059) (lf 140747555454998) (lf 1958059) (lf 1958059))) (node (node (lf 1220629) (lf 102265185058846) (lf 1220629) (lf 1220629)) (node (lf 797232803100295312) (lf 1022408384810631188) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107586627) (lf 5903624714399380570126) (lf 6107586627) (lf 6107586627)) (node (lf 2056371) (lf 7010591498306157215776) (lf 2056371) (lf 2056371))) (node (node (lf 18144022454295) (lf 138552827412566) (lf 18144022454295) (lf 18144022454295)) (node (lf 33539064422427) (lf 1022431475360464928) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510733439179) (lf 8560226076996030562318) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457101795695841518534718) (lf 8560280132286187012132) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125906229436579) (lf 98967723868206) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161600707) (lf 124806918553656) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280612) (lf 1153049057888632852) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309861) (lf 1044931877553291312) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 972878680890736696) (lf 1204363)) (node (lf 126455112851618) (lf 113261777895476) (lf 126455112851618) (lf 126455112851618)) (node (lf 12027736550504451858498) (lf 140750105632828) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1071984270166999238) (lf 8117288050842128351254) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 113810124955787) (lf 3178857) (lf 140751447769168) (lf 113810124955787)) (node (lf 103915460010125) (lf 9298276032309361573990) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 7674521151578461880332) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 1153022670011826202) (lf 15906676909) (lf 15906676909))) (node (node (lf 117658348609682) (lf 1425454) (lf 117658348609682) (lf 117658348609682)) (node (lf 33538661720085) (lf 846759199962005526) (lf 33538661720085) (lf 33538661720085)) (node (lf 120960776290500) (lf 7010456380421731205134) (lf 120960776290500) (lf 120960776290500)) (node (lf 974935) (lf 7305793446681575456800) (lf 974935) (lf 974935))) (node (node (lf 88521357615255) (lf 9371756724247253647390) (lf 88521357615255) (lf 88521357615255)) (node (lf 9224218816401005428890) (lf 1044959919126413348) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523604059) (lf 6789122476433113088020) (lf 8523604059) (lf 8523604059)) (node (lf 3514795) (lf 7674728331454972461094) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384601) (lf 3547567) (lf 936852082894962748) (lf 1384601)) (node (lf 12416524455) (lf 125356808634426) (lf 12416524455) (lf 12416524455)) (node (lf 5436416069) (lf 140754334285892) (lf 5436416069) (lf 5436416069)) (node (lf 108807751456828358694338600) (lf 8117360108436166410262) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3288604689) (lf 3391859) (lf 3288604689) (lf 3288604689)) (node (lf 91277957943850287122169894) (lf 1022424876948422668) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967695) (lf 7674584201973245181964) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718439) (lf 140747823890458) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805780629) (lf 1523770) (lf 10805780629) (lf 10805780629)) (node (lf 828761849185206420) (lf 1022418280818081818) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 118211661586583) (lf 8560009904213916385294) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007707) (lf 990879885260718112) (lf 1007707) (lf 1007707))) (node (node (lf 2214846481) (lf 8043744273325080887326) (lf 2214846481) (lf 2214846481)) (node (lf 1135011022429913260) (lf 140752723427366) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825364353055) (lf 7674638249566820237332) (lf 69825364353055) (lf 69825364353055)) (node (lf 3244303) (lf 7305757426680649449520) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13624369291) (lf 3457357) (lf 936853182406590526) (lf 13624369291)) (node (lf 11611234467) (lf 126457662455886) (lf 11611234467) (lf 11611234467)) (node (lf 14698537163) (lf 1022438076188426328) (lf 14698537163) (lf 14698537163)) (node (lf 909355) (lf 8560145016600784257046) (lf 909355) (lf 909355))) (node (node (lf 1812111379) (lf 3506557) (lf 1812111379) (lf 1812111379)) (node (lf 8781442908838841073806) (lf 1022421578547707918) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 663625) (lf 891789698342109196) (lf 663625) (lf 663625)) (node (lf 958563) (lf 1153012774809681952) (lf 958563) (lf 958563))) (node (node (lf 102815008776331) (lf 126457528238156) (lf 102815008776331) (lf 102815008776331)) (node (lf 11511308765289616048152) (lf 1022407286104293408) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711884953) (lf 7674692289463813898254) (lf 16711884953) (lf 16711884953)) (node (lf 139104127525053) (lf 7010609514903689986084) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1351717) (lf 102266124582956) (lf 1351717) (lf 1351717)) (node (lf 140200551768223) (lf 140754334122032) (lf 140200551768223) (lf 140200551768223)) (node (lf 827491) (lf 7674728321559367811092) (lf 827491) (lf 827491)) (node (lf 3162395) (lf 7969930285327948841008) (lf 3162395) (lf 3162395)))) (node (node (node (lf 112161729937549) (lf 3539291) (lf 1153042464039993412) (lf 112161729937549)) (node (lf 59926403915789) (lf 138555109113976) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301387) (lf 6493893502061884063756) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056363) (lf 6936696432321592819738) (lf 2056363) (lf 2056363))) (node (node (lf 151736094490645) (lf 117658348077086) (lf 151736094490645) (lf 151736094490645)) (node (lf 97318457376912) (lf 1022420479438716948) (lf 97318457376912) (lf 97318457376912)) (node (lf 1728707) (lf 1153002877996924942) (lf 1728707) (lf 1728707)) (node (lf 137454121795762) (lf 8117396142730743578656) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 18144022421519) (lf 139652607492186) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550600218) (lf 137999447474208) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126020867820241050) (lf 1153042460416114702) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 140754603163838) (lf 6936768496512700645414) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 125906229502117) (lf 112161863598126) (lf 125906229502117) (lf 125906229502117)) (node (lf 55530505150531) (lf 882808887701962812) (lf 55530505150531) (lf 55530505150531)) (node (lf 130307766132901) (lf 6936669408524805292054) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227943) (lf 7674692312553558081592) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597587) (lf 3227961) (lf 140749837156408) (lf 1597587)) (node (lf 2751782949) (lf 126455917625396) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173379) (lf 1130517868430622782) (lf 127007486173379) (lf 127007486173379)) (node (lf 1071983720075411622) (lf 6493992586751244533782) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 927828394321764490) (lf 3342697) (lf 140751984640088) (lf 927828394321764490)) (node (lf 6936768500368374268044) (lf 1022398488668962828) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 1153006176397639692) (lf 1695823) (lf 1695823)) (node (lf 1135037413527748780) (lf 855768597904474138) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3825410071) (lf 119858445107246) (lf 3825410071) (lf 3825410071)) (node (lf 103916265447603) (lf 1130517865746268182) (lf 103916265447603) (lf 103916265447603)) (node (lf 120960776175764) (lf 8559982882616152113166) (lf 120960776175764) (lf 120960776175764)) (node (lf 13872496543863466164280) (lf 1153029267484344352) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 105014166282391) (lf 113260301500446) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723570860085) (lf 846767996055027750) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376054815) (lf 8117288049742616723476) (lf 6376054815) (lf 6376054815)) (node (lf 3227913) (lf 1153035864956862502) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1812045835) (lf 3227973) (lf 972880879913992252) (lf 1812045835)) (node (lf 15637749925) (lf 7600977394952135344186) (lf 15637749925) (lf 15637749925)) (node (lf 7047094345) (lf 124807858077766) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899561) (lf 7010591492808599076886) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10805715087) (lf 3252619) (lf 10805715087) (lf 10805715087)) (node (lf 105015240155303) (lf 1022438071088152588) (lf 105015240155303) (lf 105015240155303)) (node (lf 936862535504150670) (lf 1153018271025725452) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17114718383) (lf 7010501426313609642016) (lf 17114718383) (lf 17114718383))) (node (node (lf 14563942553) (lf 1671244) (lf 14563942553) (lf 14563942553)) (node (lf 4228325399) (lf 1022421579353014298) (lf 4228325399) (lf 4228325399)) (node (lf 118761685827734) (lf 747675609777618958) (lf 118761685827734) (lf 118761685827734)) (node (lf 2056411) (lf 140748226543648) (lf 2056411) (lf 2056411))) (node (node (lf 10805821592) (lf 9371927861033094037534) (lf 10805821592) (lf 10805821592)) (node (lf 4228341791) (lf 1022420481317765168) (lf 4228341791) (lf 4228341791)) (node (lf 6376071249) (lf 1153018271562596372) (lf 6376071249) (lf 6376071249)) (node (lf 3178773) (lf 846773493277622320) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1207006482650996746) (lf 3457359) (lf 8560280146579838173246) (lf 1207006482650996746)) (node (lf 12550791339) (lf 119861129461846) (lf 12550791339) (lf 12550791339)) (node (lf 8043708269824413548682) (lf 140754334449752) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958125) (lf 7674737329858134196246) (lf 1958125) (lf 1958125))) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 1022435872199081998) (lf 1450033) (lf 1450033)) (node (lf 114912791199888) (lf 1153035863212032012) (lf 114912791199888) (lf 114912791199888)) (node (lf 974931) (lf 7231916398394055458848) (lf 974931) (lf 974931))) (node (node (lf 120409073868939) (lf 119860592590926) (lf 120409073868939) (lf 120409073868939)) (node (lf 136351858458792) (lf 846764697520144416) (lf 136351858458792) (lf 136351858458792)) (node (lf 51133398278171) (lf 855762000834707470) (lf 51133398278171) (lf 51133398278171)) (node (lf 1139548160517701820) (lf 7674701308757696561188) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10773132750418941878306) (lf 119858310889516) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1144019321196232862) (lf 1022421581366280248) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1876195) (lf 8117504222524730900500) (lf 1876195) (lf 1876195)) (node (lf 3178785) (lf 1153035865627951152) (lf 3178785) (lf 3178785)))) (node (node (node (lf 43433863667727) (lf 3473761) (lf 8560226107782356140102) (lf 43433863667727)) (node (lf 97318390292645) (lf 8412679181188222074958) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849485) (lf 1152999579327774732) (lf 121509793849485) (lf 121509793849485)) (node (lf 893029) (lf 720660609083113498) (lf 893029) (lf 893029))) (node (node (lf 98966248267922) (lf 136350046027806) (lf 98966248267922) (lf 98966248267922)) (node (lf 3959857203) (lf 1022435872601735188) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 6493929531958414721038) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 7010609512704666730528) (lf 8389566565) (lf 8389566565))) (node (node (lf 52229017165839) (lf 139653278580836) (lf 52229017165839) (lf 52229017165839)) (node (lf 105016045559979) (lf 1022408385884373028) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810525) (lf 5682272796012252938260) (lf 1810525) (lf 1810525)) (node (lf 141304291885304) (lf 1153018272770555942) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 1026919682631049378) (lf 125356003328046) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1459221259950268482) (lf 1022425979681292348) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 8707908163813707907236) (lf 693636812295585814) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457325) (lf 7674701319752812838968) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 335889) (lf 3391803) (lf 8560145037491505184828) (lf 335889)) (node (lf 3288670245) (lf 9298122882434240004148) (lf 3288670245) (lf 3288670245)) (node (lf 126457663250626) (lf 1044959920871243838) (lf 126457663250626) (lf 126457663250626)) (node (lf 57731273498697) (lf 8117306065240637866006) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187857) (lf 3285391) (lf 140753058463838) (lf 1187857)) (node (lf 8707709974640019669132) (lf 1022407284762116108) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232104501263) (lf 7231844329804901122060) (lf 52232104501263) (lf 52232104501263)) (node (lf 909391) (lf 8117504225823265783834) (lf 909391) (lf 909391))) (node (node (lf 5972893717) (lf 113261777895476) (lf 5972893717) (lf 5972893717)) (node (lf 103915996995733) (lf 1044959918186889238) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106488855) (lf 6493974567954688507918) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956054201) (lf 7969930276531855818784) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 105014032031887) (lf 136350046027806) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399665325) (lf 1022424878693253158) (lf 103916399665325) (lf 103916399665325)) (node (lf 52232909938767) (lf 6493992585651732906004) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178765) (lf 6936804530807277813808) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597722763) (lf 3162439) (lf 1153042463503122492) (lf 9597722763)) (node (lf 8560118009301034123428) (lf 113263388508236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5167996995) (lf 972891875365814352) (lf 5167996995) (lf 5167996995)) (node (lf 136355080093864) (lf 8560117995003019984918) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 11879456909) (lf 3449251) (lf 11879456909) (lf 11879456909)) (node (lf 131403519221903) (lf 1022398488803180558) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071970524325265550) (lf 1153022669072302092) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7315529777) (lf 8560027928508030550048) (lf 7315529777) (lf 7315529777))) (node (node (lf 50031738707979) (lf 1867876) (lf 50031738707979) (lf 50031738707979)) (node (lf 11437512784544570687526) (lf 1022431474957811738) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 8120901719) (lf 792711606051405838) (lf 8120901719) (lf 8120901719)) (node (lf 14020088513050675347548) (lf 6789194542823244169252) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2617548835) (lf 9150620975343705309214) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705567) (lf 1022431476434206768) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241853473) (lf 8560117993903508357140) (lf 6241853473) (lf 6241853473)) (node (lf 3293461) (lf 8560145030894435418160) (lf 3293461) (lf 3293461)))) (node (node (node (lf 95117487743115) (lf 3277145) (lf 7674737355146901635140) (lf 95117487743115)) (node (lf 6862972516324592599178) (lf 126458467762266) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132727140365) (lf 140754334482524) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941675) (lf 972859989193064470) (lf 1941675) (lf 1941675))) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (node (lf 3288703017) (lf 140752723230734) (lf 3288703017) (lf 3288703017)) (node (lf 1728595) (lf 140746884366348) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 792721501656055840) (lf 679987) (lf 679987))) (node (node (lf 981886983952621706) (lf 139651802185806) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1116994424494424216) (lf 1130507970812559392) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 104576584825608357357961290) (lf 1153029266276384782) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544902529118) (lf 8117504231320823922724) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10773348927599370633253) (lf 139649520484396) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 97322144410151951708749891) (lf 1130517868027969592) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1876069) (lf 990873288190951444) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 1153040263674527792) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9961593105864873607183) (lf 3391845) (lf 8117540284307098763344) (lf 9961593105864873607183)) (node (lf 95119232770189) (lf 9371927891819419615318) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960662733) (lf 6936642381429482881036) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501029) (lf 8117306067439661121562) (lf 8389501029) (lf 8389501029))) (node (node (lf 10256777031044749778962) (lf 98967589650476) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12148170899) (lf 140752723279892) (lf 12148170899) (lf 12148170899)) (node (lf 14564352197) (lf 7674521152677973508110) (lf 14564352197) (lf 14564352197)) (node (lf 8121147495) (lf 846764697184600096) (lf 8121147495) (lf 8121147495))) (node (node (lf 52228882915351) (lf 139654620758136) (lf 52228882915351) (lf 52228882915351)) (node (lf 103916399583387) (lf 1022420480512458788) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369933) (lf 7674521155976508391444) (lf 8389369933) (lf 8389369933)) (node (lf 17249059064) (lf 1153022670817132582) (lf 17249059064) (lf 17249059064))) (node (node (lf 6912598055) (lf 7600977388355065577518) (lf 6912598055) (lf 6912598055)) (node (lf 15369543875) (lf 1022435875286089788) (lf 15369543875) (lf 15369543875)) (node (lf 57731273252903) (lf 6493974572352735019030) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211569) (lf 7674728341350577111096) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p43075 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e8290cc421097d204645f8810a42f1bec90ac8bf116322c437048079192201a3d5c8c10f55484e45b87daa423222c411520f91861e82906c1372417030c0185209818a00c2903c5bb18c948163d088c30f89480e3e280fea40316842d28a76a3ff1f843ca51fd826a47ee06281bca3f344e428951f7860e0d528fac7af0fc722dc3f151f3817600c28f8c1390061057e2a4853282bb057c007815ca3df09141cc836ea3db0dbc8f48564a3d70c0c180918ca33b1cd435b919ca3d3209c417886e8edb1cd4357876ca3cf1cc41dc91b4a3a31c3c8e850a58e6e160c3a8489b818606ea42dc8bf10b521ee27690a48cab1a7c26286551136128242cc87b10b147960638030a3c720bc413488b9152222a8b0c65522c2208a8afc7310772457a469c73105f20edc1b5481d91a620743b0c72d0ec21b641b551e1a1d623128efc4e10b16157a8eec731027a16442b151db818e13728ecd1830ce5475e464887490a3235442846058ba21812382c7050d461d7a8eac0b9012d474e33486e90ae5474607e8342a39f102430051cd87f6006a8e5c23906bd47262008492a38f111424550ab889213b42c08572a1531ce4854838f21560c0418191928f9f23043e751c58fba1e663cc8028a1531ce4338825b04ba42a240bc8b7102d470e11b863e9137226c4648852903721c440d47918d3a1e428e0c69d0ebd227644e8654a37f03f4733518f8e721bb41808303231e15d23c6c78d118d45de39784410d0a45da8dec2570ce5461604984ba90f3100424547918e5e21e43c8918490cb1ce41e586b70ee51e46432875f0f221b34462873ea377235443251858e5e158c2b0864d2309437e39c815708aa437c8dc47658e5a1d928dcc73904ba055c1c751b790ea1722872d0e510a146d6384876290f31cac46988d70f221e34462886723691e3e3c78878a2a700a48a9834ea36b158c2b086470da21cfa8d9c0db021d46c634e91af8e121d7a8d6c4ef235713c400d42ed8e720f343b942e985da00b417451a98d561cb438483c30ec1469e228844d0035469639687050d461d828d1c23b0c7946862ec86b10836185a8cfc44522f146761e5876ca33708c411585f4a33317642ee820c91331e4444c8654a32f195446288d5113121b63c7886ca1a7169439691970e7e23143c8886511a6434a8cbc5a508861aa439686cd0da21d7c871855ea32b2324433519388aa463a8c8c04f02aa463e229801aa31b112c223801aa1c7438c433518b802e056a8c4c6ef009e0fa4071801aa30f0adc17751858dae1d7a8c1c5db0bba006a8c0c7070b561d7a427c8a9109d45fe46388c9114545f685688a0a2f719f48b286c50ff2235445051798d2a44a28bbc8d70f1a219c4698791118a15f439f86d10abd45d63968760a2e71a3433951718bae1a2c2fa516f8392084a8b6c09304ae0f24168516b84ae0b428b4c5d70d1e44a28b3d15911a51fee3fd88bf1111459612182d9055d0d661ac86548c0b10243025163817e0bba8b0c8a91139457e17c836a854b192432986c7054a12928aec24905f20dca3afc72d0ebd456e432915991aa23123fec8a90ff9455e10586b3041d45568a080f6a2a720643ccc89f0f3145461f0841ea29f08ac0e081f4a29b030c0de514b845a0adc10551498512019a8a3c7b9228b230c3ec414789e615ba0a2c147000205128a1c0a90361450606c80d70ddd44fe17d8388a27b1bb4298513ba2763b441148ee0a27708941138ef2a27304c401851158c164452306c5d90c1a19ca89bc1c103e544d61f28445083944ce2eb85db080544c6116822b053144ae8958f15085e3c92787cf0f0852109c7884f0f9e3210bc787512f96c610a45b3512da25a3c6c2138f14a25b10b42198f0ea25710dc2198f10a2531ce41288672a24f04e488f51258d62448e2228672a24300141f8511f845e00c288ec0d501ed446e1e886b707a9446606a9117826203da88ac20f00321082889cf390d823c9a888c28905e1443e07184ed02b544362ec910b8e6a1bba884c32306a9441e06a832701ed441603380690d2a0a62881c0bd0365440638e863e8fc3230c3f050fb845643ea87fc00303ae1a0c0ed50fd826a06ea87dc1c1041d43e615b90f7845a084287ac0050052102c3c9883f918220fa879c72b103a20943c8878f118a21b42b085630da2191c3a350f18e661a2c3a950cb8e6e432a877c6b9097d43b60a68151003543ae46a881ca1d31cb417c870906e643043b050e7a19e1712872c8d510e5438e3c688d6a1c3130c21e8468a1bf1bb42ba41b9837215d286ec4150035436e26185c8a1b307bc14d50bd8b9e1bec34190bc8be7175c2f950d78f8e22dc3d750d58e6e11242b950d38e5a1aa4221875f0dae157a868c13d06e5433e8568872a19b1cdc27990cb889e15b285ac737216943260f790c78bae10042fd50c58df21a1c1cd8740a1871cb43b187650d9a190c3a050c191ae207e464881ea17f0bdc1b550bd83aa17aa85dc4c30b8942e6396886510ce1e443c688c511ae1cfc321875ea16f04f412485610dbe0dca85ac44f216713cc2ba43599192226a1abc359005e0d5a858c301041d42be397813d06dd42b646a88d2a15715cc376838ea15315cc0dcc4f909f6006a0dbc1b7005606e2853c3e5084942962c1856ca147164c21e840909414286015802f05e1) (q (ReplayFast.packedGroup 6 0x4b7e0988354a5bb450418d80f6a5b746542af52d987e24b5e4168028a5ab1a2c3a852d3a1a21c54968c88511714b3e1a2832aa59b1a2c2f952cb808e0252964c78d11754b1e06d92c58256041a961c23d0c754b06379861d0e2d4afe11e863e90d321c443452bd8cce0e3295dc23906a94ae616882d304aa083a292c52510b621a295bc8050f294ad612b8388a5670c140088158a563011c04e52af83de0caa8b2d165213d4ab627685810802143a955c7850f594aa63e1878a90f31a3443c52a7808e4752952c047012d4a8e32e8750a543111425a48b58af2110445a529f8b024a76276856ca5371adc3b552818af24a0294cc57f252f1a1439f52958d1a10042f948d589862352949c6850afa4a0c8ad873ea523215c435528f8d221d4a946c53f212d4a2e34885870ea14a2606281b4a50f05a42e452858f1e1712941c4e10afa4a06220855ea4ff34c40b88d08a4fb08cc0fc524d847618ea919c4430abd48a606d8106a41714dc29884f7020d47be279856ca3db09241b951df847618fa8e7c6b50ed546d642a885b0a4945ee05c809a896f199425b5165a02e1c4c84b515d87c21082888c359110d44263c1878aa20f1cac91451018e6247b232ac43d0ca90a9635682a4a16f0eec85b50af848a42ba836c5d720d943a616c917a83731cdc0dc50d18e16473a85fc2392201428e39890d0a03f0ee487448d58d4a428a464c7372499230e39c923291831cc485f48bf8472482a45ec72d203d22de39891ee916b1cbc8ef48b382560d52456c6a122c922a61da915c914f1cb48da489f8262441a44ec2352211225e020910e912702fc88845e58b9e1792300c5d10c011d8e39687628c071744301484b9192212a43fc8c910fd1e6e46a879a910b2354442480d91aa20323c3c89f0f0d20e644f88388fcb227c3f247a5913e1e92401c89f10051ec644f87b0908b227c4224843916e224a41bc8b7106d1fbe45b87ee8f8f22dc3e347bb916e1eea417c8b71085204e4178812912b22a444e48819152229a1efc8bf07bd21c645f88bc901322fc404483d917e2202416c82d1079219e416889690c720b44314849905a212241ac8711129201643888048fe321c43f847e790e21f9a3c2c8c30f0920c646188349053230c41447d191861f423c1c8c10f051fae46087ea8dc322d4370479d91661b823cdc8ad0dc10f7e41883de80531e7401447958f3600a23c9c79500511e2e3c98028801b1e2c00647878f0e00323c4c78900191e163c2800c904f209c41788df0ecd0dbe2d483bf027a0db436f872d06de194c36c864f0ece235c46488670ac90dae398836a86e71cc41b9436d8e620db21b8c73106e11cfe395873e8e8f1cac3a347458e561d123b3c72d0ecd158e39785628acb1cbc2b2455f8e5e157a2b0c72f0ac1179e2e785e68bd3173c2f445eb8b9e17aa8a4c0bf2291466e2eb919aa2db1ae48b651818d524602859c7372165051e39b8146a27f1ce489f5137845644da88ac231222949ee11e91008edf1cd43b747718e6a1dc23b5c7350ed51dce39a87728ae31cdc2b8456f8e6e15ba1c8c739072115d639b85748adb1cdc2b645738e6e15ca43dc73710f51d563998754839b17740e643eb8bb60faa30bc5d90c2d17d62eb85f48bf3175c2fc46158bb21852309c5d90c2518462ec86108c1f176430743898e720e221c5c73907150e3639c838c871f1ce41c750c58e5643122fbc5d70bed17ee2eb85fa8eaf1ccc3ab47538e661d4a3a8c7330ea142ae39b90aaa3a71cdc8e950af873204f487990ae996309ac1338cb08f071e0c0065279812a012493bc04b0ce549d66ba81691d6149ce4fd82d913b949c621085db07ce1bba937c6ef01ca49a2936c66b04ba096c377926b89ea13dc00d52698cd619a40289182a4cf3dbc7cf83391c4d499600b800f08ad498e05d84a924bd49861f2841ea4bf012c04b525d8d060754138506d8bba19ac0fa829a9ecb42647b285e120d9496e2a48726a433004c2289218a4b313ac289525788a2023c0285255826e06f2929c54d0a694946391872502720d52281c5030ddd493e22284baa49b13b43774ebd9d7a36641868ef0a49739d4707817b1a55475e2e886a70e1a492a2e5c5cb118f475c463524b83fe180a40ec72b10391fee3fd82ae9e931bdc33f87418e561d0279dcf491c360ce479d5249862209c4405c80b0fef22a43fb52479eaa37241868ff4a48b1f3c0a047438e561d0a85fc249217d456613c8672a03f13842d08560903b1d048ac881ca037406c80f48579152215a80dc5e12035490e2d0875ea48314a4377523f832243f291ec3050ddd48ee3988249076a0daa91cc7fd104548de690830d19cd22c645f84df11611fe646a87f8a46b085c5d6521fa43e00a2919c2b505760e42918c029243e0172444c889117e2152917c5490a61220e4548882a45b1cd439c82bb07ad48ae1e289908f2f22dc3cb8028a3ff00a48ff81d6a4531bdc33f85cf065e0cb40e783930bce1d04913c881117e232a912c12b0061488e15b820ca44314b40d447c391821f0a905c135241522be46488af0dc1282e50589cf072e270a505c3990736282a909d2130f8d1ee646187b8a43f483c3ca521d900a21c43d9521b819a03fa53dc58b0b1a163c53d4a7594ea29fc2c98a7c94eb16542cc8a74a28b04b408347a1a28a) (ReplayFast.packedGroup 6 0x4a22a5ed0ad22e952ee28683328c6f1a3424584930be6030431b8030a9730a8414e81e304a6006aa5bc61b0bc952d6856875ea9671be41cb8740a96345f43af54af889e4a72a56c13b06e54d3e2008514a4db1a3c9a7488d8e7249b2409d17d0d850d0e8eb81ff111a204c1a154ab89aa137405d84bea95305ec9f853b3802a003c08093b2a94f028c0b481b0a94b0c340eb53938842107489a9392a947042ca50c0df01ba1bbaa4fc03f016a019c0348761012a527622286b92895526e20587b590921ed2a4cc6b30599525e06680ec892b195c332848e891b125432e848ca92b122423b8672a9270bf41aa54918602096c1c7548f90361efaa46c42707ba03ac50483f0a9171f9c41d54898bfe0802a43c68f0be95216054811b29074c7c07747f38bfe080420888490fe55206056878aa8ff12a4339947d8bda11ec201547b8c0e12cc20f5479815251de06694758f2651ce3dc80eaa8e3197c3388490a8df04d4a36c0b7006151ae00a8011031e0562a34d20f106201641fc82610bbe07e20e9c8310f72009c01180eb01de00240e983f4a8cf21243e644bd805601a225bc4b7097951963578772a8c7170c84b5421a8421f7aa30c3f1105a1ea2a2fc63f28bb00bc2a8545b9f9a127c6a0545980561542a2bc48109b9515606084daa8a750c426e5385805e4e12a28c13503794a7e224929ea49f1ad4927544f8d6e0f3c3b8544d8cae1994248544b8d2a4d9aa24c55527c9282641687c0940704dc2a84a019402162c2c98a02940328242c68a00a88f1b0484f5445805a136aa21c61b07e5510606d9144a87f030c177943d805e06f2a1dc0bd24a950e62168796a86f031c26d54358cba19c414c54338d261d5aa18c471090619caa17c23d0e421902a16c4ff0ddd50ae08980cd031203aca0f807aa85312b404c542781c20104a12c37d02c1508e17f835aa8431fac100541f8f761ebaa0ec0e10ddd506e25684daa8330334075541781d64e5490d5415838a07d2a09c32101ed5046115820aa81f17c4320540d804a008401381d70fce1efc3d3940b81d250260008054a7ff00940108003000e4ffaa03c52d02155016390863ea80700b431d54018e420d6a9ffc05527fb4e1c07553fb817613629fcc0cf01d54fde0208068a7eb15549f353f38fce1efa9f8c03500f6015c9f7d20f0f594fb6074939501fd4fae01584d6a7d300d403e53e781a2050c07f87c70fa54f9601b805502861f3c3cf4761807e02d404b46dd8e621b5444a882311b61d8236ac6d50dba4f8e8ba93e1a1820daa9efc44f0ae9437693593b30a62041486e53dd846607d29edd1a727254f6611a81f2a7af030c87e53d582de04549e280d10f5e1f1c07f4a1994324f4e4ee839514654f461e9809307a94f3e2798532a05740dc81585bb1df54f368d68512a797190c8ba53c9a44e179236cc6d906d54f1e05280a31db14f1601c807aa78702c40538d1ea78304c419853bf85760f629decc33174e17fc62953bb81720aec9169278a7731f9c3ca53af805a4eba9dbc12b06b94ed676e8fd90b863f429d9d26b0a654ec6072801aa75f00ac1ae42b184920ac29d6c87111b14eae0df81d6a7530a140f953a795fa0c3c5c753a5925e0e5448053a3857602e417353a18eca433c2e45313871e4c4c1c5539f8d0e1d129cec73905f60e3c33586eea73709441c65399817a01ba9cbc12902194e563dc87c4a7271ac433953918082056a9c7c0b500dd4e363558766a71705ec692538984461e629c3c7a50f794e1601582eea707095c1c8485f8f32217a9c0c6fd0ec5217e42f8546a6ff1a4c1d18752a6fb036c084537b85ea0d029bcc6930ea54dde0e783ed0bf54dc6437886d23c623749b853758d62106c307537383aa1bec2f35371877e1d943b1864f0db20dca9b7c39711814db61dd824910de478c851536b849a0a729b4c24d05a14d9e1268672a6cb04f41b8536383aa0c42936c2fb24da44fa9b0c23305dd4d7e1be86eea6bb11048ee535ba1c6158a40bc801102e0d3a9acc73f22ce1d8a9abc44526031ac4980534d8df21a1c9a65355807e006a9a9c6870e7d4d460938106a69f07bc2fa534d87361d1a9a5c5d10e1a48529a4c2fb07154d1e30c8610a68b0edc17c813d06e6194c8ee5343848a0e6446953418f36231299fd1c503614cf63cb87aea3a30be48e8533b8de24a6299cc671053901de22180770d5a129299bc2f906d94cd6096810ca66702f42475331845e0842997c02d005e06d28ecc6190be9055e0ab8155070a47628c4c769231244a2996c4eb0a214cae09a835ca65300ac26e532785f60cb2992c37902b94af695e87729ad7397c0b78d6aa6470a4433953218252041a98fc7b90f254c760f7931b8d1e17ea98cc3a10ead4c5e1bc83d4a62b0bec377531384ae0f62988c8d70f1a1cfa987c67f0dee1cfa986c04901394c2e128913ea613096c983c25d23594c160218066a607078c14c5301883612d297fc6312529429643d865d21494bf6357876aa17342e42af86470c9a1cfc8b3875ea5f742b42af864d0ebd4be60088304a5ef21b42b052f589da143a979d1670e814bc6359860ea5df07140f852ed87c21072942c57f2532130c94288cea5d71d048f0836ca5d31abc30b860f25cf08c432052e589d6143a042c259010a0b42971c107001e0272970c2310415))) (q (ReplayFast.packedGroup 6 0x24a29e0c35727820d72afcc223043a2ddaafbc4370866308a8ffc1bf23fd57d6ad68942abe7161c9fb55f1815202c455955ef8f2e1e4c3d1940b8f72502aa60c951129e18744a6435f8d26204c3ab866b29820a6414f823906be04c41ae435f8dd6175c2ed833106be04e4af68485080557b63748512a983073c1a285d70bb255d4a6055eb81720aec17754c1928624fc4a086f30cee1bfca6092c0abd32dc45b386c116a5579e60686c1176d57963cc87bd01d9578e1939566abc308e41ae55df9892170c62955dd807e0262aedd57516e12e4e5c98bc704322eb25c9c227043a2e4aaecd5d716d22db42db8b66abaf575c62085b91889575e2e185bb18a157563e480fe95d32bf457a86c115d1574eaba8c66aba300b4015835eab9f0aa456e55cd9886572e3608bc295ef045408d8b192a9e2bdaae4c1292b5f065c0d9558b8aaa2c6aabad5af2b15553e093954eaacf175c2ee9574989f1c44adb4b2f8dd2143a570cb2f16520c34570481390261c442eb85d90c72559c4098c4f2b5e2dc2ae3c4ad083d5716493861d1249570e2f08b60ab7f2c7c5d6833917d1313e62795bf1025570608a80feab7f56bcadecc5b0b6a3182627cc4f0d260e9483695b8ab7704e41af55b98b0e1372adbc5d70bb218e2adac0692b2f003c07b55678d260e94627906d10261c4437485d70bb2559c92a81bd005e04bc31e95970e9a1442ad9c6e90a65313e4098711074a175c2ec8693189e559caad9255037a00bc097863d2b621d34acb55b18dd21442acbcc6718aa1c4c5f54c4f9026313c38885d90bae18e4ad78c66989f1d34acb8c4eab5f175c2ec95ad8c42189453255ab8b823122acfc03100be460aacec08b0975566e2ec85dd041d565e8fc9457988616d462251f98b76170462c4c4f96d62d9c2d98b6c94d729ac2e185c1189d29ae62185bf1881204e409874d2b3a0e94acf95a90d2629acacd91f90e4e1424a2b8c2d17224a2c49b84cd2b2e2bd2ad4c5d70bba08dc0fa54578cd6175c2ec863b249a515cad3c237053547e611e87210dd247e2acfca6b10261d342eb87252b3e08d4ace95a5972230b463395a38bc224faad0c58b09c21582acfca6b10261d341d29250ab37204c3a683a50d26556cacd8b72ab3b4a2c899559b90261d3434983a520da566662585bb18c5565e2eb891b127e0c342f08bdd0e423122836c02d0182031c8365595a41e0152ac9cc551896170c5b9559188f2100a535c8130e9a175c2ec863914d6299c30d8c66ab1f0ce458148139026250aac6cb8f15fa0c345f4558b8bae17644b9c9730c3625e2ac4d45909b5204e34987510eea0e944095587805220b41fc55858bae1764493861b124955fe060847d09b9204e4a3957f0bae17644a0893f0c3619dcac28c5b0e36204aac2c6a32b0a2dc438d8b690b7a16c438255858d4616d42e08704ab0744748e948138d3a2dac62785b90b861c164098704aaff559caad957f037a557c394558196f617845ec557faab6495295bd2b705c155ee09c8031047255eaabed14f059955ee11a829aaaf3030426b557782a205348c15575846a07d2ab9c4812ae3030426e556f82360874a3c556d8bae1764961556b96aa2d3c1868ae2aad330dc628851f1639559eaad9450aacb08f41aa556381aa55860209182aabf175c2ec955d805e18eaaadc02d018602f48365559805a06f2aabc69d0dfa45d2aaac1c90609554e8a795452aa31a3c2f95407825a501aaa7c0d301ed553622784baaa9714bc3775549845e083aaa3c0d3024e042aaa2c1c103e1550e05f8066aa830ab47b7553f845a08ec30a553d83ea453c11b8610aa770c0412d8388aa7304bc07b55378c2e4b8430755358bf608dc2f949ff899a13244ff55338d2a0a7aa98c1332239179637985e4aa5f02fc063848ea6670314999552d817a1242a95c0b72595549e0a9918f2a4d54a6a92838eaa4f054ca928390a31f1bb48c755258ce2096c12e81b8aa47030c92a552189c21592a8fc70922e952d6a5a88b8aa3b1764a8a551b8a26121428855198f621f52a8bc3a10ea5545627586eeaa274bcc3af551189c25442868c5d121a154462bd915b8e7e456c919550f8d6a0bb2964c73f25921c52943c4c908861a7c33c857b0e7e233446288cf10ae46ec3c784a5250e158aa86c41b26ea53e429c8617228a08c4a85c0150415542607e8e10aa0f101426084b4a5a71a7c2e8862125a55416095810caa07233444086c2aa0300ac083518f8aea11548c754ff8d6a42d4a7ec3830ee553ee2798530a9f3106c29852438e0e490aa7bc68f053953d621e84a0a9e7189438a54f18b0e1d5aa77c5830ead44962ec9124a9db478c46f9174a98353042f347ff81560b8402a920f0ffd53aea608714a9d31c549688600a9cf0bfc8a08330a9cb45d4327836aa9c721c445254e191321fd2a6fd3ad22e9537611b81f88f370bd43cd54dba22e1c9aa6cc4ef0805535e20491810b56236c42b84a0a9ab15ec919886d119e1d129bbc84f0fee118c9bb8270a9a71a7433d84cd0d855346122836aa99f091447e54cd8c324a52983c6ed29224c1c1c750c98d2a4322a65c44908a6100a967c8db11b2220c43885e70e2e073c96754c988021a342fd83290a29531e1948516a98b17c4289487f90fe228aa61c4eb0aa1179631285e4a98321fc45d54bf826e) (q (ReplayFast.packedGroup 6 0x9c0118215019603b43db87c32db23eb4a118fb303fa58fc2cd8fb6a8472ee409c87212dae5004a1183312a3a17c431e56d98196008c07687bd10725b2c7138027042a2ee41ee96d907ea3ecc2ef81390e425b5c31e94232a395b661ee802700465b64a4b85df0f7a20e41fa56d98a3e009c01194970f6e1f0441f88630a8e1c44b6c540182725002b25c40f2c960fd2b6fc60b041d5b7628e8fb6adb704e41ae56d9804e08541ee840f0bfa18f2b6bc1390aa15b560f8955103e95b4e38f8fbaada302f403456cf8a363edab66c0e9228e06c2b56d6ad1a715b2e5db8bb929415b2604b8d3883fb085441f80150a3e10442fe81fd041e3dbab63c16f02d2389c06d8e82ad8b02b422e8056ad8700dc02b56c18852102ab5fc23d00615af609b96bb816e06eab5cc45f08ba3ed4b5bc5071f595ad632e84bead67028422e849d27e14df60c7937cad6300d4b57c0a100f55ab61638faaad57528408456a981b6042ab53c03f016a01a2b52c497095a3ebc1ee852308155a8e3b083c92bb95a860699406ad33483c4189698ad3f034c085569d8aaa060c478569b89da15ba3b8c6b50ee15a6623083f1000a015ab4bc04122095a560e2830486330c64377540ba41e502aa47d48f01dd5186004800108c2518402b569388c2015aa61c02b29855a460b3933ead1f1c7cae89254ad1b031426b568b87c6100ab44c00100ad5a1e1ee92d8ad0b0c640fa5683847a18f2b40c1732b8159fe1f0915d083a59f63588610acf7046c9fc567981c613b40b05677864a4462b3ac043008a19cab39c5f1080559c624e817700f559be1568078aa8b08acaa2566d893601eab35c17b055201e2b34c17b2789599e08f843528e959960ca949e926724cc492839712e9598e1ee85ff081959860cf92caacbf0a2c174565d806a117402c565b825a4df2b2cc8ed2caf23c42d288faacab02d4033565389d614e2b28c0bd0061593e25484af0ce5593621383dd08160fc4b25c8311081592635a8772ac4712dc22284b5289a1ae4b115647879e082ab22c3a52865590e25884b30ce50afe15a82bf0ce55906067948cac7f147c07f563d819e0c34074563b80260262b1cc217037e076ab1bc23d046a17d2b1ac4eb0a92144aa0bc113019a05fca0b5633a72a03aab05c049056a0262409c4310f310d7e01c807880bf1a4c409805f001e582cb1880f306bd58be14c829f017e01a21afc6931026017c007960b2c620d7c3a986eb2c5e1c7c19656318cd6175c2ee95e700d200b405f81f5053158be34988130eae175c2ed96052bd958b6054805cac572acc2e18ab4ac53579c0319182ac4f314c2dc8c6080bf1a4c40987570bae176cb02805eac43011c8c1561d927e2f4e30d894080bf1a4c409875306be19ac3ab86e917a6017c38f8513222e0d44193961d053d587e05193d4a4572d0c2e18b3e80bf1bac33587290a92153c284810b065a579cab9918300be00c4898922b050a57e6572891aa4571bac1968ae92b7e48acb0d55e78cd657e25e9c6e90bae176438e871b0a2657cc5e9522babce56125e9c6eb06561ca4aaf80f693472f4c51a83b713452f4e1dc922a95cb2b945bd8bd3061e2baaaf3c30b2bce2feab0dcbb317d21b045ee561981462b4ab07d57312e557e614f9615053957de2eb85d9249957ce11b863aa46b1ba41f68512a3470c2c08e80e894cf175c2ec8a670c4229924b9d5f7185610bc624482babf248d45c74829861e4eaa1cec7bd01d50d7e34988130cd6098439d835f12e656dcaf996192c360a648d181212c1e55d45e38b4b044a02bcb0f8b1f2c420e74415882910061f6417094a703620a8c56e81652c4b02d4b11c03f01295886183830b2a9e2bf2b0fc5d9067243ec5d6561d81ea03ccacf561b8dd6204c1af9619050a0cacadb91a32aea586c6065619abe656dc1af8693102619ac14f829d04665862af9c8130cd61a4cb0e95f3053e08cc14e55f38d26204cb0e802d2be61d5ab0ec5d70d26204cadb897306be19ac37585dd04c25834b0f80bf2c39587e34988130eae57cc349881306be175cadb89730cd61bac2ee82612c3b0a7c0fa8307065a03548c180332c1e1cec1ce882b0f4a55d455d80a900a9583633586eb0bae177414e82992ac65832b0cd1a3102656dc4b9835f04c21cecaba85d70bba30345a5961903ea586e5c783091235586660686eb0bae1774183832b073a4ea44158abb0f4a585e0549613806e0152b07d5751819468eaba8be892e7175c2ec961323460d7c349881312e61d5cb09866b0dd614241969615053e02fc92a960f16e158562eb85dd27b9584e2eb869310261d5c4b985090dd60d7c196866b0bba0a64ad481f5005a00bc0de86eb065a2d545ac8b7115c60c2cae256118a120cb2b07cb5916aa1bac1958b4f06125712b05c693102653c2b02c587080525ce34988130eae0d7c4b9960b0cd61bac2eb85dd2c0a0a7c28682332c1b0cb40fa560590261a4c3ab960512e5582e335829d2c0b1214899497386be1a4c40987530dd2144c33589732c0a580c14e49738bb2175c31c8b5516d22dc43898972ac13030cb03c12f03795816330943f036e1dfc577c3cf0ee52b96b028aef06122b92b02c30b061a2dfab01c12f017a06f2b00cb5516b20c2c57155ff97f6170c5ff55fd817600fcafdc48100d157162eb85d92b8a) (ReplayFast.packedGroup 6 0x3b4c2e180a31f6234e4426c4ad0839204e2f7809f025200c22f7c0731f7209947d98439029236ac0fe80cb1c4e51d4b6e80eb0f6e1f0c21c96d924361c4438981af1f3e4cac76943df909200a2137c47d00d10996132826f1f6109961ef8faf00e6003c00b8265017612b4018841f013204b409c86b31c4e3e7c30882c7066e3eaa132c265029201cc7dc8ed31a72028cb638fb703fa16d47da933f08665ada1efc2651da605240398fb903fa09bc7d883df1c4e036c0968e830062027c05d94391a721ebcb6393c5093e3eda1efd6ad04ca3b4c25e83de8bdb0304afd44bd82e63eda1efc1fd00e63ee4216814904ca4cfc769426f84ca3b4c2dd8fb684cb01cc7dc85ef1f6210dc09b947b029336ac089883880e736ac0a480730236047c76986091f6501ce0a480731e8236ac0fe80cb04de09947d986091da60f7c0188551013e02d406085191a723ec4b6396332436389c06d852d1d063ebc21fc03908524cf4b3643df8c123b4c0fe80cb002a04b409c8e271f3e0c3407487b70f7a1eac3e19393066e3ebc7d592672d5a082c3cc82a3058e34e4b63807f080e486a150c68f0c8109be38880731e8236ac0fe80cb01d61efc40d82651f661c847cf830d069d09961378fad029236ac0fe80cb04ca599cabf8fb084cb14ec132814884df36ac06580eb0a761ef40a481fd1026099604f800f002a01a48d6951a829336ac5db8bb90292044ca508e26829332cc6d580cb01d6052404f8021015202b40508ed31f6234e42f780311f6604a409a826f04ca3eba137ce270f82218c3db87c30196003c00b8bb71772147cb1f82a10a8e059493383dd0e22025c04a84bd058651fc7d64265802e12b49d9841c829332cc0658dab01d61ef43d287b70f9e1f0c0398f4103fa003c00a8017176a2edc5dc94752dd21164b5c853b2cce10c42158fad1f5e100c8d685110bda15dca5086ef1c4e038474196df006e3dbc02a81bf04de09943c3843f08c64ddc426882307be138c27380ff11a60522b75c03528555ae66d58cb32dd2032c0fe947501d61edc3e18fb32dd63eb4b5c85071f623ed42f78ed32ddb16d47db56eb81962edc5dc8427085e3ebc7d885ef29423b4c7db8e2727265a0439085192dad5ba606580eb0f7a1e945db8bb900ae00dcb71ce83283b038ca0e56cb8bbe1902b64c71106ad0a8621596c8852f0a5c32f82a0a98b027c018547b9b5607f406596e90061508e0fe80cb28e901ce0398839ad96389a1adcbb717721bba039cdab176e2ee40398faf28463eb41ad811308623ecc065842f1f623edc2f78ed3107200c4b19947a907305cc2178fb10042044c05d80c11a7232cc01a94730f5a1f1403d85932d0117be09b920886b72ee45db80731f5e508c7d68dab022607f400a85ef107200ac04f878b0f2e1f0c3d1835b27263b4cb2880c5016e32cc7d88d392cba0984a6281f086b7003c00a8bb717721c84b6b926b06320d6a41cc11303fa00c4a3d87c910721e62a3dc1371da604e49c9c0cb1f6e03e4b408519222a499a41cc1371da602c40518fb1283634e22f7cbb9176e01cc7d794231f5a36ac00a8fb32dc620e40f8947b1f3e5bac2f785df022607f40078017176e2ee4b7683f9106220b442e87930f82525cb77827f00d24e4c28c83490a8d5bbe659829d015a02841268fb1285234e2b76c00f08b201a4659845d09ba3ec2b75c11303fa032cb74c09f28e951ee00a81f1022607f40659475002e2edc5dc809f006204d476980a90162028c6598fb11a7209fc256947b2862136241cd6e30bbe36ac5dc8bb728463eb408981fd001e0c1c17f81ef292e0cb43de88390f320fe404f8459006201ac09a8cb301523b4ab71c0731f5e36ac08981fd002a07d418382ff292e1ef43cc832d013e00c400a81f5002e2edc5dc81351da602c40518fb11a720c6425684f708394f3600780152799508e00780150be246b40fa82ff0ddd01ce6d5811303fa032c0078015002e5ba4a118fb300e63eb42f89673235a07d418380ed0a22546c3de847919661e640568fb080e7147c08981fd0196003c00a83dd2d92525c18381f50bbe0fd44198831107e1f0c0398792ad93147c0fe80cb001e1edc3de883f0f861e64039c40b2c7e027c24b807302ca5b22a11d6e91b560054a118fad2d5a5bacb7181f4ad5b03e400a809f006204e409b8f9f24ce3b4c19b820b01465ab2b75c5df07ba044c0fe8029105a0fd2b74c42b084e3ecca118facadcf148c7db56e5a8ce103ab71c2ff001e00545db8bb9235a1bbaa11c0150be207d417f942306595b8618380ec83fb2edc5dc914103f9182609b965083fb07f430494c585fe0cb2304c015001e46b46d581fd1f3e08a47dc82211e82086c7b7821503ea17c4289820f03fa3e7c1108f4104523ee42f88fad0bbe005400791ad04363dbc0138bb7177217f430586311f5e1bbc1ee80e107ea3a0c419882d107e1f04207967b0a32280c76944bd8c1218fa0fec1fd1f72088c7a08015042a53140f881f50d1e08747b7820b049a0a7494a800f097a0d52a62c01503fa3ee41118f41001e46b45db8bb9063107f600a800f235a08545db8bb9228236ac0fe8faf2dbe3dbc10b8f4106325004a6281f483fb5b2c713821503fa0c1ca008fb30a3e0854a008fb3004e008c06583570e225b662a3947310b907f607396cb1c4e)))) (q (q (ReplayFast.packedGroup 6 0x1a3c14191df0be95d8e05c82f0aec354948c78390aebf17eca9a81f0a30b1ae48c2575d84ae0f241c852dba48613842d092db11ad5d6e020806ca607093c9815759910622042f382670d895d5e30c83450e2d5d5612b913eaea7022c25b552982a654a2ba8c0d302115d3ea82810d024e0cb2ba6c64f22e95d2e33f86f70bcd5d2637682ff232615d2ba3c56f0ae25d1627d974388aa006aba0c4f908a615b2b9fc69509255cf62249178a7834f04195573b83c60732b9cc6e90ce55cde1288298ae6b5384a4847fb83fe1fecb96573384864972880c5a9027a1d943b1864f0c9a1b5c88054e1802200540ad427385b2090ca708272ae630044127962ea5e74bcc8ba572fa96647849b7572d8c36475aa68c2f7072a5342b95c3490e061c5aa29c0c128a55ca62ec86eea7b717649ed41578e72055a988c67926215b6608f96d8ad0f109cb43560d8cb25832a6ac58d29a91fce21687f2a5a71c2c96946558cf6195285bc731216d53b638494ecadfb10e4b7e56ef81425bba080c0a702013a0e37e8e828293029c0a4569981525a62b35c0392cd558a634a9628ac631964b185479822a51e2a53c121294d4d460699350a9af1aa4a6b5405847a50121a1c70d06854a1e2cd92868dab192c36a50e98d4243a2b90c2f92e415c9e34e951eade70474b79563d823a58f29fac48127e9036605380d8ace3029cb3856638866598ab1fc1192c7d5976053965c9053085c4144af782462bdab92c11b01d54fc605093f0a8df08f4a375489843a5222a52c22129495c8e1cd8900a5831bfc9605717817e5c5ab80c2372e0151fe1d0947ea79b03cc9e656a3816a5a8ab42c2352d09503e11b940ea80308f4a0053ab842e4eaaaadc6592ab541b632c906c8bcb19dc2f255e78cb2579a868c6a521a14fa605093e8a75308cc9d453c7814e4f1a9e1c0b32785486e089921aa44708b491148a98e6222a2449c2391125595601f9654ac1702e4b0555dd816a5772a78c69129e153b61dc94ed22bd5c8612283b906d5351e0b781731a8d4c46988951eaccf0bfcb3340778b4e01dab8fd1e311a21d0ab8ec3a50ea55c6e321864927c55c6622491eea3e308e48f846138d66184a035c403002601aab8bc233050a0bc2b8ac23b0c815c4e060806ea91710cc2f0806900ce116413083f929165c2ab88c19b25495c3e08c8796ae1b17cc0f9570b843a17840df81d8ae1302e404c960b24ed5c1e002807cae0b197425d570384724e141ae57018be207d2b7fc0cf023e03aab7ec2292df704943cb56f9817e3ebab7bc0b925955bd63338671097d5026075826128114ffe9ff940cade70c3407756f1818212049fb56ef88c24fc2b76c7d903615ba69748638adcf0b1433956e382d20d7ab6fc6570cce0a62b6ec8030fb95b4e0e5825ead9f1c6c32056c7818a4952b60c0bb01315ae611d91e4ad6f006cb56c04f009a19ca47ec2a911f95a9606284dc84df030413756918a9218e2b36d19b041d599e17e801aa8230704a0841558372055400d55fb8252482298ac7392629556617e82ff234d544e05c9278a9cf10f423154b7a2fe1b1a169c12f03650b2e1698667059552a63458756a8ff44fca3dc65f0ead50ae46f8764a66f235c40f9336a7eb1cdc241804123a659d2469c8d3091517ae46688830bd5499e33b94b6a03f02dc9524fb9817a3ebe02080669f5b19e4a594e838de2544a5dcc249203d234e34a8067091920e6089941886b715544b0407380e620e20fec097012a125c15187f280e72edc5dc8073022645046d54073a8f601cc07c81fd0462499a0fed47b1f3e0d6c28c807327ea3ecc0078015002e2edc5dc8fb91f5e508c1158f411f6e50ac74181fd0bc23eb4283914129ce46b47da856f1b561554186892283fb0d6c28c93f51f6651ec7dc8faf00e6005ca11822b11a60084a158e831e8210842fe8f9f005e154438881fd176e2ee431788910f724504b1e8daaa8572edc5dc941c91a72edc5dc96e31f6e005c1ad85191f5e107424b8fb927ea3ecc469843708663ec47d684ad1a72142c01c942b1b55234e039801706b614647d794230842081c20e849728f63e7c01681fd001e2edc5dc87990f2e1ef43d79669066e34e47d58095033245044698ed29f5f0d6cb738faea8f70d6c28c8073005e4fd47d996d30aa1508e20e967d08414fd6b6e835aa6ef117c659c03519650d6e1ad93771da54e4e31c90c78d1a431a9bbc0731edf00bcaac4cb38142015a409c27f0ce512f624c96c086b70d6c74180d51b56045406584bd2c6657021adc1150196059cae087c50f921ee4422835b1a72204c7d88f6f00424ddc24b84ad27263edc7d78fad081632cc00293f51f694f56a188068a7275a947db5377a88a01ca7b7c8131f62045406581672b821f241ad8d390f8a1ee403981fd1ede3eb43cc84271f5e12b4a224f6f99665bb47da4cb38a1a234eb3d8daa9027045406581672b821f240fe80b10b8617047d98fb52d6e17be217879886b73edc01c80a3022a059c9ea858d27cd0996099803081b300e4b3640d7822a5a42039c07301b2035c1ad414988be52a2080c1812cd901ce08080731f7209947d984390292508c6d5410182023ebc04f85ef00e63ee41328fb3087205246d580cb006204ac7cf87132d9e5b62080c09f0bde204c0808030902709947d980171026) (q (ReplayFast.packedGroup 6 0x53cc1f6853b0a1d53ce37994f294e313242668a709437133450d58758e6661d2bacc6f32eb161fe44194ecb0f35a9c0d1476787a6069a370c6a90ece1b84c3c88da8dc31d9c2d286e0b0f31b6cc30571d81ea00c2a76c6f30d02179aa10c6932e390c4e1c98a49062625129f1c6b926d14b0629f85c4a20310e43cb436f86de43048804ff98c9a159252bd1510a25292638186f122bd284e2c792808627292418986f5142529261c992f291bf06fca1081da8f97160cb4d46518b0652ba189c39307720be438186d510e2204440493e30eb21c441b0865109be237c18383492e560c4c18883570e320d0419f821d01ce033408981bf0a7e14ec28885771ff20e9c1ea826102ca1f2c07f48df91be284e48d83a51201237e1c982452e4253b48f186a30d52237c8f38a4914ae163c5094a57a3ce0e4c17c870327c61ccc2ca859d0b1e27d452f8a4b1332295ca8e841b012655648774a498e06160c122839307720be432884df0ada113cb9091e311be479ca7686a904c21ccc1b083a70b2a29223e5c7cb0fe21f9c10092c103b12926524856d0cd211542299878a177166485d587d883614e2979c24530f91d9e35485a50ecd4a8e9518570a2bf0be41dc971b0e82457c979587d8d3a53b2c3dc6b30c2109de13b82870ce55d36ba68372b0f3599cbe94bb98d562ee2a7bc25129ed4dee1a4937ab07360e43b552f3ae364bca8afc8c50c9e43ac8af58778c4207fc87458758d724d9ac39c5d92fa552f617c8372915f0374087464b86d647843a34645915e191432594bd0e7d5efe31297beaf631abcbd857598c4a5d62c38c809062161bebc08616b0db19e439f586b89b65132c34c23922714d062e79341261d619e20a83eab0cb07fc4108811067d617e279985f21695f76a50810e8c075f7419a8602a6231a74988584984926122c31d0fb059953ae31294eb0bc9545e1d0913f0cbe545ac30c731048a5e9a2c2c4490b0a47babd3c43d2f4d617e20d94f9288214e29e5c1ff0c0522be39588af242a235c46593cab0bb1884300585b8dfa470245ec8bd21c7438c92158598d3a490ac2bd6ad02c161562ec863918cd614e02096d0b04b1a44c1253e3877a1aac12493e2b0a35ab40ac584f82d24cfac26d0eb10f9612e3b9866523dd6126356843d11315f9e22197e6b08f199c14e53cba7961cfaba1d7412e8615b2c22c24906e123061cb88c0b08719dc44a584187765cbac1fc5d7226e0caac1ec1c50ddd60ee8f786650ed560e633290b2b06f054c0a357d58e6e47bc0a3866908aa5f52c1ac31d0ddd60ce3c0876eaff35fe4859583184be19cac17c7570cba47baba8c1272ea154de20d86b12a6d60b64679296b0571dfc3aa5829817a51427fccffd0e9a3fe2c13c1532eb960962c287568ca31cb432858238d5645d2c10c69d0cf24bcaa5ed4bd11891b8687192328dab208436a46518ca21b8490a91e30dab2364a7246518ca21b52c0fc69d1d055c7e0d481a5008e0262460d71f1181016601a80a100b15f462e884432fa146f639a86b723796076b5697d4b037410c6a981891c8d5fd6bfa8390af230f340a99790b0330dfc3395817888a123ac0ac5c11f9d604e1e79648b0235ab4be3580fa75e5142c06d7812a6d602e09b81bab0130f2c95a479b8e061e6ac03c6af0c1d4d9e349805f26cd480e3c28113240560164408876b0071a2c2fd580186c62252577c6b715dd5ffe2248490affb213c23157fbacea01b2bfcd7492fef19a437757f584a20ec2ba4c2fd2e915fceb3386eeafe30e441c682fb07615fbe21b8796afdb18641f685f2afd7095c1e4838cafd30becbae57e78d5a2252bf2c6b70ee55f8e338829aafc3457425a46038d36188437f8602afbf033c07457dd8c421bfc38b57db8fe21e22becc44f0ae148f600b801924795f5e26294e6afab50740ac57d389e61bbabe8c6a511315f3e00c83fd2ebd5f3634f97c0af9701040b057c98d7212d2be3d41d02c15f160178640af8719dc31286c2af83131436157bf8bca21fe43f86c2af7b4284af053478ffa220415786c503f64d1abddc7e70f115cee17e973a8ff31abc30842b191421fe415857b99e6a34bc0c48e12ae77093cb9d57b789765ed632e8671053d5ecea328638af6307ec30857af8026005c0ac4d3b82ee34ea539c67b0cee29cabd6c4450921058e00b8162af5705dc77357a99dbe39ac0bf8dfeaf4f1a2444a4e0d84720b9a694ce0d031234a2bd2cd231c06062477f57a387c6115abd0cd2b1c1e06247974cfbaf3e39140bb8cfaaf3f05cc0b78d509a8f351c7788e01031234826a3cd471c7a05dc67c579d9cda3bc40bf8e00af3735e46cc818919cd5e6617a8312af2f094417d839f071d4c2e1cf930aa5a307fc968579584ae0e32bc9d525231e0e3a547c625151d5e461c886670ee5121e23a84870ce54e0e1e59382af1f59d4034578dac5e010414f578b817e01babc4c3ed0bc951eea3d838eaf0f1a8436257858c6218428c5c01323155e0e1e49754af03106400d577f8cca15d2bbec0c11f5d5d8e89b82cd05aa08ccbb1577b910a2282bbcc2cd05961ae4952577784760bc2b9cd7390ad95dd6027804109215dcea0e815aaee3031c178576f8cca15b2bb6d13d228a14e2bb5c30129c20e42bb4d5350c7e17ca968c6ff0d36188430192d10e2d5d9e31f85f4aecb) (ReplayFast.packedGroup 6 0xd52444c8d51112434294bc6850de21884a819296b28705740ac84ed00225d0ab5ac6572d6965066b4849f20f14b2637892c8b27f423c83d849b1ae5648e2279922b24f1ad422284bea50315ecc4691950f1a4a043689926a9af10f4a6b58e18d526382c9ed2751e715d1eba090ed2e8d64eea03852d002e1072b98c68f03ca5cc2955d2ab00f564e6bc2868f0c6250442fa5937a3062322c9ac5b71e0964ce3a68780b263054cbc886ed2efd64be22f849d27e164b622283fb30cd64ae24b85930986135484050b3a16619943b9585f86c20f42b83c4f3089e6404c2f46a780521e5c42487af2e0e1032157c6a7055d20761cc8245077a1aac40e592986ae3ff2c93c57d252d47461db91d0b24b05a46ab59238d6a12fa302c70b0c095fce39b866908aa5fcabfbc7372fee15d2bfcc73709e65fe2c32c70d30c964862ec841b0d6261f4377861729425552c8fc451011e12fac21c5a70ac5465e2e7984288d7173c33f91971e911196235864708c94f862ec85d70c79207640e991f0da64f82c8fd1750d9a2072b93c3b92e4d647633c8740a9cb1c24a72591b8da60dc291cc61707cb0f9420e42af876a292c0ff9239055d646611b81f2b22f0c0412d8390b22b59d48a4524387fe14527fcd0ad237613842d08ff9248518163528604a3b31d2c8ec86c4b227114c1f550b989c2168438390b882af0e7c0ab57d38e6e5f4ac88c1a5008e06a2acec4d32b39643e89b950daa1a1842c86c5bb209547868f08a12b2171e0497e54ad849252b2bbfd77f0ee54d9609e93650dbe1582c7bd2fd31ed64262e7984911425f02a74c70108121a94a745525870a54920abc1572f2d5f0634f97c0b0931cc4c2459078cae12d2c82c1c304bd055e0ab930ab2073f242f08f46a03f064480f4a7d8b3629f2c80c6b1083661f40cd84bea9d31874a7457c18c4a5f02c7fc2212e954bee8dd92fab1fb105425a53ad8dfa616c9d694f28ecb459c3b2476382ba4fdc128829c8db31d943b1864f0db163ee33884b105a963e612497e6a03719c4b174f4fa0363d3a4dfc61b137d63de31c909eb003600443546298c521ffabe1c61b2f8563d606796cd82365b328afc70922bd42de8dd90eb216d63ce0a99796aa1b08dc32051918d6254320abc38502ae5e340f19190a48b49143db52c98dfe19e431092c8b1e3132403b4a078d3e1a84503517da2fa45d28bfd17f1e912a36310861b151963be35a84b4b1db0fb428758eb8df24a1ac74d3871071639e6b9816f1ccd63963ba91ceb1c71654463c70723811cfe26486790b8a231c39f52938b3e4a4ac70c6fd0ebd637e2bd930eb1bb19cc0e58304b1b75134c6cc5070929635e1c994f082bf13ac0af58d58da21cfac69c011002a0582950d15d254147fe10b91feb1a300d403c58cf85125be2c66c6ef283a15a40b058cb817247c2c64c3a32865631e097911cb18b0c0c1c858c3817e0bc2888d11123ad6306007802b01ed62fe3c387d5028161c69a6839b03aa61c4465582d90da60b2c5ec4e10b3e48ca913d74b244e4c3ac5dc313128d62e63bf9420a98f431c20094c6b16f0fb4c5ac0e70a2962ce36198b19102208ac57d14701dd62b62208894b15745c4aa2861086df0efc1b748df842e237ac2ac5d730a960fe375983eafa31cbcbe857cf8d1a5f3abb5c25b2ed5040601c8100acd70294b3558738e6e61cac54c5d726294d9e399936694e719e453953738d064dcab42c1c52d09462639c9188a59f1bcc96741fd843a07f2c53c4410af211a2c52c11b28e9628eb8f80b90351628609d836ca423292c90893cab0cb0be4c328a4ab13f195c3b5589d842a0802a67c249299d626e3b5911b0edd62661cb891ab12f1abca088610b12b024c87758938b364a12c48c67729c71894a7994e33105623643a85c4b10f478452558838d3e132436157c38d361b0ababc039311944f639a86ef0a7244f4a7cc12d27db5284083523b87da1864966519393ce0b644e14a4b85f248ea524c0cd27d9284e124836a8dc31a7c26497c28ab7163c525434b90f619743ab431386260ee4aab43138626156c46b834b29e21b448ca87590e2260ac2c18a4912790d2e388855b0eb20c4cc15857723261c0c1dc88d911ba1e3c46b881f232a21c446d873129e2160c4808937127a091434488b50dc24d14509858f088224ec49c84df0db60d2c44a853b0d4653e44a051938626156c34987110eb21dfc3a94a49942624da2adc945310e24044a28a49072e235c3c688d910e2236c441831307721c0c17c87311236156c49f930f0aee620a2adc6f12192464c49b855b12794abe127820aa32713b4936975703de4c7434790c907fe4abcb98833305fe599c286919304a65e342b9588f87c2100ac40c08b019115662ac9880b11b05ec9f3588b8db64a02c44c4ed27bd5fb626486c6af77133433d86c6af4f1a74361574d8cf6278aa7ac6a92f4d436e2cc90da93c3130ca7a434b8e061c541a587188b8f15ec2bf89e086971c4c2e385c5016210dc1a556ddadba06c2b8ed7bb2c71119e36197ed08cd4d66b8e85108c8b100c28a455b8d0a15f49ac92970c8a156c46290ad21d65d32c43c3991491620e4389882b10b199424958838b9e1bcc45885e4ae571bd4b9554bb83c65cc21a6c1ef29764c721a5c34d06964cfac40c731048a19f444a45e58bca))) (q (ReplayFast.packedGroup 6 0x47de01a80549167657c0db42e78bae1774130826927b22e0a10bc217117e2d8210bd1f715a20b9c5578035283e1f84cd18b9f33ce5a0c611920f02365abc5c18cb3042e1e5c3d793d702ea22cc60953d7898601ea459c16533ea05a458892c716750b9e8fb8ad10472507c3f099a3173e679cb4185d70bba4ea405f8b83042e22cc14498cf05ce2cec151803928a22d8408d81690f2e1ebc03c48b38bba175c9d48b830472668c5cf941f0fc21ee407386eb17e20cc4187882904c2550c0208b3b019e03a408988b316214e8e06799a0a3ef507c3f099a3173e679c3dc93a3170647dc5b0811b27ae00fc8c180cb33ca2fc4a04c30f01d14f5ecd18b9f283e1f84cf393a323ee2d8408d87b9241e2abca0480b904720bc29d1c239283e483c2eb85dd2ace07cc9d4830704c22abca05961302262cecb108b10a3ef08e4a0f87e133462e7c8fb93a318264f5c0ca99e2a3ef2e7c5c18217037e04d411c826123ee075acf3cc230bae177405980a7015a2eec5688aaf33ca4ea4cf38bf117060984414541fb3462e7ccfb8b110226507c3e299e90f26027ccfc59e9962217642ed968333d267fc615842d1842107c21084ad0a3230a45688189243567fe11e872127c167a637586e30bb2309421595b333d15a0e2eb85d92d06308acfcd9f71622044c06687c533fe0594614817333f167fe07f99fb18515a0e21a8973184a1c84b4159f7b3ee2eeccff933d984630b42eb85d90d824cf461559ff985a2e7ccfb8bbb043204ac2ec927b185666a4cff8793013e02bc0528b6115a206540dd59ff823647f45b059f7985a08e40958b9f0bb242fccfb8c2b334a0874612811f298a1e4acfec5ff077228c2a0fc21d283e30aacfdc5190bb2176c2918421184167d60b299f515a202e415d96611676059ccfcd0fd16c167d60c48c28b3db08743c9541f8bae1764616933d8e3a18e216acad102ca0b54c68941f01d1279e57899d1173e1bac2ec8345103267bc0ff8b83065e0c344934819b3ea206410d8339066a2c4460980d326a267b40b281a1033a2d845688b3b0242279c99e835eb3eb67dcbbbc339162120662eb85d906722c44cfa881893cf028c0548ad1155e068415d803f013e025240cd9f116c20d14cf7833518262bc45c1830d0dd60cbc08e821b0bae17644f38a15142e0aec56880a30f3247fc40c8261069e5ddc30e8c2ab3ef175c2ec99f5b352493461559a9b35210b4cf9d96d184167c619a8c1306722c4406195c8b3df1baccaa832d2c296626cc48972b3db0ce419a8b11182604a40cb8106b3d7066444d59e7807e550acf2c03f22916786af1956715e20c1ccd0c11b01d15abeca9826100a90b56568805302ca17642ee82d533ce06745888c29019a2bc4b5787af33ca2e7c10982a333c15abe01a85d90bb65abc24b849f334167963f1833933ca2f62cf4d2711841679e0659268b3cb59dc5f8889f22322e0c183826d275567860b28ad1014263443d988050bb2177410790fb33a208545c18bbb04d20b8216ac6610cd6678416a99d105a1678e19d8b10b3c32b4460999df0196014c9348c130cc21dcc4a3814b13d70ee44f559df8bb2177415182ad04262e7aceeca5d03aa275ab6ec0af2dba0b82cedc0a3015e2b22ce6d9cd02ce05a456059d986762c32cebcbe9066a2eb2ceac5d70bb2674e9268724b3a317642ee822d041d563eac78b54b39f02dc16959cd960605ec56259cb8bba176c02380d5003567261bc83aaaeef6574bbb59c78bb21774118820eb38b028cce1c07933831eac3eb81b0b37f2c1c58f85ff162566f630d9226ab1f563c5a859bb85120ba2cdcc5490e5166de0ff996aa5271bdc94959b596da2bec55c9479163966ce09a8355336300b4a2859adb35a30c2cd5d9ab16c566be216842b18a556462eb85db2b2166b662485ff174566ae5a885ff16e16676cce8c668bd719fc37b85eb261d66a621984391849669e5c19639173d434609890d0b34b04e438f835cb34717642ee9548b343107c610599f984217845c2599d975e17fc61d599b84725dc2cccc74d0ef9665e38f8356b32b17845c44b9198ce30b42f08b90b327570c5b8414b8296053c8c1599198aa2dcc2dc8c62b31f066487e598d876a28d2c26d373309a5342cc5c0bf0061662611d93e0b2a7175c2ee9952b30f2d4c1338b58b30b175c2ec9682b307546c201598195522fc422e8bfab2ff2a745a98269169d65f60f98323053965ee1548b50b2f32c04561816f164965de1169198b2eb2f0c5c58269156d65ce110822516f1610e2219842b2e30a6c1d6596f88fa100acb6c5d90bb614b4210596b96ee17845cf5969825206caae1d5c3169d57feaff8b58b2cf02d401855cbab96316acb2cb91179609a455e596397222fac1868afeb2c308c48cc595f8dd21bac3718197032649bacaec5d70bb2500acadc5d90bb6107a4efc9fd05b2277acacc58b14c5655e3608bcab2ab175c2ee828332a708cc0f955cdab9a316aca8c29d03e54976a8d96a690170bdc37d824503aa49744058310b29f2e2c2f08c26ae4b0004b92562181b65882ae7d5cf17596536054994b823606c2706c0c31c19434e33c90d29d833b0465582691dc565264fa82d913ad651e799908b0b76426abfacfd71ec609a466b438bafea0e2ab82c6572e09651621992a8aa07152439150d1864a) (q (ReplayFast.packedGroup 6 0xec2431c8630a8d2abe099855093cf034c8c1481b8af6251240cc4812e25085e4b6857f129500060008217184e30a42d98c228003085c6138c29000203142da8b608003000457888190266085c6138c290b6a06f45b04819965e085e0008af10a12085c614800115e230942dc8b61100b04bc8fd47bf8bb2176c2104217984630a40008af10b6e085a30fc1952d75085e2848c248003085c00042d5832606da10bc21717b2039c1128221177667bc5c1400185aa308c10b8bd9023a000458880cd0f7e2abc40c80e90f7a187c3f288049033085c5ec85d70bba0c1c186830b17062fc414781f68f7f000458880cd05aa308c10b8bd9023a175c056861f01d20c1c1868b83229e0ce45cf461f842e2f6408e87bd0f3225cc19c99c7173d000616a8c23042e2f6408e80e70c3e1efc3de88190f261f840008b83061a58f40748b3b0196001c0eb9561155e09a44f38bba80030b5461188190c3e085c5ec811d0f26483c3df87bd01ce175c2ee85db33de2eec568830701d2032c00080cf00362cec0208aaf00aa0984c8c881a95a3085c07399ef177656a440dc6c11855206610b8bd9013e02cc05380ad01622eec5688aaf16c267c401f8195173e0ae404a47bf85aa308c3f287bf100b02cc05399e717762b445cf8803845a200615c91988f7f0b54611861f042e2f6408e87988c3f10d421499f318490b5610b8bd9023a039c37585d910060b5459d80cf0c3e0c1c19780e933de1edc3de87bf17761eac40d880115a202943cc834f0e2243ec5cf966b162256dccd48c2a900302ec10b8bd90c3e039c375832f0bb243ec5cf83350672304c58881a1100265a45b0480185aa2cec067821717b2187c18380e70dd60cbc08e80e90f721f64cf788188c3f0b5459d80cf042e2f6408e861f01d21ee43ec880116c2201440ccbbb015e06c40b68c28900b085c07399ef05aa2cec0678bd9023a187c07487bf10361ef43f28803069e313cce88c2b0c4a669a400c21717b22004cf899d1173d20064008b8305aa2cec067821717b2047430f80e90f7a1e945dd8805155e09a43d3480581ce1ba4402971309021452402c80117060b5459d80cf042e2f6408e861f01d21efc40d87bd0fca200c2ec826103be4eac5cf8927100a671c6154805842e2f6408e861d069d2006062821717b2175c2ee81f5229e00bc5cf8339066a2c44ad78c128f4f00dc05580548c3f0b5459d821717b2200c08e80e70dd21bac37185d70bb217742ed830d06162e0c5f899ef2b5207dc1478bbb1856098455780ab2c261e8c3cb943933523084ae3926e85ab085c5ec85d70bba1e9c5b080c505aa0c1c1868b83287a07d216ac21701ce1bac16a832f10022f644f38b83155e19ac32c8bbb053609a447f42d58f4e2d844008aaf100a085c5ec8803023a175c2ec85dd05aa56a40fb8c2b04c2502c3c989270c3e249216ac7a716c220045578805042e2f6408e8c2d15a220640c98c1333be0b5240cc2170dd6039c19699ef0f4e2d845ec906d16220cdc40c506d818a65a2616c2170dd6039c19699ef0f4e2d845ec811d032258846148b1133f629240c58819a83e304a402c21717b202ac0508bbb15a267c40c88b9f057254aa400c0e70dd257b23d3c21717b2047407387a7015e02a40518bbb155e2b44cf798cf2c422b946148b1133f605cc52447a7842e2f6440185d70bba2004183830d06162e0c5f881f7229e0a3c1308b9f155e1e9c02a80332306036cbbb47a78f461e9c40293d89007175c2ec8215045218ec6154801842e2f6408e8803036230b460981650bb2177491f87a3100241b4a069223173e206415196f715a205dc614568384c20ba2a06c21701ce2e0c5ec811d17765a0ca06977d155d503613480552816000ca068792ad071ba43358659053657b6b788514a0db085c07385d70bba67bc5dd95ed03ee453c130906d173e0b8415182a925962b42af6c21701ce67bc5ec86eb065a507e1bc86610cd6176487d8b9f06722c44b1082cf07a148fe10b8bd9023a1eec0774803842e2f643ed87dd100638345c193d9060e48fa9ecc21717b2039ccf78bbb044a04742eb85d90bba176cad481f7229e30ac1308b9f28720b8461082a9083e12b4568523f842e2f643ec87b9023a03ba706c7d90f725bca616c1791851085e07386e9042e1452173c29b074d085e91f8bbb27b22d84057811b1c1a085ca0f87b9241e19ac32c96f1155e0b9c02a940b00020c1ccf08b8305360c3c5f883b10e9a30b29ecd1fd042d48fe706941f0f72039c37585d70bba48fc55780412752633c5c18bf106620c3cb4196aea47f085ca0f920f2bda48fc568803527ae015291fd23f1c1a507c3dc804727b25abe5b0811b01d2032c8c155ed9c1a02a40508b6115a24f6609a8191113548fe10b80c71c1a4f6405480a116c248fc56853d9860e507c90793d900aa0004b5791cb2bda1c7c61659a185765982af6c0e72bd95abea0f87b9022203aa9ecc21727af0984ccd4e0dad5e4f5c5b0941f241e2cec9ec8aaf33422eec09a80cf042e1ee4330866901d2007408f81132d86584c6128b1108b20984b46996d097e3834049889aad5f507c9078b3b27b22abccd096af1775668605582e72c255abe9eb8b61060e5a0e09a92baa7b34f6410b80c128a14f665b093d79676507c99ec7b92cf5085e10b933d1775) (ReplayFast.packedGroup 6 0x25440598b5310062d440df940b05460aecab495af01d21edc3de87eb0fca52240eb8b6304c265b4a8d938eab5f2b8c5a7830f2ad6224c5ac556996ba200c5a8833b1605502e4018b510bb6177401f801b016a1ba437595dd012a502c58180e52cc254b619d8b5ca817198433485d9020a5f824a8cb7110022d3c1118b67086e176c2ee803f0036032ca3a8ae290032dc4a96880112a267bcaf44951a8162dac4008b5516e254b45b386690bae19642ee850b16d21ca438995e927522a74248845f12a1502e5b888012a5a57a428699ee90032dc4a968b670bae177411a95672bc607cc183832315c655a45b4811f2b62200424296a69003098421b866b0cb22a7414e80ad281667b44008b50aad319a42eb86590bb6141c09c840332ce1242a96c6e92b2202eca9682352ace00c409c9358aa5b17649be8b63085a304c54e85d70bba2d54a96826132a607dc89b8b53060e2d44055826b16b20ca4571811d01de1ee4cf6552d96aa08a42ec937d16c610b42eb85db080611646098a9d28ee142c57199ef023a2d4ca82c0ab246151deac88b6b16d216c45b641bb80fa06ec5b9405b8a162b8c2eb85db0806116454e94770f7a1e943f2805d00b602ac0018b53294a632c5aa547795c619ac32c85d910725bcc5818b5532da04b4abd911f33562422a1ec23d2271507e19495a8a81b304cafb93b3153a2d4c05585d70bb6100c22c850b33fe2b8c5aa811d00ba1e8c3dd80ef060e56a4ab553b38bae1774130991932fd47ee2018adf8cd21964062952c837700040dd813723f62b7a9bec4ad22a12b7e283850b226619a432c8491017a04dc2ee85db15be00fc00d81b516771ba43758195032203920ddc1bb0bae1764adb92c30e4d020606284da80fb000403e8b3b010130a633b97be967700046148b3a985b312424d8c38985300044029591018a3082613c3b9128d29260898a4892ab2ac424f8ab88103176424b915116c6127c5b6407d800201f40408b6312aa30b2612c6610cd212ea4aac5d70bb62d8c20184590dd256446098a9d16da4fc40c48165160665b49a88510810300042eb85db010256440628c13080611644aa8ab1287a4fc24aac5d70bb6100c2ec915122ba116460980c52b2201c49f78c2702ca063c9f895b30a9218e4aba8aba810301c400086610cd2176461286690cc201c425c8001010225544acc5d70bb218ea4aac0710cc219ac11d8231177a2e8416782a91225020603886610cd2175c2ec8c290972020461c41bb8e46574a03ec0710002198433485d70bb210149be93b3037601f425c8c490103256c30d895880fb1ba42eb85db2b220314201845900fa4fc40b2808130161442040c12f00fa175c2ed840308b24fc40b2928880fb304c0388abb085a020455180a5044e01f44aa8b61825203145b0495598262a644aa8a97247f044ca3b495598262a6420286610cd2142c55a95b30a3e12fc4aa407d814a304c54d807d153205ecb3487af0f761f1ca06407d953600e411380a5085a031403895fb025249a406580d3152e51d408e8aa5223e08d45508a9f055206fc03e94890f671fc43d94081982601c4a0f8a9b007248fc040801d00f61ebc3dd87c7281a2a6493488bf01a62a9408e8a968103304cac88ab7018a0204151997715420ab455695c9153648fc01c8a9915724f9e2aa852327cd507e60984050cc219a43749505031e2a6429c84bf1572148c4aa4081982601c454d923f007202043d787bb0f8e503454c92690196034c0758a96a47f060c55c41bb880a06ec05080a5247e304cafb8aa28377175c2ed840308b210140dd87a30f5e32cc91f9591018a304cafb8aa3283e01fca1ec16527dd507e15182a932c22a8291fc5d70bb6100c038923e8377175c2ed840308b2101403881bb02ca4fc4a0f923f956612146119651047608c491f8bbf05522e8aa06c83901a22a5cb1f940c8377101403881bb2bee50f401a923f2a0b564406293eea87b01c420295f70376175c2ed840308b201f43d6920f00ae48fca0fcc130f76175c2ec863b2586085411b8aa5153e5bcc9ec8a97281b142c55a53ef984606d291fc5d70bb6100c33086690cd612e455984851846244c91f965083770a8ccb081bb17460aa4afb8bbea7b310acb7d41bb818a557c0dd53b38bae17642ed8b672b22304c2018a9d08b200d4050805727e21e8c3cf81650f5601f415193b332c22d44154924d16a54ece3dd882f16e210b49d98b690a162b8c41c8b0327b22d5408e82290f2d4f66cd18b71085a1014cd584110a3254129d9c42d0dd214ecb7e851116aa578c5a782232e1e4d44581474787321d1a9bec669080a198403884c1097224e291fc231059d488e05e82d2989f02f4c054c2d80e230a2615cc6732ae312a614c6610cd217646124c23805e00ac09b8c22984f19ac33480510dd21bac37185d70cb217642ee85db22ba49a4201849109a6309c0da810521ba142c9374c27826e4eca612c4bb22a1308e3748511025e00c2610d2552b612cee2ec849722a22cea609c5d70bb665ba5f8cc59186a148c58d4b3b9676311424d8c368a3755a45f8851b0a3a2c4a5f8cc330a462c625ecc12926f92eee06d9560973f1c6c31c4b838dd2175c2ed998296c3063c0da4b3b893a127c6184b2fa7de0152588d5190285171e2e389e295e3147c49d4ad18536))))) (q (q (q (ReplayFast.packedGroup 6 0x4d640d88abd000229ac283805b2266116457c8b43156e314c5a28b3f1636588462c817715b12cfe0008a6b0a0e2af48fc8c5b18a22d0c55b8af900b651e40b9842d167d47e655e800114d6141c5cf8c5c98a30004535850718462af45e18b4315ee47e4cff8c5a957b016c0008a6b0a162d0c57c811b1846175c2ee85b5167e4df410a8af7157a1e8c3dd80ef060e318c0fa8b9f1056668cac64af7842a089c114822315ee2eca59fc05b000229ac2838b43167e1f1432c91330cd2124457c84590bb231449c380cd107205bc3de95c10f4a1464659915d15614e1e5358c3732da2c729bec05b0b6a29ac59f8af902361e4c2168c63173e318255ec05b000229ac8998459157a16d461185d70bba58b41308c61173e6464cb24b9f8bae17645cf4abd8bae176455e8b9f15754d663ec8b3f800229ac57c805b0f7259ec283913308b247ec41c935918262cfc5dd8b150b822c6a59fc00114d6141c02d8b3f0b822d129acc00114d6141c02d8ab70b6a2ae28fdd20f0f725c9402b51f9842a29ac1128be932ba4f848ccc54f006144be611805b016202bc5df4c5180022b6c2ec937d186d308e5a1800114d6141c899845900b62be46118ab70152466461a912f18a22d128ccc00114d6141c5a18ab70cb244cc334849108b217648a8937d32da125c56c8c59163606249f8512f80b6000453585071686308c55b80a9226657dc62d8af902361164216912f15b232cc3d1920f287267b41148ba933462f8a897c00114d6141c5a195f71846316c55b8af900b6200cb108ba92ade2c6a611c00114d61964283850b226619a45a184912bee016c0d685d90b6a308c9be8803319667bc415912f2c42318461b842d336944be0008a6b0cb2141c28591330cd22d0c24895f71846200cc6599ef105617649be805b0b6a2be408d8c61168e2ae461b80a9085a2b0a629c0a918a359ec9c396c29847016c2da8af90cb200045358507226619a45a18491018e11643308adb157232cc26d87a3097e1eeccb6883916392be60008a6b0a0e142c02d8af90b6a2bea5a1c00114d6141c02d91f900b600046098b4314d5308621487989687141ca2b4af78cd6175c32c85dd16f265f4ab34acf81726682563c793241e5b0a535c05b000229acac895d69587033ca3a4a6b80b629ac2dc85bf18b12ad63d0805c94d7175c2ed80010806116437485111842016c55a80a918a21e7c3d58ac72bee2f045358ad70152671c5d382a931a205940b78ace94d729ac0008ac70dd214442eb85db080611646108ab500b602a4628920f0fb202ecce58b4315ee308c08896bf1585308e8a1805a95ef05940b38acfa6a22c62563c6e9000229ac28885d70bb6100c22c8c21156a016c0548c51241e308c6298ac7159e4ef45d38af733d9314602b8cb3006e2b5cce58b4295ef2ad433586590bb22bdc56183252bc60a7c5ff8b8904da2422563ca6b18422ad46118acf18a630cc02d80a90bae176c000840308b21ba4288912f15ae02ecce5880316862f0401b822700ae2b1c3d1954f18a24d62897c0a90bb2177465987a3041e314610a822f158650e2611c5d70bb60004201845900b617648a8937d092e2b5c628817727e129ae535805a9843000402d8c1314d52e0e0b480d895bf02bc0548aa2958f2b1c3c9920f00ae2ad42df8ab6959f66bc619843918712b1e091811516312b0e0918abf82422f824a8c215233220aa459c0b12c3106ee3308669096a577203ecb9533b22f5a02dc05b00fa06ec611863d816e06f20ddc05b00fa18f40dd80010a0e02dca2887290cc2175c2ed96050ef606dc400c1990ee501f6000807d00b618f440095910a0e254437485d70bb6100ca8d88b3159e2afc094813515820cdc5654abf95a62b740de80c30d822b22400c951100230824a8c50d2c0e20062eb85db23f518f602d80010bae176c201863d0a1a2b7cb03463d800201f40dd805b100218f4afb8951159619843358b8311662b3c1689961066a2b1a31ec9510bb6175c20185d90a16141c38d8a03157e2b7c31e851904624fbc897819703262b04561941715b544be5638acb066a2b3a400c05b016e03c6aaf81bc80b706ec03e80010dd22b1402d80f12bee25444009591281a14424a8c71d3309200600081bb00fa2b1407885d700b6176431d8b5516a608945b380b315c604742ed85d7080619a432c85dd046208dc5a88b4f2ad620045b48507092200fc00d80cb01da1ef43cc912f067265b4581480196a602cc29d843517064ecc8ff40f18bae176c02d84030cd219642ee850d1002124405a803f0036034c0788b03006208f41188b5506722d42400c5db0bae016c2858b69080611642ec8c1326fa49ecafb8a9d0c762d8c5aa8b532766085421581252a09016e4a880bb00b62004c34850b16d217649be805b100666ac5b88b550e521c4c4bc48019002254402d8b712b221ba43758511319655ac197958480b702ec609959110022d3c374997f271e016c288538f8a1651da5aec55516d925464a8850b16d22d9c28685bd16d525465b88b67086e2b8c4a88a9d015a57a45ae811d023e2d54c658b6896bb20045a78b7104461e4c3dc8b5d27f22c925aec80316a202e4b108b03067666845ae495195c6254408e811f16aa2da4c6595e892a3176c2ee803f0036032c5718b6716e220045a782230dd2) (q (ReplayFast.packedGroup 6 0x76409385cd15520e3c5188365155a068455c91f302da08cc4dc85e1153d173601e80a900b6028c54a8803154257c4afb8abb028a2ac42ff80010bae1764caa8a9f0bc229920ecc0a9007a2a6c02d80a3152a200c55095f12bee2aec0a28ab10bfe027c330866b0dd617640ec99550b9a2be4556839114621dcc61345cd807a02a402d80a3152a200c5508a9f037e0004af895f715762a5c0678145156217fc1ee8021001e00cc2e68aad02d600343c388490faa598c20781430b3e2ae22e6c0012bee2aec54f85e1152e1bac2eb81a1258a2ae4552832f02da0c344c641d99536200c55095f7157619ac3758aa9071e076400785cd155a06849628ab933de0cac572816d11c917362ec836502d628c447385ff011e656c55841d990062a84afb8abb0bb22be4556836502d628c447391830bfe04143df8ab0807b016c058809f0002175c2ec85dd275200f445999e5170e00fc4018bfb174607642f08c490b9a1d743ad8af9182a0cd45ee94052bad1d762ee85d727522e1cab18af510520984b7c475b816200f458a805b000217742eb93a9170e07642f08c491166200c5d1803f2306027c37486eb01ca06ec2f1c33b182906ee11d86e90bb2176c15d81bb084200c409985328b9b02c401e80010bba016c2eb93a9170e07642f08c491166200c5d1803f2306032ccf2801d013e19ac37585d90fca1ef42e68b1506760ce460a8bdd057642fcb308099239e0e3c9e845cd8bc62fea0ecc0b10bba016c2eb93a9007a2e1c4598803174600fc8c180cb33ca2fec00e85cd182a07643f287bd06762c542f1c9e728122bd20ecc1bf003e076413095428b9b016c2e68239007a22cc01f9183013e1ba437582bb15f2598489c80e48b9b00f4058805b1166200c5d199e517f617742eb93a9170e1bac2ec8bdd06560c24511833503fe305415d89e88a431c4c544451b8042007c3f388352c720d243174369803a0084535403d814600f4ab98adb0b6a2b620a2c4ad32b500f601e813fade200041f6956301d31ba428a403d807e460c02d88032bee17742eb93a9013e1bac2ec851b007a475404c82a30576230c0a2995b027e03a45778b77170a2e04cfe8946827f032c00086690dd217645808b05160e2c4ccdf85ed037e0f74a448a310ae604fc3f640e9800205142f0803f013e00f404c805b23aa460c40186e90dd6175c2ec89e7020a5fdc57787bf128e03a457d8ae706d22bca074c03f23aa027c04c8aef128e1bac37497f7000217840b291830196200c2eb85d901d20c3ccf28c0917322fdc1b4d2010bfe2a12074c01d003e175c07487b70f7a1f3c3f2963903b62cac5d580032402050a0a2c05b007e027c01e80990576146c8c180cb100657dc2ee85d72752007458f8bad171e307c4f38afd157a03a43de87e527564f5cceb403d8a3600fc8c180cb00b6200cafb85dd0bae4ea400e8021003e027c00086610b9a125c25687d1147a30e458f8bad16962e3c54983dd13ce2be40b681bf15fa1dcc60f89470eb61d7455e80e90f6e1ef441f87cf0f061f94205803d007643fcb1c85210b4222542f1814506d21e7255ecafd0bba175c9d48b8f061e56344498c0c947b177402d85d7275257dc01f91830196146c24b84ad0fa2027c55e816d14792af640180010cc219ac37585d916562ca45808b3d2cc606fc57c85ff108e1dcc1c88b3714621fc44a383bd291128f62ee805b0bae4ea4afb803f2306032c28d8497095a1f4437586e92fee200c04f800107da198433585d9157a2be43b98391147a251c58e996b0bc2667ccfe8b80963b175c2c789b295f3068415d8094957b00042eb85d9160a66fc2f685e12b162a1251ec0930bba016c2eb93a92bee00fc8c180cb0a36125c25687d10dd61ba4bfb8803035a0074330866b0ee606941c8894713ce28f45798ba1170a2af43f287bd01d258f41878bdb11262fda55ec0012d065c2a51ec03f2306032c02d88030bba175c9d4801d004200041ee8a3d15ce2af43db883f0b2a102a55ec8030bba175c9d48b77007e460c06580e92c7a0c3c5ca8893173128f600083dd0bb217fcb318a31108204fc1dc8b80827f00042eb85d9037e17843c2813f15091f4637586e92fee016c401809f000219ac2eb85d917562e345a38b1d186e31840df87d107ba17842ff966313722a1442081a10f0a0e4409f8a3c8fa305940b580950576306a28dc51b02ce05cc5a3451b80b600fc8c180cb0bda2af4401801d0042027c00087d10132125c256851b17562e841ee852314d729ac07f451b8dd21bac07c80e50196016c04f8af92b82146c19c826504722f9c2918bda95f3016c01087c9108a2be42da8c3695f300041ee840b2cc6148cafb8c6095bf0f7420547d180b600fc8c180cb0dd21bac07c80e50bda2af440182bb15f21f4456f8b2a95f3032c02d8803013e570428c87bf15f20cec19c8bd7047204c48f94af981962e745d083372c7e2e545d3823904c91f4602d82bb007e45248c180cb1006008400087c50fa220c456f8b9d17320d940a281410af2448256fc09f06760ce4c348bd6957b016c401809f17522d140b38abd01320aec19d8c18957b03e400e80210002125c2568bf1186a03fc1ee8a6b8f922114205405b815e2b7cced80b1177e2f142da95fd17850006000805b184629ac56f8c13225d29ae02d8af90236) (ReplayFast.packedGroup 6 0x46ec43992c0975719f412182d904e12e9e17a834915912e76009801702c12e560b49142970b02eca144b81a75647d4b354b778d2a094c031829a96bb011c94f816096a304ac9f64b43833a4b1a59fc11901fd2cee12c809100a12cde01891f104761c92596c0c72d7247c43924b2b8a5a501c00b8420965302a406b4b2588ba10bc96c4b1f8cae199c14f4b1d9a3e0ab47614b0b8ce2123a583c2d92e652c1637c986c960319e457dc3b52e5d2be60ba81871bfd2bd67dd8cb704da3d1a573c7510d260e9a56dc67732112b2e12482ae95931bec9b1405b80b63fcc1878dbe8c0b07fc3024ac18dde0c5c9284abd8ad6058202dc30900b52ab62bf84cd21152a961de936e9543470454dd16730d91b6687590ad0b3a0efc36c4a99821606a254bc6f725312a56168915705952a4e31293ad213a15547584a878a2613b42c44a839446459c99d4a81ae0e42d253cc1d5244d29de85d90cf31c129ae36b91c0947b163cc2d4a238b3263822f1c5e3092527a62e79216931b1384a6a496389c219e4a6a49558cf21d12461d1dd0ca64d92459c18302f63842449cd2d02fe33ca414ceb3061e3b92401c6ed0a29200637685128fdb39c49c58e048fa3088c3aec43328f11d6e2cb95088bc7111426d45cd899a3f5a2b9c03501422cbcc6844d981761362290c09900260124025860d083d136625684d886cb02ec256963b083d0d7ea52835ba7e658f2178c18106bd09968ab9369041506ee90981b0836b1ccc39c83aa81e3140437740e984f64c1202dc30d1b8d003602d803d001a2c0c04f80f080b7003402d809f0002175c2ee8b1f01d22c5405380b315822c2c01f880327522c1ca458b0481d300f40068b0300b61ba40da96f109024e6402f80e90b1106d601e800d1606027c00083ed0dd24954287413f8dd219a42b640e9a7be5a3203ac0e90001003603a800d013e00041f686e924aa144a03ac75b001b016c01e809f00021ba437585d70bba06ec0da803d00b604fc0dd8b2501a2003437486eb01ca003c33485ed0ae61cec03a8b53014a2b140a2800f0bda2dac5b186e916da14e4291835a80eb003c00083ed0cd61bac2eb85dd275257dc8a4999316b20e3c0798932801b00f4592805b013e175c2ee807d158a029401c8b53275257dc5a799d1001a1efcad991f12b1d0036000803d16c60f745b8801f16a266ac0df800d0f0a21243f6966300ea08020ddc05b2ac2000401e805b03762d9cb7880d501d30fb407441bb807a027c132413f807a027c0dd813f16ce099605380b3158a2d4ccd09568827f016c09f81bb80b600f404f800107da175c32c85dd0376099403e8ac5014a2d4c9d495f733260d9402f971309021d5c44982f1045a563a1b2cb25339a175c0d189bc84cb1ba4334805b0376003c37580e50bda15cc01e8b6b013e019c02f8b2500020fb42eb850f01e609941b285212bc6453cac74521807a00041f6999333fe08c4ac743658bae2d7454341bb807a016c04f80010dd21bac2eb85dd036b2d9c05380b3158a2d4c01f880300fa4ea45a880e5169e522c5b881bb2a5901f62ee85db26a9016e02d80ab0b9a56cc3df807d177a2c2c0558bc10a3e00041ee80a1159200f45a9809f0cc20764ce5812f165a06d4068816503320da41b28bc480fb178c2e695b30f7e00f404f85d92bee01f4ce8852116062da4cd58b630a3e258a290d5f7026a148439195e08a4343f411c999b05de017c577877c80fb173402d80a1007a6744afb87292b661efcac7880100fa1484ca9805f0f022c8419c8bae8a431ca42eb85d90fa22c6458f99bf0eba14823e8c72910521f4203ed9d1159667ac03e482980020fb42eb833917422eb4cb5851f0e262a0a400c12f03b11f465f08339174d178e02d80ab014202b401e809f16ce2c545698bbf10062e8c2f1833917b9178e4018ba3162a663c2f145cd80b61734056803d16ce02aca918bbe8b9b027c92a85cc8ebb00041f685e132d6560419c8b048b9b016c05580a1007a2b145a98145007a57dc40199ab16e22d8c581809f00020fb437485d70bb22db429c85231502570c8f8823333de04cc8f9405b8b9a016c558803d153a1ba42ec85db0f7e14cc3ae841f0fa22a54052952315451f4601e8a9d0bba176c59d808f00351d7601e8a9d0eb704bc04f81bc8b9b016c558803d153a027c37487bf301614ca02dca9900021ba420283dd00b62a5c0668ab90a4614e42e6875b0eba2a540c4849f06d11d76291800107ba00f454e809f2a564a9424b836903162ab41638aa1067243f4552475b8b9a148c00083dd0dd21bac54d97f702fe0da42c689ae8b9b148c00083dd080a00f454e866102ca0da44aa8a9503320d963b98599128d076691a800080b72a642e6805b152a02945518ab92bee2aec54a84050cc219a437485d70bb2127c29c84bf14ee186c53c405b807a2a74097800107ba2a6404f866133962a6c068805b06d22ae42cc81b51002251a02dd9cb153605fc55c403d8042000405480a300b600f4af88a952bee200c55d8aa1028a2ac41ee85ff03b22a641b28a9b01a2059c3ad840f28ce57023adc145156217362918ab886cb00040a28ab107ba672c54b8ab902e6148cb72921a83b302a401e80a3152a588401e80a900b6028c54a8803154257c4afb8abb028a2ac42ff80010cd61bac2eb85d91536))) (q (ReplayFast.packedGroup 6 0xd0635a890f089e1cd48758341127e4d0c442c901101b093427144e58f021daa271c5d70d1e19ca1a0d0eb101a2214487844f126e1a14bf386b5261e233444188810e1a2504a328a81302621941d9893b11d224bc07e91d10e1e0be41a081fb2682560430884df09c6139430c85752e9604ec0df837304964182386c69b0e1a186c36195070c015f9e2bf8936afc315f44a654e5a1d642b417c83b929c95f6e221869f08d55f5e3599366903b1a1c40e49a181aa4e421acc72f099a110436388a3232a622c1ac401f81422682001d3d70f7a1e943f281df03ba007c0018054839713ac86e81cb0ddd5e16bc2915d09d61524ac581cb21b95f060e181f0881b1bb42874101893604043da840c9d73327c1348eb8809b011c02682d0af7f001c07657b1890a4fdabc3c4032eef1164629576d817604e4b5f5759884e0f7424d965d081a1ea642487a8ae730334b4056d98a3e0334b6c5733a82208c4ae148b382d222ca686cd0d1cd605bc6f556d180225b42b92c1c9041d492e07c924b02ce05bc68957239e221184651563ba4e258ec210571d9a4e3b2c1548ed8a7df19643a852a3823a04846bc4a3b8b064a8a4adc95b27de244a51cca390b1628eab87d75300615c1e05c8030a5f3507497c56fdb2220582b7dd6fb190202c463d56fb815a02a46ca56e58be25372b71c1cb04be5b460078304ad5f08c401854db8a12536ab41c8db114d59ae87388a6a9c707140fb52f9a5f20582a5ec245297926c6a7189b0940b1a8434f869b14095986b1a988f1835518ea31908eac7f0be412290a2a10b0bf4c8c87249f7f0f0c4874eb784da35662f089d894ff132448f4a37899a132451b49b79d163a943608eb093633d441348cc0935f26bc2ce85970b2229fa4d7c9af136e162c4d849af8b2a163c4d74cc78b7616e48424a7b838a17ea53aca7b14e923f66638fbf04d23efc47e8d589b273b9c75b830d1b2558ee00b8019060926a62cc858f0b3a26a2b1ccdf702de3452b16c2c524c619caa3dc2fb074251ea86dc8dd0f1e436a8afc6f9072e457ab10c56b02b5586617e81f2ac2713cc8855607813a026c008802d0415581622997f2abfb1bbc287937387da000299bd3372e4d370e01583549b73186c9b94da59b8636e419a8da4abe30d243818718abc3578410555ed8d422262af0c22f04621c92aebd19b0415499e43f9266abab08dc11e832e95372a6cc7155c984d2585a957c24d255d571e11c8235052d570e19582fd04154f56060827f2cea4f52ad9c0a12c2556c605696c2ab5f1bf42c7875e94ef166453b4649872e19222f2c7030bc956762c793acaad31a7c264956893d70f0c4f5559181a205ec0a1558f85b227baac6c5a90ac1562e2eb86eea5ef55ac2c792f6ab0308a4c7f556f893a01fa9c6c3bd271955ae2c788dd114d435e86b96b0aad31714c0286c2aabf0b64bc3552d8e5e62b2a95c0f7002a07c2a88c0192a1346b41f5550583ce532aa80c04102b153d611a8354a9d71a3c128839f2f2e07bc864978c8bd715ec2f547a78156086490f87a6a36b084c00c841e8d4b1c2c20486a50b3e110c27091b5094153a639c873702b9538e1358267195d52ce66182691ea922e602784568f371e6c45c54a5a8b21372a45c6e90dca5f72106c6b70d5e083293fd27f030e05d470a547988b264aaa3bc58b2a21519e341975884e71a8413952018d0e48025cac121172947ee05491fa88d71cac23554398dda5db2a14c6772f811bce37994e8a81b1cbcc7c540b8df261c29a0c6f726812f062628bc0975b15e45d6480b872a202a3a3c6870e8d48e63329238a8131114ace53f38d7263ea9f7c3b530c94f5e0899496a7a3033c8d14c1f8176307a56fc42715bd2cee2288b3aa77b028cb7153b3879a64c227ac4f530cd4e3e27a992c940f1a74503538b814263429c3c1912a5509ce33e827283fb10b40fe537d837e5c729a0c72b26811fee34d87faa6e31cb4a7a536f8de653aa460c6f911814da639797e68f371bd43cd53658e6e5ce23f9c21d0fe54d8e33d97d6a6b308ec9064b2588ba1e5c3d18057000a2c92610c0b1184126860c48113019a148c20595d4932326444d05355a6aa3c3479b818d1a6126464c8839913054d569aa905b02ea35ca9aac17902ee356a960c599132d19263c6881f05ee52cc324836aa5331a3c20090c7039e079418a98b5080213c48d6918d00c6124a8eec13d26e24772948c4eb0a92144291ac38302b13c4e0ba81871c1532966528f2108ba3c4a917d2d50e364b3290bc5bd1e45484e45a929111a94806122839932361d028fcc0db2a024b2a1afc1bf06bd47561d683b106fa0cba8b3c039014605b43db87ab0f9e4f14897c58d0285216642c88aaa243124487fc0bb09b5433e01f96d0a17f155422f894aa17710b49c45061afb608027f9c16701fd371e08e8e0d22852116b91891a88171ec4422807b000a102a6dfc3dd084e0fd23cac0ad0f29314621780b102421e4a611c0a10f1509be13785ed0a2d307e2568096983713ac9174c198e720beca8e4c15805a18fa609c6b90836185cc4a991f0412469c9358bfb820a14e25f8c0a92d852f86217843720c12f7633b87010a7e538a5ebc7010a7e53ca19fc87110221c0c1a4972b067e1864bd84bc1887a1a7c2504bbf808e48625dec57f13012eb626688b50b16) (q (ReplayFast.packedGroup 6 0x5c46745395825a042a9aec19d2365481e394854f0a92042a8c2c0d102fe512262bc9eb13f9311e6cd923f1c2530f62ca9958935b26b458b92069587046c5614c17a6ba1e8a5efc173174b154428c8b41a4364e5441c4ad58a5a28e60968550935b2c5c4d68a390e6e1cd4336866318ca16dc53a8c57097604dc31e4a39935a1cdc3998ad5162e28e42c4845918ca14642db8c570a5a141c61e8c2f0932593258bc7350e661df256ac7350e661df43728533135a28e453e9254947328e462f4a7d8e6e19b432d87330b12141c9994a398b6631924f6c59114f926b66238ad5135a2d040ca8199182e311c336918513da28e439a83b513f928e662389ed162e1cdc39a86e50e7228e419d833730fa2e949988bde93db1cdc39c858f07720f0c4f656578b1a16645314b41988e19b433184bb15ab2b542c685990e6a1cdc5314ad5988e1cdc2ad8735128d26b662387370e6a1b943368663135e2d042998b17026e5aec25d8ad5135206244d64b418252041c06d8b412d76311c39b87350cda198c25d8ad51352060c4d6d6571359481e626920716e959065aa8ae3065a2d64b1fc30b123557b632c8669091d56b618f80f0ab1b126c06c87b515bd56060ce93509efb065c9a84f7586421bba7b6cf751eda089c10c8f7c9edb3dd47b6821d1f4d3dd610d8229044a3dd27bfcf7f04323ea2762c21d04523b12a59cecd04363bcaa37d54b291528265048dbea6bb08a4bf750159f4a40243609014a6b7163c9ad95aea10b1894c265001a74a246a72bcdf11ce205bc6874d059a0a06040b5817d19e534163f6816902ce33f2459c8931166059c0b68d049ca724bc474813d12792e06162930c91272e0445988929703342c6f481891ced2b06c7480548d0332ec6a2900920023ffc3408dba92b7395c71c8d7f1ca6323c6f98e59023a1184b204681884e007e24f801e8bcf369c6d78da3190233ac6c48d7f04d22e0209ac1350bce336c22d8ccc8bcf117422f906e80071dd40018af4826b41a466b84612115000e34081350eea1ccc001876b0cae198435787530bce06f4a01802d0e4613f45604003836e1dd4283850d00061dba2f8cd4109363f32001c681026a06f406180c5017a1dd4391946f239e065c97e95652586454418385df0be2256c6588cd71ec63774bfa80031cb9256e34087750ed6513c97e86570ea60e4c8e783cd068a256c4984cb1b27e127424c8d608d031dd439386810a0e1dd457a46818eea1dbc3ba868115eb627c3a8485b885e2c92340c681036d1b7e57a8cb129651a063ba8727026e513c8e781990ed64bf432b86652d8e453492a802d266608442c1925b122618047eb8d6905523e5a300c4cd126d179e2f981350bf60c8cab245278d6a63f2232c57926b907b649d88b5127903eeac088d910b6236c36f90850dce1bac3768319063a073c88c82fd0d0207b4c8c913703e61ca410a89011102222c441869d0e62091433e893f0b9e465c07d844330c224f4c12893681f714ec384869d127259f44a0861b0c025e9ca6985e70bd2593426886d12d0e165407d852683db560436f88d7103e236c842831d22320bf40f694a90aee161c3458881109e240434e867d2e4224dc26694d30d8e186413584652e19560636f97272231421636f91192e4e236c44096450b0e4212a83d4112cf9421649b86df184e0c7484296450aee1a4c37386eb0dda0c64a7794d3099a1864394853b0a9259ac2ca94778b1e2582842d4210eb21dfa36fc6e70dd61bb418c831d0d021b7c4a3877521e2421236fc68128421dd44a3468192861b9c37586ed06320c8418e82fd060e51dc32b86910d161a4cc87991903e600b4119806f0d02137436f8903129a18948228feb04d6338236fc2152b5a41146f38feb20323384848811d04d602b426595ee8d0351dc3a482fd0d161a4c0f9802f0d22197488c86ed0642073c288855123de1a0436f94ed926e15e449e5477863a1d5c2bb81cf2232309ca7785870d0251dc0f786df8dbe24dc49f886b0c4a61faa3bc6df127a240443791e32c7d1a0649b91193176073c61382fd28ee07bc49f86810b9e1cc4474893d0c4a2bbc22094ed121e21f412495eca8ef62ec4748bad127a240433d8aef048a243c35082d930ee0d644a0858d2a6e24e24bfd8bb12fd11961f68464a6a71a1c121872b08861ab4a3b889510d6233491986d126a551de36d86cf22b5309e17d8c27125d4d0e3988939127624f434f867909c2110c2bd947729aa62f43679800a4270ed448751dd8c724544bb44bad928624ec49e8bad126d309e8ee8c27076a2456577890e9227245c4888913122a484c48c523b876e0ed447151dda23247461db88e8a2330bec49750db82c2644c00d50af86364462292c4e10a4a62f2851d0db144541862c88579088247725a3c67b1102213c231923b0d8522de8c69178904f04d406296be8dbf24f41b08165027a057445b89470b520efcac685630dae1b7c329864d104e428a45bc13d308624e439a86b52c9222dc2c883b3027a158c5a38ea90876110449b944b0b0e25148578900916f04f4c2189392c920594c2f48858cf2111435a8735261e2334462888b110243acc0988e9027a59241d988b712021c341268695224a25021a0c9370d0a5f9c48786b50e6a113c577886511d224bc1a088c5152e1d1449f83991109) (ReplayFast.packedGroup 6 0x3d32645c03502de450cce187d905b25652635cc8b18d6048499f817719212c9689d923f164a045c6c78dcf1dd6142426e84d51dde02ec24b8d211a8e5bba592d23f164a3b247a284dd09aa02ec24b805519ce14246954f459b2a14247904ec98f2e1e8c23096931c57001496c4c2386723b2202ac0350f2e308c3d182d900a931b604f80af016602940558c6d193e321465184dd09b6116424b84ad194e646c6504ccb9e8a671a644cc9b1dae37fc8958ccb1db131f62608f4518fa48fc7158c88a177027c26e998e9d6b3d7475a4e2ba47e2c947154fff813e02ac26e8ca2988f311c2148f1a9c2f130470b4e7d898202b4cb74e1d8866035c70e8e7c9f8f538c0fb8f8f8bba1bba7aec2152aa63db27a2c42f086e3f1a75ac22104523d1271fc26713b136366c686c11b3538be2608c470d8265ba70bcfa30b6a40526e7ced10d823bca6cfc2211b3d369e89d8d951d76367e1868d7699771b0421b82291b3e48fc70b4caf81621b0421b8caf0b8238ba657c221247e60523e8ce391b76402c7ff8f4b0fa232ea3f2c121195d0ea609083a904c21f946ed8ea306be3e523f2c2210fca5bec6e78da708664ee4b854e1f8002310c2308e1c87530ba443283a89c3b17842199586995f38746d18caf1eba3d8406680a9086608a4a3a47e584420c34b7987bd0fca077c9d585e11f1d386618690ba9847308c3d593e89b2f44ac91f8e0a9a931cd437791bd31b934ce09080b1247e339499f4c7582e605bc63a4cf3ac2a08ccc1e96d4997b08b4018482990520c2c1868eb498f732f46cb8ce71af231ec6c799591b3532f605380b119cd321e2678c87068e32f471f82231c3132f641c87bd197a35249c48d32997b05bcccf85c11979321e91f8c87061a38ec67c8c8b243e4dda643d23f190e387c22f91fb0f25305e2608c73182e20e43de87a519e666a47778c9d26ee3482679cf311a5e4ddc6544c17898231cc60b8cf29c370c2c1868e1aace359c43d1574b9dc635040b78e32a8c73b8c0b38e3295f32be467bd95719ed49fe3be84d50d6a137401699bf2c8e59fca554e518b76170c7ed4d5ba4fe356c786816f1ca1331e6639462ace320dc1fc4f3d8446087479e4ec39b1a3b0c770821d32dd52ce05680b119553b1601a96709b6b44ac6da87929caf047408d81131c0136d676294b29b5b2f3c5e586ee9b5310bc1fa4d5d9b5e3f547e18fa12e9638b2665c1171649323e09080ef0f7a1e946478055006a359c6ae8cff04521d72647ccd519965d2c6474c7d9b5e36d463e8da91cae36b2ce3cfd508663f0a628c22918a15d2e114974ab3831c6c3c04e57824208a42198b249b0f341472b817502e233c2610cd891842361acdfd6490ef95b9e88d96e707a13dc67d08e2d06723dc2cdad9b5212210b483c59b5886e10a483e53e782fe4f9acd7c0a1015a34f2cd4c437045248facd3cd4127e232dacd0c23304720ccaccfc7b70f7a1eac3d296b1098a32cacc7d98f015202c465a598f993602b476c5983a34e43ba365c6cb1a3e028464d4c7398e6663ccc149a5899a13244d25969b2d2349acc7c0ad014e31b2cc1cca30142349a639c0a90162028c639597fa35a145407291ccb2fb39ec698817b1c2936666cc8d949ba7374c6c48dd727ce37626cccd970b663662672c8b319c965dea168492b2df3b647708dff086e48facb5ce0b03123c8ac56d8ad0b7617046ef4c17990a384c7078e0126ee047460b59699e263c12cacd377086e045c114921eb2af05bc0b98d3e9fc73f8c2da8fe6b26308a42169474b25b35a40b78e5c9acb358c2da8d649af7048408a8d7ab257647c7f085bb1fa1647e2e085b51fa5646e291964c9b6707cc1974d0d916634326d8cdb11b5e16cc6d953c7a78e4f0c69e58afa2161ccc3bb585f823662bc0d858159b6236bc2e08d8c9afb35f4c0a8fd89afb170c2df8fd099d335f46748ce2a17703bc85d87bc98df347c6ff81891dbd2be657c816f1c511b2e05480a318dd1b2636586430d915e062e08fd6a2fb1a74bd3870922f918c61f0988f0c62107aac7c2fd05fe599cbc083ea8bc7178c26e548f8cb619b424853c99e921bdc9e449d1ab1e27426bfcd951afe05bc67552e7a81e0cbc973948f0c714b9e35992e69a8b36ec65d8d4530be38e240bc225102e045c9515913844a35dab5bcea51e4e059c72e548f87fe599a973d66707c20ffc97386169b0b1cd435796b69aef0474a47834e99cb33946c2816f1aed643e6ca8d8902d6372a132c25924ee0b3a044c089079e0992c84c225102f205c17058ff814a349ac7cd8f931f713344e858f985b2563c26289f0b1d3003c08558d182de37cac65d10b0cc21dcac5ac6c1315b375c2da8dd8a79b03240185089a11216d48465373a79a4dcca50589f815e02cc79249e58c4a186c4f2588b84d20172c3fc2c107a135661348d58b0e332a40559870b0ef02940558c6c965f2cbcb584cdd8e3e1e0266cccd90b6a3372c38cebf1c2632a410f826927fe48fac34c42d247d619e976841d30cb0f9c28a586195de02624fbc9d905b227dac2fc0351581616e0bb816f1cc936060bb816f1b016136ce0807a9afb05bc0ba8d7cb04b379c5d28e68b00b1cd4a5158019dd25d2c70057ef89fe60d2ba5c433247d5c9e05d84dcad77481c3c0544980ea1e043be87290a9e4a4439a96aa99d3)))) (q (q (ReplayFast.packedGroup 6 0xc346d54d639ac6375c6698e9f1cb200e45604ceb899a2742640c797247e1e8c6408d892b6633aa3fdc2490ff53cee7d58f4f13ed36966d28e3594164f4a6d2cf3b1b4a367c71a8fed06763de2409c29310253e3ea4381eb006136c632e97e294b31cd4b1d8dcf324e137250eca1d329249cc360857b141640f250ecdb114b23e3c505830b099228727c7cfb50b663eda6e2cdc5204e40c4721902f1a9e3304216801e9ef7115c7b0c4ef0a293d4627f8cbb080526fe4df89fe9e8719e433b8a689d0f38b47e88fb11d0e3f4c65a8f43335e09b48c24f1993e20b644e94f0b998240c47a89023205a3ec40558f0a94cb01cc52ec6c11b2529667d285b31f4529365328a59149a1a9452e4ebdaa12006a6c8c433085a417a6c7c71b0aa1362e2e095ca90531c6c8e146a799ee3c94b8e8eeb1e32349c75e87db1d96047421685ff0d4d0c264148d8b1b1e0c246c84f53b296368e8a3967a861f368c1878dc5061a3d427a6c12d2d513d2e8058f61061a376a788c11d28e93af67918d27093e3c626d1c30f06160c246d14d958b76170481d4d9380b63d4a68dc6790cfa5d32547cd931d7a063491b8d1a951b2a345478a8a948f3f44c8f8ed8944b19cc243845694431334523435f86be365250fca1d144a28843528a1e9b771be4c8e430f9e9636ec1878fee9e1f0a0c1744ec39c0e4b32742c68b2ebd3686b6a94151f1d365e6678c7b9b2e31ea544ca8917c241dc21390669aab05c40b78d5498433bbc3ec87dd241e1ee47618da118423204ae48da29caf3c1477583371c153686112821f1b4135e672b8d79022e363a714cf0f1e323c447908ca31dd6382c1ee8461044a045c96c4deb9bd605ac0b38e289bd73a140b88dea9e8b068c0c389b89437132450d4e199b5e3f2c7a18e191f413c56a2297709e2742842a84ee1b0b63b846b84f0b88c20d3a770c17902e6393a768c0b92e0e0b8c04a809b0026012c75ac42131dd3ab66488eb49cfb176431c95e89c930aec1e84da7912623a26cbc0af331d31ee724998e944f289c89d8cf71bfe1b046518eeb1c1602ac6d3862b247d305e6398c7b182e3c9477582291b2d31ee63d8d949ccb1454a6185e298df31bc0bc81711cc937fe75f8ef31dc2366c186987099373b5476f818b1bfd2c968958c9b19121b047888ca31c1602ac5924e498156134465149dd93ba289a0b1c01302c52a8e55190889bbf16ec2e084cf1bbe48fc7304e3987061bba712c98505b2260a644d13b331e32247684d878ff255548864d659aca059c0b68e649acb37e40b98eac9a2f05fc7054c9ba2563b8478a8ca91c26627c5924b799166343468b8b018d823632551c5bb0b824262529c001052e2a8c5db8bc71d6e2de2514c047097526fe4df84c514a6283c5808a2893bb44ec4ee84d11ffd321651f8c6f0d82413c2da904c98df41642da9056947f3c2c3608f04944f44ec67b8ed91cfa326a4f7cc8518dd26fe4f78a47144e2c0450649bb8992133451f49b9937e26ec31089b897c310a45f04a898c4e18ac3118a88937b26f47fb8e4906723e224dec9bd1c720cd471249bd866e0cec7bd49b3937a26ec4d989b90af64b224f1cf111a4e382c7758e731df23c9475d8f191d9600e406883090bc20f749be41879b0e061a4dfc625137d27164d58d6502de05dc72d49abb2d6349a4cac5bb0992170481d89ab132a0e5c4c546bf8d7e28dc4ff82d9099a278cc2089c49ddf04540908e389dd300e4c264e1781ca460a65dc5db247932be6ae8e17195e32ea68bd85b1a2d3b26ca587d90f7220e4b3d8df89d8759ec41c8df29d731f6c7044eb39c1e16cc7084e2f816a00fcc3087609b1b36340b3816d1cb50da629180d106d138ae6ff86c11c25386e76e86c11e6138267048cf686bf3b2c7758e7306be3aea678c17719e13826895913b1c5e365a703c63f0c7208dcc014ded99fe3c4c7244dcf8d6a12ec25b844d0841363675081731be535eea1184b708ad341605793c6942b5c5cc618e1b042a284450b8a0f1aee1bcc50a47eda8ca1adc95c41878fda341468581871bd133de6c68d9499cf333c3edc7db278d333e4ee8ec2996737ac0b68e309943059c0b881731d2d327671e816d1bd93236b2494651919326608d8d7a991b454429c4c8599ee655c0bb8e3098eb0c3421491fe98d70fb4000828f052a0a042fa968b0ce5311e39a8c2386ea1bba4eec9dd1e32382c6ca98691e4927763608c468fb702ccc7f43f18f2e1f6c3d181b107e238ac02b43f1ad0e0fc46358c8d102b02eca0d43f1ad0e05cc63a92d907b621346674005891a4a5422c8c6d0e6a00147748b55193a3bccc008d8f0a021bbc1a78eb329c6505434a802d0bc50d3e21985e12ce2622a002c48d252a11646368735184600148968433226a384c6548f310926195c32f8695069e205490780571966622c0198d2f1d7e2e1460f83cf2ec50d3e0129295069e0ce4766914f1d7e4a7c13499dd0af62772002c005160632147078ec92546140437783f1106e1e8c02e988b04c2538c6fe43f19c260fe41f885e107b60f746fe8e09229e508a002c1172d0e4b643cb879307b600143d1883100ae0fe46548ca10bc2508c8a78c98984711647038f15184644b43118627226a124c34a89d91d7229948a787f89847045c64f923104c23ae4aa28c229923089c10f82251eba) (q (ReplayFast.packedGroup 6 0x1dcc32b8667050a0a6c717854f0dda13c41c880411532443a542c12122a5287e1168cbd05ca570a490c4cd148923be1169724875350b4b4583e3282a112cb3342b187160eaa142d52303ca153c38d826107520a14280850b11de0ac42b7929f0ada013c32e901a91df142ca1b87350466487cb8b97072b36176c246841d1ffe0f964dd945685635a7c1f28769286e548c3ba871f0e360ac405f827b051a248437586690656565c47749218ed21cd48aa80f1228259d433982fd231a01a2158c2b10c8b1964335829e85635ed4a1b848d2d3e1cd48aa80f122824c5417e914b0ff2108c1f586450cbe24844dd82fd22961fe4a1b848d14e65ed41d982d72232287c03882bb140a244c15886c6943f0144b33492185fa452c3fc848d05ae04ec0ae83cf137628142468a730d8e228c40f891311524462322c67330ae0934b0581a307a10f96a1b95230e6a51943b986570cce199433086b70916487cc51978d1ef10a16142828789da5d0494f8644850b079438f95230a9e01d41f298050ed20ea43ba871b0e6a0a1c05f828504f60a34b3a8cbd0ce601a423a88030a2a07348d6482b86661346187891a850f619cc038075286e153c13087350a761344143823304ee5c1ca62882b08961234223942d2cce5052415cc9920be5a2c4dd8ca912b636446a2822919011346bda83331f6a26ec1878a1f123a2494491891f252624821f2c1e50ee61adca1b86650cce195c38d9867300e01d41d495230eea153c38f83e531463b4441580bf050a458c65e8215150a122c7988187071a26f46378333193210dc4ca8d9909a20c2475980cd2bc92a16bc68f6090571adca2690f687cb01d42a798048753548c0f287750a9e1c7c38d873505060a2c13c828907ca108c1d4850b2d3e1f94334866126ca124c3b990f909aa20ac54289bb189200345598b871dde387a3f2d5ad22a90ea613c828b0e6a01d495187690ce60ea42768c74875301d495181e50ed20a2c38f87752a460a0c2a798050e6a09e433992b927761c6c1f2828926460ea4171c2e505c600c21d4c54f00ea6014a9187750e3e1c6ca1b83a9091a13fc62383d0875350dcb458803065e43e460b89bb0fa20ea43f25323a83a0de4c2b52b980ea1cd41e783cd2e120eac0d1832f283a615ca658802a547079438d828b04f20f9414487750e3e1dcc35b9437289a4a8ca24943721ef43dc91e52a38ee61adc03a95230a9e1cd4a5198a2a4ef175c285921f0bf549963fc841d0032082a91ec9bb137948e67d18da6a46f1964335829ca43f04cc8a0941301e147fe0d4930b328510960d1842516f226e455151fba9e21e02654c9bb211232a20f2c1e5217f50cc3c04f318e6a010413d93f7253e121c35b8769283a5c7c0ad48ef91a601a2379c8f511e623bc47686f311ed32a673c8f3519523c9485f8f30a30b069c99a8f60a28f3b4c3608ef8a14f197499c50998cae611a7a0d1ad1e81417e39a96ad24ca615c176815a9e8b0f340d44f1b80be1e026bcd6450f01326664c8d789c53068c4744acb825a528a471c8e311ce2b2c47a4d9b84fa4c8a697cc7b1c523b624cfd42d0919079655781e5051e0a043c0945924aa1a4c02f98c90e6a34bc3b496750ce638bc0348475218e14547f68ebf133e366cc3392e89b37516426d925528be366c212c8931372109275fc12d300934bea2c84db24aa519482f8a3928be06948b887611e8a31be55184259e4a3cc42d98f34857304cc8aa41e5884a1da40f2969b0f02516426d92550d26017c15c8a39133e31bc12693670536497c6d590fb07ca503c2468bac98df1e0402f869328b249540f284251472267cc6483d0933f1da439a81a3079e02641299276857310943b481e52d361e04a2c84db24aa1a4c02f8735050609e451c82b90ce60f3c15b82bb05c648e4bb3945f1b36224c4dc8d2e884b1e04a32945f03ca5a6ca2c84db24aa31bc51c81a51d7e09f478d809b030e267c212862113393afe0d28693053609349868f6098df1e04a32945f03ca5a6ca2c84db24aa5d9451c81a505721adc9b3925f1e8a10965518d2e85734e142a841e58f02591415c953103c90ae6349964500be632439a87692d5a5074b3c815902c21bbc2a883cf10f65a549c28db083cb1e047a6945909b6495434998c928ca517c15c8ebf04fa3c6cb8f815d2f5e13b443d97ff084a1454b45855103ca575c09c89dd213231bc4745099937a409e360992a9e37519435b98629d7f1a4c6d8829b10f6093481342b9a8ca1a4cb22805f31920a0cbb282b902ba13b443d8c75a996145215cd46504c21cd4b8f81a905c60ae415f9707214e044463a8d9babea2a8a63ac3572bea32a46cd8f251de63c6c75f8ecd015a31d282fc04127ee4a7c0ae816101b64166577971ea0af15b47da8b9d0805409eb8f815c9517068c7d14a85b356664c5b58a8b2fc22a12697cf311a5e3cd4b4e8e789fff0004cd58ac516ce2d8cbac8a9c9fdb0104b3c4c6b8502121c63543e58e6a1fe4c0383e50c193ed634a84909f4b599c1d54fa396f223a27d0c48d08ae012c9e64f799da23d860c388e8939b1cd4ce4876906f20cbcc1a96ad2cf1272e2ec802d0462025c04d86b304c927260e486ee917322e4bd18f60938f27244e689cb0d4a271a7a7c24507325f6a7a0d243003536ae35b82ce94bb29746c4cf411f3e) (ReplayFast.packedGroup 6 0x250433b869b0c3621fc2f4407380e62f4c31390410b6a40f25e9c0af267d189e313862312e12a2e54589331282186c7798ecd0672384a545ce031dca0ce476342918a9e1c7c38d807503ca1ad439a829115162f4c8ed8c17311e200c19692712cfa08b48a797072f6d305ec7784b72f6a08ccb834bd38e6a0a5c8538a99311e200c1969271229e59f254cc6b519012a2e35a87730a9e1c6c39a868f2aa2521cb9881eb09fe0ffc8658a8b23b609dcb8384511af60adcaeb4a8b8d1e1ad43b990a7053a45a412683d104a61ad438d948703d655443b987750a9e1cd4b23927f1f1e5e14ba942918e3e0794142854f00ea1ad43b9980519321dd438d873515162f4c143829123b60a0c145827927764c8c3398c732d16200c1978c17123623a46c68c8719c90a4603a871b0eea079435a877317a62a2c2a798050e3e1c4414287351532623c401851524e213bc278967d05220cbcce48c75109a31ec59288e91b1a35943608cae98eb23a46a388b319ca367c4a297e71cfd0a46148827d03824f6a54cc0750e361dd40f286b50ee62f4c1438a8b0a9e601438f8285153231d46d88c81a95663ba63ac07517a60a1c35a8735052209f46cd93232c9e5a2c59288e91b1a409c6b24bd3a4da55441d584ff188d2a660f28a8b0eea14ec25b84c111d21d8c2c8893c9517153c03a86b50ee660143ba871f0e360a1439a98132a1e0eac936828715322a2c8ed828331de55641974a99b11e200c9389507065d2a2e35a87351516022c01884dd03d236c4c774a8b897e068c32e932293bb1e0434987572cea0a048918068939b05ac0b88df8933b1114b9f499b899a23aa4c2c99d13365cb44c248d3854e0aac68e4763927a25149408936850b06dc09b8d8f2a461ad43b992552d8e604c0cc80bd1b9e12ecb3e94111b6107960f2871b050a4a5493687750a7611ae49d8939128a246c49b857f0b260f9637c873e8563018c03288d285270cbc1584285850a07942a787350526142c3b183e524aa02f423587e50cb219acaad832905351d8e26a94550d2a11ac24986690fc90f9614281e50e360f94af48d8b28ad0f960f28735050a0a4c1f2846b1c5e153cb4f850b0e3645540789141243e0bec17e9435253a1d8c20e8b9d0d011d8e75e80410d03068c91c446b852e48dc90f43e583ca153c149850b050a1c6c39a87e50cb219a424583e52bd10a4e14281e50eea153c130873500ea1d8cc02846b050e1a041499255036e027c05b80bd0326429c7da89bb1ac6265640d893c8d03511426a94550d2a0a5c853829d0926070ca1683fb03ea0bfca5c42938a76079438d871f050a619cc03854f00ea1d8cc02846b0d021da439a8293132a0cb4199880304fe121a4cac0650d2a018c717876900ea1cd44ca827f0ce6121c01884470a2a07848d549958d2a1da403a8735286a122c8bc944b285a0f4444bc73525f2068a149c53b03ca1c6c38f828530ce601c2a780750ec6601423586811c5e1da43ba873505260ccc44b429380ea0a4c13f86732cea5a2c7bd4897912e1454201895b231648e24adc735079a3d4244bc95b112e4c1c6d3891b16f22654187495b879a3fb40d14681a14e4a747da89bb13ba179e8448bd3149911ae0f2854f00ea1d8cc0287690e36619cc0382850eea1c7c38887350726273492a81b72d8e00b404f80b7017a05940c983cf079a084450283ab1eda0c1cb9d85e704fa0a44c1a867309e213fc8d6843b231a00cc235895b0d02045c6bb8dd288d729c451b89ff049211ac51045e7860e3db41308db11f6a18046a28d770bcd27360f2854f00ea1d8cc0287690e360a143ba871f0e6a2a6414a82811c5e31aca298803139a2a2c75c4a998ec61da403a828503ca1dd42a7871b0e6a2a6413e82910ce631d4c1a81e903c613bc27884ed09fe3e848c684d498eb01d41c99867300e0eac62384df1236251437c872b1b76232c17a934b1281308624684571376012c5bbc9c511d12a660f2854f00ea1d8cc02876930ce0a1438f871b1b624a7454c8307073e0cbc17f82fd0dda200c61094ab16ee4732610cdb119323ed463d9057137631bc61083cf058e3db44ee8ca91c323634c5a88f30c4e520a610c9bb18f632641e8816513ba32a470c8c21036131be4dd89c51c512a666d881e50a9e01d4c02876930ce1dd438f83ab3392311c176917909fe13544dd8d2f11c736344744763850a1dcc4719099287607943b9828511c64264717854f0e3e1d8c19682ff021606a48ff8f608ec707943b9828511c64264a2a8e2f2dbe1994333865700ea153c38f8735300a06a48a7929d00ea2a64a169415038a00b43b1806307f6006c0708f608ec73d443b1838c9533122c91e401f99963f4c6d78d3d196a3f2c00f8e2c91c7238c14781e50ee6199432b80750eea153c38f873518de60d40f481e309e213fc106849309aa2a62637c6650cae01d439a8c6f288a1354a0a997698df0eac8a780750e6a513463786ef06062a62637c4f11533042c91e48e38ee6199494e86670cae0a1414d943b03ca1dcc32b8667050a0a6c71783930d6e1c6cc3398070a9e1c7c54c839f065e0bfc0858803284e06a4abf818711c6309c6424a9983ca1dcc32b8667050a0a6c35b871b30ce601c03a87750a9e1c7c39a83ab15321454377957f06020c0c8b7810b247a018c8e64a9983ca))) (q (q (ReplayFast.packedGroup 6 0x1834247912904a60eacb338417288a4aba2e5c073000e13f41c9910d0e36141caa8877505e615dc2c48a730b965194ba483b3027625143a288c521d60db488c45cb982e1622003c5cb00e61e042c38007130b1d24a778bac8b9701cc00385070a121cd438f89fb145e0ccc19681e305fe67bc4c285cb0ed2463413b498580e614240038a2f0eba1c7c19682ff240e27ec19999ef039e23bc2a799a12e0e0c1ca9187750e22141caa885770e6a1624519856b04ee1adc3b48985035223a46a38ee119d229a61148d7694675d241964a2f93f61dd403985070eba554400384fd0e6a579c6798b1f2f6a1dcc1d98a2f289645e41584a2f80e6001caf384fd0e6a141c3ae89fb19e62c7c3b997b50dde1dd42a795510b1215d41c182e307660ac24fdc073000e0a5c0e787750a0e1d74aa8857713f625124c2c98513f724fccde8940930b29b453489fb0c3607fc766475d8e36517a072c91b128a2c14466888b1309001e03985070a1213f439a874d000e548c141828b04f2670466e948701ca11642e587690eba0cbc37582ff05fa4634339475d8e6a0eac4328c4733920f341ba800112a24cd4938800d19325a1c5b18af3167a314c55845cb8ee65924a1b849481cb1d3466e82d70726142427e85770b1229cc60b8bd3065e0bcc07286650d321adc35a8575027625143a288cd118a220487586c7146e61144ff40e58a12337419786eb0b121cd4339856b2e91001e039874d0a0e13f42848735000e116434a929f01ca1e04ce08cdd0a9e32043b985cb0bb61774375866900021084197848f03d25b1c8f98031013e28bc99296a92c8e32645c9968716c62bcc61c8b130eba2ac2517c0010bba49a4065820f17262b8c443811b314a52342198c38910f00045798aeb0fa30484b4345cb8e6a32041cf8695300a60d437793231b620bf4247944b04265b1c1e8823f23e6068a072c00701ca01ca0f0ca8d0cf2172c3a240e58d2a11643a6850709fa14241308735338233741d5955104a20a6c6d08f5d03c23dbc3868c4733920f341ba866900024cd4938800d1932039475e968700662bcc5898ac115611c363b99649288a1252003c0730e9a141c28484fd0e6a162463f83070f02670466e854f19021dcc00386eb12660cbcbfb84d503d25aa416a8c7b12e6566c64c8b9329062ba2003c0730e9a31fc3c0873509fa32043b983b30a9e1c44283931d14e63374ce0839f060e16241c985090aee09844649805306a0bcc17f82fd1b6215d409d82d5000e13543e88887114628bc1b691e311a21d14536870d14d128be518870d145d1f4640f878d06da1d1451940078aea001caa68bbf033e0562003cc7b0aea04ec1d9842307d6001c00d90ed008e0f444a282a30e8a2314875836d146e1f4440b801e800f326489d8cf722561e643c987bd0fc203b400380cd03ae37f2642ccf722763264577819f042636d435387b9292e38aa640c6570cce1984c1a829a98ff01cc63ac74d0b1213f460bc3ab17a72f4c37586612fee0de43b94bd38e6a1bbc623837d2efd2b8e8968b551e222b8a50fd66713bb47ac1d54309861203c2442c5db0cd23ad2347c68f2ed117a639a85d9221a0c2618f82b885633d0c55a428584765c1a0f2c9430692246a039c285155e0a1439a81e50d6a5164039807513b90a1603981e5050a1ad439a871b0e3e153c3ba877307660c24280850b2d3e432caa885e900c611141588a1f0bba17643df992732ce01f4ce580f315161bac335838f1e8624bc4a2893f127a2ad42bd8884956b2514497891b2e5e243a545c289051e0eac11f88650425287e34a84450a16153c8aa80f12282467ca4e82fd30ae0f440d184ad1d7917a635a87352ae25a9c49984bb0fca487c32e867108a258ba184c1e50d6a153c38f8073050a1cd403a8ebf0bd2018c22286950ce60a0413f824f235a0ccc28a847d249e659c10a891b061e0c240588dde8bd3079435a877300ea3afc38d8073050a1cd4ab896a70976373c32e867108a259f4034802d017e17a4b1781c1234e591ca0e92388bd301cc0f295710d6a5a9c25d845100d202fc04f871b0cba55343b980751d7e1c7c142873518d64c8c0d18fa31c1101ce03981330aa20794039850b133a04cc6c795510e3e04cc39a85e91266487c15c87e5143e0a5a499c5db0bb219a43fdc421153117a635a8773076604cc6c787350ff217a4078921f05721f9414b97b505ae476c25d82bb0ff6446243fcef91dfe16cc77e47fb921e24fc3fd89408bd3176c3349423153101ce0f282850d6a1cd403a807328b217a422c84450d2a527424986730aa210041fd8253049e00bc0888139025a190400d950b0ff24574c93927902ca42fc3fc86b504c21cd46cd82792bea37fc7f18cd9015e2ad48a145e983ca01cc3c082918ca22eb2039c07503ca0a1435a82610e6a1c4438d871f0a9e1dd4c028c990522116422286951f6a134c8cf949d252a124c33984c107da0feca168253049e3e940398277197a0bbc199967d042a006c065891b061217a449989410cee1bec34d861b24cd17a66c986270bd202a465c8c7f1b3e32b22f4d23128ea31fa039c4450e6a1ad434a8673049e094c249949d233e3ed414b807322ba599ca9e4073839e111424983ed0982134c64c86b50e6a649cc0391f324f2599c00d82150456059454580731266) (ReplayFast.packedGroup 6 0x246c17986eb128a19cc33c86f90482192c4974a5d99323f1c1498c7b1c1240c47218e1d2045287639a80071f8e5b1ca9184d1935613424d8c0070e361c7c3ba80e501122ba4386929f252a1cd403a98671d7e601c4d88c99200228741748f15057649f41e78c731b4e246c6e28c873159287694f853b19ee271e94a853b091a32b435249b1800e14ec92a80b72d8e06dca91802d079e07e450e8e87061e26c44e3470da52a1dcc52e832d04b200b4386850730d529763b986b705d2519494f92950e221cd461684fd0a0e3f1c8008a5c985b199432b986b289a448401680c503f2069c48d933504223692574c08901ca4a7c38f871b000e14ec432949105d24af41e681b7266a23a457484230ff228bcb03944513f52ba6c0382131eda33dc353cc7b14e6333a044c71b01ca4a5422c87750e3e001c39a83ad076230b4432837706ea0f343b482e9065e06dc99a913719321fe47b68423191e5154b2a89fb0d4e141ca4a800112e60034af4808915d11a9e1748f6d19ce1a9c712992a99cf3db464c93c3099e4cfc6734c8fa53e14ec6478cf789821a964a0893d12721a9449d4cf380ea619ca0e8ce9a31a473475e4cb98dd64be2657c4c9127132b627f89aa991f267c27e85072bda4c524cfc075133d29a619682ff240d297679d891b1b1249cc9a1892e93573f1c8008a5d14fd0966b0c833281cb1c6c00380e500da003cbc593992caa5d6c26a854f02161a02072c7750a9e14ec07285010a12096488e89bb1922581494e446b86f20eb212cc0e50a0214243ba853b0ade32b2072c4d50eea153c38f871b000e14ec0728caf14d20b54b548cb909fa141c4dd8cd910ca0f3cbd7841d300e09645678c731b8a40044c893a5065a44646a389ab1afe25141cc8c8e84b3096423586eb065933661748c7b1aba332e48082d9121d096639a941d0dde056412c80472da236ac87d8332803f0ba41f5801f1b8a49ccb33884499731cd429d8075283a26ec64884ed253a0a1c464865d0bea0714ba14cb5805a32ce108923c995f1dd429d8caf09fa1624bfb974908d532be3ba853b2d3632b64dd8c918ec624ec2c5893c96f30b644804a6981ca13543ba871f0e3614ec4dd8a6881cb1dd438f871b000e1cd41d683b110ca0bec174832f01ca0de41e69335282206dc3fc8b7909fa31febfb858896f3108c64c84d518f63db4b4d8075137650b46ae890f1c1232a416c8a731b222de2072c71f0eea001c1d883ad05f60cbc26a871b0e6a1dcc61686570cc20394a1685f32d7644dc91e4a6988d60cb43888307184e372c8288a691fed30b61d68c2d0cd65fc2616c3ad07625fc49849314982f1cd4a0e9811079a056a5fbc6eb0dd2385a5e9d66706592eee7098f3502fe39e25bccc7b267e3b2c7398ed90f4e328a59ec1731ae12c0635b87690d6a5c7a570c2fd065d2b764598a8da49637d2545c8e914e7359458089be94675d040b14a2fa4ca601a4fdcb79112526fe659817302ce3a224c2c2b705761fe46e7491f8bc61232158c28b22b10a4e7568c911e7e088c7d34073b06a3682004ce1b1e41001e03980070012516414985cb27ed0a4e03980090b96002478d800700e60024a2c8069008a094cb5384fd0e6a15d42c487490ce649543b4918481cb1cd4a0e408995865a1c59e400980e6142400395730a0e1c6c38f854f0112039402082b108b21a5423b80650b02495414985db0bb20004b078885177610740188c99001a08543c992d92d0e1ee40048af317b6468c5fb42938e6a5074149815b0d6e1da435a96a92e3d0ac600380e50082022403985070eea1c7c28484fd2ae61cd4b5393f70b1200b405f856b2c1a1bbca0e82b10ed20e0caa6815915de204c19989bf09a10ac6a3287732c92108cb6f81c51d790396044871b00e6141caa887750e3e142427e80072ae61cd44c2806524aa03942ed85d90dd6583cb208885083a0cb471782b115ca561448f8c2d15b90ac601e86eb065a67bc7ae962915d2032cc5240e580e6001c39a84fd0a0e1c6c3ba95510112261423b86950e3e142407283b30ed25254894944b04fe0ccc15840e58e6a01cc27e86ef000e141c38d87752aa202244c2806524aa11dc031854f0aee51943b9964908461adc71783eb034e5aac0c3966701c926162c485752fee197433880452e9258bc034802d1b410a4e894981081131dd42a7871f00e6142427e80070e6a0a3c140829501120a4c2c094270dde0cbc33099c90ee50a4e02087750e3e1cd4b53858930a6305c5e9856b065e599cb5486eb2f5e19cc3b481a8811301cc2848507000e13f4ab9871b0e3e1dd4140828f05121cd4044845900ca49541498769292a176c2ec86eb2c1e57a4210832f007a0eac43289511236221c5618ae0852701cc00384fd0a12141c38d871f0a9e1dd4044806508ee018c147828928ca5924149842307d600c4b33823f03922a2a044c7750b12305cba497f6800f01cc00385cb011201cc00389850f01172e2c38780811301ccc99800780e613f4003910d0e36153c3fc81c9011232f411682e5041502262e5807309fa001c886871b0ff20724c0385072aa21dd42a7871f0d5e17642848735214e0a5ca9e822b264e00c4a0882a3289602242c497492f5e10741a0c3411289172e03984fd000e443438d87f9300e1dd435785070e6a172c2ec8695226a)) (q (ReplayFast.packedGroup 6 0x1d743c08f130bf20e84ca183092bd229cc37942598fca0224c9982590d5e0394c3386170112225c0db94a528ca4cd43c083a107a20b1c306425981125174cd288b913060224a2e80e5000e09647618780917322e404499329173260c044945d01ca200c45c99a5065922e644b898301ca1454276875d011252940db87811d860e840ae88b8930702242a881390a0e517407280070f02260ca548258930702243c080e5112e4cd4283875d28b252940db83a11306100c0098a33012e31ba4c1c78122661cd43fa489781122abc44b80e50112516426d87350f02161c348848d09220fec2259667133d254628585d7243e17e2471c0890a121e043ab865d10f62eb244bc089155e225c3f2c08901ca5174003878111c6141c3a48583334a0ccc196932704b21f9437581c505fe3b0c5ce8d8491c752a443f489781125174cd280890f021d34a2e80e5112e517cc3386af28ca185c577964728222b8244bc0890f021d3403a80e507421d2c501945d294a1cd444b8769079e28bc3fa8287302222e6afa8ca8912f0224501878128b21d3403a87350ee62b2c580487fb34a09623facec32fde45c2072c0e501122aba3f6d2ed08024ba2072c0891406039400387ed0b0e1a44a2c945d1e265b5c48f84db25da10042a896e925d207e409695f51546289a3f6c0890f011c367db8ed302e6389a340c9451236243c57d892e81cb0224b6b870d0d0203940449459294a001c3c08f130fca1fb4b2d92a513762eb4474858313891fb663d83cd033a067c64c89bb20023ec46608e431a9e322c77c470d81125174add868101121e0438687e52cb6001c0448f1328ba5164a52868128ca1e0438687e5254a1fb465947e58f962eb2386ca3928b24162340c0891405039663a80e487b72be464d40e580ea0224a2c9255294a001c39a87812dae0e9c3a583db266a03943b4837706ea0de46238673285a1f2c2778c2081cb022499a945924aa5174a5280e5254a18364dd8b7681cb2194c8b89bb01c90f6e044945924aa001c3c0874b074e01d49d983cd07b6053c45c91bd14725c7a1edc3cd10ca069c0d28099025a63a2072c20b1379022600387350a761c6c38f854f0eea039494a80890a16142430694552caa50ec32587e5243e03c415c914105f6601494f83db005a019c7d7801303461074c03868111de32bc47189e28d03068c4fd899110fe1c3481843db85f6595422c80313186027c030966702c20f6c0d189fb132221fc34090311fde408c7d88eef044a10cc96c464b8cb219a4245460d81121424285871b01ca153c39a853b091a1304a2291f304ea03c415c914105fa463424986570c1a0bec94f877332860f3c325470d949a186c51889db149e29b47a78a5e8c1b142c284854f091a20143ba90ab2d3e068c4a288e911662a342f3c57b12791346459979f1bdd0b560d18893132239bc77f8efd2d3a348a13ac6590cd2124a044c71b01ca4a543ba871f000e022413a82d51f5e00b412c800701120b547d7809f005a5be40208fb92caa515438f877501ca09d494f871b252a1c4439a81f909a22bbc2f38161002a036ca0e8cf31932141cb078ae512a2454cb0d45e79e9a3d12268c15b2bf2507212cc25906590b5638d80e5253e022426882d509822e7420e98070a761a9216ac00701ca4a7c04484d102ba2bbc174871b173a1074c03816505aa1c7c3ba8275252a153c39a8c7b0bce13f428384950ee65aa40cf8c992bda1bbc3068259060e0bf410a8c850e1a3362306c735112e1bba2f3d29f02ba2bbc1748b9d083a601c94a854f0e6a14ec4cf89c72d5209641998215226e179c6cb44d181ca0224003871f0eea09d494f871b252a1cd429d8865264e134427e85071f8e183426094450c9728bc352460d9e9a4c9c4328735092a1dcc176838329c25ca4377821315ca5614adf44d1a53e14ecc33980719ee1cd4a2694fd133d0b5616a96c731b61dca243c507289909d639a83ad076211ac8ea837d0ee6195c3328661306a50b427e849328aa122a044c71b01ca4a543ba871f000e0224325805328aa5954a1d8487264e0ccc19682ff05fa29a40e791372e2e0bcc0d187f913f6108c4c88ce9008644644a289831b5619e412282750fea43ac91d836a890f192c044871b01ca4a5438f848709fa11dc244860d09a120aeafc8ebe89a31cd40038fc728aa1344aa182e9001e1adc6a4882b15ca29fa268c7351f8e1342340d1471e01183639a80070e36039494a848709fa3f1c325848908ee02243ba854f0e3e2194a4892bd0d02108c3fc910d07021832340c2e928aa601c109823f105600c448d894500c221145328ce8890f192ca1d80072caa5154044871b01ca4a543ba854f0e3e1cd429d807530ce601c4d581a30d02550ccc582e92e2e010c10a86b710ca121c4158be110fe33944498d471a66285243fc9911b2a21fa340c0070c965954a1d89ab28aa1a024d5c0751d7d1a0638d86808c970224072929f0e364a5438f80070a76192c199832d14d244dc12c87f9005a0854cd094450846495463d8c990d4e365c2f385070d4a1c365f0933e8bcf32bc2f3464b800e1c6c38f877501ca0224574870d0ed20ecc94a854f0e6a26c427e85071f8e287480089ab1d7e192c78a891b195e0c3a4d5cae52b0a3032325c9ab200215dc22c8a5d288a47cc23f846f24de) (ReplayFast.packedGroup 6 0x23a21f8c0073382001404484fd27be16242838cdd00b606dc34b8c7b2bda3afc5458e0887036704002808909fa4f7c2c4929508b2141c35a87810ee6153c66e805b036e001c39a8865021a32641f8957308fe134c1c091f3095a025493c8215300e0124375882907620e3a1c0c4450d6a1cd4c9387bf24de0e0433943f18d2e1cd494a95ed0dde4c54a71882a80131ad4aa6924f0b11001604486b50f021dcc2a7871119ba670402d81b7000e1cd403a94af28923264268965500120eb42f591f3017612b410a84dd300e116494a83d12c5a11ec401832d11d24004386800518da3594313893d07e216447298e9a8bd7595435a877318f60f441638f6d11d229cc353967f1c11002600384d12caa337402d81b70f026704a248c99011252bc2a78865001247cc05d84ad042a137404a980708b24a540088213047e073c474890f117225144df8d65015e65244fb862707e217aa45ccb792f51002604480073382337402d9449295e06dc004482b91d213fe5398a26801321944748a732f521d7400444d18f02670466e805b28920224a57854f0e2206dc003853b09fe20ac45684d3006208541d682d511d233942688d47274a35da456c4c1192113fe03a80890d6a1dcc66e99c1000e1cd429d8865105622b4c9384ff260e1454377915d08f60e0489244ff87620dd427f48ad898252bc648489799ca35dc6a3482bb382337402d9449036e48e2414c307262a0004006968715e62ac461c8b630c4e52123fece9f02ce3962340c9cd1d32059c727437386e63c14705817d1ce50dce71583730d8228fc0be8e7886e73b540be8e6a855f03ec9774259888a21e202dc05b0276022435a80070e6a096409985090a02035488e8d8f295e1dcc57782ed0766067c0b092190ff25ca40fd82f32232533c1b988230ffa243c456890084b320a412c82af0ceb1dd42c394a4855f096427e882901121ad402d80070e6a66fcce0819f079a0abc94f847f324e1efcc0842af879e0f340cf873512661624a0e86ef3246054415784172cce361a157d63b128a4464480890f1282533c1cc82d9055d096641480070112096402d86b50e6a01d4a5786750eea52942a8945d088a53c43488139092619ccb5683fb08020dfc1d381612cce00546d94675811252bc03a86b500b6001c39a99bf33823374235819f079a0f3ca0e81613022486433a87f928220ccc340482981121ad402d88291e9a225c09985090a02035488e90cb11726444415947f02c122e635a819f079a12ec22881609057001c044805b04b2225c2858509091a20aa44bc05b0112225c22288b8912f022402d88971056160c3ba8bac905724cc41548978112016c45c88970eea113c5d648b98d6a12ec0cf8772912f022402d807510571ad439a99bf033e0f34a0e954d09761974c2b482983261dca02dc05b0112001c12c475da4e615ecca44259acaa1a5cb6380c104b11a5eb2a86b50976493c228806c89ff1cd4197989724e10dde1af82691d750b164a289412fce4b244a1405b8d2e2abc34b878100b6022435a80070e6a1d74a5294f1088a161c34880751472399433981a3034a13fc1bb82c50fc91d7604486970f0262243ae858717591d7634b878101121d743f6c4450d2212423aec0890d2e62245d646978112622402d86b5000e1cd438d871f31ca2bbc17683ad0d2e1d7427e85090b12111494a847f0fca29a47e3882a8fcb068c0478bf70dde5b4c339475d8d2e153c02d80890d6a1cd43ae850b0a025a7c0d184ad0952023ca5583eb04ea03c4b3391548ebb1a5c003808931ca1ad417683ad15de1dcc1d9871f0a9e016c39a8075300a068c25684a90176023ca55875d1006178c196867515691d761fd942d08f6599cb71964e8d2f001c04498e50d6a2bbc174871f0a9e1c6cc44805b02ca31ec34b85070a121624af69409300a326466c8e090062085463e86c10b763b246f1469781121ad41768aef31ca153c38d805b000e1cd43ae850b2d3e254424681a312661a5c04780f122aa556417e98308ebb001c0448aef00b6639435a82ed075a1c7c2a7871b0e6a01d4c0281a30116023c018875d300e1fe411582050666097cb2186750d011d7604486b50eba4a84246475d80b6022435a854f00ea60140d1808b0062085400398e505da2bbc1748c7b0e3e1c6c39a8d1b0eba2c946ef8cd88ebb4574a1684b52ab21a0202dc089026e363c35a873500b606f4b638a030a0200b405b94090e3e373c4998aef243e1fe42f495c322a9016e09b8d8f01121ad40038735311206f4b639523140600b405b94090e3e63943b9995f1b9e162457782ed0ff20eb4b23941103920ccca1690011236016c78542599f5e019c00782588de7616c59e8d068c1b396480383391f21172e0ce965a884b197c58542658896014202dc2650d8249ccca4805b0af63d9a132ce351b1103964149392811303940449589000e51640378067002610748fd800728b201bc033844b001e3ebcb2a925504b264cca2c925528ba21e4320980728ba190400393351e26109212cd3950345039604482590b9602245578259112e0394044800700ea1cd4a2c945d30d6136c3b9848d133e0fec17e82fb0f023c4c3f6820f07a21a44132966684b3183447182588c1b096428080e50bd20ca444b975101e614242858089294a06dc00387350a76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35a47cb908f14020aa47eb430f946e29c4c7c86770d89007e0028a11003e1dac3308735283a1dbc53684fd0dde0e0c959401f942200143b7819f079a1dac3308735283a172c8e784d50cca199c32b92fd08464a6c536857709fa141c37796952da24be42fd90a533925e3418783450e421a9c00f430f89aa1c9430c88c1061d29b63b586650cae473c94e8a16937f26fcbd44a11800a1dac50884fd0cca15d48e792fd0d4b14ec3524a4fab4e00c250bc751141d2846002876b0cae1d44b4d91cf141f265426a8a3e941b08e4add49ffa62a057222fc45f08b6327a362ca0513fe1b14c5891ec912f5f043394889b11e5a2c25c447ba54a31cc6ad89a508f51afe37784fd13610c3e1878a17142228344448a0e826b346c09a88970d7e293a534c6670cae0a6c640969494cb0c0400d46bf8d7e5d2a52fc04106fa056252ec05f283929664dd8c4a949f64b47934355805a0d5223dcd6919ae00d423d4a4d932a28fe4dd908a94673bd470a83391d9d28be31f8237272528a633a88e8944f1b048344a2199c23ce46f397871d61071e0e3820a943b1a541408672942b044c08e8e408bff17fc7f549fbb39a65e24fbd97b1589278e057987693a31a547da8507091d273634a829c938f33846f38f3918a63ac24e2d8d930d526f67348e330d8239722ffcf770bfe3f324d8c65731091f6e68287da8d4b32bc35244878cca195c06280bd090e4cca27fc4ff136205a4c6849b19a22059c67f49ab84363e12460c3b3079a0f3c46049a7a7e2336a460ca3713fe286c4608a20932702fc59b49918d6e026a45ccf2711723a924c4c2bb22f50e061c0898791f22ab447543f1852226dc0b396b707e21b047344985846a4bba4c1c99510fd254665b8ce10d82335a499d5f52121239e4db82911ea623864708db691c723c42bc88ea91c3379c3608ddc91733d4c6ee48ad822a336c6458d6e912f269c4c489932e5e261a442cd9b25dd21fe845882b9fca1b0484e482985125e2a33ad97d0cea34640b78dfa9037640c7f5480b9db2189c79047fb8d6e4d9a3fcc4d51376334c6eb90071b8e3d7a353ca37143629c4c7c880b31f517362e68c528d2f08dc977467582d2059c6844627b29215e44e845eb81722cda1bbc377194513fe7058d2702f639ca1a0c3b1075a62a498a82fb0bb20d02268ce5d1f2e0ce4806447b9cba37745608cd687e3518c7454381932a2b721a0cc2b2baa18ea16ac63500610b06bf883ac855f26ec3524291a2263b8a10bcea902ce3982044c99f09fa141caf686ee80b7189447b4049863a4bba003c81b042d001602d80050266022435a85090a0252bc00380d5223a0abc0ad82fb221a2efa003c735000a012455781331b1e1dd40448509295e016c0db85010a165d4435a80070a761dcc14888ad09a60adc9ce82c1090659549828067224a4862160c0f30e6a254428494af0a1609d407883d105fa2cec674801b095a105c16a88e92c3a359215bc0f722aa003c033827485231ad439a83ad0612219433487bf126609d4b1284be8093001402480890a1252bc280813300b61ad406a911d055e53848c5815b05f6469c023910d084212e2024c00502661544002850b0a12001c0448697091a04cc6c7805b036e1404ba886b50e6a1c7c3b9829112660ae417d83d1130a2a2c5924009abea56fa002c049001219d402d804909fa001404486b5000e33743b9846b056e05742c086b50ee60f441518340856f1cd41c193270dde562c7e395f88093022402d800500920abea57815c8093002400280890d6a1cd403a80490eea529422294f10d226062024c05b036e0224a5780750d6a0014b2d80070e6a67043b98865283a0e0c174815b285a011c90c87f9282223a42fc89ef24e665244fb857b0b223d92004c05b000a022400380090ca21dd40ae918b29c25164a2e99a50092141c3a6874910ca4c9c965820b2ebe12dc320942280131ad43b9804909fa0024023829101c248d2148c7350dde443444240498d6a1cd403a94af283a53840ad91a71451001602d80890d6a001c39a80050eea5164a2e8291294a154422294f10d22161c09680750ce64c14249840107f65b3c15783a70092649c210946530fe1fe2024c07524f2012412a966732fd0abe1bd825d04b665fa148c007000a1dd4a2e805b01124cd4148945f0c821a2c15b84fd0a0e443415785fa856f194412c8bac85230adc1d9800701121a5c00287751e26517402d81b70e6a0e0414884fd0a0e1d34966887f2dae3f1c1604291800e022434b80050fda0224002877505210b0627f82c08703001c0448697000a1dd4789945d00b606dc43299a50702141c3a68587259a4c9c0fc84ff133633621c0c00701121a5c00287ed000a51ec03a877528ba022435a99a510ca001c34b8f1300b606dca2c8381300e62ac3fc988f0416004404a89fb1c4a64ac64443818d6a1cd46e79279012a197400987fa856f5924044400581121ad4003800505d221941d682b72ee2031cce0822d33421fe43b982bb14b10ade1749649056e0aec6e799c10ff10b0647388f711c2239484288f2800b016c99a805b070200143c083f12ae6022427e93df0b1211fcce084450d6a1dcc2a7871119ba1cd41e88b3b05822fdcb7342c18112134c222805b036e1ad439a992700621efc10a86730582184452c8307112e) (q (ReplayFast.packedGroup 6 0x1dfc3c087350ed21d2c991431d8352036ca2284eb09aa4d3cb6794550a9201d4658877f0e6a2bbca328773221645bc97c8a69063a309cafa8f5b11fa3e32658c73926bd052e39c814a995f652c0d881211b79052e1be814b0ddd32b64ef858f329132a6216933e80b3016416c938a8ab7595c2ad4a55928e166449c455b8ab62952652c5b5211d328e14885b51879289e8398a271f91327e01c95909937379441c8e66992336746988cab1c2a5bac79b4c8fa7e235d2645cef51c2a0cdc7864c899f52321e7e083371c6532166e88dd51bca360c2918ade990334c49f88caa98fb26dcb3d88e092f33c9c6ee89791d491f4679b90171fd241c483d80af0fa131d6020977d073e0582638cde11e663d4c75548e78fb6239a637c30d1ed531b61948309262a196c3379970987b423ca238fe895e72bcc6d89906985b405c82d83351f353086b4d90a5253a054ca9883ad065236c250ec6e70dd60c2223ec0752afe11f428a86e514392fde6b993f119bd269e4d38d6e86f71b9c1bd98dc97c3414c80683371cb92f16b5781cd19d12efe94e8153050e19743388a4d21b20eb25ddc48728112dde3208639005a08c4a4c8098967b5a2cc4790ee964b31145e286c118c12c2e09c868b2c6e0d72580c8fb11ee4eb44794af9a0123e4c19c8e5a95e736c414d866709692ba6c47863322b911d63a587332d4e595423a80e505025f5c89295dc88bf117c6524ae79e6a3b7c3608f2288bf117cb914ae19cd639e43608e7283d707aca434add8d2a1234a38940f0535293e0648a4e95971ae4b7a998303920b3a560cdd920123a848469075023a033cc98437b87f650b4180830306f6099400d4ab5956a30f44b44ab5987a51da558c121022a38ea522c8f911f623dc33c981e8917192c184865b0cda122a521c33301f60cb250cc0a3015231c2505d41104260bf4195447d80ea120c23e80670a2a1b94b3a49179486186c5224911922215e448b499f80ea633ca0e97752ffe50944cf49ff928e24dc300893d0af259aa4c9c1c919d1097e201942d00320dec12f46a5a9621b1a2b8c6770cfa276210bc571042e05b40b98df48ae339d4707817f1e5d04d609a8e7b1c2a05fc79b42c581764b2a09ac6a502ce05b4733401f94162862002c01f000a473a00fc01f026a2aba157d7690c7104d600f8005026a0abc0998992855f007c2848ab0826b007c284801f000a04d4162975125fa108c3b587350cc2488c7178665253a4504a2a8a7b272219d209ac01f0a12007c1629751000a2ad4157876b0cce195c39a866106120a743b7929b13c61d4433283b30a16140494e89b10dde27fc1c18134855f00143b586650ae2007c28589b1000a4bf429d82ae956b06dc162c01f0a12007c00295470ede0f343b58665156238bca1d81a3008203541624ab1803e00143b58ab10a1626c2558c4d5000a1dac33292fd0a76513494e82ae803f007c09680050e6a1dac085866129410e062c4821189da15d20d9c17702e6342200fc005003e1dac330876f04221cd41c081b300825074a80815b070615a43774a7b9472265a514c48109a906ce00291cf003e38bc0d98675042223a21c0c381000a1dac33091cf003e38bc0d982110e6a28a4020929f2ee50e06002876b0cae1d443308665239e007c71781b304221cd426a929d07020104bb941b3803e02f409b8211036528e66589941327d18ae1d683ab051e0cba108c0050422513c00f91cf2bba068c3b586610ede0f34315873500824a7cbe34a2f814e02cc6a04979815e3d4a315c01f2d4e007c315821128b24fdc0d1462b800a007c97e87350ede473c3b58e2f079a108c32b86650cc208440d18041283a18ac9fb850709fa63340168ebd07d6599c9288a7b0c7518ae002876b0cc21cd48e7801f1c5e08440d1941d00821dbc33283cd058b4a740b04211a876007e00f8a390c56084400f800525fa0b14517929525fa23a4afa8f391cd205ccc7b462b803e280a108c005289e007c97e82c5145e517494a96db042257d4734901906723e72311c62b0c4625e2379c6f32f712ab670a8f37031234c2551d355137127964f289d8951b35945dd48ad9e6622b47f24a8b815602b47eb4a71815666ba162c005003e29c400f800525fa14ec1624a1b861a286a538d0a5175929b68488f390b76427a526cae7075528de839845d19c1077e8fa81de942f3bac70583391d95278e0cf92b08d97278c365489b826e226a09ac4d5026922b64568e629423046c08a8d82940310cc2169062918305b40b48d708d8b046c0908dc0898b131449c46a59bf605cc757401f800a473c97e801f253e1a9235fc6bf0dda199433386571182141c24783eb23e61b12460c6650cce195c249912107f61b1613296668d4f0e0c35346bf805a51144e246a78e6a4be2187c661285a1afa00fc0050ed619843b7929b003e0c3c53684fd262a0f42187c01f000a1dac3308735142250748e786650cae4bf4211876f079a0c3c3a985cb09da0544464929d05fa141c86d45cb89aa1624526430f800a1dbc1e6801f0ed6198439a8a11283a199497e830f09da4294464929d08d629a418b8507263a674a187ca11000a1dbc0cf83cd003e1dac3308735283a04ec8e7865707664a6c97e81610022578450b84fd0a0e162437798350bf6508417983170e4a186417484d5061e) (ReplayFast.packedGroup 6 0x14ec9a7893d1286251cace893e84bf43fc4ca862a847f3b8c65b8db718a63a2a028c0750a9213ac004814706f6014411f92550efe00b45dd9753221614b420d972529da1804306423f80a200241bd80833102152403a854b09d605943bf8b170f021454b248aef0d6a543c3a597ad006215c40d084b12c86623c3f2827d23360984300830515f216d41af4083896e14b40d1405180120dec2a4807509d608fc04192550efe1e0401680b722161d2c12f81ab28ca1dcc0828c152e4a199c332805113760ddcafa900b20a20cd47ca4377aece07147a0425f8a92020c11f800906f6152c0a38165032e26eca768304810708fc2a48009028e14ec3bf808328ca24f449c8937128625042c6867b0af21884ab440838a921e043a584eb00ea1dfc8858aef0a2a00241bd8b1704be08fc4dd854b028e05940d087692ca60f8420f988f060a020c01885210c661842041c9bb005a020c22b96670ce622140e38af91ee216d41bb43059bae2e9472c425f847e00241bd80750a92152c275814702ca069c064877f162e1e0428a8aef03461da4176910b0e9614b40828031060a100cb45895b002619cc6bc825e860b1e043a58b17137601d48cd861705ce503c18283a90ff2202a1d4c9112e3a189cc9543059af20a6c127830485cf07ac3fa83a6847f00241bd854900ea13ac2469471289a523c9a783fb047e49543bf87810f4200b4176910b0e960994248966707520b9a11fc00906f612341fd84eb269e51c42a48075047e1e86a26877f0f022bbc3b983cd22161d2c248844b0132599c01683a7282a36c211fc5490a9613ac0d3826501921dfc0d183cd221614b4082966713265a5401896e9047d0dee2a4807509d60dec3d096a509ba00b405d81a3034e14b4082877f0f02145439a83cd1532442c3a595592d165a54c9097668f431524269925508db11b4256877f0ae359240d0965288db068c29699270efd0dee260854900ea13ac1c9808121fe511426a81a7269e0ecc320877f0f021454885873515de068c3b4874b08da0bcc06e852d0ce60decc0382411af2446450295f50ae262cc1b547639d563ccc6b786c51dd118ae3658eab1e6635bc8098cdb2d861e845ca414b896e14b40d5405d9bae292472c400982ca0024315819f03361dbc02e96552d4e5c64a13814b0266035488e930b16b9052eb5397192caa0a0414a828f065e06d42a58549218e052c8928c90829743fc53f405d80120174610876280bb18ac023805d01aa0584275814a80bb18ac0cd8191193200240cf876f02ca322464580af03621f643dc8c9b00ba32b40498a5480bb059464480af03621f643dc8c9b241e15242a584eb04c2286c045987d00ba13742dd8be080bb11649a7805d0c7257d46704a1b991243fc5f089bb0d822b74c12462b801218acba0983723de13acbf98a4c8ec742945df462b80121d8c315928b0ea20a54bad462b8ec60104a13854b0c56286c06a911d02c231d439c8c252a29286e3b1943b0c561d8c2a4800914364fdcab88983096e106c60a4a1b801215242a584eb269e1114c808639143631be651887e943713ac9a78445320218e424b816501825df423e82610956594c018819d042a57d47f58d7518de4172315c7630082152ca2a862b01aa142c88e8161073e122c036462b8ec651540048a1b287618aa637c2ab00fd29fe2ad8be114fe379463790169437509cbad8995051e37848098f6921160cbc50d462b8ec651542758041284e152c004862b033a036c2968ce90ede058412d8341051e01945e2855b187918aea1381a906f218aa3b1c0090ec61ccc94592d50ea2195c32c865d19a612fc65a4cd389d6623c1848514996b00243b187510cb21ccc18480090ec64b5494584eb0a2a100c26a87510d26195c65a8b9d147e0de48b586268ec700243b18cc9932a317c62e83088ec70024669849702ca14643b1818f132a3322648c63918ef57d4c1247638012334c8e781650a7632440ce852d096e31dc2608947127a163c3b14c918d96125c0b285191932332464881b10fb21ee42da8c9a99a70024669876f25fa0de40ce9653173a107a669c0090ab6333e4ca909a85c30bf40e6407f814a01fc90e82e09993336c6f08d6f1992398a63bc6cb092e11642228c81334e269c87786c50eba098463b4cc9a1ae486a660ccb50c4e28fa65ac9bb1fad31de0d88a5d0fb2483c02e8c7705563322659cfe928b6669a52ec1b12dba1f5c11287ab197e4e2c6a54a479c6629246db49c58c1646d2004c009033e066c023831d2c922bbca3287731c5e43fc04c944d19690c762a4877e850f1ccc1d18a5c801300240c98137063a44742758549063e0a1a18ec0090326063c27585490a2a32343bf414d896e30949204009829a04cc88e831f09d61524143819d0efe0f3c004856d0cd2442a004c133223a15246bc846b0a1623f42ee85d90bae381c1098008850f632c3bf414d863a05340a890cd23de5c643348549138a06743bf82872c260f3c7a081c909aa26ec57c860d121e16d4b8e49c58a92612c3bf431d863a01d447e9221096e01d42a484eb0a2a2714a1398af28592716275807511fa32c42a4831d01922c5c3bf941d0dde2bbc3b989c514d226ec6598a470c4e413252eca5d02c10a4e7ae829299671bbc61392f8863b01d42a488fd063a59243bf48fd8a92))) (q (ReplayFast.packedGroup 6 0x21c73e84b50a5a29ca043c0750a96115c079918309fe1374ab8808724d113fe00083ed04ea01f44fd996d324d115e1d3954f01ee0f2cb2989fb001e2e12132c6e90bb2175c31c866b0bb6107c29c89e704ca129c5924265a1fe515413284d481cb03942a4800909e61dfcbea8c4730950dce39a94f881cb0c7439a8a7f001206dc072854909d6152c184837308ae5924bd9934f0f4226ec9f687811616395ca7687fc88af0dcc18e87350612152c2758a7f001206dc07285490ed223f43c08c4727da1d2cb29821708ae13fc25896e689ff224c2e084fe88af14541f084a723ba115c44988b32c71115e5c089cb0ce65b3c025934f08ad0dce18e800901ca06dc53f86bd28ca152c27587350a920c243d093ed06e637ac34080af044e1b04311990f247e2b0c6f946bd8a961cd447e93ed14e626fc5468ae115ce1b0468b44a78b22166c4ab42e78b2216744b7427d91c6266c18240e58a92002413e80e509d61dfc39a830905ce106c89e40e5982a039426e42e7a88a13549a796ce84fb152c2758a7f001206dc2a4877f0f021cd4184910b0f421d2c28a86bd2c921ad462393ed26ea594c54684a72bea19cc8b887f505ce09f497746bd87da1dfc2a584c121fe135494a873527da34343798943127e1af46144a7f801223a242dc0ad10b5297e0cc995e944b33ecbd24a0ba662282a510c22d230d22ce09d88b2943b19fc9e44a1b809e2af24ffc0a72add27b633e955e939304547f949a98cf2620a293c44d0a4d264e0cd91f889eb113427a44678cf6119a4adc6a1268d24461c1918891e302a456348c38b22230a473c69b252d0f9647d88ed0b320f92472cfc11d1606147f448ad96ea2d340b68c649113426c799816d1d552216442816d02f22ce2442cc1d02d62d22405c8f10b1e23ea1f2c8ed11f20f9447247f982e605dc68147e582da05dc68947d18dde507452f47a1996205723b3c14d2ab212ea2f4c9a913d912a601896672ba911b67de8d3b1da90026004846d064a15241ab446d801217a423680b728a111f678e964d1e2d11b600485e90ece11b487f84eb017613749a7976d26ea4e3c25784a90a9204e40b2851508fa57d4c12819b144111b603a854909d611b22f4c0090a92603c2f480090ecf13ac2a4807508da15240048357062e31bc95f942f30e6547496a899518bd17a6028800909d6152403a846d0bd21e842b887668f43014403a854909d64afca179243269e145426a899528fa46846098c5f1392575a3b3c00909d6152403a846d0bd21d9c26e8995005a4edc1af4767801213ac2a4807508da059422c934f0ec615243194763892e4dd4afa865f991e3382319d3af09b517a6275928b25aa1d4426a85150cae1974c4784be88db1dfc8858317332d0d7e36588ac80a34334b8c84d4801301441af8009028e1834664406babea31a2028c051287617a41af800902ca01ac799846d18e101ae004835f00a2051c035899525165a9a035c00900d6051c4ca406b8bd21524275835f00a200240b2928b25aa1d4428a829500d600b432088e68c4f41f4b2690728bd301442758571aafe1452263c7db1e6632bc3eb87ab2116404c7f286c50ae20894263933e8ae33aac9e28d6e8a4337748068f631c1a652a1afc35f08eb15243c0435f80a250ec00487330e960d7c27585490efe11d428583090bd249dc29044758a921dfc275874b0e66145403a85711c5e595423a86b518d515c603a85490efe13ac28a942d2876051c0d380830ed20f34b3a85711af20a0465d8a248ae359d41d397fb07f6599a236c0af01623f421afc05128760024a2a95710a9211b2028c009028e01441af85710c4e3322315d2fd0ed6195c1574627801201441af85710c1b1ccc9f783088ae315243c0854909d61ccc2b892550efe02dc2f48a1d061205342ed9269083e2fea2b8c74b0e661524285927706121764290ce7d1c0e5734aba95aa86bf0144004835f2d4a137426a80bb0346034c296926906121236331866d097d0dee1ba8acb0ecd0d7e028850b136200241af85490f021dac22c8133028e1464b63837b21fe12b48f984970126267410a87d1195a3f24b268fcc86f70024028835f0a165b1c13a84eb03460dde636954e86bf1ccc2858275061101461af805100120ddcb5285490a96051c0de802d013e02dc1bd899510fe28fc60a841b2ea50dee2a484eb028e4b543a885150c82195cc4788890ed626ec2ad8ac086ef0d7c028854909d6002422c934f06ee49540b2802d013e190443f89b712a2238401b8057019e1e8c3cf87bb0f9e4fe40a1811d0aaa40521bbd6c706bf0d7c63d800900a215242758377091a1d4432b876b07520dea246c14702ca265463843a9a5aa1d4428a968b0cae623c25a437b80121524028835f06ee13ac0a3853b141e156c96a87510a2a100c32f801306f60ea45bb893d1286251c549893e87530ecc4ff437b80121524028835f06ee13ac0a38a0f0a2a4b5420180130ea21a4c0b281a706f60f24660437b949a0f4c97388e686ef13ac0b28459091a4a2c9a783fb047e25e43608a2115ba0d021afc00900a201d42a5835f0e6a1dbc97e91cf0ed60f3426a89b1149a50b48a886be86bf002402884eb028e05941af84d509ba125c04f80bb034e0ddc4ca876286ef01d439992d50a2a1bbc59e83750ecd0d7e2a484eb028e) (q (ReplayFast.packedGroup 6 0x287650789510012142447088f30d7a152463d94410522046c56a89b704ca266c36085cc941f15244798ad5001213ac3a6913d0eed23ce00485493266283a444d739110b1f0c3eb994c8d83221484846bd8a92002428c845913961af42848ad50a0e23cc0b28a271112065451c964d0d812226444829091e7002447985490d7a2b54284852b1396313c148929f0f42099444448f39396002435e85090a92141c61e8ad5092a1dac50e8165253e23cc0c78197032a052c2ad4a1d8012141c24a89cb0ed630f494f805091e723cc14846c1a0f241f43608fcc8d7b272c4de854900121af450e81650a9614245d288e0943b002424289cb0a32313c61e829102e604544d685bb293e3f5c84890690fb6089c21987990f92486c28488e08d7b272c4de8549001214644a88a1d02ca141c28488e10226486c5458a270f8a1f243e187b927ae0c1c35e82152b760a4a35ec6bd0f1528760048a0f987a26f42a58509036e23845ef829093971524c998008923f1e4c01488311092247a02ac9c900aa32dc7e68fc9139635024e4cce120fa41cc4e58d7480ab280411380551392046c6418dd119de272e56f80350f6a01ea4e4c79721ea1e2c3d7883f00f62b7c6af40559baa33446b0811b00a926d65f88983a41e1f64ca6491f87ba510c2074885b36a2212444c8e1023630f44798485144e23b461e80af1112116411386c12d0e41e2479d9b511c2046c63d8889110a23b62dd8fd6911316ec8484885844e4cfa43fccab1b3a3ce47718f170226486c11380ab3289202e08a8db7196e3fac7e4921b015210cc3e48a47271248fc1838f47043a453c7bb4633815e045422c95730c66202c6704633815e0454ab9845908f218cc4058c828c67089c0578115243648fc3e184330fae450c66646278c66189c08a880b83621ff63eb87d90f86483cb4480fe8feb137405d81a28d7b17bc21990908c4f37ec50886268c67324c0dd8c968c4f2fc490796ec8377045406881bb01fd15c690d92052d8513fe06889c88393488425b40e5910a2dbc593818516bd005e0e491568013039400b85d90bae0024b488c2a8013005c00083ed01ca002427f8c4f04ea5a92280c00107da515413a84d489ff31745b985b518c5132e4dd8c2720a5131e2a586f288fb132c99f41b383662ab222bc56f09050dfe51f89bb06ef3294793405185ce202a026cad5072614ec28c8051009a55fca2a9571092e4dd422c929508fa0fc41bb88ad293e57d493a4377936626e484f907d1d624274b268555143a26d212cc8ed0b3a257a0d9c1b331cd016e6f28ba51ccd013627592d525160134c47860d0a29005e00b812d001248a400481b706ee09642a4801700b614ac072856f08ae0dfc96a8483932a22244c34457802e14ac2b7825901ca0024507812d0e664fb21bbc05b01ca002461e887f036e115a12cc549002e016c072800906ee313c24184c704b20dfa263c76115aa122e51c89388907039463744578b6a0a421f8c0db27210dde096948f27d9016e2a4801715aa04b4004805b06bf135426e80bb091a4fb202dc54901ca005c56a812d00b60304abf94550062097c3408237218d097e24b84590a324a549ba95f50c4d016e22c80e5002e152456a804d0a5600241bb9441269e1a0402894bf138e57d49ba825e809b4a2c26a84ff09b9005e0048017009a53a4184404d80120394026805b06be06dc09a898686bf005c399830880b7005c026850b0915005e026805b002e00240db80e5130e0d7c86689bb1e4e39740b9908e86bf2654300908a802f016c0268009036e152407292d509d61d4428a86570d26100cc478013002e00640368c7b06be21fc14888e1137a66d42e080cd314a3f5c113909086bf190431c823130dd016eb8c84eb269e152c2a480e5001206dc026835f06fe0a4447089bd26ea2e94afa805b02e205741bc905c86ff1904319863886bf13ac9a7854b0a92039400481b7009a4a2c1af815d06f2260c320942f2f6600b411892a5185a4d54b2c435f81ca00240db928b00b61904a17823106822b743b0867509a2131c2e08a3280b70fc402d404d80121524072845706be013426a90cd132a317c184404dae320d7c2a4850b0a02002407281b706fe53848c5815d2a624c944d080d500360e7ca648c191362011c026868126aa2a8c7128fea86ff0d7c2a481330a16002407281b706fe134c2b884830d7a1bce15796af23411af624b85190be64dd4afa8c691cd23ce4758949f0c47587c6ba4571a39e142c29d891f0d1a04d44058b0086ff152400480e508ae06dca2a862286bf152400480e508ae06dc1af97190a9213ac0728009036e115c1af934f0d021af42a5857102ba0dfc6ad805a86ff0dfc87f80bb095e4b2c8cf97792ec6447c8ea405b91e6016cc12435f89aa55c426e90cd01760d7a35ec4eb0012039435e983b262e435235ec54909d64d3c340800901ca115c99285708d0318e432094450c6708c48d0457189d615c40db84eb269e11644e395f526ea188e87f835f932a0d7a12fc1b70c66097a27fc75101765ad222bc73306124b540db84eb0a964a2c26a84dd0a2a433401680bb080619048c593752bea64f4c124265852226dc0b68c3c81cb039433491ef01ca19842a4877f0ee6039403a85490f02017c3bf8009036e17642eb86390cc219a499288e904ca) (ReplayFast.packedGroup 6 0x1ccc2c1874f283a1bbcc0881610cce1acc358804709aa293c1d383d3099501962c483ab0ad60544ac7987280b3002428385090b0e0a441d583ad263a1a0202ac549001264cc02c80550a960194b53834f00b223a2032c0090a0e152c275801700aa55cc02c85490a12161c244828103760d04147806500c6431c37980970c8250bc33a823e869f1afc33a4313934a22e2187d65918c908fe3ed8c99042a08c42688a33099e4cfa0ddcad526ae1d8435f8a7a80ab152400b81bb00120154284823f0a92016456a84eb11d222b447542918a0e152c2758587084a0d044e88695149e19b40258447143e022211fc519026a326411f42818c721a34157405589d601642a4801700aa0a0426e84d530fa3052140c0090d02141c2a585770b0e160434682af052204d430c853b128a26644cb86790b1a55a202ac549002e152c004805915aa0d7c1b986810a0e152c28484590b021a3402a84d3098d08fe18784cd069d016600b80090a92142402c9573047e61e4283854b09d6161c24482af0682019403186f3034a068cb2996a3083212a41d5423f802e00242a48059020a2b542a584eb2ae6142411f96a7096e122a11fc5070b0e11dc1a083eb051e01941408063178a12a467483010755052e4af895d062624c202cc1650012152428480590a96052c6ce8ba51c29052e00480590a92005c0a581bb847a5b6a0a5c5090a0e152c11f814b0fea02bc0dd414b8a1211640a541bb9932059428c814b03620c3c3eb87c30ae2117472a8ba51ba1016600b80090a92142456a85070c6601647718e7b1e3a367477a8cab1e2e033c08e82250156109ca3a4059802e152409680090a0e18cc56a81650a1208fc02c81bb2e4e148411b970f137625e20ddc549002e04b400485070c6618ac11f8059020a2b5429581650a12069c1bd84d501925abc01881bb046e11f202cc0af002e0024284812d0a0e18cc0828ad50a56161c02c865b135a0d0404489d123d617346d8465b8a0e1a0423f953523e508fe2848165047e3a2c6db90bb1ea518cea17940106460c5c2fd865b2a2901660b2845900b108fe22c823e8c4f27accc68c568a4331ec0b285211376024c5798cea88fb1b14365852108fa01621bdc48d06f61bba1a1c3dd084e103a16fc90f0686250202cc6c51966016416f82db14b901660d8933f0fb2483c31384271abe016466646279d3a5b0c66845cdb06a5a520ddc2251efd01663eb87d90f56483c02c414b9932059428c81bb1dc632ac055814a837717347198cb71d1602a40dd45cd815e189c2e681b08c4f02bc6c18dfb1926260cb6145cd8fae1f0c90d80ff0ffa034463c45719906486c649434f98f60c3c0a581b10fae1f643e1920f069e360c3fe8c82869f486c6fd95b119250c3e63d8e5d1e4e06ec7524291a342134cb5742659166224cb1c817319e1083e020807283c3111492f414b9b3a32ac73d85711c2901cea74941d02b605641be97d280ab1afcb2c8f371bca337c4da8eae802f052cb638009072615240a589cb0b9a005c31381e10e9e1ccc26a9375092e137405d809f005a059428384eb0a1255cc28c820f15aa01ccb7a805513923b0414d89e4841f00241c985490296272c2e680170c4e07843a785830e66135424b84dd0176027c0b285070a1255cc28c87f503520de4148805504c9078628384d526ea125c26e80bb013e05942a585092ae613042bb853b0a32078402a852d18ed07860f08f38802f17340b280090a0e152c27589cb0a92052c28495730a32116494a86bd09b6511404f820f002e09941878c931cd238cc72a8b23069e01cc710430faae618ca02dc55b00b5005e56a860f0c2a198c00b830e841f052c00485491396152c2e692950d7a43fca22858108fe11640b284eb0a1255cc360880b020a067465881610ede004410782cb0d765ab42ad8c649017142463b46bd88b20594ab993750ec611640b285092ae61b040cd8c768c6718cc40545cd8012272c2a4814b2ae613042e684dd09aa027c05d849726ea189c35e858311c221fa475d4a128721bba470c8e1264a4d52470d5f5327921fe00485070a9614243e8c9b90a32272429698248d7b4dd42bb95f51e7235d484f817711ea23ac47c88e711ed189e28384eb0be617e4313865b3069189e26a937509ba00b427585f30bf21a3c32d92ef0ddd173600484eb0b021e8400485770a92052cab98509139613ac22c92950b0e160435e854b0b9a2b5431386bf915a4fb2313d29508b214ec36098070c1e0f9433186bf061d17360a580090a9255cc28489cb08b2141c2e686cb0a3219d431346c1abea271a313c62704c91af69ba95f50f42271a2e6d0ff095a097a148c4ab3021099643f8e148297152400486bd0a0e142413287d115aa04144e588e10522063c0cb8195029650ec4db80cf0ede30f40b2895114e226ec2ad85532fa6549c9f297492d2a5fd2148cc3d020a13ac2e696a7096e0a4465880411436058475e85832fa60bf41d5429191c20a444db8c7d019e459c4dd8d688b9b0a4461e81650a3231ec2e6819b147201522e6cc7b12a22384148811b136e17342dd86c08fa309940b280090a12152c2a489cb11c22e944de42658012142427586bd141e30f447996a7189e0994a7487d084cb238414889b704ca31f40679167133635a2479c00911e62874c058a7d29f1)))) (q (q (ReplayFast.packedGroup 6 0x4efc00385490f02473c004805b113601341c98065096e42d429681b300a229120a5c0b9270a3c3c1748285051606ec158405b800e0134004952300b60724cdf80b90126023c1778f0f05d24524116827902c2052c14085070b1213d4a9390ed05c20eaa0a5c04d000e0024a91805b0392024c174808f229266fc05c82ef0476052c0b081eb045a468485a8589132a57d484e4161888a274202dc0092a46001c0b2804d00b602e404981a12bd628849c282e9047646842a481eb0f0231dc2848280829702e4159405b8012548c003804d01066724235837900b6473c2a582e307a5016e3be87690e6a1d9a003c54b0012001c02d89892c164a9c1f5405b800e0024a9185490f0201341c9805b319e01943b79355148a596494f829080cb0de488d876b07a9016e00380092a4615243c0839300b61dbc9aa8a45258223ea02dc0070012548c2a4878109d6013402d882908ae31cc2a487810a12162439b94f903660c4a02dc0070012548c2a487810a96013428c929f00b602fc1449543318666ec65e801304764a6cc3d841f061e28e4157405ba53e636c3b582810a961524284830f0366016a003c0092a46152c27580650172001c56797113146026617183b1262a0eb2003c0090a960194b838233042a02e48f88cbd050a582ca9185490f0213ac026814b1052001c3b781a5058214b414582e30c2a06ec35d9708800f02e415d81a105d20264a4380130096100c2ba80070b12336c8458f3320de2ac442d414bac1602e404482c105122744171844b0131022605c82bb05d266ec1fc809880cb0024a9185490f0213ac026808900ca1dbc9108a391962052a032c04d0a921e040049523011205841bf8009011211ac141819d06f201342a4878102c205942a584eb0a12141c032931b23be31da0b0d8cf2a4613ac94f81b5035232c408283ad02c20fe622589d0836b152c1bc83f881130024a9185490f02152c27581a7011206d498a83ad05c60f4cc1c85ca836b0024a9181a709d606d2044c5490f02152c026800907f21ce41ba83c9061266ec04443f9875a0a2417198db0ed60f4a0dac1b518460eaa1f5d17b07cb0b8c160437b93124c941af43778d6e66eca26435f86e60992187d3ed0d7e0c3a1a7cc730a92152c24b85090a0e1624540954d23be4d5432b85f30fa10ace2a68b36852331cc3b79355134a3c9c4c3853b0aee14246ee985f060e0f92140d94706ee16cc2e08f3680d719e43c8404d801250dc8ed8445009a1a440359649041f0c74945406b8e6601ac064c2b3057a19ca026c20f001250dc064804d07260a44a5f94372c921df48ed844509820b5c29d8d5b0502152494f91df252a2a8c4d986c922fe25121a0c54d16590a0620d86b1097d083e00494370192013414896c70351032600491db286e1114107877d01920ba443283ac841f5b1c0049437018e28848d0804d092e476c28c8281041e15248ef82afa52a06cc94f89b9264a39a479c86231d610a06b638009286e031c51091a1009a476c1408291895a594a140c0090a92477c94a816508b2068cc678762847f5e843fc8e6102de35b2107c2bb245a12bcb2f9512820319e4a5b8954809b00248ed94370a5614b402687330dde5284a1c852b0e661bbc222852d02021a442c2989505d209e41d283a32c9e5b1c97c81a6820301cc035c2e9074603241e9404d801204b48f282330a5a54fcb5c91db08b250dc08096490efa5b1c107823f00d6152402690c728821b0211fc009286e59243be812d0a5a5ae48ed84790a92097a107d6c7001250dc08096490efa04b48f282330a5a54fcb5c91db088a125c22c80c702ca6254174828b04f20a240dd964f041e32045fb85b5134d083e00491db286e1114296989505d20a241458165025a4794119953f2d72125c22c84790bee197c2a495f4837731a459b85f52be90406296800923b650dc222807305d203241ec8009286e476c222852d00e60ba4064852b0342123461183d281931cd48e78769056101ce15d90ee80d70c242a4929500d5005e0c18d248013002400b8549326501564608b4a802f002400b805518561424ab980012d8e01cc6338b7315ee10cc590800d14224cfc0b98c6280e7005c02a8c2b00125b1cab980010a0e1984334851932da1424a5584591796319c5b98aff187602bc57b8a010236247a02ac009002e141c32c85d90a920aba00bc009002e01543a699c080ab002402a8137002e152427585070a120324a1d81bd036e06ec0168a7d031e190429c8cb1283a01cc30380650b061d3cc2b40c98012142428384eb0a92015409b80172d8e50ec0de81b7005a29f460a81650c56190437780730192160c3a785fb306a01249bf992100b604142e640c98682162498e918f075501ce53e86ef2d8e141c2c38487084a1a348638673306a277202cc4290201015600485493266002400b854900aa016428380c909d655cc28c820f02ca01ca064d3f72eb600b414a828f0bf61902039ccb10a0e010422c8581284e0584c668dad0196036c5918c4d16ea30bc05795c1022a10bc3e287c910621e641fc82152d9501660048055002e152428484eb0a0e06ec02c87a1196201cc2c1858115020eb402392fd09aa0984064944107aa11ea0ddce07280a18e48e1868f23a9016600480170a0e1524315854b09d60154658805900ca) (q (ReplayFast.packedGroup 6 0x108425b42058c6a0814b3e45bd840e18d430845718de21c522b5c0090e4d159609594a284131acc1048616867f0bd419f4527a7965dec4f644f58d1a13d2290c58325e91396272917489eb1004baf44e58766549a268d0391c8e147482144cf949a1d52265d9bf0ee1131e3bf8a3a89671c3c17c921489630e8c9cd44a98b0e1fb2253c4010c6d12468f188d112a9122e374848a80d34a7c9fb8069008a08421c8c6ed0721122e37595772fed12264ca8fe4890f0aac1568f72810b455c04244838b12333a1a5c5830695080e10182ca88fb10848ae9864875339bc0bf8e0282fb05f41d48f08862b0f94738818b1bd10c4e18985b1062911ee98f93d0884b09ac212447780020fb4af64391a6120e4223ac6eb0dd257f21aad32906aa1372235c6eb32a60cc222fc02b09b5058e993816317a5115e2eb941c87d70fac22b445b901a0934abe4425899a10921f5ccc707d5115e6638f2c884b02cc112923082fb0ea40be4315862a3f8220fcc1f0026213220ccfb71aa20aa47c14403890226b4a4a43f987f205acc9243f99d2e05d468a43a9875232846fb81791be10fae79b85b71e4d0f960bf81851c090f5e09596aa875305ac0b38e4c84bf05a412f437f993e5464b34437b806a2cba1bbcd8119d90dce6ab8e4d02de3c221afc625259d0d3e18596cc86830304b899305286105f673b817d1c210c567ed85bf1dbd0c4e7f08fd90b723b72187c123267d0c269fa806685c335f49da82e11db10c16224844f09a90b862de8eda85bf03049fb42c18146613215dc6732cea641215ac209059d0ace37e94b50e2d083e34e90e30ac907ae10781ea8563623ca5542af82a642a20e4c69d117906d60e481b484f3500c26e41bb837609e2004c35300110a464228944850724bc4808399128907ae14181eb0b7216ec83f42839e523cbc2db8f20841f0a0c1074287849e006a0f5d0870b86424a0e4c1eb03910a061138798841f0a0490b8f2a837706ec10742838b6216d42d98f1e850316fc2e0908084fb4e1495d42799e6642542dc909a84bf028c774420f9e6e16fc84b41eb8b6216d477d41c99dfe16fc81b41bb8b6216d479641b5a06a3bf42dc903a82c3018c674414d9fa63e4c153904e82970004230845b1565026646c880911b6220c0ea90bd316e0c52044ce5b02e2413a043c0010866109c61c40838c3a489a032d1e32855016e6b681691d5101361e6876e809306a41bc81a280130d4401840078012001c2ec85d7000265541f680492a4615248ef804d00b601943a6864b1052020c5b8845f2981020e2eb85d92bea56ac62d406580be0ba4caa86eb27de467428483a72f7a0cba02dc66109c9013600083ed0efe61545c88a668093001c00083ed0bae19642ec8009018e57dca1b96c70092473cb24804d00be63943a682e90bc62bbcc678087137256f45b8404d801250dc0248475239d012600491db000e655410795f700020fb43be8c6717220d045334007809a001c02d80490296016c02490cd0012548c003854b09d61524399804d0e961dfc29386b52c92442c184991511fa311c40197ad080601941b98e4906be09f2032caef01063c3c142917080930024a9180070b0e20a43a6804d0e661524275874f0a0e012402d93750a124b3449994b30b06152c24b8065011202e415a970701260244b2191f1042a2a2404c815b2452032c64c87990f161ef441f80eb1909019602d8009000e1ccc2a484eb0e9e141c0249375259a161c414874d0b061424a91804d05d20e8c032815d013101962a48009000e0ba41d1805b0e6613ac3a7850700924dd43a692cd0b0e20a42c185092a460134032808f050e0262032d1cf00c9052e94584eb0c1a0ea204cc5492bea271c51b893281131ae40a684b70ece12ec20d82e311de0e9c1ba93f280cb0f4c0e4405d857a0f5a02dc00900b6019404482e900ba219457797d4811302640048089000e1ccc032830900b613ac8858803074a0e8c14194871ea10176032800905d20174bf24099800e016c0328af500120224399830909d6442ca91854b0a92013411d96cf23be2c2ca328375013221ec3e597d52c0a50740b2819d2aaa26ec1828af90b6a285a04cc00709d6019488580090a92477ca3283750d5e016c39983091006022402e83a505625b44bd1405d8112002402d80070e6601941849523137613ac8858375009a146417483a715de0c1c1b9837b11c60172044c0070e660194184805b09d6442c40182f30012548c2a58549009a0fec3488377269e267cc8a87732e2a12441d983750112112cb3383a705c60f440d180f90a5a601cafa82de80cb0024a91805b0a9201343bf828080b7001c2a584eb0a921ccc02680092a461d3c2c3874d0a12141c2c1882900924b3402d929b0ede442c78782e9074a472c35392fd137657d48468cd51e4a3d2c7518ddb094e02a4c7a405b800e161c2c1874d009a26ec2ad908e809308ecb8a85fb0dde0a0c02440078012152c0b084eb00b6001c04c96f6800f001c004854b02c20a149ba80b900ca15243c0805b009a06d425884b302960ad41f241b5a16a15243c08009113606d4b118482836b15243c0850704be16220b0c065000e15243c0800900b6226c02684b70836477c53680090a9212dc20d91df26aa26e494a828110520d3a032c0070a921e048e7800900b6) (ReplayFast.packedGroup 6 0x1c6c8ed89950c3700042eb8c431716316c55b85e108ba2532280c001084e10bc61844618ada2652184c95901ae23ec26081ff0a9200041f686610bae1764280846104ea134c48b805f0eea24fc4a083091202251c55a86830c361a8c38249038a9200143be446181ae23ec2ec89590e36240c00085d72ae224dc49f894108c2186c55d495983fe19643a88917920626540ff813e920707fc2ec85db01ae1524210800116d630d401e842712061c7c38d8be318b608a4090933f02ca4cd458d817318b123ee0ff800107da175c2ec864b11f6256403a895f029657a448b95aa92bf558c8e994ec92b323ec0ff95cc920707fc62e48fb83fe035c38d8c5d16e6170462541ff81ae14240ff48f790264cfa0ffc1ff01ae1524002999883ff07fc39286190dd6175c2ee88f72b52646449f805f220e251247bc1ff11c31bac19788c1b2c6246a45cd7910b11204e08d88129167032c085481382422baa192c3250bae1764af94425ab322dca192c7110dd21bac6d68aff17d6658cc8942698cd6196414d800107da175c45941ff8bb2176c06b854908421c8438f832300020fb42eb99a3333a2e444b841b181ae0516390871f1855035e0ff872901ae07640a289590dd600bc47041458dc611d40ec81ff0e52507c06b839333961c9c330866b0cb217642bb874d2bb213044ac95f72ae608c414d82cf128a24044a0890f0d36183206bc6e308ea07fc394866b0dd619640a2838f01ae2564afb9573046208dc14e826903fe1bac3948959046e06c206bc1ff0e5257dc47b866b0dd605140ec81ff11721ca42eb86590bba57fc06b829d12f264641958813064a2d9c5aa842516a50c9647b922b1652553c19240d7828a57fc0ff866b0dd60e3c39485d70bba035cc8c81b18656400206bc1ff028a24c40ec88b90e5219ac32c82992b520c1c06b88c103622d541128b52836356a491580f300fa257c12f81690072670c24b81b10546656c3eb99610f562e845c18ba29183086c10c8bb281af24c447b81ff11721c4406b915316a9035e47b922b01ae0c944f3803f309e257a0a2c1d903fe1ca439388b9000219ac2eb86590bb2507c3a695d912b257dcab9821504f202ac14d8459076203ccb439269028a30dc61985b916c50c9658a85c3163107fe37184750bb217740ec83252a92672cb3b89972bc600041f686610cd6175cb78864503fe666c52982cf127e243c4a099b72b9d07fe2ec85dd2a921984335927b2bee0b3c5d785d9121e07fc4a043258dc60c9423a47a7969e664ccc389d8864b265c0ec95e30bae266419286450f4e1c74ccd8a53130e1c74af185d70bb224fc4a089010c36099c5c747a783b2265ccd195e30e4657dc4cc832504d219643a986450cd61bac4814325933204c419288c10e9a4aec4c1426980022ffc59988fb15522dfc5db8b99086209a43d349998dd21bac240881900be31fa471c6450002175c4714997932e0764af1800107da175cac9871d332624fa4cbd5930e3a0764af180010bae577cad18b890b862e1a191c00107da1ba437185d7046a0c8c6d049878002175c5548b7f1ab23032055c03d16a602ac54e49838cd61964ab38ad092f358ac54e495f958a2b4c2e18ad692a300041f686590bba08d4b8649338cd61bac32c833105324002498c03d16ce02cc5a9491f95ca1bac196891a92070e3c14148fd8c8a00041f686690cb2123c2eb998116fe253448e81d5120523ee5ac812317fd23e61e288e89027204ccb9821f16f522e645c8abf16d123de000842f08623102245c48b0b1123d63c988f3906236fa475cc59188616ec5b548e3969e2d6454e8eb716e1238611b88d186564472460c723047a434245ed56d0e4522e6092812316a9204ecb98bb28577204c15d48b3972265944ec48ad915a2d5408b8b02915b04540908b0c91371b9c070985689c7426414b90a722d207d213fc27f09c6453a44bc02d005e56d2449c007000921fe06182d28d9746b440141f9af8245cc0fc4535883614d232dc6cb0cb521ee37e94df0e31216eb1a8631183521361bc83a69017142480948038802144a3fece471fea0ce47c347f993ee2d4a3fac49f27891fb638f8a0c8fa308a44d547a1817e03a4bc7451589d614523c8c71725211af627586bc8d970a9c36546bb9f023eac1548d4c8c2b40ac35d86148ee30f8487647679f8a170c7e147638e7260623b0cf090b6e3c1a3a7c0a70e9712749e24717aa9e057a36ec5b71db5184630886dd210610cc8324611886a1842379d15124c2123a308c42f086e41aa16ac2d50c211b76218843920cd1b2e1558d348cdb017c33646c9849e49aa362c44f10f6592485a819d0ce91b062c693528d7f13ac52b85308d7b553c28485328d7716e42db8ef88d4f54ecc694681ac6a454460d467582be1e02336c2510d26426485386728cbf13b4288465baa8234e2074c0bf01d25252239c51108e6144a31ed54f025e18f40d54641805a370a31bd4032aba06f231ad4dd046e1a3444b463387a6416a315c583099d188e26a902e81331bec04c4615a05e170c77f4065877a0194509460d85b204022fdc6f52be117de37e86f1154117d620090c7051e267203fc2a900fd083e270820e8be701b4c60806e8bc7004427a45278c42149a2e6c153231e54a2168c6b305a10ad612483bd0db9095612a82b48b97))) (q (q (ReplayFast.packedGroup 6 0x2d2c01e8813044211ea280c05f3335122e5c7826d84da2aea192c0c723e10c8ea789398861300342eb85d913c90ade3358659053200041f685d70f4d052e37585d70bba052c0fb4293801a1e02134c00d2ba507fe191826882972544196414588ee003400083ed0bae1764cc094c11819020e0e7800d0bae17644a08945127e020c4a14109801a19acab395d12209035e00685d70bb218e4615400d801a035cb63810881af035c00691fd021104fe0ff8c08821304fc0069523027e052c08486590eae00340a2871b00020fb433486e90cd619642ee943b1ede0a742b6970d132a1a8a0a2c13f028a003409b872532ba06f20a5c13f001a548c084813f001a051433586eb0bae19642ee943b036e3dbc14e81f3065623f4284814a828b003445f8144827f04fc06bc0d70e5104fe3718475027e22f20ffc0010bae07fa09fc00d0e3a042400083ed0cd219ac37585d70cb2514445f81b7016e02f4999829d12a2294c4c3813f0006160c612855b03ff318455c8eb71719052e084800d0cd61bac52f8389126504fe3be85892f220a0a084c00d02125b1c09f4109827e003406b81ff0e4a50ec23b8293001a50ec23b85d90bb6152421086610cd21ba433592552a463dbc05b856d2b36309416789130212052c4a789bb33590a4e3a6827f891606da0ffc0d7027e1c7c191800d2876548c134413f801a04fc06280d728a21ca20b0c66b0bae196414d997513b104fe006813f02c222fc3944161abee04fe00686e301ae1ca4391832308ea19ac37586590e9a60a40db877d053611dc45c83ac82132f0c5d482a915b1035e00680878bae176431b407d80022dfc2f08c0c801b04fc06b8659001a1d5c4818086801b035c284807d001a04fccf7891e810f0034cea807d81ae01f4af1871f0e4200041f685d72b4901f600685d70bba04fc375807d06624ea432c80d70e3e04e400083ed0cd2021c596848e810f003406b81390e3e2cb406b800d02721c7c2f58c2514b101f600680d702724aea006c13f01ae00041f686610cd61bac2ec85db03fe0584325827501820c24006832d065604cc13f854901e6108403e803104560b3c04387f933562462043c1ff00020fb40b0864b04ea030406b813f0dd60c24006832d02660cac13f8031042a03cc03e85492ac204242ec85db0842021c01e933f2a8e22b213fc00107da192c13a80c1036308dc018400d861200041f681ff02c209d422c80d70cc219a437185d70bb217742ed83250e360a4c0d882b703ee09fcaa78549001a22b4b43842117b62c4c19c8ba0856f058400083ed03fe09d40d880d70266192c060813f0cb219ac3718299056d0c9609f830903fe00041f681610c9609d406080d70cb219ac37187252b520a64afc8133056d0c260ff800107da058432582750182002406b813903fe00041f681610c9609d4060813f0cb219ac371956705320adc0d8c07502c304fc06b86eb0362584406b850903fe0584240813f0cd6196414e80d706121c6c2ee85d703ee238c00083ed03620a4c05584590bb2176c57288132c6a5a1c210958518710c2609f81b10cd619640ff816109020a7406b85d70bba1c94c8c85090dd60cac32c866b053a2b9436f89c2836304fc335865903fe0584240829d01ae1c7c390832482c307fc22c813f01ae00041f686eb0bae17642ee85db126211dc2849635084214040d8832d0b8e1c6c149830915ca07dc0b080cb15c6629444345c7827e1bac06b850903620cb4afc85d70bb257cc39243098e2256145f48a8516e107fe09f80d70dd607fc38f85c7061220a419543098c3601d409f85d70bba17cc06b854f0c3601d409f81ff0e361a8c09f86590eae0c22351c66b0cb20a6400083ed0bae30145e18c5b1716653c71f45c781ae07fc38d85d90bb6152421080870a9e186c03a813f0e3e1c4400083ed0dd619642ee89310b8e0c1c19580f30d4660fcb868b93005a01bc382814b129e57a42e099ac8d4748dc0f4959e8b8f186c03a813f0bae17742e385f383ee07d444b92368b8f035c0ff871b027e196430d87570cd6175c14c95cd0be6294c0a589870d461a0c2e346a381ae07fc30d8075027e1c7c35145f38be601d2414c66b0bae19642ee84dd2ae200b4ca8470596d62a145f1461b81ae07fc284871f027e1bac196861b0bae177438281f72ae648da382c0d703fe1c7c09f86eb0a120cb4afc461b81ae142406b81ff0e3600041f68931027e1c7c37585d70bba0cb414996350a9e1c140fb81f5246e00b49fb86eb065a00041f689732c62186cb53800f021223dcb00410982ca04244fd470581ae07fc38d871f027e1bac1968ae50c372474ac284cd189107fe382813f03fe186c39295e30cb21d4c62e82692ac6474c4ca470583fe142406b46a3a3a604cc37588d08c37035c09f86590ea607fc390850902661bac2eb85d90c7608dc1958c5d0613560c4ca41ff83fe1c941848659027e19acab8861a8d07099c1358a9e8c370a74192c95104d10c260ff81b10e4907fe06b8721064904fe06b800107da198433486590bb2176c2a4842103fe0c2409f864b04ea54bc1449655097e136a09fc5d90bb6035c2a48421061265540ff80010cd220a44ac871f0e36476c043861b027e1a0c02f877505d25f2453a8c4515722f9c6308b6d2d323142341c0d703fe0c244ac99551052) (ReplayFast.packedGroup 6 0x106c980920b096e197401583bc8dd31c0c9bd460d8d421832371d26b0a05012e02583308daf5a9caf5829c80bf017c84c46bd89d614c2355d7af04d91a8e05d92a48d37174412491108003000444d41f9800207e231ac0010c691a0e000876281d30004074467380021e822b2c0010ac9100e000840287af00041eb466b80023dd2334c0012fb90d0600083408577000415d466180026142064c00101911966000978e8c970004c0e46458002528a31bc001182d187600098108573000415c461b800251ba2f9c001116d17ae00098348bbb0004b5545db8002584a0e5c0010395176600093d484ef000413b45d78002442a078c00101e1171e00097d28b7b00049f6459f8002467a2bec0012d5915b6000949c8a4b0004b9e450380024c52280c0012ce913fe000964e857f000415f44dd80024552245c0012cc911ee000941c8633000418c44778002552a23ac0012a2911ae00094a088c30004a4f44538002512a212c00127750fe6000943087cb000448843bd800249e21d4c00111910dee000850286ef00048a04359800245e2198c0010ce50cae00086ee864719e4bd3431580021ce492d8b5102bd0c4e9a8885a8613434c49c42b7921a4d3449642b58d9a61b2149c18b1c010a3600087351c7109fe1e189f484eb49b40f7871d066509b6009801908a606e2134c94304cf62ec4974255879a51944a042218d3a1d944aa420f8d7a4962098c00102624b7437741ff86ee5e6a0fac69b30b907ce0f98d2902ee05cc68041f39ad63caa036c06f2f1600b40364085875205b40b98dee810705f40418315194237c2036d6a700da01bc1658011010906060bc8314802f005c0c0818502f206346854181802e0fe473b81811a59005e0f981f5002e39c20fac16d02ee343a0f9c3f91e11077e8c79749075507660008569196105861db893482970a34bc54145877a24ba09fc5a1041d042635582b480cb1aac03240d78a760c4a055c0132a21021e457974e810705b41f2407d81420dea03ac6b304a901ce35985bc80d315f48bb91c10d9a110436b982d0abd017e3318a6880ab0becc9b403d8cf60d62006c59f0a49001e21596d8800301cc0008055001a196401e8757000e280a01ec055007a19a43748460807b01cc02a856d18b601a40009523052600042eb85dd00be3dbca1d81f30105000600680012bb600040398b9f16e500060069575000216d42b68c60800301cc02a800d00020fb45b5803d00ea04cc2b68c5b086601f422c864b04ea2abc06095630a3200c45a28215010e2c6c08a92a909fd021e28c8055000265b44f38c59186a00fcb26849f15b101f602a807300ea04cc2b68c5b16d601f48ed808700aa01f42b68c5b010602ac01684dc8157015403a85d70cb217742ed81f503e603cc19494b8810f00f402a800107da030416f95792d4e5c4c0188b45092e2b641308215112e07a40b493c5060e653c0ef8b8a8107015400083ed329e058203ec05511d501ce371805508e901a662e805580d20154b04807d00d2015400686610cd21bac04180ab00be654c0a5850106561af43df82e90efe3c54039877280fb01a402a9609027e01f43a6999080fb0a4ccc8406980aa0424402806900be042406b83230cb21d4c043800d0cc21bac2eb85dd1ede06dc3bf81f305da051499593a5065601f206bc055021201a43a6880501ad021e043810980d2020c3a6805f0296206409f856d00020fb432c85dd02125c3401695b88297576409fc50900a901a602a80ab100a02ac034847704fd04263358659053a175c15b8a53027e261c34189d90002589c2dc999481570a4c041c05516e6142463185b918a901a602a96030155015602a80692a460762034c0550bae020c034805f021208840a58a53130e1a0c375805f03fd042602f800d0dd6175c2ee80bd28a20cb40fb8ae5010e57145e38c0d171e099c0844069810619ac2eb865900d20a742b6814b14a6261c34186eb03ff052c198810880d30034034856d0f0230aa041c0550106017c3a68269044207fc00083ed0cb217747b7970d11c109a63a6805f1032035a041c08300a9088604380548107021c149826880ab015411095f70b8e020c02f995308d609b4572807d801a175c2ec8925124e24a447f807d0c3a122a136c05f08d619643a987ed03b1020e11085c700aa57dc2bb800d0dd6175c2ec808333de0cb45728645124a249c49488ff125601f430e826d244d020e02a85c70aee0034375823903b256ec0418330844301542eb85dd2752171cafb86eb0662003400083ed0bb20c24b7c8819331210945728925124e24a430e8220884b19ac375838f001a08e4add90012bfd0c2602f80ab80d200343c0842480ab19ac2eb86590ada171c02a829d0156052c15b8a53130e1a0c1848683171e2bf455d93a7043e046c9ff95ee8213175c4ec800d0bb223fc48589090c3a4e9a02ac56d0b8e01540a5805f052611ea02ac56d00aa1bac2e3832d056e2b9433586590532003440c95c518c216ec62440558b8e15b423d800d00aa3c6c0a540558b8e15b4006866b0dd6196414c82b70662595401e81092aea303457e8b4b00aa4e9cc7a4109808204222e3c47b0e9a0a4a034c0c100d115b600695b688f711ec1344069890201a42c4447b801a4f8411b86eb2baa66144604221981a2dc45f48b8f15fa)) (q (ReplayFast.packedGroup 6 0x3a2c02b8fdf026e23ec719806f029200c404f858b0b260dfa0a4c8fb1c660da474580571fbe04dc037816500621824b63809f196e3f5c24e93c502921ebc7f287c7243623fa1b4c0571fbe0da47eb84291b6e14242d98fe4885306446a083691fae12740c98fc100ae3f7c09b88fb1c6601bc0b28113019a00c43048cb72d621ebc3dd83371f525b84320436980ae3f7c09b806f2411015e47d8e3302ca14742148e8b032235041b4812f1b6e486c2db87c50f923f5c90787b100ae22dc65b405782ca00d405096b1092e4fac22c8056885323ec719851d02ca16dc7eb88fb1c66034459f87c50f72201441c8db686d301bc2db92091fad036677185b91fbd01be0378fdf1ede3b8c2dc8fe880df00bc01681bd1dc603647458fe900de38cc2f888af0a1236dc09081650b763f5cb788cb71192450a037c0d91d1601bc06d940681b30364214836907ba1204457442986d211642f88165196e3dbc771812117e2483c3ec914286d301bc2f8802d02ca10a46a08f6f1dc610fc26b9571092e32dcb588fe90f5a16d42dc8fe51fbe14241b4443f827608547eb843f1dc6028c09091c5294d10fe21b842f086a3fac7e48fdf15d2623c294850725aa15bc2444429805e00b421481bd1dc510a603784d907bb0f747eb4369a67a36da160c03727cd01be03780d99ede3b8a037c2150be23f341608e8b00de32dc45780a91fd203647f582371e8e10a405481210f3216e43de8fdf2c7a23fa06cc5f1024208540b28ca880df036421f83691fca00b4037899531925084267443f8be204840d682c11d1603647e6821502ca55ccb538fd71a821f6c21f43699fca0b0406c97d92af25e02160c5f1068a0b041b4849911ed0da616080d91f9a00b49fb83690f3e3b8a214c42b084e3f7c2838fc886d332dc7f480a91c6617c410a81650a460da40cf8d41093e5ac43d787c727b25ce44814369990e17c2160c0d91f9a17c4016816511f6066c7718d411fd2048424f93f7196e00d416040d981b23dbc47b40d99f9a17c410a816506d232dc2428ee311f638cc08b85ff1fae2a2c214878b0f3e1eac74580d90f5117fe2f884851dc623ec719811706d232dc22c8fcd08f23f242ff80a10f5335040cc83371f811e7e2f888fb068a12660c98c88890b0da465b84591f9a17c410a812101520f747eb84792d0e3f221eec5bb1fd10da622c8fcd0be212042428fd71f920da47718121016217fa1b4cfcd07ba17c40b288fb1c66045c24c85ff145e06447f483691d1512667e684991fd117fe10a96868be300bc0168fa9223e08d411e8f771e8e3fac0df8f6f1dc617fc3cf87a91fae23947e688d108b2242c2428fc910360f741f9883b10661fc441f94892cc60a8c24b95dd0be123467eb823d0f3e2344485d7811fc9234610a802d27ee3a2c46881230236240e47f8fde91a302c43c587ab17062342472cfa9047a17fc3cf8f6f1dc61ea47eb80b1042a23940b2933e91cb0454091811b1c663f7cb508db68f5317fc7b78ee32ae622ba3cfcfeb086e10cc7eb957f1f9117fe7f48fa91ede3b8c11e8feb0b723f7c2ff84331f923dbc7718507115d17fe0b282151f5208f4016802f223e3dbc7718cb701521e7c99f8ee3004a0454091811b1c663f7c6db8b430342034c2858fe91d16551ca038d411f9214647e685ff1216127c3d484108f3f3dbc7718cb7015208d47a3802d005e447c7bb81bf047a3fac10a81651f82240c6a089111c66066c7f48e8b006e16e47ef89171226046c6db850b1f92242c3cf87cf0a123f94a3088e4922f10dc219842d1fae3f247e684ad07c214b420e491381524cfa488c02d005e447c7bb833b1f81242e65b803701525a4c2848fe4920702a47bb8feb006a0ab4b3787af0fde080419d85fd0bfe38cc5958fdf0246440247fc5091b6d23f6a39884091cb3a2c7f488e50aaa050a47dc61f1a8204a40db81bd11f636dc0c78e8b1fd2059404f80bd018a32dc7eb849d325e5acc9e28fe51f921ebc28387bb2dfe3f7a30fc1290c3d116e14b9099214e116a47dc8fb1fca14247ef8fe9100a16dc7eb48fb900a3fa42d98fd684ff09fc53148f7915e3b8a475cb1100f5238e06d818f2641238623d97ca91a74ff49bb48d1ad4e3502464c8c10fb1230e05880a31fae47cc6a048c18f7220e245ec397125d22be4578fe4917322e471981731fd122e60b28fe902ee05b40bc8d411d163f049a880db258a011c6db8fa902b20de4993963f1f7522deab98fe50b623fa23a5ca2f0e9522be2da8fe88bd317a4b2c48ad8b86403a44dc5bb0b72401244cc24305b2256a0e3c6b123420cc48cd81c68d7f62644a24145828a66322a5c54b01ea1afa339c46b2289052e22f810c81d319cc074814a912f0ddca6d439b87362b22443cca7192a05ac662431388d60c4c414d2c50e5117e6ac585f92aa21ca418c8984903313ac2eb46d9897e5c9c25a46498de21bf4c10435f8dfa0d7caab43bf8b3a0efc1cb86d90c92231446b90c2902715ec46147f983265e5a3f6c77526fd02763ba942080974c34025809c8f7f1dd43b747b386361e9e282832a8f431bb4282832c8ecb1ecc9c547638d3e2262382c1cf23b10a1e12982868ddf234c58e4409805a4b2a184c08325c6005a0c0c22f2ef105f64a383091279020e0be818101050036204800c8dd7469cc7e801a877b) (ReplayFast.packedGroup 6 0x13a4c5f4623892e163431140539102213c33d84690d8e014c16b936a8e8308f491242478e823bb477585b71de100ee01d8249048e62fa411c77526f1206e3338769227d1f762bc8441099a2d1a3ebd30b32511f3e3ba944e84bf4c2ca1083cd04bd023620d808c8f9310d421c90768bbb04b48f240e18a9204b42ee404f8e6e5d04b4d929d09da0cac02780e08f530be41b5446388b21334231858931d904c6275925b02624a423cfc12310bd100e20183f903d51e6e7288fce8e8739447e94741913622b4804470f8e1e41542e1904e8e1f16e4c8646dd8752162236cc589075213b418f85128d9319f444c455d9dbe157476c46ad8a7e3f6a078c0f106591a960b98d248d371a7435246898cee5f0a326d0e70ebd17fe1268299053e0af407445fb90b620a225fc9a910b22f02189d29f0e6e1524189815e896f1a7cbf6448d8b1a48ca226c7750e4d03860708a6502b10b0ebce8c9d02e6059c746408da6ea468411884eb30fa04b401882c3096e5d4c0469190858713acc3e812d26ea1ac48d082310062134c8f994ab091a1134228832b08d6122400d83013241071e372937523421ac4be29329088a1a3425f83310586071a2f8c53f0b1613842fd8be50f35149eb7e81a489533f547ee85b71fcd07ee0d484a915de59241d998e5121e149c8d0937503f6186487489008a4f243c4a185271281035e06b8fd91fb616d476d44a9835219440d484a931ca2eb22afd15d0db1149e29389008953604c48785f105b206a4c0982e90d6a0bb42af86910e6a1114198940931ca4c14254835720020e9c48d83491f3d12a635081a90d2211142c394f10952124c44994c709820fb4614893e8be359241d981a930261ad4176855f0d221cd42228331281227044e7858729e20e4c44992111496276c411882111060cfc4e194c7260a2764bc484928abf06a4c7289428abb16ec36e44cb85fa11d224cd8870e85096e222825a8913599c19543fd9f6e3ecc2dc8ed28353251435a8773076612241fe8aef0352243a12dc695066106a60d485770af652bc49e41a984b61bdc33c82f903520a0c1c984cb04921a842e78aef0e621ad498788cd118a222c44a90eb2e5a47b44a0813b12b60b5c24c98891279126698788cd0b9e54b42ae893726821a5438793032a6e24ea1fec6b509321dcc1d98aef09121cd42af84452812243c17c86792e5e24fc48d868d066217c4129824f07f917c63468901260a12442bb91c88abf157c2f886a1121d17c648782f90cf21cc4b97893f126e246c2bf8491120264e493689410c321a6a2afc64d05f2243c49b857f088224f4c4484910276240445488230cf25cbc49f891b1102222cc9c926d0c321b0c8eb89208a031a5419882530d91132eb97891a892309141cc849106d512663c091ce8913096c49743fda63a00240f783fd0036599c1bb832e890b446423a44658d1a5da212dc3cd0995073612d81cc887f251445e891a8853164485b44238b1e21ac46d8a6b0abd102e275853287cb65a46aa8dec87bb04f423291e929790dfe2cb91be86df3bd4747816d202d0da64a3893d06de24ba1a7c947127a24bc8308936862b140459d428f808e2892137ce4502ce3bfa12fc3a12e6a1a4c98583e52f2d088e2359320843b152400241a9a3c21d020a4d29f2ed613d20a1c315135d049e220813e81b32824075406f80de3b8c02481b680df22e402488e880af526c9e2404981b2015c77183dd024e01246a0806f23e604cc09c8fa9191236dc0248d4100ae3b8c0b2819f1d163fa42da8fe50286136422c8481136a32da0a1c1271c66015c77181651f9a148c90d8a490f8a0c1c185830d241e3eec7a3828f2a8a0ce47bb41278092350402b8ee300de3fa40a18db7024e47cc47641438092350402b8ee301ce050c05880a91fae32dc01f826f00ae3b8c037812d1185050e0a1805706fe3b8a0a1c0571dc601246a0819b1b463a2a024c0571dc6059405181431d16036445785091b6e3fa40248e33033a652c3eb85bb0f563f5cb788cb72d62125c3b78a548093012402b8ee301b222bc2848db7014601bc0b28bcf019a052409c8ba50e423fac2838fc9086648fc111821d1e8e3ddc0e096d509fa0c62024c0490a32015c77181431d16036445785091b6e028c03881651fd2097c71981a9243629243e28307241e16ec4268fd704c25bc48fb8cb684bf0364024851900ae3b8c45785091b6e028c0b2852d0a0e3f347e4849f084e102c3ee994a809303640a18e8b00923d3471940499fd203e40a18e8b01b2015c77188af0a1236dc03881650b7601247eb96f1196e097c24b849f0b2616647e6896925fa108a12fd6b100fa1ebc13087bb074e0c1c9eb41499f76015c77180a302ca0d3c7d440d99fd2015c06c41439fd20da402b8ee3014605946db81430f721f64ca541439b6e015c771811b04be015c7718db701460594ca58db700ae3b8c08d813b2fbe01c40a183b3034d050e02b8165007236dc06787d70f9e050c2218149028209243ec920f0d5a125c7718bcd17923fa42dd85551fae3f945148cb717e2585c344916129a10dfe0b2994a851f09841479617196d05260a48fe906d3015c77183691fbe14242da8fe486d3015c2dc8ee28293015c77193bd0f561f5c0518165329636da02bcfe900de015c7ef8137029251b46a0414986d2))))) (q (q (q (ReplayFast.packedGroup 6 0x11d460d815f073a0bcc20280f90aee16241898aef121e01d439483450212203c42988a309461b1c15582a906790426425878d26c64c3c1f685f9127d01d60298003127211641ce858906262bbc487873508ea0bcc33d861910b65f3438b88a32ff2309c88c881f295901c62c9893a80a7000cc8580710006131449c845909aa250c27587350cf601d429d81090ba2188437f80532f9a101445288a10a7221c42b887150dea175c235892b223250e4c24891482131a7c33d897b0de215fc99d9893119a23a4427888115de539ca1486c7121e0fb44b882d90d1e242203ac4eb087a1a7c33d86bd0a661014029897b2676233442b84a112f64cec462859b0b1a23a4577890f12d601d49d985b9146230fcc2440538dfe014a03ac97b12d64cec9d98391118a28c45b2984880e3116426a8939098a0014038893b0b2614fc840407188b2000c49c84c512ca164c0e340538cf618840fa977b2f9900ee4a2800380e224e4262800300a600ec03a86e11146465434f8c2907da04240b481ed00ea1a7c37088ab0f1e30a41f68109040e20642759259041e14cc88c935115b62452103c5770a7617140c7c58d127905a60388939098a000c029803b00ea1b844528871107a05a427585e482d3014c01d84c500e224e4001807517ba24ea084c5830a4260bc002407580ea53bc345893e80eb24f449f85790b1a10f434f845929521f744358877091a158c2e284df0db614ec5d688190af21634397843d0d3e11643118531080a128432a885306ce212c88c936307da083a01dc0031286014c001864b098a24e4001805300ea042401d834b0ab500ee49c86e1114242b4511867b087a1314451884b08d222ac3c78851232a1a7c61483ef07da18942e79569094a172429d8545006a14844b7848d0ac609cc274816900766712084c43d0d3e19ec4bb86fd1446166453b90a311b61a6c2a18545015e213c42b888126c61284a698dbf0c5a4b5a03ac577305501c6001894280a7014c49c84c508b213543a68583127a16348474053898a1164038805309aa102a029c071098a24e4001839300a6250c22c84d5112607ac84081b70a7e13b4b4d85211276063c0c98c8c80e3131449c80030726014c22c858d127a135444985930b3607ac49d88e907224f3a029c943128e014c2d285ab0b5e24f449d88e9306e099a029c943128e1bf421e869f0cf6638434d88db05ae0424427885711020a8c25284a128525e9c0388405127e1864310862d0d1645c42338941006a184c03a87ff040e09a4130931903e1000e49c869f098a116422680030ea21d5c3ba84d500a6251c1b189e1080a092c205d4ed210d0d8e42b8510849719ec12586193106228485691b084970e4c21e867b049624ec38394d70d36042497889408213332c48798c9021224ba125c54929f5014e2c985990b36156c4b488e92e8e051cc1b854909e607aca358532800715dc2268939087a1a7c262845909aa014c49f8003128e29545a3851080a7116426a844d00a6000e3ba80030ea6224c1f540538aee113449c843d0d3e13144a38a5500a624bc20582450492092c31484e706c65a0a205c72d0aee465c211840a8c53251c21e867b125e0424122824b0a22139e21e867b109e220423494d30c5212da029c72d0b9e10f434f867b0a22213c440919700a611a425b83a304c62402029c4e7120210f434f88571102014c318c2a5121d139e33d86310e1246c434d88db04c6213c870444d889a295422c84c509aa139a318d3710a23236c8d844e78cba423c3a49087253a53b2258c3b9125d113632b87750ed5102e2c1893c87f72bbc47443c38f1a36ea1cec735043a11d460d92e525220bb4318831b0e510e460c781972165097e33c857b0b1a61b48ad88cd0db650320abc3a528421a4c12f881b0a4a055a1c6c3a12f050c3e2bf85f7099a19ec34e8873114217142e486c70d8610e409180af044e217a176c40b2a9e4cb216dc3fb050d09ce39784430ec507463c3839c809313c4181832a807b01b40e880492fd653c4258838d0482199c17689df12de254c1708a070ab600f2024c04903a30f344a3404980922bbc4a3404985b60e8448782430d420e8c66582e90cfa0e4c0b2836105c201244a3830f0722246c49e893912860bd40f2872f08861bd4381924917623a0413988950f3a074401b84e687230874226430f8c82136a170c1fb128d01261c883a100921d344a388930a2218f417042db87462402036c2db0746240444c830f07920e44bae82f3322e0e8c1c9893d0e1201b43a6891b0d3a163c3af88db013224fc74284010fba24da036c709127a19f41e4869d251601b449b84410c022164a7682d7084645b45a384d529c65fd2187c3a31132243c1748ccb1202246c33e869d072601248d488db0fee22045838bab0e0a24fa16dd7eb121e0f0c0b294f129da24f4a7891a911b622042c789370d3a1334bdd94d32cd64e8416e82db08720c3a44cc3a12f2e4d24bc194f107661a74a8f88db110224dc66597ba91071f7421148598b1e133434d464b8efe43c2261d0b5219a1d24325441b8986235487285c4877b5d4499a948b0a21071e26a8781211d02363578735083602348c8920b038e0ef2426ca0b21f6093414c913111de4f020f7d26d03de5d9c11d829688a3094c22883309053469cc3a44e789ce) (q (ReplayFast.packedGroup 6 0xe403c87af105e1f8c3f78117172e08bc115823117a22df460581db004a551c57641d1812a2ff460385b50a0e300a08bc5d50ba2045a04ac0950343031c5ab411784020a9c1548bed03422b32063c5b9180d025601f8bb5003a17542e981292bf6238c06282151662031c9cb932126a2146400780cb012a2f44b5f911f18162e5c21c8117159a029401c9108822f175460f81fd17e90256576800f0ba2173c08b8c0b046e5abc5be8b97061a237c15182a9012a2b3208bcaed1662081c44887b92dfd031e4718b31042a04a401f8bb50baa17440cb819517da2b3405282ab05e21ebc3f7884304022e5c11796af17a2081c605403f807e031c08b8bd104122d5c09495fb2d7232f410a823318162e5c5be81d117fa081c44887e103b60cd45768f7d17d907460948a9103a21912104c03f022e2f44114954715da08245fe85dd1e9a08541198b3104d62df2104c209007d08a601f811717a207445fe82098b7e300c23c91da83a3031c09685dd2d7232f410a823318162e5c1338b7c822f08e4104403f97f200fc5ab81170b862ff208bc03f16ae09545e88bf9003a17542e9812d022e302c11d828500622b3405f8aa7006a08a408595470196074457642298ba614642968c0717ea3b143da84bc822f04b4058801d0baa174c1148437055a2df411980312e0e02fc5668aa7290200d408b88b30f050ab611481171e9a551c5988aed04d70d6c0ed403f84aa2f442e885cf007e2ff49ac920d0232302c3e88233172e2df413393352a8e065c0ca8aed17da2b3418682ad11bd099e2e885cf004a045c28d8846807f030c094825517a22fe400e85d50ba210d465e8031172e085411d8c0b040e223c433883500521fac3ca80a704022a9c56682a3007e065404a4255847248945fc80c304972d5c116c5bb180d08260639224838710c40e141db8baa173c18681da840f17442e78713045210e431741c38ba6173c1fa4119845a483208bc52d17ea0074012842d07bd045605880af17f22ed411691e4804b174c2e885190a5a2fd4216840e80334d64b8096e5046e00640e18609139a59ca011c5d30b9e0fdc6d484592d4a2fe200ec01d16ae0454587811b15da034c0918bfd004a174c2e885cf2a8e501c28c850b17ea592c5f7401d804a008c2e985cf003a238c5878113022e2bb45e882070fd220b412a401d803a00942e98b3102322f44092811d022e2ff45768b0f26a2551c6038165032a14642968acd17ea015e24f805682332cc454885d50ba60464576811f0226033c5fe8b0f049608244478783007200dc566848b154d092e0898b0f023e2ff4067801d00462a442ea85d30b9e0c1c3398165032e06545f68acd00721e143c487ad0fce0bc4b3781db05462e5ca088b7c841350046058025004617442e796c90c5d04660128a910ba61744133884102322c3caa3954f0a320c6c207847717e9046601280230baa174c2e7811901a22ff413582090fbe1fa43c1882d007200dc5668aa72d4e11641f9824a84d75a3c6074267804a008c2e985cf0fc220c4104954f161e095608c83f517fa092e2858bee841317542e78307064e07d2103c5d50b9e631c44f830703eb076c5be41f19ff606246a141e180560c220b4c4eb2522140caa74109808e27ba03bd4f10b0e224ca63404fa52a08dc2c384010d1607c4aa297c12f9e0e9c0088015009e03dc01590a100ce26c424982cd059e0f240f0404f8a2a145c20e922f0412517a01dc69f0de219e40848947009e2114c8e88cd10ae220436186c70c321884665803b1281013e34f86f10cf21cec00189371202013c36188a311421e34428991d07260a0c17d9809121e090c03b97d104aa23a2027c6190c4a013a084c003021205a430c862524da24fa0e3c73526165e5c2be863682d31a7c37886790d86228c3c6857b30d9042634f867902121b0c45288712e56246a084c6190c4a24dc027d295127d00ee2219807080a12842d383fa8007000c4a2803b128624e4541804f128d01d628183d48077013c00189390d3e131401d80750a76152408485990afe1934366928482131cac21e869f0cf62ef44b485930836042494285c52ad225f420286cf10ee1864978889510ae22043184075809e01d44a34109887a1a7c33d84a1097e214c428861910961e34450936308d22a5c3a286c707da25dc1359551121901d601d8939098a01d433d85ab0e0e1a6c8c088db11020c8c113843d0d3e215c25280a50942101c42788d70f1a15fc3268a9726c6150447a4075927600ec49c843d098a13ac0b480750aee1a7c2cc810910ae128420294fa8213233446d810882d324e4001804f087a19ec2ad899508c60c3c42790ad119a042615a91c080eb13b48f7960505d901c6543851680a70ddc88b404f8076014c10e80031272131433d845909aa01d403884ed0afe013c30c97cd1146212c9b183ed0a26551c49d94790b2612fc28f8e5a809f014c49c821d00ea131400180710afe13b439a804f0212228a038c45909aa16244ca8071210d013e029821d0e5201d4262893908b2135439a84ed02d223a41eb81b7009e15dc21e869f127604242d688531cb63c8c0b784a482d319ec34f86c30d8e089c39a816515de15fc49d890f021251e42a0853d0b260b7443a933f0b9101d602984c51272087422c8735000610f434f867b09d6) (ReplayFast.packedGroup 6 0x4a542228493238e03040338031002218fc2a7975f01ea145a011d54f063e11dcaa340218466483200ec01d004e2d5c0db8165003b008c587803f15da033400e8bfd00662cfc3e28023161e00fc4608aec803b00a400e8b57015a0094566802117de4fec23c8c030b6a301a00ec0ad004a2b3404f8bf5012a2a9c0108bef0052008c587801d2d1a407c23c8b3118060b0460340ad8052009456680bb013e2fd404a8aa700462c3c01f8aed019a17542e985d1092e301c29184131082211c42487850fe21f3401b921b2e722cc40b2818b16ae0b145f6813705460b1c018989d172d00960118b0f007e2bb40668095154e027c5fa8c070142127c012409f812a2a9c0118b0f007e2bb4066802117de17542e983e1180e027c20e8519015a2b3401a8189240502b6058802117de0f8404a8aa70052301c04f841d0a32141c6018023161e02ec26b8459015a05940bf86a3166102c604a8aa70052301c04f80a901022d5a056c03f15da008c587921b0f8a16d49078b572d86407c598409f80462c3c01f8aed019a00a424b84ad159a0284012c0350312009204ac02117de55fc014403f80422fbc2858bfd00422fbc2868c030b62301a014c03f0052300a01fc03f17fa00842838bee805300a45ab85c117f100a601f8bfd17f2008c587801d0baa174c09b80951662034404f8aa7006e1e0c3db8029159a02dc01880ad27f22bb2014c023161e03440bd8028815b174c2ea8023161e025459880d1013e2a9c01b878517f202b401f8bfd003a00b410a8793016210dc605409f807e50ec5fe4095807e2ff404a943b154d025601f8bfd00422fbc2838c0300462c3c2858aed019a04dc5fc801d0baa174405688d301d62b343db80b7270e1fac01882a3042a0804a3a8b97086e5abc605403f812a2fe2019c02303422c3a014c0a700422fbc0118b0f003a17542e98785004a1f1424b849b01fe2fd428c92ec804b17542e992aa8043174c2e78021004a2ff421883f4804b00842e985cf07ea00cc0128027804600a45874025804a2bb40118b0f004e2f4409c8ba50e3e303a013c02515da00840118b0f0ba6173c1fa8dbf168210cc5fa83390a32302c88a8b96804b00842e985cf004a302c21983f4804b00842e985cf07ea009c217842717f22fd40128033818e2d5a012c023161e0094014c173180d009601288151599009609996b9176a008c587809f0baa17440608aa7004a2e5c1548765040100963058c150e36303a010c023161e20cc41887ab0fb200945ab8029004210c42178433084e2ff45fc8c0b17ea00fc5da803315da02c405d80c1159a2a9c0b7938b2d620a8c1548497138a2e5a019c023161e17542e980cd32961e0c0b2816f0066307c56640b180462c3c099809fa87a5abc04f403f805210cc605842f17f210c45fe882d0f82008c587801d2d7204cca0c8aec805300945ab8023161e045c5fe81c315da04cc01480af016204545da8bf9172e0c9401f402983862bb4416811717fa007401480bf176a089410c8227043e2f445cb8c0b16fa1c8489383272ba102fe00e882d0052085408b8bfd03862bb409991e517f202fcb838acc817f045c5fe81c315da04cc41b87a301a602fc55380352d89070e41687c100462c3c00e9418834314746034117804a068206cd0af06550096063802481a720b441d801d0ba2173c01882150052029c0598acd176a0a1465e91f10466302c5cb8bd10a362df2063c023161e10c4217843317fa2fe46058137018a5abc413809f972e00fe19c8bd0804b20b43e08023161e009441c8aec804b20cc0118b0f152217542e9812f004a032c06a8783166200e401b8acd154e02dc230819917da0cdc19d8bd1223e2e5a012c12f10761f9c41680f7004a2ff42848c03013e2cc40638aa7007e20cc3d5882d003a05940c88193180e2b345f680a1271616cc01482ab17f208548f28bb4818f0c1c2ea85cf017a3ee413081dd16fa07a4018409f860e20cc41d87e700462c3c54885d50ba6173c0688783007200dc5668aa72caa1184130819903ba2fb45be8337064e2f42012c025180d00fe00e82d310fe027c5da8029044a087c5e8832716f900962db880517f1008e54885d50ba6173c0128bef007e301c0118aed01a6551c0638bf5280e14bc5fe843107ea20ec3f385b717f254e4afd83070cd608540fa40c780462bb4aa38519004a2fbc2e885cf068623cc4204023807e238c598802517de17542e980cf018e065456680390f0620cc01140c7807e301c094802517de17449cb8519018e21041a18bf50a5a2ff42db928917f1031e01f88e31662033c0128bef0baa174c2e7883103862ff42968bf5084e1e141f98039006e116456690cf154d00fe603803f16ae2a442dc8bfd025a191201fc03f16ae00945f785d30ba2173c28c8105180e16e45fe940717ea109cb25405981461fd201fcb57007e031c5fe403fa6a22bb40128bef003a173c8a293350a5a032c06c8bf4804b00945fc824b007e4e5c99080dd00b102562db8c0680b32a4427b832a807f301c0128bf9007e16dc5fe403f807e2d5c012822d17f100fe0b2802517f200fc5da85d50ba617444718197032a2cc45f68c07159a0164155803917ea27fca0387ad01961e12012c03f176a02545fe81d116ae57ec4718215166241b40b28197032a2fb456682ab014a))) (q (ReplayFast.packedGroup 6 0x3ac01290332086002c72380351d2a05fc01b85bb1e0600cc09b80291b921edc3de87c3243614642c985950aa2008400c898b239e263a01bc00b1c8e410c01a8e9502fe009481980291b92033408985bb1e0604dc0758b410f6e1ef428c87ab0aa200847fa8337067240847c3819902321d2c6a94033826e002c7239043006a3a540bf8025206600a46e4830727ae29243de85190a4640a42a880211fea1c9419c8032806b00a46e4800b1c8e00948198035208616ec7818193204204dc0b280cd022603ac5d287bd066e00847fa4035a086009481980350b763c0a01ad6bd20860094819800b1c8e00a46e480cd0226354cc0d80a7093a16ec2d98f03207e04dc881980b19864cbc06180352d621ebc3d685070f76483c81280ed2cba10bc22e830728d21b7a010c00b1c8e00a46e48113117e1c840379045016610dc1404019860e002c72380291b92044c7fa9247004201bc05982250f3217bc21b902500324112012c0252d8e3c0a012c0611d2a00dcab98cc30016391c0148dc9019a044c0b380eb18a61edc22c87ab004900de81f80371e0616d48214037a97e40fc0308e950016391c0148dc90226019c81081991aa6410c01c855527ce5d5c8148519006d019e06281370016391c033911f06763e1a033c00b1c8e0cdc7fa406180ce03140308519005237240058e47301605945a04073b0362d02033c0610a3200a46e4800b1c8e019c5a04025aae21354b938cc3092e0092033cf030016391c0b9904280c300a403096c720863c0c6e4800b1c8e1d5494796f109aa5c9c66184971aa62864b754061ad8e0184b788cc32086002c72380291b9203340898f0300ce01cc0b990290b16164c07587b70f565ac46a984ad09b216044ab40739e06002c7238173005222246e440679e06002c7238173005237240668523110a5a02030d0430016391c81f80612052148c4b3857b0afe258494f8a4080c340fc01480370b6a3c0a01bc13714060314018986708fa12ac10282d500e65782019d1151f0d00a601b9039208600cc2db8028806f142481f8037206616cc8214037900a00ca014c8052065002e0058f03208616e481c8029025a30443224029805240e40058f030b72410a014c00b1e06410c01485bb206500a60058f031822018401b80af0152028c7dd8029198501862a4852b00163c0c608812102363fd46e4832b06360d5a01bc0610a5a40a42958519006e002c7819043182216d481f85090a0e3724812832b15be210441f87b910621e2c0778dbf042a074c18385df282a3d52030c52d2052002c7819043084e409428385b5207d00de01b90430b3623a201bc0371b92125c0058f03208616ec2da85b9206640fc81c8a2900ce330c6a9819b27f65ddc74a4037801600ce78190430b6a16e481f85092071002e0059039006640cc2db9042806720145b08e95001640e46e4811f019e00dc07587bb0065015e256902880672d8474a812920864a24ab98165032a330c0198d52806f40e482185b1207d00ce01c87af0fa644bcb58400b825200cc01b800b020a4a22005c0372bf603144718e95006614b428c81292086041c0ca81971aa640843b7806700163724284903f028e1554cd8902120863fd40308cbd00ad018613f855b21de080c8d3400b9aa600e40b280c52052018403782ab014a01e400587af085a1eec8228827046e3fd4b1e8f5480c308e465e8ff500af0cd47c3400b9aa600e410a807b00ae1ebc0058797023a3fd411e8239045e411432d87f31f0d00de4718e95006614b48148519208640cc01b8165032a354cac690250b66141c81f4037982219ca019c12902164cd45ec8e950066330c01b80cb208605940ca8d5301420182033d043092e127cc9d902880c324ec2c9858b11d500ce05e8129037900a66a996a72caa1a54238827b09fe0afcaee4027864e4b7a012d6b11aa5002694a80270802002437285130dce198c39c80250b0e1a34a9a84450c7e5014b1a854f007e00c4c0b80b509721084be783ad0659002601380250b0e1a342009535252a431c22280330056007c0f3863f0012153c40186cb0f4200a435a833104ba0eb2014c01f006600ac94a868d080254d431f8009004a153c39385870ef9007e019802b004e00942c385810aee1a342009535252a431c22297c109ea551401481f900221a6435c863f00ce0bacb1a854f302e200c27f84df121e2ad4030813b0762524400f84188067009c34684012a6a4a5401f98172caa00ccbe784f50022019c60a96350b95018603088c5012a46bc46b91950ac225b448390c51245025615b898080c346ec8568561235e25ba019c4010d1a54d401f90c703ce00cc200868d252a54d401f9817004e00c403086cb0e42119201fc4d3006100ce200868d302e431c0f38027004a161ca9a92950062018436591ad08ca58d438d90fb0c8a17ac28182830ff9009e01285090b0e160434684012a6a431c22c802709a6120489c8031022203d409784f52a8a00cc39c83af31a6007c6008b5b17aa2e6c5f98b351556086c21888f08067431c94a868d080254d4269803101ea1a5c3d34029888a1cd435a8634804f0094282868d080254d48639817004e54ac19085d70802009428490c70d1a54d4c0b80272a564a542c38031182a1df41938726804f00ac07a85e300cd009634684012a6a) (q (ReplayFast.packedGroup 6 0x46c056419588da06540c681791a3d065669f81751dbd060666583da82ff05bc474417b8a4a53842f9416f85d2332c4f7416787f20b7a0b0d351265a0ef20aac2651c51050e18b832a8273359c1548f94826f01242c441338e863b7a050c0a1070a04ca06ac3d526260e1406a81338afa588419840f18e3e03c2096c57908821a74441412381aa2f4a07fc003129500fe07f803f10f104864fe91a5114e27e438491750d5227c42ca858f13e62a044fa411d8e7211d208dc4871a6e0a9c69f4047808e307c29b4119875a002a085c4b1128d03b67df8946814b5e5412b9778813f19e4221869f0b1a26a426484b7317a129425085c50b92089c052842d0f3d01fe2208579099a5ff421140798a061aac2444073a9fe01e2037c86110ba1f9c3dc97bf03ad01ae35c809f0dd501560168180804f009c02a85cd2f26510402a85cd2f2601ac0db856900e600bc3be873911d206cc0858383065501ae853929d00ab03b40138055005e01ac2a68ab480d701ac017825100e6046407689cd29ee0a5c39c826100de5a14a7a838f0656078c0a7926b156901be3be806f02ca265480982250ab6125c8b694111f3201fc6b797270116422c0d8882a823309444e680730b1101ae03580ed84a201cc4e6802f0efa120a035c073005e01543be8142804f009c02a802f00e61df43934027852e53dc12889cd00d65a1439c832b2b8e009ca6c851680d70944a7b8297139a01ccb4286dc80cf1844c47806680ab01ac017829700e64264a7b805501da453ca8686390ef2079480c40ed852e01540178251053a273403990a72f2e078c281811903d21de42c489950542427202ac0ed005e01cc84c94f7052e1ce430c811b2a1a183c8a781c126165e5c281847b07ce006c0a795810ef206dc02a411ba9ee57d208cd0df02aa15a4ba040ed852e53dc84c806b264e453ca868639005e01cc07695f50ef24062076c06b264e0792035d5c7265609444e6802f2b8e01cc3bc806a80ab1ce423d88e90366011c02a815a80d75b6c1ae932907d500be84c876b00e600bc3c04033800624da017c251052e53dc84c90a700e627343b9802f071e0f3439c806b006611ec19581b70dba0462003cdd91cb64204003907480d742643b983cd036e53dc84c807304a2273414b886528221dcc1e690a7005e0e3c07687390656185c03586dd08f6046647484ed132a056c023823e822f5e6c6c08ce302e607fa076d0990ee60f340db90990ed6094414b94f7214e01cc4e68773005e03b438d82790dba07aa017c3cd07060c0c17d94152f2600bc083932f11d20e044ca8216822b1304387876082271c3c78399351e110446a9d97410035042e985953b08b61024271410983e238da082c3c502c103fe200868d10f2515424940efa53e24f2069c475063e4a42068c3ed088a1ad48e38341092501262c0893d009203fa066d19d0165012606980d106c244642c0850300924c2407782a305d2332c066839307124c1c3d083cd036e4b140ad810911d103362bb80d1019a0d8406991190a06137c07784fd1202090c34382a319960ba439c837b273e535446687f7110209c40e790c7127224fc30689ed03f613042f081b70ece3b5a077c865121d034e48080cd108a246c2bb934d11962024069891b0df20bd40f2839b0622073c863893e81a703342bb891b269a233c3c788c52376233442b80ff0df20bd4077893f0012034c49c40ef94f2502c30c834501db087439440d38b1a110c26493530e7e4a1c34f8563094a172401c8123338900ee264803a81a3161c4a280d1125e03bc4bf80ef125e03b42bb890101a623a41cc8aef121e0414360895c820b2bbc48786f1093103be49780ed0b0e15dc07780ff020a241433c810b0da20a0ca6a410b84be4a1c1fd890e820b15241cc80d311d22bbc1d6921302be0ba466583fd032e3eaa07fc0d1128d03be07685870aee24ec27080ef118a46ec246893881df0a0c4aa40ed925e15dc068890101a60b8447440d3848a0e642c8813d21e6204c1b8886d0da6233c3a340d181a203343ac85810aee034c004817c81a715dc06680d3127e163c38486f71541034e2c0893c81a3160449e89430b1e03342bb85f6819b161c4a240c78e0e138497d88c50e8a190c32392da80134bfc00440c582d2057a03cd1cf0d6a1cd403c84c2817f1124253854f2559007e2229295218e17d431a86b1003d02ee3a886570ed61d541d083932c8a251c48080b5a5e624ba059c2e90163332c03740af832206da056cf8b1f7a0aa46ab40a98e6212ca053c3b707b9028e1dc933680af0d9402b40a1a9d2198202cc16d00b1027e2be8314812b1b94280407b8e6a088a03cc6c5239d01ce39c866c80d71b9430d406788561f22024c7390091018633781ca80af577437940378e72191201ac5d9068100ce09585bc8053163c0354025820e043427b80dd0bad0086b33847480331d34996400b804200640058e470052372426880728043006481c90430b6e40cc010842b00ae43fa010c0192072410c2db90330042498c2d8903f0b723c0c00584d1004a125c25684af205214dc019841115be17f481284790abd00ce0058e4700523724066811311f900960148dc90016391c80f94171d29008600c90390016134472380291b92033408981652c662cfa00cc00b1c8e00a46e480cd0226) (ReplayFast.packedGroup 6 0x175c17f980d01460e94b2280e904ee5c0c8ef81ef06661424a78806109aa180407f95f512721634846406b80d601140099421074a1dfc35a87fb0ed201bc84c96df2bba07a40d581a702525942037c6b5287e069caee80b9016d01ae03183a501461ccc470806b163d018e0098102808b19c41d286930e66018c022829f00d703ec23a40638d261ccc1d284cb0ce200849358447065603ecb174013874a1a4c39984cb00ce018c3388013004249ac1f18447065658bc1909634802719c41d286930e66004c022844b053e13ac2a48475063219ac39496731001019ebcb814f0dc5018ea1083a52c8a1a4c399806730ea018c38e871b2e664684b9d90dd08a20d34077406380ce61d41d2937514165ceccdc94210eea019cc3a83d30c4e1a4c399871f21ba114403184ab1835018ea10871f074a5914399806b0226018c45f9099052e025418c4067819a50843ba8711074a591428c869304c21ccc07384d5297613ac2a4847501f2189c1e9904b00ce1ca49708f8900de19ac521406f9fee086c092830706663d5c28681bf03ae411c3f4843110c5019e8258711060e098438e835106360c6493690510416372c7ab80671e7a047c037854681f31ccc27583a50d2609349b397d701f20d4c18c82e3053103e6b228549074a0d3439480efa49a18ec0f496de81cf161cb2240cdac8a161c4dd40c5a53e00ca05fc3a5287e0b8c45f812f1485028e94f8651006502662cd8258811b159cb02407f8012246a039d8330ef501b62c080be809f15ec09e859108522314c3686d10da64db42b0403d8eea06c200fc3b92e42430445340098046250c0048553003e03bc019401f8ca20026004801f0b0e00ca00fc009007a251c49e83070aee1a742c389370c0204b4220867b00fe24fc21192db07da220449d96350d121524275954f0a6a2502004c93d007a251c1838733001201cca76869129e2013cc64806d06fa240409d847512763fe409f887d0876110c34189390d62007c4a08db9127d013ea788393007a251c2c7872d060e1ccc497804f074e0bdc0328557121e042c2b6870929ca1b5449c971b114227a40ab988280e724f4039892f05ee00f44a3858f0d3a0c1c08591e711ae207c0a8836b0ca64b6c0464073801200f44a3893d00da04ec0e480c51275013e1c98947014624ba004c8e9007a251c49e858f0e5a0c1c03994ed29e20e4c1b498c912020bd48d88709001224fc37d8098801353c400490c70292013c1ec407380e606dc474803d128e24f42c787331d52085c72981690cd101ce01e8947127a0c1c09d815d319201cc0e4808d8f2224ea039c90129c2057401e8947127a163c18394ed29e213d41bc893f03ee075447c8f58807b0c1c399803d011a01cc3ba81b10aee225c497893d05ee03343e7890f0492039c07c886f23c60dac1d9876e81f3473c49c98bd12764bf434040e787264de480040cd811a24f401e80730eea06c42bb88e91ca60334412886d3086639449c40cd811a01cc01e8e530f7e0ecc49782f729a20db448083931045023601e8023060e250c3ba862a80e7008c4a1403d8046250c3ba87ed0199008e37a8073011a008c49793b32a1e24f449c80330b1a110c01e813b29e20df440c893b0e0214fca9088690371008e039808d01ce09840fd802301f224ec37a89390a7e4b4c4a040f9811a039c1ca824505ee51941d9836b067e2082073c023120224ec29f870105ee0d8418386f501ce24e40198bdd0b0e06e449f81511176201c94c40e78e221cc4183865106ae07942f8893c80470c1c37a8073011a0d84388873315de243c2758019006664840f292d1128100662758733251653c444986bd0a66008c00c40998b9e23644588098811b0c1c38889470dfa079437a808d127a163c51e88d910e21c6429d972b0c320d5c3bf9164811b1c4413480730e22054c263407381f2039c03988e9127a164407380f90e221bd4183835703ca06f4432890f25a20f044a0808d067e24e442a98f0837b05747298e8c80e71614039803281f303e407380050e2223a41838357127614fc2cb900e81f31c4407c41b9a9e61c540abd4cd127d01ce03985da81cf251c474859d060e039c49788f905ee4e0446b881f02ae0d3cc6b836882af160c3e58151314103e618381e481cf1c4418381e501f223a42ce86fd0dea1c4434e875f11b2202443887190a7614fc49e858301cd03e634e83490dea56bc46c8811101223a42ce82b30c321c442a981b7060e055c0dc8587126e11041ab88f926b61ba409d80f9058506e637e83490dea21c438c853f0a76202438880e7b0560e4c49d932d01ce5e620abc7110aee6324c15839329da240494a8ba7127d05461c99433200104667298e96802b0e94521400f802a003c23d81b88207055cc5c40b78d6e4d8458f408f85060462045ce371dce05cc7fd406b935a01ac2c4854902a101ae4d681c100d61d4c32b865d2e0a12d4047808b082a1224294856a80d726b40e1831d0e92057c23a937302060bec17e806b07a6189c08980b703790546a7d841502a1070e8e78775035107062a481c10e9a1c9c18b8474838315242c486d9183605441ff988e816f02dc05e9753082a057c23a88e32ab2599c25d866724ad054627990b502a212220d8c0bb099d06862a985a302ba37da0cdc65b0d75046e04188e8815b)))) (q (q (ReplayFast.packedGroup 6 0x4072801702ca118403a888700de01dc9a4830701064d440828f091d2e37349d187bd0f4a585c130828280eb01bc03b8165010601fc03a8087216a0b9a037c06f011205e40c28e6e81133bdc0b68e9080eb01d403fc01702ca59243b986b703c2026a03bc0010d7e0a449cd892e80eb059404c406fa03a3a4c0b58efe808f06b408a88e900de05cc0d6837301124154023841f15e24122037ce4b0b723932035c0010b11018e1f49744808b0004141403d800229ba01ac0010761008e2bd986d119a220442b86790b1a13248ad82a50db64da2010c00312910066000808e802b00040d4400d85f60ea2004ce25003d000600480011201002600a800d0002028c004893d1276246c4a3881922320064019893703f6029c47440158eb20034399893b0012246c00a8021126e02ec3bf80d329e1005600a858f2362236c42787090d3a19f43968441025a133442c98a7127e098c8cb401f8aba04cc2dc879a8027033c92280ea801b146405180130012246c006894731c6235c8ca81ed126e53c41d0810a801b0034004891b0a32000405187330eea250c5d687010a7e1a440248077127e62449b780d112710036051893d0012246c00983b3000202eca8b8577125e007c3b689410e16008c4a1853f001a24e40fd91d080470ecc3df401f8012246c00983b32a2e042a009c0a3127a004c01185190146007c49b8bad116a21b4ab587bf128d008e00089010012246c1228243125e446448783a12569007e00089010012246ca788393074224bc05a87a9128e2084438928b00ee1dd449f8bd71285004e00080130b2a0054ab5886d116a002448d8901126e1a4402494f126320e4c00f892e804300040248936802b028c49e4013814624f400989470b1614640008009123600541e683cb074223a404380fd05d2332c718401580022404270858b0146394c0fd83cf1272243c00a8577091a21ac445860512821abc36440158a32000401e82e91996250c00286ac8027162c28c80a30e66004c2bb8947001253b448d869125164c643ba8769000a250c30e853f1d4d004e00984e10b16158443791e3000224bca5e890080270054009890e802b0f2c4a3401389c2162c2b0886b00020a8c66582e90026251c00082a305d2332c350851903f623a4004891b12020e8404380fd0cfa090ca788b092a5a24da009c0011fc20124019400180020e8ca7880450276008c00980a3126e24ec49e8127128d000601180010026011400a8a2b027627cc5dc8a5a802b008c00080a3008a04ec00a802113ea2ee45314021802a028c51640158002008c3138045027601fcb22857709c24bdcad0886d11ba0004011812110de478c022813b004622a451a4001808a028c399801500420f2447080150042000401a83a50c8201140c983c9049a1a4c399957b00d60a6c06492bb00c6133c1f5846f23b501ae00a8021006a01ac022819300021ccc44e806307d601bc071832a80df00540108001006a0e94320804501460f24c69882909b5018e01a80450146005401083c931a6064c399874d08f607ac414845e806b00540378021802a011434980a30e66057499298c908f6056c0508041057a4daa00ac045014601d40318001008a004c34980a30e6611ec01a97cb26d622fc2b285268003004c00080091236551c00a400180fe025400080213222018c02280a3071a2e740918526812b008402280a300eb057401ad30b00fd008634980630eae011401180a30e6601d40ae8383004215f406a816300fd0086009804500c6028c03a935d0d2600843ab87330bfe0004151871104c20af484c82c9006a268400488e90fb6351c40b89ee80eb018c037c733008a028c1e4806f057a238484c406f808a028c1e486930e661872035c3a3074a01140518733197100060008063874a01fa000c07f014601140db81930d4e1a4c0108753015e3dbc126838d152a548c8a6812f04ea0cb400087290d664932022c0450d261ccc004891b074a02fc9818063053a0a5c12980fb235a0caa031cf6f00425944b018353002901160048044806b1a4c3998a290d7200d2022c91b2f2e00841d29645008a008c00986930e66161ca5d806b06a2042c2b2806f09e213bc031828709aa055436b811280df1ccc010964500d61ecc009856506a60d440aa87330656011492e970700dd01ae1d286932c8a161ca5d97970026005407995470066018e011882907a601860d2811a808b0084022871f0012246cb22850900290116a10807e8047008404e807e8043008400980a3175900864a1802301ce246a009c07f0e6611d400981b701460bfc17e82fb02ba008402280612fca51942a5830911d1018600982fb074a5914349873307a203ec2ff4045ac9220a41e840218d26004c17d87330dda01d44d180452ab20bfc0108287066262e40db9439095615240894045814605742f481188043004c17f84152871004e0308693008a1ccc0358331049e094c935942100261dfc2eb82ff2c8a01bc01085ed0dd50086022806b26ce018c34987330662093c129926b2842004c3bf85d700c201bc15d83a505fe603442680212c8a5774514809506664ebca788658812b0e94b2286930636143428480ab069a53c48ee95f5095226ec09c890e80df0e9407d829680c31a4c022873300d60cc4129824f24d64d9ca1080130efe) (q (ReplayFast.packedGroup 6 0xa8c3b7804d079a23a48e780050ede015c0db813502960faa02bd1b313c6015a005c8450015013602698390ede0e0c2e340ef85f62062026c04d239e1ce41b0848511d2246c044893d31d624e2010c18b004103ae0c1874e81cf54942248739066103060be808880bf1bb402f407baa06496c23a868106365592039c59720b5010e94f885b00e500fe0af80430a924a7c39b85bd007e0c4c9a8807b26521adc2279661101a030a021c76f31360674c1c403f812e0f44b2483128063431c0f39295046e1004346803f269e145c37284f1235a463443c84930182010c8cc80312386449422f403fa18e079c94a823701e603d48c6803e81b713ac200934f05724b9202bc1b70365000639a946500ae59243b9876f0002057c27584751836152434080db22a2143c10790af069a03bc903405781ce03ac3b98657002a069c57790b30ede519439a800108ea306c2a4915100ae01ac20640eba57a001a073c01711d103966a3830b022d035677a901706de05dc5678d4a81a3388c1548cfc818f1be4011407787264d2403b40bb959e009a04ec3cd013902a680b85bb1de902460c997490751002e01a800a80eb219411f82172c4a5bdc013406780ea019a03fc37b092901e625084050d7901b62bd91950f1a6354246406586fa0322003c0071275016e02d8e751a56060c797405b8fca016a029c6790cee01fa023c5a1018d001e003892f0112251c023890f00a620744804053800e251c2ca8047121e24bc0448007128e1c1c9c688d7103e2a9448d878d076a014c49e8079261e24fc54d926d0c32022449786d30de201944a1873d00da18048be40798aee014c49e8047121e24bc0448007128e15fc276893721aa04ec5dc4053808e243c4978089000e251c383938d11ae207c552891b0f1a465494189372192637c49f4047800e251c0448519125e011c49e8ab509c2616403488d911ae24dc3c68fad1236014c864893f0b9e1bdc0544053800e011c49e894730b2235c3c6881f11b61a7428c8ab5011224bc022808f1202031c00e85592401011e003894701121cdc02a80c50032638c35c844f08a6203446b8937127e1e3454b4009a53e24da003c519000a022406a88e9125e165c0db804705460394003891b00a602ec06882f71f5a23148dd90eb102624f400480c52c920ecc0da90370c2a3fc477f836b29a215dc2a0853d09820d1c0d7864f256e0402003c30701ca1c4402382a301aa06dc4748597011214640028735125e19a417c83b701fa03ac07384ed253e473ca57860100f2397c3ad8e5b000e15dc0488541035e476c71e8491321227ba073c0d501ce23a2075c0d511d200cc94f80e7927a394c0d040e581aa23a42cb8519000a025c9468942808f022449780d511d2243c027893d077606dc28c80050e6a19a41e8964901fa00cc70280472155035600a8939002a0224497867900664a7c49e80d5131a1bdc02280bb219224fa071c02b0a9a15aa06ac0231229034e04b80d180a602e400540bd9276250449c8a811279023601a80af001501d639c84ca80e71ca4003872280df1fe4985402183121a92007d51b00d5001e39b80090e3e01bc02a80bd011a0d4400784ed063215d400393cf16861dccbf28b1f22c65b7a003c7110e3e002402a871d00de02f4046873700ea003c2b2929f24da13b4289988f06320084003893a804355cc58f82b0800f63bc30080210b26001a007c73700121c7c039806f00aa02f4046800f02860c5c27984f90ad203242b282870d2a0cc43b4806080eb002439b87b280df015438f8009017a160427696050422140c0228737028601cc1a9807509aa07ec2de806f11d1030e04780450c290216042826f1d2502f61d4831b0cbd01ce0db80730ce2199c02a877303260842039c00906a20d4c039974729260ea2039c00900e617341a8808d01861cdc276832b063215d417e94510322064c54a80bd04160a5c022819b121d030e061805515de0bba039c73709da050a000c00100e5033600081368193000436e4071800201c205fc001070102ee00086be8173000421f40b78002077a05ac0010ce902be0008290815700043ae40a780022652052c0010715028e00099c881430004c85409d800260ca04cc00124e5025e0008780812b00043bb408f80020eb2044c001128901fe0008974801301fc004808906ea0ea2044c07f00121c7cbb0967703b2197a03fc00107560022029c001075500260008009087e1c7c029865f0b020d54cd980758e3e1852037c73708f60a3c0ac40538e6e014a02ac0010ef90026bc9800100aa1df43208009046a1cdc38e8569065621940e292ef04fa5b54bd884e280ab42a4004871f113e197a004c7370c820024854847b00aa01fc03a8a2100de0caa03fd0df02210156000800921520abc32090fd258e1cdc23d90df0e3a01fc12b9697052e23a414880892a764ad40528055003642c454a92f1082e4a92044c73700ea0cac03782c7144901fe15790fd21524b1c965807f070a5a5c013817e80ff0abc85492cb21fa4b1c39b847b21be54ec00d84f906560e1cb4b8297030223a2004d793000219043be93b321fa437c38f8569051a4b1cb24877310ca136c04b865704fa5cdc0b7800880eb0e0cbc9406f8dda13ec27c91b9039a006a00bc0170106059403780252c9200ac4c8877280df) (ReplayFast.packedGroup 6 0x156a009c0951ff90046006802306ae079401688e9002606dc008401384a200b401181e506ae003400988e90c3e00840c281791cda264c43280951de90086011800d0041004e4748013004a009cbd58d42804f06340bc8d20804b238cc629320802704240c6818b19f10046045817905250036011835703ca0034aa7801111d2004cce780250585004e00888e900460034aa7835703ca06dc6a3401180460034aa7835703ca00b41b08165013a004c0088193025e03dc06580951d1e352c720803902821f4c3ea87c70f6203ac80696c72022147459f4011805a0274011800d06ae07940084013804600b404e800d06ae07940cc8011812a3bd42dc85b510164042006c3b300460d5c0f2802d1236004404e83c9121e00340cc8097128e1a8477a89430dea16e443d400d802200b4006802306ae079404e816506c202547478dc11a96033c01c81410faa1ec40138197142a004a013cd4b1d1e068c77a85b900b2404456a9002802323a4006802306ae07940db809706dd0036006819f0049003601180a306ae07940168261002205942e6809d0326156c04a84971dea02a46a5807d0b6a403465f800d20250046474802301460d5c0f282510e7206dc6a391b32882091c0088027012e0352008c3f109e60042016c02306ae079404b9016804b0de439c84610175008e1cf94eb04a244fc00083b305f6250c029894706be24fa010c09703ca1f5a00fd5f52031007603584ed27be0364289401780020152008c1672de25dba006c48100d5000e044891b001a23a449783bf0022005c1cb86790df2001c17b8003027604149754003a16a051c001858112a5005e0068007007e034a008c91b125e00344748089072e36ec46291bb21d6204c49e400d923602e4497800700221cd4577800d121d0046044892f1236457c4a3400d81121be457d84990cfe1a142bb893f01b624da002c005001a0ba402a80b0801b23a41e4800500aa0062002c8e9079e0ba400a8005001a0264000821d008a023c7d98fb707fa16dc0408fb0801b23a4002800d0cf20f3c1748001002a1cd400c821d0ed20114047801d0bce25544628011002e030c0da83fd08fe02fc78c9949066209041394017800200640cb80b5000d004603584d5137640b2006c001002a4a7c10e84d50122030a002c001012e0062000c865121e0a8c00682e900025e5c13e8005009a50fc1289385012e23a40088769003e00841c78893051607ac21280170191008618083750606463c01285f300d6029c03a4011af2e4e6c0088893050a1ca200bc8e92f2e1ce4008876902aa0d6408691eb08e9004605281870606041a002c2a3001a0ba40009797009a50fc9c28097079a4e6c13e88930e520a140d34001801a0a8c002950f286e0f34a1f938505d2628c008837d000200da008c77304a21ce41c48893051207ac03f8064800b0034151804d287e0ba4008876906f20e0c00b8005003f0ba4a1b859f23b500160f5811d0009005e128873901d20324292869502f654cca7081c708ae4f72008c00d054650fcb7b82e900224e1439c930b09ba5924a1b8f0f112648a413e88e907ca07cc48d85c3151d004600682a3270a1ce4174930b09ba5bdc914827d287e0ba4b248001286e001430a88e901ca246a006c00d002206dca8793b300de00b2008c00d00224ecc0db4011803e0a8c04c8679001a06b416c80ab13ae0044a8789d30992163403691b6802306dc006c01f0546332c00b800d00220f34474804d0ed2167c010889306f20324bec80a702c2085a010c00d009a00443b48251002e0f34151802f071e589402082510e72059cb82954d0c6d005e006801f00220f34474804d0ed20a8c376830107060dd418193df16f200bc2f99625014e01ac02d400d803e00441e688e9009a025c3b482d90546003417d838306ea5e4c00b809913a6270cc7589d6802f0c0c18088e90e7200bc2f9962504ca4d4407085fb021d003601080050022007c006804d0ed21ce45bc8251005e0e3c0b38403002d008600883cd003e003439c8b7904a200bc1c780410b8e11ec0ad4017819207aa006c739009a0f343b4847505460b641c98017006a0034010401791d20e7c0448033123624e429298eb12790046008801f0046549cbb088e916f2005c1be83a880471dccb24801f05b2013415180570132275c4e9867900461b4437c94d523260e4c40d4057ac924c2c016c91b12720224063893c802f005c00091b28057027c49c40218132275c4ea896313a50046015953b11260c04008802105461ce4b24877311d24ecc7a28e2f2d8207ac03f806a8057008401587732c920a8c47493b332225c7cb60802d12720834264818f029900ae0108f4511d10086151802100565194109402b82ca0c041d4976a804300ac00f805701a2008405640578dde05c40ba82a719e900ae151816501065924958401f80ae05940db802b00ae059402682a30e7226fc4f7962525620b14b2483790706025c386802f015e03c400f402b80ae059402682a30e7206dc0158769012e038400f80d70e7202fc04d838507060cc423f80c8817f0c14237806a813702fc1ac847f01ce0332015c165032a592404d802b0049015e04488e92a1e4ecc1e6805701de4c2c2f389391276240449e859326a5015e9d9950f014e246c33c8b05119a220425b8938809b))) (q (q (ReplayFast.packedGroup 5 0x5144a38017127a163c319401d800a005439a91cf25fa01ea006c90f0112005c474800d125e013c49e400d80221ce4474890f078e00340028089002e005449e85a90442006e2bb8130801b00040028089002e00541c9800d00170074005400d87b22232002c023003e022400288e90b5201a434e801b001a1c24480875f11b6235c3c690c5123623e44a189370c9201240189467127d008e00d80118002251a002c01b0002251c00d8165003e00340448679002a1a74008800501665d541c989430de23a0c324991d0b4a2334465888b10e224e43018c13128100862bd802880230054008401f802e24f200dc2690112005c00a8759239e006c49e803b1271007639c84eb0262496ca8185490a0601ac44b84730c8255943a0880306b2494c30392c2802f022439b85530a3200540628497219a42d405e85770b02180449b88e71286496ca81854908ea057c60d812b047a0074a498771258d005600f929f00aa000404b80a7127a1c4400f8007125e022400b881905e6309c2488901219224fcc6f88cd118a233c42b8881237643ac3c7934500560054474401f80aa000400380970066005401f8012802f005c001401b80360004009401b94c2028400a803d0036294400f853b0cf215ec036858d0992623200fc443002a2bbc502867900da1634264885300f1006e000800680270574007401180060034046400f8022008400380230026006c9a881b708d64cb4003800300d60334275851308ea1a54007847308f2309c1f5801f02261da402e805e8047004c00d86728043006c0098673036e0094009801b0ce6004c9a88023002201ac0db8020804b000401240238046004a012c0550375008e275948a8043144c23c801707d5006e39c80110036394c5a4401b8e6a0044028401391d206dc009801a803f123c16d83308037025c09a40138026057c003401391d206dc0008055026900461088011036e004c22786650cba09b439b88e900c20994230898900960b1c00d80b7003e4e0c02a401f88aa19c432e8003011e0a6cb9d832900c64ec200dc0852f264dac02240138e6e004c339813511d1004e18283ea8023004406f856f01ba1124064401184da115400d9351089e4b140879145008600440019793001a00d2008c44908aa599c197950500e1003601181e506ae0034008809d002600840168011013a008c006952702ca0d5c0f2873904c20a8c04b8d4b0ae632fc00f855b27c615b417293f6803f008c0f2800d0042025c1ab801102ca0a8c1308d4b0ae632fc128939b322e0a2414a8a9505a20b2c118966d003d004e0768012804300b4008809d001a549c01080ed0126) (ReplayFast.packedGroup 3 0x24ec0038001128e001400a80b3011a5d5417d97e90726609c09d893d156a01a40238ff9126e15dc4628008800b001404440099b763d2448d8031127d0016001893b11d2000c00380150b2e001400588c711ae1e340068009160a246c043837e8013029c2bf8008801b0de4007400b8006004400340058006001c000894711d200541e280728007022400b80150006001400c893d049a002c5778947014e163c06080690d7224dc632825a8017001400b8012800b00140448017002a13ac281800a8007003400180010e72022400a80b301da019c48d86f9000a022400a894700364c42001c015000a000c48780e3003a)) (q (ReplayFast.packedGroup 2 0x1400483c90166002cbcb98f30276008449e400b800a000c003800907660f2448787093046235c3c6808912362c146dd857707260abc0534009811200140018007000224ec4a3869d0e0e0024985891b001613940a988d700ee0f0a005c003000e0024985891b0df224ec0008947127a029c85c40098006) (ReplayFast.packedGroup 0 0xc0038001128e02240018007002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43075 : (runProg 6 (evenMask 217) (s43075,get4 s43075 0) p43075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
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
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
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
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h64 h78 h91 h96 h100 h106 h111 h112 h120 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z3997 u14 14) u32 32) u78 78) u96 96)
  have u66 := (R (R (R (R Z3998 u14 14) u32 32) u78 78) u96 96)
  have u3 := (R (R (R (R Z3999 u14 14) u32 32) u78 78) u96 96)
  have u67 := (R (R (R (R Z4000 u14 14) u32 32) u78 78) u96 96)
  have u27 := (R (R (R (R (R Z4800 u14 14) u32 32) u78 78) u91 91) u96 96)
  have u48 := (R (R (R (R (R Z4831 u14 14) u32 32) u78 78) u96 96) u112 112)
  have u56 := (R (R (R (R (R Z4834 u14 14) u32 32) u78 78) u96 96) u120 120)
  have good : Claims4 f s43075 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3547,Z7712,(R u1 Z12 1)⟩,⟨(R Z940 u3 3),Z5259,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u106 Z1755 106),Z6552,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2634,Z7191,Z2634,Z2634⟩⟩,⟨⟨(R Z307 u3 3),Z3778,(R Z7834 u111 111),(R Z307 u3 3)⟩,⟨Z1110,Z5802,Z1110,Z1110⟩,⟨Z1965,Z6742,Z1965,Z1965⟩,⟨(R u53 Z2759 53),Z7332,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z523,(R (R (R (R Z4755 u14 14) u32 32) u78 78) u96 96),Z523,Z523⟩,⟨(R u121 Z1279 121),Z6170,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2166 106),Z6912,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3002 57),Z7451,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z719,(R (R Z4903 u14 14) u78 78),Z719,Z719⟩,⟨Z1484,Z6366,Z1484,Z1484⟩,⟨(R u106 Z2379 106),(R Z7050 u111 111),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z7588,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3593,(R Z7740 u64 64),(R u4 Z154 4)⟩,⟨(R u4 Z984 4),Z5395,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1815 u67 67) u100 100),Z6602,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u56 Z2671 56),(R Z7214 u64 64),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u4 Z335 4),Z3826,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1128,Z5978,Z1128,Z1128⟩,⟨Z1998,Z6786,Z1998,Z1998⟩,⟨(R u56 (R u53 Z2810 53) 56),(R Z7385 u111 111),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4790 u14 14) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1322,(R Z6230 u64 64),Z1322,Z1322⟩,⟨Z2200,Z6935,Z2200,Z2200⟩,⟨Z3098,Z7475,Z3098,Z3098⟩⟩,⟨⟨Z748,(R (R Z4989 u32 32) u96 96),Z748,Z748⟩,⟨Z1533,Z6422,Z1533,Z1533⟩,⟨Z2413,Z7084,Z2413,Z2413⟩,⟨Z3373,Z7637,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3644,(R Z7766 u111 111),(R u65 Z206 65)⟩,⟨Z1023,(R (R Z5589 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u53 Z1879 53),Z6654,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2718 u100 100) u120 120),(R Z7247 u64 64),(R (R Z2718 u100 100) u120 120),(R (R Z2718 u100 100) u120 120)⟩⟩,⟨⟨(R u68 Z373 68),Z3866,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1166,Z6034,Z1166,Z1166⟩,⟨Z2030,Z6842,Z2030,Z2030⟩,⟨(R u56 Z2878 56),(R Z7410 u64 64),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R (R Z4833 u14 14) u32 32) u78 78) u96 96),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u27 Z1364 27),Z6272,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u48 Z2249 48),(R Z6981 u64 64),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3180 u64 64),Z7502,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5060 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u27 Z1570 27),Z6474,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u48 Z2469 48),(R Z7127 u64 64),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3420,(R Z7659 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z258,Z3730,Z7801,Z258⟩,⟨Z1076,(R (R Z5629 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1942,(R Z6702 u111 111),Z1942,Z1942⟩,⟨(R u117 Z2742 117),(R Z7287 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4733 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1203 u32 32),Z6106,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2095 57),(R Z6883 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2929 57),Z7432,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4868 u14 14) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1447,Z6318,Z1447,Z1447⟩,⟨Z2318,(R Z7021 u64 64),Z2318,Z2318⟩,⟨(R Z3233 u64 64),Z7555,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z891,Z5130,Z891,Z891⟩,⟨(R u65 Z1689 65),Z6514,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,(R Z7169 u64 64),Z2576,Z2576⟩,⟨Z3489,(R Z7682 u111 111),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R Z7720 u111 111),(R u1 Z16 1)⟩,⟨Z956,Z5277,Z956,Z956⟩,⟨Z1782,(R Z6558 u111 111),Z1782,Z1782⟩,⟨Z2646,Z7195,Z2646,Z2646⟩⟩,⟨⟨Z315,Z3787,Z7838,Z315⟩,⟨Z1116,Z5854,Z1116,Z1116⟩,⟨Z1970,Z6752,Z1970,Z1970⟩,⟨(R u53 Z2763 53),(R Z7340 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z541 u67 67),(R (R Z4763 u14 14) u78 78),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1299,Z6185,Z1299,Z1299⟩,⟨(R u106 Z2175 106),(R Z6916 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7458 u111 111),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z723,Z4940,Z723,Z723⟩,⟨Z1495,Z6382,Z1495,Z1495⟩,⟨(R (R Z2398 u78 78) u112 112),Z7062,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3325,Z7599,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z3599,(R Z7753 u64 64),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R u4 Z990 4),(R (R Z5510 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1825 4),(R Z6618 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u56 Z2679 56),Z7229,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u4 Z345 4),Z3830,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1135,Z5990,Z1135,Z1135⟩,⟨Z2007,Z6791,Z2007,Z2007⟩,⟨(R u53 Z2820 53),(R Z7392 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4796 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1331,Z6238,Z1331,Z1331⟩,⟨Z2217,Z6941,Z2217,Z2217⟩,⟨(R (R Z3102 u122 122) u123 123),Z7479,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨(R Z756 u111 111),Z5004,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1548 u96 96),Z6434,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2417,Z7107,Z2417,Z2417⟩,⟨Z3380,(R Z7642 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3651,(R Z7779 u111 111),(R u65 Z213 65)⟩,⟨(R u53 Z1038 53),(R (R Z5599 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1905 117),Z6666,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2725 53),Z7259,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z384,Z3875,Z384,Z384⟩,⟨Z1175,Z6054,Z1175,Z1175⟩,⟨(R u56 (R u48 Z2038 48) 56),(R Z6855 u64 64),(R u56 (R u48 Z2038 48) 56),(R u56 (R u48 Z2038 48) 56)⟩,⟨(R (R u56 Z2884 56) u64 64),Z7415,(R (R u56 Z2884 56) u64 64),(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨(R Z624 u14 14),(R (R Z4838 u14 14) u78 78),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u27 Z1398 27),(R Z6284 u111 111),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u106 Z2271 106),Z6990,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3198,Z7512,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z851 65),Z5079,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1593,(R Z6489 u64 64),Z1593,Z1593⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z7136 u64 64),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3427,(R Z7666 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z3737,(R Z7807 u64 64),(R (R Z276 u66 66) u78 78)⟩,⟨Z1088,(R (R Z5641 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1948,(R Z6712 u64 64),Z1948,Z1948⟩,⟨(R u117 Z2747 117),(R Z7292 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R (R (R (R Z4738 u14 14) u32 32) u78 78) u96 96),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨(R (R Z1230 u96 96) u120 120),Z6122,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u57 Z2102 57),Z6892,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2942 121),Z7436,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z707,(R (R Z4875 u14 14) u78 78),Z707,Z707⟩,⟨Z1459,Z6330,Z1459,Z1459⟩,⟨Z2328,(R Z7026 u64 64),Z2328,Z2328⟩,⟨Z3246,(R Z7563 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z901,Z5202,Z901,Z901⟩,⟨(R u65 Z1703 65),Z6526,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2583,Z7173,Z2583,Z2583⟩,⟨Z3496,(R (R Z7686 u64 64) u111 111),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3575,(R Z7726 u64 64),(R u65 Z29 65)⟩,⟨(R (R Z968 u67 67) u91 91),(R (R Z5343 u32 32) u96 96),(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,⟨(R Z1790 u3 3),(R Z6568 u64 64),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R Z2661 u123 123),(R Z7199 u111 111),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z323,Z3794,(R Z7842 u64 64),Z323⟩,⟨Z1120,Z5914,Z1120,Z1120⟩,⟨Z1974,(R Z6761 u111 111),Z1974,Z1974⟩,⟨(R u117 Z2787 117),Z7353,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z546,(R (R Z4772 u14 14) u78 78),Z546,Z546⟩,⟨Z1310,Z6202,Z1310,Z1310⟩,⟨(R (R u106 Z2185 106) u122 122),Z6926,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3052,Z7462,Z3052,Z3052⟩⟩,⟨⟨Z733,(R (R Z4966 u32 32) u96 96),Z733,Z733⟩,⟨Z1499,(R Z6398 u64 64),Z1499,Z1499⟩,⟨(R u48 Z2405 48),Z7072,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3341,Z7619,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z174 u66 66) u67 67) 68) u100 100),Z3625,Z7757,(R (R u68 (R (R Z174 u66 66) u67 67) 68) u100 100)⟩,⟨(R u68 Z1006 68),(R (R Z5516 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1833 4),Z6630,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2694,(R Z7235 u111 111),Z2694,Z2694⟩⟩,⟨⟨(R u4 Z352 4),Z3837,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1153,Z6002,Z1153,Z1153⟩,⟨Z2016,(R Z6805 u64 64),Z2016,Z2016⟩,⟨(R u117 Z2844 117),(R Z7397 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4815 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1339 u122 122),Z6253,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z6945 u64 64),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7484,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z5028,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6449,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u48 Z2455 48),Z7114,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3386,Z7646,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z225,Z3680,Z7785,Z225⟩,⟨(R u117 Z1058 117),(R (R Z5605 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1913 117),(R Z6678 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2732 53),(R Z7264 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3879,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1179,Z6070,Z1179,Z1179⟩,⟨(R u56 (R u48 Z2050 48) 56),(R Z6868 u64 64),(R u56 (R u48 Z2050 48) 56),(R u56 (R u48 Z2050 48) 56)⟩,⟨(R u57 Z2917 57),Z7423,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z640,(R (R Z4846 u14 14) u78 78),Z640,Z640⟩,⟨Z1435,Z6298,Z1435,Z1435⟩,⟨(R (R Z2293 u100 100) u112 112),(R Z6998 u111 111),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨(R Z3205 u122 122),Z7525,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z869,(R (R Z5115 u32 32) u96 96),Z869,Z869⟩,⟨(R (R Z1600 u91 91) u96 96),Z6493,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7151 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3443,Z7674,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z281,Z3756,(R (R Z7816 u64 64) u111 111),Z281⟩,⟨Z1098,Z5657,Z1098,Z1098⟩,⟨Z1954,Z6721,Z1954,Z1954⟩,⟨(R u117 Z2751 117),Z7298,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4743 u14 14) u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R (R Z1234 u96 96) u120 120),Z6138,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6901,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2947 57),(R Z7441 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z711,(R (R Z4889 u14 14) u78 78),Z711,Z711⟩,⟨Z1472,Z6342,Z1472,Z1472⟩,⟨(R Z2345 u111 111),(R Z7034 u111 111),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3261 u111 111),Z7572,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z911 u66 66),(R (R Z5236 u32 32) u96 96),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R (R Z1734 u2 2) u42 42),Z6538,(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,⟨Z2602,Z7179,Z2602,Z2602⟩,⟨Z3505,(R Z7694 u111 111),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3585,(R Z7732 u64 64),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R (R Z5350 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1805,Z6586,Z1805,Z1805⟩,⟨Z2666,Z7204,Z2666,Z2666⟩⟩,⟨⟨(R Z330 u67 67),Z3801,(R Z7849 u111 111),(R Z330 u67 67)⟩,⟨Z1124,Z5962,Z1124,Z1124⟩,⟨Z1982,Z6779,Z1982,Z1982⟩,⟨Z2806,Z7368,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4779 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1316,Z6214,Z1316,Z1316⟩,⟨Z2189,(R Z6931 u64 64),Z2189,Z2189⟩,⟨(R Z3075 u64 64),Z7468,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z739,(R (R Z4983 u32 32) u96 96),Z739,Z739⟩,⟨Z1509,Z6410,Z1509,Z1509⟩,⟨(R u48 Z2409 48),(R Z7079 u111 111),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3355,(R Z7629 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3637,(R Z7762 u64 64),(R u1 Z186 1)⟩,⟨(R u68 Z1013 68),Z5558,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1838 4),Z6646,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7242,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u68 Z366 68),Z3858,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1161,(R Z6018 u111 111),Z1161,Z1161⟩,⟨Z2026,Z6829,Z2026,Z2026⟩,⟨(R u117 Z2848 117),Z7403,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R (R Z4827 u14 14) u32 32) u78 78) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u27 Z1349 27),Z6260,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6972,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7488 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z5042,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u27 Z1566 27),Z6456,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u48 Z2461 48),Z7118,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3413,Z7650,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z251 u2 2),Z3686,(R Z7794 u111 111),(R Z251 u2 2)⟩,⟨(R u117 Z1065 117),(R (R Z5619 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1924,(R Z6690 u111 111),Z1924,Z1924⟩,⟨(R u117 Z2738 117),Z7279,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3883,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u56 Z1186 56),Z6086,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6879,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u57 Z2922 57),Z7428,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4853 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1443 u91 91) u96 96),Z6310,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2304,Z7007,Z2304,Z2304⟩,⟨Z3211,(R Z7536 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R Z887 u2 2),(R (R Z5121 u32 32) u96 96),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6502,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7160 u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3470,Z7678,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z302 u3 3),Z3762,(R Z7822 u64 64),(R Z302 u3 3)⟩,⟨Z1104,Z5720,Z1104,Z1104⟩,⟨Z1961,Z6732,Z1961,Z1961⟩,⟨(R u56 (R u53 Z2755 53) 56),Z7305,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨Z493,(R (R Z4749 u14 14) u78 78),Z493,Z493⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6154,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u121 Z2126 121),Z6906,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2953 57),Z7447,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z715,(R (R Z4895 u14 14) u78 78),Z715,Z715⟩,⟨Z1476,Z6354,Z1476,Z1476⟩,⟨(R u48 Z2350 48),Z7038,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7578,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R Z916 u66 66),(R (R Z5242 u32 32) u96 96),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R (R Z1738 u2 2) u42 42),Z6545,(R (R Z1738 u2 2) u42 42),(R (R Z1738 u2 2) u42 42)⟩,⟨(R Z2610 u122 122),Z7186,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3536,Z7701,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3548,(R Z7717 u64 64),(R u1 Z13 1)⟩,⟨Z944,Z5260,Z944,Z944⟩,⟨(R (R Z1761 u66 66) u100 100),Z6553,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨Z2635,Z7192,Z2635,Z2635⟩⟩,⟨⟨Z309,Z3780,Z7835,Z309⟩,⟨Z1113,Z5804,Z1113,Z1113⟩,⟨Z1966,(R Z6747 u64 64),Z1966,Z1966⟩,⟨(R u53 Z2760 53),Z7333,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z526,(R (R Z4756 u14 14) u78 78),Z526,Z526⟩,⟨(R u121 Z1280 121),Z6174,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2167 106),Z6913,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7452 u64 64),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z720,(R (R Z4908 u32 32) u96 96),Z720,Z720⟩,⟨Z1485,Z6370,Z1485,Z1485⟩,⟨(R u106 Z2380 106),(R Z7052 u64 64),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3317,(R Z7594 u111 111),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3594,Z7742,(R u4 Z155 4)⟩,⟨(R u4 Z986 4),Z5403,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1816 u67 67) u100 100),Z6606,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R u56 Z2672 56),Z7218,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u4 Z339 4),Z3827,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1129,Z5982,Z1129,Z1129⟩,⟨Z2000,Z6787,Z2000,Z2000⟩,⟨(R u53 Z2817 53),Z7386,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4791 u14 14) u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1325,(R Z6232 u64 64),Z1325,Z1325⟩,⟨Z2207,Z6936,Z2207,Z2207⟩,⟨(R (R Z3099 u122 122) u123 123),(R Z7476 u111 111),(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4990 u32 32) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1535,Z6426,Z1535,Z1535⟩,⟨Z2414,Z7089,Z2414,Z2414⟩,⟨Z3375,Z7639,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3645,(R (R Z7767 u64 64) u111 111),(R u65 Z207 65)⟩,⟨(R u53 Z1027 53),(R (R Z5592 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1885 53),Z6658,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2721 53),Z7251,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3868,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1167,Z6038,Z1167,Z1167⟩,⟨(R u48 Z2032 48),(R Z6847 u64 64),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R u56 Z2880 56) u64 64),Z7411,(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R (R Z4835 u14 14) u32 32) u78 78) u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u27 Z1367 27),Z6274,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u48 Z2259 48),Z6983,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3181 u64 64),Z7506,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5075 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u27 Z1571 27),Z6478,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u48 Z2472 48),Z7128,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3422,Z7661,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z264,Z3732,(R Z7802 u64 64),Z264⟩,⟨Z1079,(R (R Z5631 u32 32) u96 96),Z1079,Z1079⟩,⟨Z1945,(R (R Z6706 u64 64) u111 111),Z1945,Z1945⟩,⟨(R u117 Z2743 117),(R Z7289 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4734 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1209,Z6110,Z1209,Z1209⟩,⟨(R u57 Z2097 57),Z6884,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2939 121),(R Z7433 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z651,(R (R Z4871 u14 14) u78 78),Z651,Z651⟩,⟨Z1449,Z6322,Z1449,Z1449⟩,⟨Z2319,Z7023,Z2319,Z2319⟩,⟨(R Z3234 u64 64),(R Z7556 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z895,Z5136,Z895,Z895⟩,⟨(R u65 Z1692 65),Z6518,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2580,(R Z7170 u111 111),Z2580,Z2580⟩,⟨Z3491,Z7683,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3568,Z7721,(R u1 Z17 1)⟩,⟨(R (R Z964 u67 67) u91 91),(R (R Z5327 u32 32) u96 96),(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨(R Z1787 u3 3),Z6561,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2649,Z7196,Z2649,Z2649⟩⟩,⟨⟨Z316,Z3789,(R Z7839 u64 64),Z316⟩,⟨Z1117,Z5855,Z1117,Z1117⟩,⟨Z1971,Z6753,Z1971,Z1971⟩,⟨(R u117 Z2784 117),(R Z7342 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R (R Z4765 u14 14) u78 78),(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨Z1300,Z6186,Z1300,Z1300⟩,⟨(R u106 Z2177 106),Z6917,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3013 57),Z7459,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z724,Z4941,Z724,Z724⟩,⟨Z1496,Z6386,Z1496,Z1496⟩,⟨(R u48 Z2402 48),Z7068,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3327,(R Z7602 u111 111),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3602,Z7754,(R u68 Z168 68)⟩,⟨(R u68 Z999 68),(R (R Z5512 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1827 4),Z6622,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u56 Z2683 56),Z7230,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u4 Z346 4),Z3831,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1137,Z5992,Z1137,Z1137⟩,⟨Z2009,(R Z6792 u64 64),Z2009,Z2009⟩,⟨(R u53 Z2821 53),(R Z7394 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4797 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1336 u122 122),Z6242,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2219,Z6942,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7480 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z757 u111 111),Z5010,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6438 u111 111),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2418,Z7108,Z2418,Z2418⟩,⟨Z3382,Z7643,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3672,Z7782,(R u65 Z214 65)⟩,⟨(R u53 Z1043 53),(R (R Z5600 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1907 117),(R Z6670 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2726 53),Z7260,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z387,Z3876,Z387,Z387⟩,⟨Z1176,Z6058,Z1176,Z1176⟩,⟨(R u56 Z2042 56),Z6857,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u56 Z2885 56) u64 64),Z7417,(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨Z637,(R (R Z4841 u14 14) u78 78),Z637,Z637⟩,⟨(R u27 Z1403 27),Z6286,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u106 Z2272 106),(R Z6991 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3199,Z7516,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z854 65),Z5080,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1594,(R Z6490 u64 64),Z1594,Z1594⟩,⟨(R (R u48 Z2480 48) u64 64),Z7139,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3428,Z7667,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z277 u66 66),Z3738,Z7810,(R Z277 u66 66)⟩,⟨Z1090,(R (R Z5644 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1950,Z6714,Z1950,Z1950⟩,⟨(R u117 Z2748 117),Z7295,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),(R (R Z4739 u14 14) u78 78),(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,⟨(R Z1231 u120 120),Z6126,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6895,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2943 121),Z7438,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z708,(R (R Z4878 u14 14) u78 78),Z708,Z708⟩,⟨Z1469,Z6334,Z1469,Z1469⟩,⟨Z2330,(R Z7028 u111 111),Z2330,Z2330⟩,⟨(R (R Z3258 u111 111) u123 123),(R (R Z7565 u64 64) u111 111),(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩⟩,⟨⟨Z903,(R (R Z5222 u32 32) u96 96),Z903,Z903⟩,⟨Z1706,(R Z6530 u64 64),Z1706,Z1706⟩,⟨Z2585,Z7176,Z2585,Z2585⟩,⟨Z3498,(R Z7687 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3579,(R Z7729 u64 64),(R u65 Z30 65)⟩,⟨(R (R Z969 u67 67) u91 91),(R (R Z5344 u32 32) u96 96),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R Z1791 u3 3),Z6570,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2662,Z7200,Z2662,Z2662⟩⟩,⟨⟨Z327,Z3795,(R Z7843 u111 111),Z327⟩,⟨Z1121,Z5947,Z1121,Z1121⟩,⟨Z1975,(R Z6763 u64 64),Z1975,Z1975⟩,⟨(R u117 Z2788 117),(R Z7359 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4773 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1311,Z6206,Z1311,Z1311⟩,⟨(R (R u106 Z2186 106) u122 122),Z6928,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3072,Z7464,Z3072,Z3072⟩⟩,⟨⟨Z734,Z4967,Z734,Z734⟩,⟨Z1500,Z6402,Z1500,Z1500⟩,⟨(R u48 Z2406 48),Z7073,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3351,(R Z7620 u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z175,Z3632,(R Z7758 u64 64),Z175⟩,⟨(R u68 Z1008 68),(R (R Z5519 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1834 4),Z6634,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2696,(R Z7237 u64 64),Z2696,Z2696⟩⟩,⟨⟨(R u4 Z353 4),Z3839,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1157,Z6006,Z1157,Z1157⟩,⟨Z2022,Z6819,Z2022,Z2022⟩,⟨(R u117 Z2845 117),Z7400,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4820 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1340 u122 122),Z6254,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2238 u111 111) u123 123),Z6948,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7485 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5030,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1553,Z6450,Z1553,Z1553⟩,⟨(R u48 Z2456 48),(R Z7115 u111 111),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3388,Z7647,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z228,Z3682,(R Z7786 u64 64),Z228⟩,⟨(R u117 Z1059 117),(R (R Z5606 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1914 117),Z6682,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2735 53),Z7266,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3880,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1180,Z6078,Z1180,Z1180⟩,⟨Z2060,Z6870,Z2060,Z2060⟩,⟨(R u57 Z2918 57),Z7424,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z641,(R (R Z4848 u14 14) u78 78),Z641,Z641⟩,⟨Z1436,Z6302,Z1436,Z1436⟩,⟨Z2295,(R Z7000 u64 64),Z2295,Z2295⟩,⟨(R Z3206 u122 122),Z7529,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z879,(R (R Z5116 u32 32) u96 96),Z879,Z879⟩,⟨(R (R Z1601 u91 91) u96 96),Z6494,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7152,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3445,(R Z7675 u111 111),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z290,Z3758,(R Z7817 u64 64),Z290⟩,⟨Z1100,Z5696,Z1100,Z1100⟩,⟨Z1955,Z6725,Z1955,Z1955⟩,⟨(R u117 Z2752 117),Z7301,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4745 u14 14) u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1235,Z6142,Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z6902,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2948 57),Z7442,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z712,(R (R Z4891 u14 14) u78 78),Z712,Z712⟩,⟨Z1473,(R Z6346 u64 64),Z1473,Z1473⟩,⟨Z2346,(R (R Z7035 u64 64) u111 111),Z2346,Z2346⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z7575 u111 111),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨(R Z913 u66 66),(R (R Z5238 u32 32) u96 96),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R Z1735 u2 2),Z6540,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R Z2607 u122 122),Z7182,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3506,Z7695,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3586,Z7733,(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u4 Z978 4),Z5352,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1808,(R Z6590 u111 111),Z1808,Z1808⟩,⟨(R u56 Z2667 56),Z7205,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R Z332 u67 67),Z3803,(R (R Z7850 u64 64) u111 111),(R Z332 u67 67)⟩,⟨Z1125,Z5966,Z1125,Z1125⟩,⟨Z1984,Z6781,Z1984,Z1984⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z7374 u111 111),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R (R Z4786 u14 14) u32 32) u78 78) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1317,Z6218,Z1317,Z1317⟩,⟨Z2194,Z6932,Z2194,Z2194⟩,⟨Z3095,Z7472,Z3095,Z3095⟩⟩,⟨⟨Z742,(R (R Z4985 u32 32) u96 96),Z742,Z742⟩,⟨Z1518,Z6412,Z1518,Z1518⟩,⟨(R u48 Z2410 48),Z7080,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3357,(R (R Z7631 u64 64) u111 111),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3639,(R Z7763 u111 111),(R u1 Z192 1)⟩,⟨(R u68 Z1015 68),Z5565,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1871,(R Z6650 u64 64),Z1871,Z1871⟩,⟨(R (R Z2715 u100 100) u120 120),Z7244,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨(R u68 Z367 68),Z3859,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1163,Z6022,Z1163,Z1163⟩,⟨(R Z2027 u111 111),Z6833,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2857 u120 120),Z7405,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z599,(R (R (R (R Z4829 u14 14) u32 32) u78 78) u96 96),Z599,Z599⟩,⟨(R u27 Z1358 27),Z6262,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2242,Z6973,Z2242,Z2242⟩,⟨Z3158,Z7491,Z3158,Z3158⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z5044,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1567,Z6462,Z1567,Z1567⟩,⟨(R u48 Z2463 48),Z7122,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3415,(R Z7651 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R Z253 u2 2) u14 14),Z3719,(R (R Z7795 u64 64) u111 111),(R (R Z253 u2 2) u14 14)⟩,⟨(R u117 Z1067 117),(R (R Z5624 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1935,Z6694,Z1935,Z1935⟩,⟨(R u117 Z2739 117),(R Z7280 u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3884,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 Z1189 56),(R Z6090 u111 111),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6880 u64 64),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2926 57),Z7429,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4854 u14 14) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1444 u91 91),Z6312,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2308,(R Z7008 u64 64),Z2308,Z2308⟩,⟨Z3230,Z7537,Z3230,Z3230⟩⟩,⟨⟨(R Z888 u2 2),(R (R Z5122 u32 32) u96 96),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨Z1659,Z6506,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7161,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3471,(R Z7679 u111 111),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z303 u3 3),Z3763,(R (R Z7831 u64 64) u111 111),(R Z303 u3 3)⟩,⟨Z1105,Z5724,Z1105,Z1105⟩,⟨Z1962,Z6733,Z1962,Z1962⟩,⟨(R u56 (R u53 Z2756 53) 56),(R Z7306 u64 64),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u27 Z503 27),(R (R Z4750 u14 14) u78 78),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u121 Z1268 121),(R Z6158 u111 111),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),Z6907,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2955 57),Z7448,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z716,(R (R Z4896 u14 14) u78 78),Z716,Z716⟩,⟨Z1478,Z6358,Z1478,Z1478⟩,⟨(R u48 Z2351 48),Z7042,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R (R Z3313 u96 96) u112 112),Z7582,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z917,(R (R Z5245 u32 32) u96 96),Z917,Z917⟩,⟨(R u106 Z1743 106),Z6546,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2611 u122 122),(R Z7187 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3539,(R Z7702 u111 111),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3550,Z7718,(R u1 Z14 1)⟩,⟨Z947,Z5263,Z947,Z947⟩,⟨Z1765,Z6554,Z1765,Z1765⟩,⟨Z2639,Z7193,Z2639,Z2639⟩⟩,⟨⟨Z310,Z3784,(R Z7836 u64 64),Z310⟩,⟨Z1114,Z5823,Z1114,Z1114⟩,⟨Z1968,Z6749,Z1968,Z1968⟩,⟨(R u53 Z2761 53),Z7334,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z532,(R (R Z4757 u14 14) u78 78),Z532,Z532⟩,⟨(R Z1282 u91 91),Z6178,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2169 106),(R Z6914 u111 111),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z3010 57),Z7455,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z721,(R (R Z4924 u32 32) u96 96),Z721,Z721⟩,⟨Z1487,Z6374,Z1487,Z1487⟩,⟨Z2382,Z7053,Z2382,Z2382⟩,⟨Z3319,Z7595,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3595,(R Z7747 u64 64),(R u4 Z156 4)⟩,⟨(R u4 Z987 4),Z5410,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1817 u67 67),Z6610,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u56 Z2677 56),Z7221,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u4 Z340 4),Z3828,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1132,Z5986,Z1132,Z1132⟩,⟨Z2001,Z6789,Z2001,Z2001⟩,⟨(R u53 Z2818 53),(R Z7387 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4793 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1326,Z6234,Z1326,Z1326⟩,⟨Z2210,Z6937,Z2210,Z2210⟩,⟨(R (R Z3100 u122 122) u123 123),Z7477,(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨(R Z754 u111 111),Z4991,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1544,Z6428,Z1544,Z1544⟩,⟨Z2415,Z7097,Z2415,Z2415⟩,⟨Z3376,(R Z7640 u111 111),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3647,(R Z7768 u64 64),(R u65 Z208 65)⟩,⟨(R u53 Z1032 53),(R (R Z5593 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1900 117),(R Z6662 u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2722 53),(R Z7254 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3873,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1169,Z6042,Z1169,Z1169⟩,⟨(R u56 Z2033 56),(R Z6853 u111 111),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R u56 Z2881 56) u64 64),Z7412,(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨(R Z622 u14 14),(R (R (R (R Z4836 u14 14) u32 32) u78 78) u96 96),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1394,Z6278,Z1394,Z1394⟩,⟨(R u48 Z2261 48),Z6986,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3182 u64 64),Z7510,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z5076,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u27 Z1572 27),(R Z6482 u111 111),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R u48 Z2475 48) u64 64),Z7131,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3424,Z7662,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z270,Z3733,Z7803,Z270⟩,⟨Z1082,(R (R Z5638 u32 32) u96 96),Z1082,Z1082⟩,⟨Z1946,(R (R Z6708 u64 64) u111 111),Z1946,Z1946⟩,⟨(R u117 Z2744 117),(R Z7290 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z436,(R (R Z4735 u14 14) u78 78),Z436,Z436⟩,⟨Z1211,Z6114,Z1211,Z1211⟩,⟨(R u57 Z2099 57),Z6885,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2940 121),Z7434,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z705,(R (R Z4873 u14 14) u78 78),Z705,Z705⟩,⟨Z1450,Z6325,Z1450,Z1450⟩,⟨Z2321,(R Z7024 u111 111),Z2321,Z2321⟩,⟨(R Z3235 u64 64),(R Z7561 u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z897,Z5184,Z897,Z897⟩,⟨(R u65 Z1698 65),(R Z6521 u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,(R (R Z7171 u64 64) u111 111),Z2581,Z2581⟩,⟨Z3493,(R Z7684 u64 64),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3572,(R Z7722 u64 64),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R Z966 u67 67),(R (R Z5340 u32 32) u96 96),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R Z1788 u3 3),Z6562,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2658,Z7197,Z2658,Z2658⟩⟩,⟨⟨Z317,Z3792,(R Z7840 u111 111),Z317⟩,⟨Z1118,Z5860,Z1118,Z1118⟩,⟨Z1972,Z6757,Z1972,Z1972⟩,⟨(R u117 Z2785 117),(R Z7350 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z544 u67 67) u91 91),(R (R Z4767 u14 14) u78 78),(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,⟨Z1302,Z6190,Z1302,Z1302⟩,⟨(R u106 Z2180 106),Z6920,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7460 u64 64),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z725,Z4946,Z725,Z725⟩,⟨Z1497,(R Z6390 u111 111),Z1497,Z1497⟩,⟨(R u48 Z2403 48),Z7070,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3331,Z7603,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3613,Z7755,(R u68 Z169 68)⟩,⟨(R u68 Z1002 68),(R (R Z5513 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1828 4),(R Z6626 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u56 Z2684 56),Z7232,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u4 Z347 4),Z3833,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1146,Z5994,Z1146,Z1146⟩,⟨Z2010,Z6796,Z2010,Z2010⟩,⟨(R u53 Z2822 53),(R Z7395 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4798 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1337 u122 122),Z6246,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2224,(R Z6943 u111 111),Z2224,Z2224⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7482 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z758,Z5011,Z758,Z758⟩,⟨(R (R Z1550 u78 78) u96 96),Z6442,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2419,Z7110,Z2419,Z2419⟩,⟨Z3384,Z7644,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3674,Z7783,(R u65 Z218 65)⟩,⟨(R u117 Z1053 117),(R (R Z5602 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1909 117),(R Z6672 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2728 53),(R Z7262 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3877,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1177,Z6061,Z1177,Z1177⟩,⟨(R u56 (R u48 Z2044 48) 56),(R Z6862 u64 64),(R u56 (R u48 Z2044 48) 56),(R u56 (R u48 Z2044 48) 56)⟩,⟨(R u57 Z2914 57),Z7421,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z638,(R (R Z4843 u14 14) u78 78),Z638,Z638⟩,⟨(R u27 Z1404 27),(R Z6292 u64 64),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2278,Z6992,Z2278,Z2278⟩,⟨Z3200,Z7520,Z3200,Z3200⟩⟩,⟨⟨Z859,Z5083,Z859,Z859⟩,⟨Z1595,(R Z6491 u64 64),Z1595,Z1595⟩,⟨Z2507,(R Z7142 u111 111),Z2507,Z2507⟩,⟨Z3430,(R Z7672 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z3739,(R Z7812 u111 111),(R (R Z279 u66 66) u78 78)⟩,⟨Z1093,(R (R Z5645 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1951,Z6716,Z1951,Z1951⟩,⟨(R u117 Z2749 117),Z7296,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z464 u2 2) u42 42),(R (R Z4740 u14 14) u78 78),(R (R Z464 u2 2) u42 42),(R (R Z464 u2 2) u42 42)⟩,⟨(R (R Z1232 u96 96) u120 120),Z6129,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6898 u111 111),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2944 121),Z7439,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z709,(R (R Z4881 u14 14) u78 78),Z709,Z709⟩,⟨Z1470,(R Z6338 u111 111),Z1470,Z1470⟩,⟨(R Z2342 u111 111),(R Z7031 u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R Z3259 u123 123),Z7567,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z905,Z5227,Z905,Z905⟩,⟨Z1712,Z6533,Z1712,Z1712⟩,⟨Z2598,Z7177,Z2598,Z2598⟩,⟨Z3500,Z7688,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3582,(R Z7730 u111 111),(R u65 Z31 65)⟩,⟨Z970,(R (R Z5346 u32 32) u96 96),Z970,Z970⟩,⟨Z1802,Z6578,Z1802,Z1802⟩,⟨(R Z2663 u123 123),(R Z7201 u64 64),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R Z328 u67 67),Z3799,(R Z7845 u64 64),(R Z328 u67 67)⟩,⟨Z1122,Z5954,Z1122,Z1122⟩,⟨Z1976,(R Z6776 u111 111),Z1976,Z1976⟩,⟨(R u117 Z2789 117),(R Z7361 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4775 u14 14) u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1313,Z6210,Z1313,Z1313⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6929 u111 111),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R Z3073 u64 64),Z7466,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z736,Z4968,Z736,Z736⟩,⟨Z1505,Z6406,Z1505,Z1505⟩,⟨(R u48 Z2407 48),Z7076,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3352,Z7621,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3633,Z7759,(R u1 Z176 1)⟩,⟨(R u68 Z1010 68),(R (R Z5520 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1836 4),Z6638,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2701,Z7238,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z361 68),Z3841,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1158,Z6010,Z1158,Z1158⟩,⟨(R Z2024 u111 111),Z6823,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2846 117),Z7401,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4825 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u27 Z1346 27),Z6256,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R Z2239 u123 123),Z6961,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7486 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z5034,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u27 Z1564 27),Z6453,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u48 Z2458 48),Z7116,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3390,Z7648,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z3683,(R Z7788 u111 111),(R (R Z249 u2 2) u14 14)⟩,⟨(R u117 Z1062 117),(R (R Z5607 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1917 117),(R Z6686 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2736 53),(R Z7271 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3881,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1181,Z6080,Z1181,Z1181⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6872,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2920 57),Z7425,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z644,(R (R Z4850 u14 14) u78 78),Z644,Z644⟩,⟨(R (R Z1441 u91 91) u96 96),Z6306,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2299,Z7003,Z2299,Z2299⟩,⟨(R Z3207 u122 122),(R Z7530 u64 64),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z882,(R (R Z5118 u32 32) u96 96),Z882,Z882⟩,⟨(R (R Z1602 u91 91) u96 96),Z6496,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7157 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3446,Z7676,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z291,Z3759,(R Z7820 u111 111),Z291⟩,⟨Z1101,Z5717,Z1101,Z1101⟩,⟨Z1957,(R Z6728 u111 111),Z1957,Z1957⟩,⟨Z2753,Z7303,Z2753,Z2753⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4746 u14 14) u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6146,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u121 Z2123 121),Z6904,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2950 57),(R Z7443 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z713,(R (R Z4892 u14 14) u78 78),Z713,Z713⟩,⟨Z1474,(R Z6348 u64 64),Z1474,Z1474⟩,⟨(R Z2347 u111 111),(R Z7036 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3291,Z7576,Z3291,Z3291⟩⟩,⟨⟨(R Z914 u66 66),(R (R Z5239 u32 32) u96 96),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R (R Z1736 u2 2) u42 42),Z6541,(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,⟨(R Z2608 u122 122),Z7184,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3527,(R Z7696 u64 64),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3589,(R Z7738 u111 111),(R u4 Z152 4)⟩,⟨(R u4 Z980 4),Z5371,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z6592 u111 111),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2668,Z7209,Z2668,Z2668⟩⟩,⟨⟨(R Z333 u67 67),Z3806,(R Z7851 u64 64),(R Z333 u67 67)⟩,⟨Z1126,Z5970,Z1126,Z1126⟩,⟨Z1986,Z6782,Z1986,Z1986⟩,⟨(R u56 (R u53 Z2808 53) 56),(R Z7382 u64 64),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4787 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1319,(R Z6222 u111 111),Z1319,Z1319⟩,⟨Z2196,Z6933,Z2196,Z2196⟩,⟨Z3096,(R Z7473 u64 64),Z3096,Z3096⟩⟩,⟨⟨Z743,(R (R Z4986 u32 32) u96 96),Z743,Z743⟩,⟨(R (R Z1526 u14 14) u32 32),Z6414,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u48 Z2411 48),(R Z7081 u64 64),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3359,(R Z7632 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3641,Z7764,(R u1 Z193 1)⟩,⟨(R u68 Z1016 68),Z5572,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),(R Z6652 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2716 u100 100),(R Z7245 u111 111),(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u68 Z371 68),Z3860,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1164,(R Z6026 u64 64),Z1164,Z1164⟩,⟨(R Z2028 u111 111),Z6835,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u56 Z2866 56),(R Z7408 u111 111),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z615,(R (R (R (R Z4830 u14 14) u32 32) u78 78) u96 96),Z615,Z615⟩,⟨(R u27 Z1362 27),Z6266,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u48 Z2247 48),Z6976,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3176,Z7495,Z3176,Z3176⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z5045,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1568,Z6466,Z1568,Z1568⟩,⟨(R u48 Z2465 48),Z7124,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3417,(R Z7657 u111 111),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z3726,(R Z7796 u64 64),(R (R Z254 u2 2) u14 14)⟩,⟨(R u117 Z1069 117),(R (R Z5626 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,(R Z6698 u64 64),Z1937,Z1937⟩,⟨(R u117 Z2740 117),(R Z7282 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3885,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u56 Z1192 56),Z6094,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z6881 u111 111),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2927 57),Z7430,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4856 u14 14) u78 78),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R (R Z1445 u91 91) u96 96),Z6314,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2313,Z7010,Z2313,Z2313⟩,⟨Z3231,Z7540,Z3231,Z3231⟩⟩,⟨⟨(R Z889 u2 2),(R (R Z5125 u32 32) u96 96),(R Z889 u2 2),(R Z889 u2 2)⟩,⟨(R u1 Z1663 1),Z6510,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7162 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3472,Z7680,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z304 u3 3),Z3775,(R Z7832 u64 64),(R Z304 u3 3)⟩,⟨Z1107,Z5731,Z1107,Z1107⟩,⟨Z1963,Z6736,Z1963,Z1963⟩,⟨(R u56 (R u53 Z2757 53) 56),Z7310,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u27 Z512 27),(R (R Z4751 u14 14) u78 78),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u121 Z1270 121),Z6162,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2163 106),Z6908,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3000 57),Z7449,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z717,(R (R Z4897 u14 14) u78 78),Z717,Z717⟩,⟨Z1479,Z6361,Z1479,Z1479⟩,⟨Z2356,Z7044,Z2356,Z2356⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7586,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u27 Z926 27),(R (R Z5246 u32 32) u96 96),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1744,Z6549,Z1744,Z1744⟩,⟨Z2613,Z7188,Z2613,Z2613⟩,⟨Z3540,(R Z7704 u64 64),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3564,Z7719,(R u1 Z15 1)⟩,⟨Z950,Z5267,Z950,Z950⟩,⟨Z1770,(R Z6557 u111 111),Z1770,Z1770⟩,⟨Z2645,Z7194,Z2645,Z2645⟩⟩,⟨⟨Z311,Z3786,(R Z7837 u111 111),Z311⟩,⟨Z1115,Z5826,Z1115,Z1115⟩,⟨Z1969,Z6750,Z1969,Z1969⟩,⟨(R u53 Z2762 53),Z7337,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R Z4760 u14 14) u78 78),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨Z1288,Z6182,Z1288,Z1288⟩,⟨(R u106 Z2173 106),Z6915,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3011 57),Z7456,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z722,Z4925,Z722,Z722⟩,⟨Z1490,Z6378,Z1490,Z1490⟩,⟨(R u106 Z2391 106),Z7061,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3323,(R Z7596 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3596,Z7748,(R u4 Z157 4)⟩,⟨(R u4 Z989 4),(R (R Z5509 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1822 4),Z6614,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u56 Z2678 56),Z7228,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u4 Z341 4),Z3829,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1134,Z5989,Z1134,Z1134⟩,⟨Z2004,(R Z6790 u111 111),Z2004,Z2004⟩,⟨(R u53 Z2819 53),(R Z7389 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4794 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1328,Z6236,Z1328,Z1328⟩,⟨Z2212,Z6940,Z2212,Z2212⟩,⟨(R (R Z3101 u122 122) u123 123),(R Z7478 u64 64),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨(R Z755 u111 111),Z5000,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6430,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2416,Z7101,Z2416,Z2416⟩,⟨Z3378,Z7641,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3649,Z7770,(R u65 Z212 65)⟩,⟨(R u53 Z1036 53),(R (R Z5596 u32 32) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1903 117),(R Z6664 u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2724 53),(R Z7256 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3874,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1172,Z6050,Z1172,Z1172⟩,⟨(R u56 Z2036 56),Z6854,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R u56 Z2883 56) u64 64),Z7413,(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨(R Z623 u14 14),(R (R (R (R Z4837 u14 14) u32 32) u78 78) u96 96),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u27 Z1396 27),(R Z6282 u111 111),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2266 u42 42),(R Z6989 u111 111),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3183,(R Z7511 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z849 65),Z5077,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1573,Z6486,Z1573,Z1573⟩,⟨(R (R u48 Z2477 48) u64 64),Z7135,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3425,Z7665,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z3735,Z7806,(R (R Z275 u66 66) u78 78)⟩,⟨Z1087,(R (R Z5640 u32 32) u96 96),Z1087,Z1087⟩,⟨Z1947,(R Z6710 u64 64),Z1947,Z1947⟩,⟨(R u117 Z2745 117),(R (R Z7291 u64 64) u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z440,(R (R Z4737 u14 14) u78 78),Z440,Z440⟩,⟨(R Z1229 u96 96),Z6118,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2100 57),Z6886,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2941 121),Z7435,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z706,(R (R Z4874 u14 14) u78 78),Z706,Z706⟩,⟨Z1455,Z6326,Z1455,Z1455⟩,⟨Z2326,Z7025,Z2326,Z2326⟩,⟨Z3237,Z7562,Z3237,Z3237⟩⟩,⟨⟨Z899,(R (R Z5195 u32 32) u96 96),Z899,Z899⟩,⟨(R u65 Z1700 65),(R Z6522 u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2582,(R Z7172 u64 64),Z2582,Z2582⟩,⟨Z3495,(R Z7685 u111 111),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,(R Z7724 u111 111),(R u65 Z28 65)⟩,⟨(R (R Z967 u67 67) u91 91),(R (R Z5341 u32 32) u96 96),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨(R Z1789 u3 3),(R Z6565 u64 64),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R Z2660 u123 123),Z7198,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z322,Z3793,(R (R Z7841 u64 64) u111 111),Z322⟩,⟨Z1119,Z5866,Z1119,Z1119⟩,⟨Z1973,Z6758,Z1973,Z1973⟩,⟨(R u117 Z2786 117),(R Z7352 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z545 u67 67) u91 91),(R (R (R (R Z4771 u14 14) u32 32) u78 78) u96 96),(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨Z1305,Z6193,Z1305,Z1305⟩,⟨(R (R u106 Z2183 106) u122 122),Z6923,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7461,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z732,Z4951,Z732,Z732⟩,⟨Z1498,Z6394,Z1498,Z1498⟩,⟨(R u48 Z2404 48),Z7071,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3337,Z7606,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3620,(R Z7756 u111 111),(R u68 Z171 68)⟩,⟨(R u68 Z1004 68),(R (R Z5515 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1831 4),(R Z6628 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2690,Z7234,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z351 4),Z3835,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1151,Z5998,Z1151,Z1151⟩,⟨Z2013,Z6800,Z2013,Z2013⟩,⟨(R u117 Z2843 117),(R (R Z7396 u64 64) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R (R Z4813 u14 14) u32 32) u78 78) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1338 u122 122),Z6250,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2230,Z6944,Z2230,Z2230⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7483 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u48 Z767 48),Z5021,(R u48 Z767 48),(R u48 Z767 48)⟩,⟨(R Z1551 u78 78),(R Z6446 u64 64),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2421,Z7112,Z2421,Z2421⟩,⟨Z3385,Z7645,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3675,(R Z7784 u111 111),(R u65 Z219 65)⟩,⟨(R u117 Z1056 117),(R (R Z5603 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1911 117),Z6674,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2729 53),Z7263,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3878,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1178,Z6066,Z1178,Z1178⟩,⟨(R u56 (R u48 Z2047 48) 56),(R Z6866 u111 111),(R u56 (R u48 Z2047 48) 56),(R u56 (R u48 Z2047 48) 56)⟩,⟨(R u57 Z2916 57),(R Z7422 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z639,(R (R Z4844 u14 14) u78 78),Z639,Z639⟩,⟨(R Z1420 u32 32),Z6294,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2284 106),Z6995,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3204,Z7522,Z3204,Z3204⟩⟩,⟨⟨Z864,(R (R Z5102 u32 32) u96 96),Z864,Z864⟩,⟨Z1599,(R Z6492 u64 64),Z1599,Z1599⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7146,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3441,Z7673,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z3741,(R Z7814 u64 64),(R (R Z280 u66 66) u78 78)⟩,⟨Z1095,(R (R Z5650 u32 32) u96 96),Z1095,Z1095⟩,⟨Z1952,Z6719,Z1952,Z1952⟩,⟨(R u117 Z2750 117),Z7297,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R (R Z466 u2 2) u14 14) u42 42),(R (R Z4742 u14 14) u78 78),(R (R (R Z466 u2 2) u14 14) u42 42),(R (R (R Z466 u2 2) u14 14) u42 42)⟩,⟨(R (R Z1233 u96 96) u120 120),Z6130,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6900 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7440,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z710,(R (R Z4882 u14 14) u78 78),Z710,Z710⟩,⟨Z1471,(R Z6340 u111 111),Z1471,Z1471⟩,⟨(R Z2344 u111 111),(R Z7033 u64 64),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R (R Z3260 u111 111) u123 123),Z7568,(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩⟩,⟨⟨Z908,(R (R Z5235 u32 32) u96 96),Z908,Z908⟩,⟨Z1718,Z6537,Z1718,Z1718⟩,⟨Z2599,Z7178,Z2599,Z2599⟩,⟨Z3501,Z7691,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3583,(R (R Z7731 u64 64) u111 111),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R (R Z5347 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1803,Z6580,Z1803,Z1803⟩,⟨(R Z2665 u123 123),Z7203,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z329 u67 67),Z3800,(R (R Z7847 u64 64) u111 111),(R Z329 u67 67)⟩,⟨Z1123,Z5958,Z1123,Z1123⟩,⟨Z1977,(R Z6778 u64 64),Z1977,Z1977⟩,⟨(R Z2805 u120 120),(R Z7367 u111 111),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4776 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1315,Z6212,Z1315,Z1315⟩,⟨(R (R u106 Z2188 106) u122 122),Z6930,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R Z3074 u64 64),(R Z7467 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z737,(R (R Z4980 u32 32) u96 96),Z737,Z737⟩,⟨Z1507,Z6409,Z1507,Z1507⟩,⟨(R u48 Z2408 48),Z7078,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3353,(R Z7622 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3635,(R Z7760 u111 111),(R u1 Z180 1)⟩,⟨(R u68 Z1012 68),Z5521,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1837 4),(R Z6642 u111 111),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2707,Z7239,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z365 68),Z3854,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1160,Z6014,Z1160,Z1160⟩,⟨(R Z2025 u111 111),(R Z6828 u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2847 117),Z7402,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R (R Z4826 u14 14) u32 32) u78 78) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u27 Z1347 27),Z6258,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z6968 u111 111),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7487 u64 64) u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z5035,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u27 Z1565 27),Z6454,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u48 Z2459 48),(R Z7117 u64 64),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3412,(R Z7649 u111 111),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z3684,Z7792,(R (R Z250 u2 2) u14 14)⟩,⟨(R u117 Z1064 117),(R (R Z5617 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1919,(R Z6688 u64 64),Z1919,Z1919⟩,⟨(R u117 Z2737 117),Z7272,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3882,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,Z6082,Z1182,Z1182⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6873 u64 64),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u57 Z2921 57),Z7426,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z645,(R (R Z4851 u14 14) u78 78),Z645,Z645⟩,⟨(R (R Z1442 u91 91) u96 96),Z6309,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2302,(R Z7006 u111 111),Z2302,Z2302⟩,⟨(R Z3209 u122 122),Z7533,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R Z885 u2 2),(R (R Z5119 u32 32) u96 96),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R Z1603 u96 96),Z6498,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7159,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3469,(R Z7677 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z301,Z3761,Z7821,Z301⟩,⟨Z1103,Z5719,Z1103,Z1103⟩,⟨Z1959,(R Z6730 u64 64),Z1959,Z1959⟩,⟨(R u56 (R u53 Z2754 53) 56),(R Z7304 u111 111),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R (R Z487 u66 66) u78 78),(R (R Z4748 u14 14) u78 78),(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨(R u57 Z1242 57),Z6150,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z6905,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),Z7444,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z714,(R (R Z4893 u14 14) u78 78),Z714,Z714⟩,⟨Z1475,Z6350,Z1475,Z1475⟩,⟨Z2348,Z7037,Z2348,Z2348⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7577 u64 64),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R Z915 u66 66),(R (R Z5241 u32 32) u96 96),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R (R Z1737 u2 2) u42 42),Z6542,(R (R Z1737 u2 2) u42 42),(R (R Z1737 u2 2) u42 42)⟩,⟨Z2609,(R Z7185 u111 111),Z2609,Z2609⟩,⟨Z3531,Z7699,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z3591,Z7739,(R u4 Z153 4)⟩,⟨(R u4 Z982 4),Z5388,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1814 u67 67) u100 100),Z6594,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2669,Z7211,Z2669,Z2669⟩⟩,⟨⟨Z334,Z3823,(R (R Z7852 u64 64) u111 111),Z334⟩,⟨Z1127,Z5974,Z1127,Z1127⟩,⟨Z1995,Z6785,Z1995,Z1995⟩,⟨(R u56 (R u53 Z2809 53) 56),Z7384,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4788 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1320,Z6226,Z1320,Z1320⟩,⟨Z2198,Z6934,Z2198,Z2198⟩,⟨Z3097,Z7474,Z3097,Z3097⟩⟩,⟨⟨Z745,(R (R Z4988 u32 32) u96 96),Z745,Z745⟩,⟨Z1531,Z6418,Z1531,Z1531⟩,⟨Z2412,Z7083,Z2412,Z2412⟩,⟨Z3372,Z7633,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3642,(R Z7765 u64 64),(R u65 Z202 65)⟩,⟨Z1018,(R (R Z5587 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u53 Z1877 53),Z6653,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R (R Z2717 u100 100) u120 120),Z7246,(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩⟩,⟨⟨(R u68 Z372 68),Z3861,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1165,Z6030,Z1165,Z1165⟩,⟨(R Z2029 u111 111),(R Z6838 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u56 Z2875 56),Z7409,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z619,(R (R (R (R Z4832 u14 14) u32 32) u78 78) u96 96),Z619,Z619⟩,⟨(R u27 Z1363 27),Z6270,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u48 Z2248 48),(R Z6979 u111 111),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3179 u64 64),Z7501,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z5048,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1569,Z6470,Z1569,Z1569⟩,⟨(R u48 Z2467 48),Z7126,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3418,Z7658,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z257,Z3729,Z7797,Z257⟩,⟨Z1070,(R (R Z5627 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1939,(R Z6700 u64 64),Z1939,Z1939⟩,⟨(R u117 Z2741 117),(R Z7284 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3886,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u56 Z1195 56),(R Z6098 u64 64),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2083,(R (R Z6882 u64 64) u111 111),Z2083,Z2083⟩,⟨(R u57 Z2928 57),(R Z7431 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4858 u14 14) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1446 u96 96),Z6316,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2316,(R Z7015 u64 64),Z2316,Z2316⟩,⟨(R Z3232 u64 64),Z7553,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z890 u2 2),(R (R Z5126 u32 32) u96 96),(R Z890 u2 2),(R Z890 u2 2)⟩,⟨Z1680,Z6512,Z1680,Z1680⟩,⟨Z2560,(R Z7167 u111 111),Z2560,Z2560⟩,⟨Z3488,(R Z7681 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z306 u3 3),Z3776,Z7833,(R Z306 u3 3)⟩,⟨Z1108,Z5795,Z1108,Z1108⟩,⟨Z1964,Z6738,Z1964,Z1964⟩,⟨(R u53 Z2758 53),Z7316,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4752 u14 14) u78 78),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u121 Z1271 121),(R Z6166 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2164 106),Z6911,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3001 57),(R Z7450 u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z718,(R (R Z4902 u14 14) u78 78),Z718,Z718⟩,⟨Z1481,Z6362,Z1481,Z1481⟩,⟨(R u48 Z2362 48),Z7047,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7587 u64 64),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u27 Z935 27),Z5247,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u106 Z1746 106),Z6550,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2623,Z7190,Z2623,Z2623⟩,⟨Z3546,Z7706,Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43075 ok43075)
