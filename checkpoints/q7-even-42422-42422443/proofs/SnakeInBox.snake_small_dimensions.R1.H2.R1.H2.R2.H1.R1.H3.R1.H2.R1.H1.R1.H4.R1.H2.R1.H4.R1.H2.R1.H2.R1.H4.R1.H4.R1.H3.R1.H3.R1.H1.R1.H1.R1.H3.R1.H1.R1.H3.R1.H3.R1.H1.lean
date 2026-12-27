import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s16438 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1153018271159943182) (lf 155659) (lf 155659)) (lf 103915996995749) (lf 778319) (lf 3408193)) (node (node (lf 10403094675) (lf 8191201146618365050936) (lf 10403094675) (lf 10403094675)) (lf 516143) (lf 1941731) (lf 102266124582956)) (node (lf 99517413499043) (lf 5973286981) (lf 2023669) (lf 138552156323916)) (node (lf 97318390243469) (lf 8781650092016033906830) (lf 9445881521099197104318) (lf 1022424879364341808))) (node (node (node (lf 1384601) (lf 1153022669743390742) (lf 1384601) (lf 1384601)) (lf 11437512784544570687526) (lf 827491) (lf 3424597)) (node (node (lf 12080840853) (lf 1153025970828460092) (lf 12080840853) (lf 12080840853)) (lf 499769) (lf 1941733) (lf 139650460008506)) (node (lf 126455112851618) (lf 5302231115) (lf 2007157) (lf 1022431474018287628)) (node (lf 34637770711055) (lf 186924762071060) (lf 3178765) (lf 855787289937690684))) (node (node (node (lf 11476885643) (lf 1153018272770555942) (lf 11476885643) (lf 11476885643)) (lf 103916399648939) (lf 9003074085041039229092) (lf 3506533)) (node (node (lf 1270046982567772170) (lf 990910678028714046) (lf 1270046982567772170) (lf 1270046982567772170)) (lf 6778626117) (lf 1958119) (lf 9297969755648862617644)) (node (lf 12416524455) (lf 121509793849541) (lf 974935) (lf 124809334915092)) (node (lf 8781442908838841073806) (lf 122609976631495) (lf 3211543) (lf 140754334220348))) (node (node (node (lf 13892722831) (lf 1153024870511509552) (lf 13892722831) (lf 13892722831)) (lf 4094074925) (lf 15638257893) (lf 3219847)) (node (node (lf 122058542629014) (lf 1153043564893814872) (lf 122058542629014) (lf 122058542629014)) (lf 118211393167559) (lf 17248886993) (lf 9297996781644673400884)) (node (lf 11611234443) (lf 44535523106831) (lf 9445872513900345131228) (lf 1022420480512458788)) (node (lf 483379) (lf 14564376728) (lf 3408175) (lf 140752723771472)))) (node (node (node (node (lf 1204363) (lf 7969840194643703595022) (lf 1204363) (lf 1204363)) (lf 134702591025301) (lf 8523604055) (lf 3227973)) (node (node (lf 12013723795) (lf 8191210153817619808312) (lf 12013723795) (lf 12013723795)) (lf 8523341883) (lf 1958091) (lf 1425454)) (node (lf 1026915284316102818) (lf 7047159881) (lf 2007219) (lf 139651802185806)) (node (lf 103915460010125) (lf 1513254010252525640) (lf 3162371) (lf 140752723509296))) (node (node (node (lf 1138699) (lf 1153035863883120662) (lf 1138699) (lf 1138699)) (lf 466985) (lf 1876195) (lf 3490135)) (node (node (lf 14429659287) (lf 990906279847919676) (lf 14429659287) (lf 14429659287)) (lf 1597507) (lf 16980484325) (lf 1687630)) (node (lf 2751782949) (lf 13893214411) (lf 958565) (lf 846754801915494414)) (node (lf 91277957943850287122137102) (lf 48934106488855) (lf 3211535) (lf 891816086956720188))) (node (node (node (lf 147339658502154) (lf 990896382766727206) (lf 147339658502154) (lf 147339658502154)) (lf 105015911211163) (lf 108203214782563847118798886) (lf 3391851)) (node (node (lf 10403111055) (lf 140752253861950) (lf 10403111055) (lf 10403111055)) (lf 112163609419970) (lf 17114718439) (lf 117659287601196)) (node (lf 15637749925) (lf 114912724033677) (lf 139654554501334) (lf 1022424877619511318)) (node (lf 1450033) (lf 135804653068439) (lf 3162395) (lf 1022435875822960708))) (node (node (node (lf 927837190414786698) (lf 1153029268558086192) (lf 927837190414786698) (lf 927837190414786698)) (lf 139100906021045) (lf 15638241449) (lf 3441021)) (node (lf 11208532131) (lf 127008023109831) (lf 1153052362330144976) (lf 9371909858729212428340)) (node (lf 12550758563) (lf 100949364644899552838074382) (lf 2089087) (lf 1044959919126413348)) (node (lf 12550824099) (lf 23220437066) (lf 3522869) (lf 140752723837016)))) (node (node (node (node (lf 1597587) (lf 1153024868632461332) (lf 1597587) (lf 1597587)) (lf 9002839869819446395028) (lf 17114587351) (lf 3260743)) (node (node (lf 7748434236364146507923) (lf 1153035866164822072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 140200551866543) (lf 1663147) (lf 126455917625396)) (node (lf 3154452519) (lf 15638012103) (lf 2023603) (lf 139653278580836)) (node (lf 8707655931444491223180) (lf 14027432137) (lf 3514795) (lf 1022421581366280248))) (node (node (node (lf 5033385995) (lf 1153018271965249562) (lf 5033385995) (lf 5033385995)) (lf 12416614552) (lf 57731139018789) (lf 3473755)) (node (node (lf 12416393367) (lf 8191327249606954909756) (lf 12416393367) (lf 12416393367)) (lf 14161584323) (lf 16980484269) (lf 139652339056726)) (node (lf 3288670245) (lf 13893197963) (lf 16980549813) (lf 1022407285298987028)) (node (lf 97318524477583) (lf 122610110882003) (lf 3326223) (lf 1022435875286089788))) (node (node (node (lf 94567664820362) (lf 7969822198936891752496) (lf 94567664820362) (lf 94567664820362)) (lf 9224218816401005428890) (lf 128108608413863) (lf 3359091)) (node (node (lf 14966546575) (lf 1153043563685855302) (lf 14966546575) (lf 14966546575)) (lf 125358017413317) (lf 16040714415) (lf 102266258800686)) (node (lf 1400875) (lf 121509793800333) (lf 2072701) (lf 846761398985261082)) (node (lf 11879702701) (lf 9076770979996205891734) (lf 3195173) (lf 140752723673156))) (node (node (node (lf 11879456909) (lf 8191327243009885143088) (lf 11879456909) (lf 11879456909)) (lf 1135011022429913260) (lf 892971) (lf 3359103)) (node (lf 12013854883) (lf 1035945575865450695) (lf 1153052362061512880) (lf 117660227125306)) (node (lf 33538393350181) (lf 114912858267791) (lf 1720444884026638398) (lf 1022431475763118118)) (node (lf 33538661834773) (lf 16913244364) (lf 3359035) (lf 1153011673955860492)))) (node (node (node (node (lf 17717329960) (lf 7010555464011580047382) (lf 17717329960) (lf 17717329960)) (lf 4228325399) (lf 778329) (lf 3457359)) (node (node (lf 98966248267922) (lf 999920075904106552) (lf 98966248267922) (lf 98966248267922)) (lf 516157) (lf 7315693613) (lf 125356808634426)) (node (lf 10847144907794660253730) (lf 14564335817) (lf 1859795) (lf 1022413881831981068)) (node (lf 1433647) (lf 14430134419) (lf 3227913) (lf 124809335210040))) (node (node (node (lf 13624254603) (lf 140752253567002) (lf 13624254603) (lf 13624254603)) (lf 1531963) (lf 130307766132933) (lf 3375457)) (node (node (lf 14564139161) (lf 1153043563014766652) (lf 14564139161) (lf 14564139161)) (lf 8338874188302428700867) (lf 7449927727) (lf 2064508)) (node (lf 7046832169) (lf 12249124497688531386436) (lf 8523800663) (lf 1022420479438716948)) (node (lf 105015105904783) (lf 122610110881943) (lf 3277077) (lf 1044938474623098940))) (node (node (node (lf 112161729937549) (lf 7010609521500759752752) (lf 112161729937549) (lf 112161729937549)) (lf 4094124077) (lf 9076870067985174806694) (lf 3539315)) (node (node (lf 14966841495) (lf 140752254009424) (lf 14966841495) (lf 14966841495)) (lf 12027664488512367419458) (lf 16040730801) (lf 9371981913024715604014)) (node (lf 3959775267) (lf 8707854109071898132620) (lf 208915598770236) (lf 1022435873004388378)) (node (lf 797232803100295312) (lf 729175) (lf 3227943) (lf 1022435876628267088))) (node (node (node (lf 1543675923) (lf 1153043562209460272) (lf 1543675923) (lf 1543675923)) (lf 1564735) (lf 811083) (lf 3473791)) (node (lf 55528894341157) (lf 5436416071) (lf 974947) (lf 138550948364346)) (node (lf 97318390292645) (lf 8781650092566125297862) (lf 141304358756543) (lf 140752723427366)) (node (lf 33538661720085) (lf 16913244364) (lf 3506491) (lf 7010429358823966933006))))) (node (node (node (node (node (lf 548875) (lf 990893082621181966) (lf 548875) (lf 548875)) (lf 103916265447589) (lf 1040479) (lf 3547567)) (node (node (lf 12013707411) (lf 1153024871048380472) (lf 12013707411) (lf 12013707411)) (lf 1040447) (lf 1941707) (lf 112161729380396)) (node (lf 125906229436579) (lf 7047028805) (lf 2056437) (lf 139651667968076)) (node (lf 130304007577765) (lf 1712209) (lf 9408965512754617893054) (lf 124809335144496))) (node (node (node (lf 1646745) (lf 7969840199041750106134) (lf 1646745) (lf 1646745)) (lf 1515577) (lf 843875) (lf 3490133)) (node (node (lf 1237015) (lf 1153029269363392572) (lf 1237015) (lf 1237015)) (lf 499761) (lf 2072813) (lf 113263388508236)) (node (lf 126455515512999) (lf 630859) (lf 8389566565) (lf 1022435872064864268)) (node (lf 91276186993368266130636814) (lf 1761367) (lf 3195149) (lf 1022421581634715708))) (node (node (node (lf 13624369291) (lf 990893084231794726) (lf 13624369291) (lf 13624369291)) (lf 103916399648923) (lf 9003074083391570215076) (lf 3408231)) (node (node (lf 12550627475) (lf 8191327250706466537534) (lf 12550627475) (lf 12550627475)) (lf 11953940561512800755778) (lf 2089199) (lf 102266124582956)) (node (lf 15637749927) (lf 121509793849485) (lf 17114783975) (lf 1044959918052671508)) (node (lf 8781505959783715651726) (lf 122609976631447) (lf 3227927) (lf 1022424880303865918))) (node (node (node (lf 11745222795) (lf 7969849220534656024624) (lf 11745222795) (lf 11745222795)) (lf 8389107765) (lf 15638257865) (lf 3375485)) (node (node (lf 122058542629006) (lf 140752388325470) (lf 122058542629006) (lf 122058542629006)) (lf 127008023060679) (lf 17248886961) (lf 8412634130898297126964)) (node (lf 11745452195) (lf 52232238784527) (lf 9445872513900345131196) (lf 1022424878559035428)) (node (lf 12550840499) (lf 119311374549144) (lf 3457327) (lf 124809335472216)))) (node (node (node (node (lf 1335435) (lf 990896381156114446) (lf 1335435) (lf 1335435)) (lf 103915996881045) (lf 8523604047) (lf 3293509)) (node (node (lf 14161207443) (lf 1153025970560024632) (lf 14161207443) (lf 14161207443)) (lf 69823216705583) (lf 1958059) (lf 102266661453876)) (node (lf 1026919682362613922) (lf 13490512069) (lf 2056439) (lf 126458199326806)) (node (lf 130303739076749) (lf 14027448525) (lf 3195139) (lf 140754334122032))) (node (node (node (lf 1006739467) (lf 1153040261929697302) (lf 1006739467) (lf 1006739467)) (lf 3825639465) (lf 1892579) (lf 3359067)) (node (node (lf 14429642899) (lf 8191291220809935880252) (lf 14429642899) (lf 14429642899)) (lf 4765294659) (lf 15906676941) (lf 139651802185806)) (node (lf 3288670247) (lf 13758980291) (lf 7852564533) (lf 1022420479036063758)) (node (lf 105015240155307) (lf 52232641372183) (lf 3244303) (lf 936852083230507068))) (node (node (node (lf 147339658756109) (lf 1153025969352065062) (lf 147339658756109) (lf 147339658756109)) (lf 9224227824150620029098) (lf 108203214782563297027211302) (lf 3457387)) (node (node (lf 12819062935) (lf 1153043563148984382) (lf 12819062935) (lf 12819062935)) (lf 1026932878649893058) (lf 16040911055) (lf 9371909854331165917228)) (node (lf 12416589993) (lf 130306960662733) (lf 2072827) (lf 1022435872735952918)) (node (lf 3288719405) (lf 9076798002144061571270) (lf 3195163) (lf 124809335308356))) (node (node (node (lf 9731956877) (lf 1153030368069730352) (lf 9731956877) (lf 9731956877)) (lf 139100906021037) (lf 1049465172316979368) (lf 3473789)) (node (lf 11476967587) (lf 963883583378350274) (lf 1153052362330144944) (lf 139650057355316)) (node (lf 12550758539) (lf 114912858300615) (lf 1720444884563640414) (lf 140752723410980)) (node (lf 12550824083) (lf 23220437018) (lf 3408183) (lf 1044959923018727518)))) (node (node (node (node (lf 1597603) (lf 7305766418486741418004) (lf 1597603) (lf 1597603)) (lf 9002857884217955877012) (lf 17114587343) (lf 3342663)) (node (node (lf 1220629) (lf 990910677626060856) (lf 1220629) (lf 1220629)) (lf 17114325179) (lf 9224444023323630321834) (lf 1474612)) (node (lf 6912548903) (lf 14027399365) (lf 2056419) (lf 138553901154406)) (node (lf 8707709976289488486540) (lf 14027432081) (lf 3383707) (lf 1022424879901212728))) (node (node (node (lf 9597722763) (lf 1153022670011826202) (lf 9597722763) (lf 9597722763)) (lf 101716906541208) (lf 107598678076773038304280644) (lf 3490139)) (node (node (lf 14563877015) (lf 1153040264479834172) (lf 14563877015) (lf 14563877015)) (lf 13624729795) (lf 15906480301) (lf 1867876)) (node (lf 3825541157) (lf 927853687049044106) (lf 16443547829) (lf 1022413882368851988)) (node (lf 105015240155279) (lf 119311441748167) (lf 3178773) (lf 120958896332860))) (node (node (node (lf 112159850864778) (lf 990893084902883376) (lf 112159850864778) (lf 112159850864778)) (lf 9224227823600260169882) (lf 9076870068535266394310) (lf 3391859)) (node (node (lf 14966841499) (lf 990910679236673616) (lf 14966841499) (lf 14966841499)) (lf 1630279) (lf 17248936169) (lf 7896134300734210031662)) (node (lf 3154485291) (lf 130306960629901) (lf 208915598835820) (lf 1022420479841370138)) (node (lf 11879702673) (lf 9076798002144061472918) (lf 3227941) (lf 1022431477910601798))) (node (node (node (lf 14026940557) (lf 1153040263674527792) (lf 14026940557) (lf 14026940557)) (lf 138551150198964) (lf 909411) (lf 3383707)) (node (lf 12013887651) (lf 1035945575865442498) (lf 1153051262549885104) (lf 9371909862027747311674)) (node (lf 26941055082509) (lf 113813078204559) (lf 14093884494345342271550) (lf 1022435873809694758)) (node (lf 33538930286629) (lf 1810636) (lf 3391803) (lf 1153018271025725452)))) (node (node (node (node (lf 1253521) (lf 7969786155846221561878) (lf 1253521) (lf 1253521)) (lf 3825524759) (lf 778321) (lf 3178833)) (node (node (lf 10201768082) (lf 140752253812792) (lf 10201768082) (lf 10201768082)) (lf 516153) (lf 8389501005) (lf 126456320278586)) (node (lf 127005338427555) (lf 15638077641) (lf 1859763) (lf 846753702403866636)) (node (lf 34637904994343) (lf 117661905731730) (lf 3260681) (lf 1044959920468590648))) (node (node (node (lf 10403045515) (lf 1153018272636338212) (lf 10403045515) (lf 10403045515)) (lf 11584834534455804051498) (lf 134705812644005) (lf 3408225)) (node (node (lf 972878684850667668) (lf 7969930293024530235454) (lf 972878684850667668) (lf 972878684850667668)) (lf 1613893) (lf 8523735119) (lf 2080894)) (node (lf 7046897705) (lf 114912724082885) (lf 1040503) (lf 1022424877485293588)) (node (lf 131403384938639) (lf 135804250415303) (lf 3293461) (lf 1044959920737026108))) (node (node (node (lf 1171471) (lf 7674692308155511570480) (lf 1171471) (lf 1171471)) (lf 8389107771) (lf 1908841) (lf 3252619)) (node (node (lf 14966841487) (lf 1153043564356943952) (lf 14966841487) (lf 14966841487)) (lf 12027736546106405347394) (lf 17248919785) (lf 138550143057966)) (node (lf 11745468587) (lf 8707854107422429315212) (lf 1711436585663037500) (lf 1022413883442593828)) (node (lf 1466419) (lf 5973401673) (lf 3309863) (lf 124809335406672))) (node (node (node (lf 1812111379) (lf 1153049059767681072) (lf 1812111379) (lf 1812111379)) (lf 516155) (lf 811051) (lf 3506559)) (node (lf 10773132750418941878306) (lf 5973286983) (lf 974899) (lf 139650460008506)) (node (lf 97318390292621) (lf 8781587041621250719886) (lf 140204310257855) (lf 1022418282294476848)) (node (lf 93091568025198314593337380) (lf 16913244364) (lf 3522875) (lf 990883187016384526))))) (node (node (node (node (node (lf 286739) (lf 1153022669206519822) (lf 286739) (lf 286739)) (lf 103916265447573) (lf 8523604055) (lf 3178821)) (node (node (lf 14161191059) (lf 7969849224932702535736) (lf 14161191059) (lf 14161191059)) (lf 8523341871) (lf 1941675) (lf 125355869110316)) (node (lf 125906229502117) (lf 5973352521) (lf 2007267) (lf 117661569302606)) (node (lf 103915728511117) (lf 5436465229) (lf 17249067261) (lf 1044959919931719728))) (node (node (node (lf 1646761) (lf 1153024868766679062) (lf 1646761) (lf 1646761)) (lf 466997) (lf 811075) (lf 3408215)) (node (node (lf 152837887811602) (lf 1153030368875036732) (lf 152837887811602) (lf 152837887811602)) (lf 466993) (lf 1941709) (lf 125358016593996)) (node (lf 126455515504802) (lf 647243) (lf 1024117) (lf 140752723214348)) (node (lf 91277957943850287122169894) (lf 52232775721031) (lf 3244301) (lf 882808887701962812))) (node (node (node (lf 7453250302387237781643) (lf 1153022670817132582) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 103916399583387) (lf 1892455) (lf 3457383)) (node (node (lf 12550627467) (lf 1153040264614051902) (lf 12550627467) (lf 12550627467)) (lf 125907840311491) (lf 1958095) (lf 9297996777246626889772)) (node (lf 11879653541) (lf 121510062301381) (lf 17114783959) (lf 140752723279892)) (node (lf 8781505959783715618958) (lf 135804653068487) (lf 3277079) (lf 1022425980218163268))) (node (node (node (lf 13892706443) (lf 990896383437815856) (lf 13892706443) (lf 13892706443)) (lf 8389107757) (lf 15638257833) (lf 3391869)) (node (lf 122058542596238) (lf 118211393151171) (lf 15638077617) (lf 112162266251316)) (node (lf 12550791339) (lf 52232104501263) (lf 9445872513899808129212) (lf 1022431475628900388)) (node (lf 12148170915) (lf 119311374549144) (lf 3309873) (lf 1022439175700070488)))) (node (node (node (node (lf 1597579) (lf 140752253468686) (lf 1597579) (lf 1597579)) (lf 9002857885867424759972) (lf 140202699579599) (lf 3342661)) (node (node (lf 12013756563) (lf 1153030368606601272) (lf 12013756563) (lf 12013756563)) (lf 8523341871) (lf 1859787) (lf 112162266251316)) (node (lf 1026919682631049378) (lf 14027399367) (lf 2023651) (lf 138552827412566)) (node (lf 6936768500368374268044) (lf 114912858316945) (lf 3260675) (lf 846777891659677752))) (node (node (node (lf 1812045835) (lf 140752253534230) (lf 1812045835) (lf 1812045835)) (lf 101716906541208) (lf 1859779) (lf 3391835)) (node (node (lf 117657945956498) (lf 1153035866433257532) (lf 117657945956498) (lf 117657945956498)) (lf 13356277955) (lf 15906676909) (lf 1753174)) (node (lf 3825541159) (lf 13758980235) (lf 958517) (lf 1022424877082640398)) (node (lf 97318524510351) (lf 12618104422856315822150) (lf 3260687) (lf 1022431477239513148))) (node (node (node (lf 112711552835723) (lf 999920074696146982) (lf 112711552835723) (lf 112711552835723)) (lf 9224227824150620029082) (lf 131407277777095) (lf 3285391)) (node (node (lf 14966546583) (lf 999920076843630662) (lf 14966546583) (lf 14966546583)) (lf 125357748953282) (lf 17114718415) (lf 126455380754476)) (node (lf 15637815465) (lf 121510062301325) (lf 2089211) (lf 124809334931478)) (node (lf 3288719401) (lf 8191327264458147414166) (lf 3244315) (lf 1022439174357893188))) (node (node (node (lf 11879456911) (lf 8191291214212866113584) (lf 11879456911) (lf 11879456911)) (lf 139100905971885) (lf 893027) (lf 3506557)) (node (lf 12013838499) (lf 1035941177416278210) (lf 1071986469257216176) (lf 112162668904506)) (node (lf 6862972516324592599178) (lf 122609573945543) (lf 1720444884563640382) (lf 846767996055027750)) (node (lf 837768498751226002) (lf 190221820444698) (lf 3424567) (lf 140752723886174)))) (node (node (node (node (lf 106663500726410) (lf 7674701299961603538964) (lf 106663500726410) (lf 106663500726410)) (lf 3825623063) (lf 139652943757518) (lf 3457357)) (node (node (lf 151736094466066) (lf 8191327247407931654200) (lf 151736094466066) (lf 151736094466066)) (lf 17114325167) (lf 8389501029) (lf 139650057355316)) (node (lf 3154436131) (lf 14564270277) (lf 2056403) (lf 139653412798566)) (node (lf 8707709974640019669132) (lf 941365585509941392) (lf 3178761) (lf 1022431476971077688))) (node (node (node (lf 10403029131) (lf 7969840201240773361690) (lf 10403029131) (lf 10403029131)) (lf 12416516248) (lf 107598678076773038304280612) (lf 3539291)) (node (node (lf 12416393365) (lf 999920076172542012) (lf 12416393365) (lf 12416393365)) (lf 14161600707) (lf 8523735143) (lf 1884262)) (node (lf 7046766629) (lf 1679437) (lf 2023543) (lf 1022418280415428628)) (node (lf 131403519221903) (lf 122610110881991) (lf 3195157) (lf 124809335242812))) (node (node (node (lf 918828891648401546) (lf 8191183127821809025072) (lf 918828891648401546) (lf 918828891648401546)) (lf 1548349) (lf 9076870068535266394278) (lf 3424627)) (node (node (lf 12819030159) (lf 1153040265822011472) (lf 12819030159) (lf 12819030159)) (lf 47834058006599) (lf 17248936145) (lf 117659421818926)) (node (lf 3959791659) (lf 8707854109071898132676) (lf 1711436585663037500) (lf 1022424877887946778)) (node (lf 11879686313) (lf 9076798001593970114710) (lf 3309861) (lf 1022435875957178438))) (node (node (node (lf 14027202705) (lf 999920075367235632) (lf 14027202705) (lf 14027202705)) (lf 138551150198956) (lf 909387) (lf 3408255)) (node (lf 8338730055520019054755) (lf 1646665) (lf 974965) (lf 9371972912422530613306)) (node (lf 33538393350157) (lf 122609439662223) (lf 141304358953183) (lf 124809335062566)) (node (lf 33538930286613) (lf 2064605) (lf 3440955) (lf 1153024868095590412)))) (node (node (node (node (lf 1384593) (lf 990888685111476246) (lf 1384593) (lf 1384593)) (lf 4228177943) (lf 729169) (lf 3244369)) (node (node (lf 98966248267922) (lf 1153043562746331192) (lf 98966248267922) (lf 98966248267922)) (lf 516145) (lf 8389500973) (lf 1523770)) (node (lf 95668787273890) (lf 15638143177) (lf 1728691) (lf 1022420478901846028)) (node (lf 26941189316623) (lf 5973254165) (lf 3293449) (lf 140749837197368))) (node (node (node (lf 11476787339) (lf 1153024869706203172) (lf 11476787339) (lf 11476787339)) (lf 105016045559979) (lf 128108474179749) (lf 3514795)) (node (node (lf 1269787) (lf 990906279982137406) (lf 1269787) (lf 1269787)) (lf 5167980613) (lf 8523735087) (lf 95669054717996)) (node (lf 11342766245) (lf 121510062301387) (lf 7986798679) (lf 1022431474555158548)) (node (lf 7010555477762724118670) (lf 119311441649815) (lf 3326229) (lf 140750105632828))) (node (node (node (lf 148437156880394) (lf 990895283926171696) (lf 148437156880394) (lf 148437156880394)) (lf 33539064504365) (lf 57731273498665) (lf 3449251)) (node (node (lf 104463940632718) (lf 999920078051590232) (lf 104463940632718) (lf 104463940632718)) (lf 12027736550504451858498) (lf 17248919761) (lf 139649654702126)) (node (lf 11611234467) (lf 1695823) (lf 141304224719069) (lf 1022418281489170468)) (node (lf 434227) (lf 14564376776) (lf 3326247) (lf 1022439175163199568))) (node (node (node (lf 1812127763) (lf 7674692312553558081592) (lf 1812127763) (lf 1812127763)) (lf 4228341807) (lf 13355938164704931299370) (lf 3539327)) (node (lf 10773348927599102173218) (lf 7047028807) (lf 811059) (lf 8412679180088710447180)) (node (lf 95119232770189) (lf 8781650092566125297806) (lf 9445881521099734106334) (lf 846773493613166640)) (node (lf 101716973740197) (lf 1826911) (lf 3350935) (lf 7969786151448175050766))))) (node (node (node (node (node (lf 1161964990027153418) (lf 7010609502809062080526) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 101716973625493) (lf 6376054863) (lf 3195205)) (node (node (lf 10403111059) (lf 990896383974686776) (lf 10403111059) (lf 10403111059)) (lf 4228341807) (lf 1958115) (lf 1409068)) (node (lf 810742502202319010) (lf 7047094345) (lf 2007251) (lf 9371909873022863589454)) (node (lf 130304007577741) (lf 5436465225) (lf 17249059068) (lf 140749300326448))) (node (node (node (lf 109962438312080) (lf 1153025968278323222) (lf 109962438312080) (lf 109962438312080)) (lf 3825639465) (lf 811043) (lf 3424599)) (node (node (lf 10268893331) (lf 7969930291925018607676) (lf 10268893331) (lf 10268893331)) (lf 1441185969646010416) (lf 1941677) (lf 1671244)) (node (lf 1384489) (lf 614411) (lf 8389566517) (lf 1022413881966198798)) (node (lf 91277957943850287122169870) (lf 52232775720983) (lf 3162383) (lf 1022424880169648188))) (node (node (node (lf 147337511018506) (lf 7010609516003201613862) (lf 147337511018506) (lf 147337511018506)) (lf 105015911276715) (lf 57731273252903) (lf 3309929)) (node (node (lf 102264984453258) (lf 999920076306759742) (lf 102264984453258) (lf 102264984453258)) (lf 125907840344261) (lf 1958063) (lf 112161729380396)) (node (lf 12416524453) (lf 130306155323589) (lf 16577781975) (lf 846759199962005526)) (node (lf 8781505959233624260750) (lf 122609976533143) (lf 3326231) (lf 1022431477776384068))) (node (node (node (lf 13892968591) (lf 1153025970023153712) (lf 13892968591) (lf 13892968591)) (lf 103916399665325) (lf 15638241481) (lf 3416479)) (node (lf 2617548835) (lf 127007486173379) (lf 17248690353) (lf 117659824472116)) (node (lf 11745452171) (lf 100949364644900102929465358) (lf 9335178535360133824700) (lf 1022435873675477028)) (node (lf 12148170899) (lf 14564262040) (lf 3473717) (lf 1044959922616074328)))) (node (node (node (node (lf 1335443) (lf 1153018271562596372) (lf 1335443) (lf 1335443)) (lf 9002857885867424759956) (lf 14967038159) (lf 3162439)) (node (node (lf 14161240211) (lf 990906279579484216) (lf 14161240211) (lf 14161240211)) (lf 12819325103) (lf 1859755) (lf 125356405981236)) (node (lf 1368103) (lf 14564270279) (lf 2023635) (lf 139652339056726)) (node (lf 8707709976289488486564) (lf 14027448465) (lf 3416479) (lf 1022420481854636088))) (node (node (node (lf 1812062219) (lf 7969786158045244817434) (lf 1812062219) (lf 1812062219)) (lf 12416614568) (lf 1859747) (lf 3440987)) (node (node (lf 10268893333) (lf 990910677894496316) (lf 10268893333) (lf 10268893333)) (lf 13624713411) (lf 16980484301) (lf 138552827412566)) (node (lf 7046766631) (lf 13893198019) (lf 16980549861) (lf 1022431474152505358)) (node (lf 105015240155303) (lf 12618104422856315822102) (lf 3293455) (lf 972880880249536572))) (node (node (node (lf 112711552868493) (lf 7674674293757002055728) (lf 112711552868493) (lf 112711552868493)) (lf 9224227824150619963546) (lf 135805324288167) (lf 3482023)) (node (node (lf 12819062927) (lf 140752253927494) (lf 12819062927) (lf 12819062927)) (lf 125358017388738) (lf 17114718383) (lf 138550008840236)) (node (lf 15637881001) (lf 130306155323533) (lf 2056379) (lf 1022413882771505178)) (node (lf 1369121227842879528) (lf 9076798002144061571222) (lf 3277083) (lf 1044959921273897028))) (node (node (node (lf 14026940559) (lf 1153035865627951152) (lf 14026940559) (lf 14026940559)) (lf 103916332548268) (lf 893003) (lf 3539325)) (node (lf 11476983971) (lf 1035945575462789314) (lf 1153052362329948336) (lf 9371864826031473524794)) (node (lf 1417261) (lf 131405666967751) (lf 1720444884563509310) (lf 1022424878693253158)) (node (lf 1482805) (lf 190221820444698) (lf 3473719) (lf 140753059471464)))) (node (node (node (node (lf 598057) (lf 1153012774138593302) (lf 598057) (lf 598057)) (lf 4228325415) (lf 6376071249) (lf 3490125)) (node (node (lf 99516071190675) (lf 1153040264211398712) (lf 99516071190675) (lf 99516071190675)) (lf 139650796044462) (lf 7315693645) (lf 113262180548666)) (node (lf 6912598055) (lf 15638012101) (lf 2056371) (lf 138001326563388)) (node (lf 8707709976289488437388) (lf 14430134467) (lf 3211529) (lf 1022435875017654328))) (node (node (node (lf 11476770955) (lf 1153024869035114522) (lf 11476770955) (lf 11476770955)) (lf 101716906541208) (lf 107598678076771388835266596) (lf 3318163)) (node (node (lf 14563877013) (lf 140752253845564) (lf 14563877013) (lf 14563877013)) (lf 14161633475) (lf 7449927759) (lf 139653412798566)) (node (lf 3825606697) (lf 44535388872717) (lf 8523800679) (lf 846758100450377748)) (node (lf 96218744414351) (lf 135804653084887) (lf 3227925) (lf 999902478013808700))) (node (node (node (lf 112161729912970) (lf 1153022671488221232) (lf 112161729912970) (lf 112161729912970)) (lf 4094124085) (lf 8781695141208057757862) (lf 3506547)) (node (node (lf 14966513807) (lf 999920077514719312) (lf 14966513807) (lf 14966513807)) (lf 56630687948871) (lf 17248936113) (lf 126455514972206)) (node (lf 3959808043) (lf 8707800064226900869260) (lf 208915598835772) (lf 1022431474957811738)) (node (lf 11879686289) (lf 1777753) (lf 3162407) (lf 1044959921408114758))) (node (node (node (lf 1204243) (lf 140752253747248) (lf 1204243) (lf 1204243)) (lf 138551150149804) (lf 909355) (lf 3441023)) (node (lf 1351717) (lf 4899528773) (lf 958515) (lf 126456320278586)) (node (lf 33538124849165) (lf 131405532684431) (lf 141304358953151) (lf 1044959919260631078)) (node (lf 31339638464533) (lf 16913244364) (lf 3473723) (lf 140752253452300)))) (node (node (node (node (lf 1646737) (lf 1153018271696814102) (lf 1646737) (lf 1646737)) (lf 7986274327) (lf 193520355442768) (lf 3375445)) (node (node (lf 12080816274) (lf 990896384243122236) (lf 12080816274) (lf 12080816274)) (lf 4094107697) (lf 7315497005) (lf 138550948364346)) (node (lf 1035923583082487970) (lf 1663051) (lf 9224480056518695862450) (lf 1022424876948422668)) (node (lf 34637904994319) (lf 186924762071108) (lf 3326217) (lf 140752723574840))) (node (node (node (lf 13624270987) (lf 990888686185218086) (lf 13624270987) (lf 13624270987)) (lf 105016045559963) (lf 9003074085041039229124) (lf 3457381)) (node (node (lf 3959644179) (lf 8191291221909447508030) (lf 3959644179) (lf 3959644179)) (lf 6778593349) (lf 7449731119) (lf 7527082324569524437036)) (node (lf 11879653543) (lf 114912724082829) (lf 974951) (lf 1022435872601735188)) (node (lf 8781505959783715651750) (lf 135804250415255) (lf 3162391) (lf 140752723607612))) (node (node (node (lf 148439304364042) (lf 8191201142220318539824) (lf 148439304364042) (lf 148439304364042)) (lf 68723570860085) (lf 13282128667113555558440) (lf 3187075)) (node (node (lf 122056126677134) (lf 140752254074968) (lf 122056126677134) (lf 122056126677134)) (lf 12027736550504854519879) (lf 15906513073) (lf 102266661453876)) (node (lf 12550774955) (lf 52232238784583) (lf 141304224522429) (lf 846766896543399972)) (node (lf 3959857203) (lf 119311374549144) (lf 3359023) (lf 1044959922079203408))) (node (node (node (lf 10134659219) (lf 990895284463042616) (lf 10134659219) (lf 10134659219)) (lf 8523341883) (lf 1958125) (lf 98967589650476)) (node (lf 10773348927599370633253) (lf 5436416069) (lf 1666396741098553394) (lf 117661435084876)) (node (lf 103915728511141) (lf 8781650092566125265038) (lf 9445881521099734106302) (lf 1022420481317765168)) (node (lf 101716973740181) (lf 778327) (lf 3375425) (lf 990888684574605326))))))
set_option maxRecDepth 524288 in
private def p16438 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26ee32a862f07d126e60a1811c936f02d411641ff83fe02724dac4a90a5e1582163c4ab058e10fa2cec5910b3926b616089ac9367051c11a49b181720f920e1c0b907cd058e0e181c502c604824d7c165049526b632c86469357041410649798c5a163c4bc499b8b1616a249cc32312c518861cf86210c8124861f9856091ef24842ab46618936191c49085528cbf12bc2b1465d899a199232dc3b507c919661cf86578c1a18ba327c4cd0af9193631383ac8c970ab4177464786460fa231ec54d0c9518de2a688f68c5302c411646118a9a24e2219c4210865001e32680068b5b19342d646098c9a1842301c65b0c11176632d85d88b87196c2e145b78cb616da2f4c6030bd1188e31e86288c4318f431146178c7a185a23ec64f08f9183632e86208bfb17f430646138bfa184a303c6370c8d179631b85e48bb718dc2ed45d58c6e17522c5c6610b15175e33086068b9719842e545898cbe16222cfc65f0bad13fe32c84fe8b3b195c27f40198b3e00622cbc59d003116562cb80188b1b165400c40078b1a001a2c5c58b000d10de2108436931f15344c748138716204a4acc4a51335253e2a6894e925715344ac46658a9a199248bc071122d2456268892a9207153c48a49018286240a47fc0b511fd1fc601a89008aff15342bf45818a9a16022bec54d0af9160e2a6858284a7153c12940f5885e03d215cc42d057111662158458888310a422044578856115a22ac42b08a9114e21584528497153c125424d8a9e0932127c54f049d09462a78250888710a422145678a96159a2b2c54b0ac9158e2a585628ac3152c2b0417182ea05c43f845898b12001a01fc03f092526a6177842d056a147a4d3c51f012226824d2c48f02d605a428f8397872e0e6400a49a3915a107445949a1891e12340228932933f220c152886086d70dac15982ec933b0cc40328044902b02e4116437f898a0dfa409c4c506520df23fcc7f9102a0d84409499b898a0e2c27748cd85ae2332224c423097214fc08b84488ce7148c24a85548bbf19cc2ef49998b92030231fc15712c908c60ab82308c33130427545e788120faa295c64f0c311266204856a87670ecc28f443581f21264210852b04c20774112843503f618fc32785e6932f055412c8964931b072c4c6499583ba08941104993891613ba4c8c5e30bed26164c28018809700644c2804a931f130c2bf48f7882225622ffc8f70bfd26360a981a49317193c31f49898a9a153c0d982968b33196c2cc801892ff25fc00c49878162009a0d7c1af023d16fe32f85be8ccf191431846538cce194c27f45b58cc216d24c2c5a30b2d260e03c80a48e0f0ffc20084030e0d17b632e85ec930314ac32ac65d0caa13fa2d3c65f0b4d168e33085a292ff166432d861c8ba7196c2e9497d80de009a4bdc0b9004d25e61f4852508de154a4bbc13101f525d624e82650ab125ce0f581e9126d17ee2fd86030c6925c62a68543099215fa4b7c289129905660aa815901f5192e325857e8c4f1974313496d80ea009a4b5c6030bf51916327864492470a2449149698ada13ee27d823a92cf23dc331496584f6248a4b1c3ff07d1249621189248a6f14dc25a856a92c3052c11b46738ce617fa4afc317004d172632f85c88b37166c00c495d863a009a4adc4a509d1192e288824a88fb192c23e4959898615f2332c5450af9163e2c7866492af059424949558652254e033837c92a3153c0b28291099e092c28885828c5719cc31548f18a9e23c24a7c4c30b01253629d856e87c3157c46543dd87ba008c1f0494b8a9e0a4c2c14949829a07621e9c54f0526130c2c143cd87a6143c1e64947897a14ec146856c928b13141bc4943898a124a4a0c331065e005249fc537096a15b2225c423089524f621584cb05d2151c22c493b865224c249cc5850afd243e215842f023d192623e81a50c92199c2f04633894e243c0c781d1023d16462c8863289eb102c27a85938aa6198c2c9862b11dd13d62058325097613d4497856a8c5b199c3164937865a0cac00a48f591ea18b249ac043056e023c00a4933885a10bc00a46158c9e1852498c4b3121524be33a858f0c5a0fa2496c4290a5e12a4220492b80ce059414781c2925305940e1492782ae0692492c2d70895248e0f0823a924318ac33986628bc7193c2f1491f8bc6193c33c459b8c9a166a48ec2ad05d9246e09e80e90215246609f81af0239245e0c28050810b0214041851e922b078c1254913898e016402884a50072059c24943b187620edc28f4911816a009a481c4510622240a487c13f027a063a486c30b061a0d52485c54f02be124a484c0b9063a241e0a080268133020404c4905810202d404c49038242004c17743c1878a0f0428f49018312014247fc081040e026247ec4b3031d174633085d08ca304f407481208c1f04fc09145f18cbe183a2adc54b095214bc2b144718636009a236c46d0ab6198c2c985f10ca208ec23d84fe88db11b423884ff0476195432e85f491f70f641d648f989a20e0247bc6730be123b6476841e91eb163c33a48f383c6084a21fc429087d23c6126824f0a1212142b348ef864a0fa2476c6710c7123ae162801491d319d42f9c6670be508c60ef823a845f08c4010822e91cf072c25e8285054e15b42ff86718ce619c2179c2b305e523960ab81550d79) (ReplayFast.packedGroup 6 0x13fa526c98b0c61292e477866d8b2219b42ac4a498b0a15822ffc5ff054d291e0aa823a948b053c11a49e98a2208322a9c1e311e6083405a809a895b12b44f4408b8a4a154a044c08b0112147a4d4c32909a226a22d8c6130b61290e23f848906ad0d4e1a98343092529060f4816904a117960a785e4947f111c08c45dd8162050411942df888e046416f86130bb910e621c834705952576242849106b1003e007800b018d179605c895c8b8f184c2e345978992160a0e7c5970bca073a470c41d11c128e6012802107c928b6097804a94570c441784a27899e0a542c04a0f87b21b224d4c4b313ed1b4e1ff84010da5262605c823492d30bf42cc434f896214c42b3433f867e0d3c24949138266166a046c08d0a3d10ee21d810a914f0eec1ef46f7827a0472370c0950002011a362c3bd01591b061d183de8bef020404d45df86da0f1c17545d5806a014a2ddc5d50b751576015805f009215262d185a889f3025450780a488fb13e423e85f70cf225a227cc4f909fa14562b688e90475142e0a2810a848f051c08441fb83ba08940fd41b9943a01f42d585c3014906ce37082590d8106ae13082570d890136262838b065215241be804d0a9e15340338296809b13141c583290a920df4252804d092606e41bc81ab09da053c18881b308d6091c28a850b0bbe08ba28ac577052d142e262838b094a0ca42a4837d035613b40a7804d092600f4518851502ba13141c584a5065215241bc837d035613b40a78311009a124c0d9846b048e06e42ae82970b0a1bdc38986cd12ea259c4cb4247848e08bc28585330aee26944d441b3898a0e2c194854906fa12940268493007a0de40d584ed0622053c1738461144e0b341aa81b30372229c14b48b1945628b2453c58507e90b86458841b114d06ae262838b065215241be8379009a1294271814b00da27bc489849302ba06ac48c857708aa0b82489c4c507160ca42a4898906f915261c584c5094a1524276814b0af201341948235003606ac2a585868a930ca4252838b098a053c06d837b062215241c58329098a036c1bd857905ce11844894a25816a081411b4a1d805e017a489c329098a129402685870a96124c1c5837b0622053c1668357006e06cc11a82970036056c48941b3921608d400d8050809b0ca41c584c5085610a4026814f08d60c4451c404d8a1a144c215842f0a0a0e2c2528329098a13b450e806d0366036c03280d506f21454512804c943b13141c584a509da10ac0a5850d065228741bd4a3d860a1f7a51dc0b5042515761c58329098a157451cc37b01b60de251bc5d50b2d28d60118025046915262a4846a945300745144a33803a006c11b4a25894a0e2c2628577045e177c17084ec8bbf0f040a7831108d614cc519455d888a0ca4252838b098a2894276814f062211ac214854906fa15742a685850aee124c11785330bbe0f04519c9a903fa110a2efca310bbe0f3a518c0b10469177e01e81b9045e05442a6805b04f2088c283851d072e2694075815d00c2244410982551466177c36d8a310da128ce36786c314630784292853f08d928be51586cf145b096c3614a2b84ca096437c45df8972072c0d385df054d15761c584c5094a289427684450622053c285846a8a2b0e5c1e7450b865215241be8429045e08d4299801b016202d42ae82e50a16144428e83ce8a171454285850f092600f40dc8297019e05a404880148a2b0f3c28a84930372269414b455d845e14cc1e082ef06ae110c006810500a1152619485790b0e14bc117840f0782152422181fd0ab928960a58a251453006c11a4a2589c61114252838b098a0b845124a1f82ae069a170c14b065215342bc857706fa27bc17083c106ae05ec2498a1d943a192e011823487830c2c32542e182960ca417282e1004e02c41e785070a3a146450f83c1144f0b341ab4a258296111419484a5071613142c3854b046a008c0d5850d143906ae24981ab052e242c0ec4a2381ce03ea510c18102111a0612b82610d010f061e0849306fa05ec4f74a1f885211041e084930a3e03ac1be803d072d15762a589a90c9615741aa49ef836601b40ec404d86520a5c2a7804d143a124c123823d049227bc4d44a1d885a1464177840f06fa03541e7404d8296007c011830b03b208b41ab890b02be099c0f1804d030224cc109808104a1286e24e85589433057c5098a04942f02dc0504a1582be093a509c50904a128460f58250941f16d42e04a0d80d60162505c1dd13c52826126824f0a22122c2bf4437892e10da503c16504a52816258826b0ac5280e24d85589403132c2a382e908a527fe25e857093fb14942ab49fb8a62158a4fcc15b032527de0ad849293eb133c1488582886f0b0421b49f3820a084a4f8c941092526ae29989aa93df269412849c9899627224f6c533087d27ae23c83e893d3041422049e7822e06924f2c54708a9278e211853f0ca927860f1824c93bf16642d549dd804a00841f345e98922064a27fc5e909fd276e0a0812293b30414256844293af149433049d584d2159a4e9c15f049527460f1851e92ff25fc1c449cf8b2219ec2b74523892a148c2a949cd82be240a4e5c03700a127261748378938f0ac416449c58a8613242be4555893a09942aa49c38a5a19524e0c67107d211d42b549bf8b220faa4dec2ad05d5)) (q (ReplayFast.packedGroup 6 0x17ec3234ac5958a0252565c613003129e64ef8a1c846f01cc11b4197817229e20c6c18d090a065a564c31d07cd0af601585a3057a0122563c1ef0129171e2e382dc958b07bc1174ac3887a11aa560c4a1087d2afe0048050957b11440904abb862e0b3255cc35100a52ade05c8ab5863a0f8a545c2ad06160b2253fc349072929a618a83de947700b40244a378a8a103432e4a2d85f20b62511c14f004d1fae015805e8fcb128427547d7810e02b23d8c03300d6014a3d1c4cd0b011d5e0408756810b021404d46e18b461b823cdc01b03fb007c1f3410b83fa042a3c8c14f08d500e61028904806f00dc01c849286c70d8c02f47838342017209ec13d14d11dee1b0805e8eef0aac22382da8ed301ac028465d899a160a1bbc25704fa08c21b9c40d0cb90d3e136834e836b0dcc1bb8492835b06b40da84928ebb01ec0fb80948eaf02dc04d474f8036007c1f1403d807a06b4034447180ea11c23a1c313068a0b2239cc02f00b91cd6398829b0f451cc615082990f211a6601d89328c971d6420e87568c6710743cb445d8c961d743c781f90e6907ce31987cf05fe1f7a08fc1f9144502be3c1811f0e66146c3c1811f03e6060424780af04a210b4214874f059a1ce43b4851b0a0a0834214878f0f3629fc34982570d3107ce057874f023e12c428287830ac6123c28d81950326142c10787690e561cc2057c783091e12c405781f3032a05140c941f389621e0c057801d0a0a159c39c84870baa0d340f9814509d907ce24781d5031d03fe04d820e815f10a425885050f06047c247851b085e02bc07f801b00e21d0a07fc4b10f06047c057842d085214142b3874f059a1ce4013845d0302175453b834d01fe07cc31982a10f3511762588783023e02bc2148505091e158c28d842f032a042c10780b708b91d3e39c811f096214143c18567091e146c214842f003e008c01282f50e9e02bc07f8743832a042c2fb820e88bb1cc415084e708b91cc63cb84e7083a1e5207fc51b0a0a060453b820d03e603fc150875d03f21a4a0f9c51b0a0a08343c7864b0d2503fe0b781810baa29dc39883510e861cd439d813303e610c407f40af891e146c214842f0a0a064c0c78a77015d1d3e28d848f0f06094408f84b10a0a158c3a787690f1e16140e88299052e1e423b4c51b091e1e0c12884b10a0a158c2c281d105360a8414b87a28ea700b4023474f8f06047c3994739823e12c428287830ac6138c399c7330f1e0a8c3bd473385420a943bf450b885210bc285472b816e0f9a057c20f021501fe057807f0135192e325873903e61cc2325c1f503ee1d8222ec7ad083a1ec208fc11f085610a40a7864b08d508de1a68052823f047c25885050f06158c2b384870a3608dc22e84ed02960604393c22f147608d207fca3701fd18ce18383030f8d117624784e7069a063c53d820703de01cc02980330baa117439c877f0ea61cac09c807b012a16cc2dc85a70c66166a22ec0730baa0a8c399874f00e6014c019807b012a16cc2dc85a7054611743938633943a0bd41ae8a7c846f12c43c185050ac608dc2738a8a846f1e0c08f84b1091e121c215842f02de13b40a581810c661da43bb812901ce08da39ec0b50bed08de3ef8aab083602e43f582370fca07bc3eb80fb05f228da08fc4b10a0a1e0c2b1848f085610bc0b781950326051c53d820709ce07440f7811f145a08d405c8aab0e7a0c1c20e87c90ee61c8c0978337009528b621784b10f06123c0ca8147085614142b1819303a2047c2738429085a05bc55a8335059a0bd418a8aab156e10743908a2d0ee12ade3b98a2d0e452ad6214842d059d1176214842b0d661ad422e859a8e7b1cf43e387210ee20c0c09785990b2a1694370c5b50dc12ace05a823495630d441674aaf840e29ea556c14b04692aae3ef841d0fcd2aa6019806895171e1415187ba8fcb0c3c54547dd8fca1f6420c87dc8fcb107420d87e4954f1cfc20e873c954b17140524aa38046009411b4aa18102027a54fc31315192a76214842b029e11ac011823694f710a42178a7a879f143428c842b085a0f441e7836d05d92a6e18e846a953301841be4a97885610bc0904a958fb610743f14a93885210bc0a4810a95231f441ce87e8951f0ffc1f54a8d885210b41664a8b885610b41da82ee951306740e74a878be608ea3c1c7830abe10a425886b3085210ac5438a8908d60c7418d87e18fd210743f04a8983aa053c3c44a87890e10a421684e909d61fbc0bf876b08621f44542c34515070c4c165493f83aa053c275478384d609b412a8505096215842c2842b0d761a4c34e86b504fe24fc33a85f304621a240e8822f0f052a0605a80a094ff1d7421887928f071e64152878294fb01cc1ca4a7b828e042a3c4c79f054a1e2253cc14f045929de0408a75806a24ca539c585125529c62978566895b14cc25641ed81e207b2362c0b30d8929be15682cc94db05040904a6b80fe02bc0564a6981d2041a533c07100a129960f481690495298e22c89b908a5137e038807506ad136626f84d90925298605e83ee94bf161427f4a5d81660f9a52dc4a309e709a44fd44f189e611fc2784a59899a104c4a54a5785d2151c1e544998a72126252ac96b0cfa15b2529c5850ac529460a281d8949f0cd41f9466588c2130427444ff898619920fdc1fb03ba) (ReplayFast.packedGroup 6 0x278e0f089e294af0f64439464f8826193a2c9c4010b2514ce29986b29393280427089c89333280452b8aff08ad00c633486630c1a18ac1d083eb07d201ec04a8031133216ca5bcc4a51661102e25d840b0ad529363238a4d086d2dde2c88b5a94470c6c51148f3864a12ec4794561894615825bac41114bd194e0ee852d0ca52dce1fa835480bb00ac02e4aef830a2bba5b8c873101e0e744344b6f853a222a5b6c0070b9e030259fc4a5125e146c4b98b3092b70e2c262895a880f101c4774985870e073a496c9850ea51156496813d08a92cc62a78b3e886f14a421b4afd894a2cc24fbc54b13ed042e2c28afc81db03b40854b6b894a13aa5b4c50114e52d9e18c839496cb1da41e08b3096170e2c1bc423381722c2c1194b6381de04925b0c62d12c523e603388f886a7128c263854b015e0d3c0e8815b04da0d4a27cc07909f12d7e0ab823a88af151c22b437b898a0dea4f8c4c513e1295e2078a568cab07842018654887f130421f4af989622be25acc4d116b12d761848598837f056c26381d1037d2d6e201864696b3019c0e0445785d20f520c1c1790306124a229c4c108ad0b8e231854709820b8c2294b5782be07625aac4a709d52c260f182130102154a250c501161110fe2508461087d2d4e280861096a30554491443f887e115a57fc0a9159119564b785150cee11cc32a44f384d2240c24284f288932bfc22445e7897a179c47a8498966f010c06349eb86522cda28ac56b0cee27ac33a428b851612f40ab85148caf0e8432b83e89493016c0e3464d8c9a19da162c48b0325097e16282b88463097c11849e789462922442c851110911f60a981cb13cd0c8625d832108f92d3e58f8882969b0ba42a384cb14c52d1e1348b468b07094c28885828c93108c25c81170c912d2e25185669693130c5994b478a62128c1f98566936b0fcc4da49218a6224824f5c6550c5a27aa5a2c4c5071613b223dc5f308f52d0e20489cf0bcd2d0603388128adb12f42b648e784c2239a57dc0e501c200ec034423195f608c259fc4c712ad2cf645988a3073a2042523c4c7148d2cee18a83e6967304fc0ec4b378716103c4a944fd89fa094a59ac245092511ee23d865296671514208894a92ab130c209838b12a92cc61c5832906ad0b4618982d0965f0a5432ec4130cb92c460218b1086a70d4c0c94b2d84d6274a595c291135d27de25880af13ed2c862a284cf16412ca629784a908852c9e20985969643104459043cb8a8a0f2a592c40111dd2c8e2678b21852a160a58fcaa3038512b623084ac8c3b02542db861c887f2a2c21f446d84b609ec0f0846c8a4b0784292846c89fb057c13b447b88f613f411d424f84a6093c0f18276963b2c64429428f82ca0a3c127446d8a8211b258dc5cb01812c6614d8864962f01ec04a42c78a660b1a58ac4c115e12c4e01a80c68137002404d4b11811a031a2ffc2590bfe097234ac2570d292bfe22d84ac8c03079430044c98992150c22a460182ba2bfa153c601054d27ce29989f2961f008400d81d8961b28a40ec433382960762157c2af0665281e0af81e304ce09424e6c267139912ae29984aa91d70a4450344ab895610fc475844085930abc1644b05851e2c12375c2250dd52c2e01283e290a30a6c14e8850856f0adc1cd4b09827a113c22048eb820623aa583c1d11229254e2688952925f0594147825291e71264204892e80af00d402b40ff83c603fc04088f3048e083a07fc1e30aa60424010814701fd17be11081a50bc617ba4f4c50113d12c160b28902960701841bf4b018e4e083215ac013056a2af257fc10101e9063e253815f031d2bf625186110a02158a4b3c25b02ae19cc4b38964948f056c253849284bb077c12e8a469497100452542df85fa0b7a4d2c54f1349248e29d8922959f095c57e48b180fa2b3a2a8c551116126b629489ac95e707845804abd89922bfa3bbc3030eed047e094811e927f129c49f473584461cd251fc12f147d229e18e88a693db05244f6431186222bca21cc31b08711136188844c8877052421d410b828e042a537c1431579199625086648bbf0c342ef4a1984d62862510c145144118de2a28636835f04fc0d74611898618423b4c0330ed10c2e1858a6e955301ac5544a55862a2a322cbc5430b2d276629989d8937b0c2c4de436b861a0daa48ec30b1239248e1448a5512452c060aa828904752bfe2a18a6295cb079c5724afd84fa17fc1bb49f983a227e257dc96b0cde155a163c467058d2be613689fa940b14c42c28a0492f7052c4bd45eb8ca617ac1104209816a0284104808495ef01cc02c4ac3861a0db417849ed862e2b0a083c10713da042201fc025003e131c0ec403d80da01a401e803e95eb103c1e64af388a20bb2578c4a709d92bbe0388ada95db01cc1a685d495d711fc245818e95d301bc0344471829a11c2021c0430082124a573c04306651136226836f05d92b960f280148def03a437b4743855a1d0a571c06f07292b862628329094a124a56fc49b06460ce256ec545131d27462a789d0838b07940f38940837b071424581bc94e312a45384adb806a0142047c98514750236047808c95b300ac0244ad782fa124a516c2ab14592b561af8a2c95a70cfc0294ad1861e009a3bdc02f0ef52b3e016858d0b2a106c2e485a301821d4c0248acd932e))) (q (q (ReplayFast.packedGroup 6 0x1a443c04047823e1f1c0948057039e1cb42ca85a3032216e4049848708521204217842d0a16091c0f7809500ee000403d80150eaa00d438f804702de1924276424780ae024c2858781085210bc48d810d0ede05bc54441cf823e1f1c0c885b90252015c3c98429085e073c3b186990eaa01ec04a81ef03ea246c549810d0f4e1dbc3e7816f0312273c38f85a30ea5073e0c885b900ae1e4c3ae86990ea9064608f87c70b3604a617a830505f223f43e4411f80ae1e4c15281ce80af1c3c2d18057048e1e0439a811f0ba216d414e82a30f861e9c11f812915b61fc40b780af0ec609cc0f78977000a0252094c11f048e1e0415187a7053a1f0c11f870f0b6a168c24784810e3e04a402386e1000207bc3c7819104dd1cd6039806f0e3e1cb409483f98056011a123c9d700ad073e4eb8780823f1d5403d870f0b6a2b1202bc0930a32146c217842d12fa1dbc08f878102560a743e18057033a1cb40e78247006626ac00a4247839e25f43b7811f0f0204ac3e2871f02521cf20e7c11f0f0225f43b7812b053a1f0c02b819d019e1cb202bc7c50b3216ac2468481039e0a8c0b781290fa21e9c38f87690e5a1ce43aa8057047e0d542af8274825310a4217816f02e6091c3b1411f87f21cb408f871f00561c3c4be876f0f8a1f1c2d187350ec62b6409485990b5607e61c2805e823f0fe4396814b12fa1dbc3e28429085e288403887630252047c0c28aef03b21d540cc89de823f10bc2148a210ec625f43b7870f0ba216d43d381f9023e05bc5338035162e1d521fcc70f0b6a262c3b183f9006624cc03b89170f4e07e404a43f992fa1dbc246848106ae278c05783f90f95278e0a589ef0f8608744ff87489317052c3878429085e29ec0848a2103de05bc370871e8f8b0bd4508470f92fa17043b7898b13c616543a4842b085a0bd4508870f0f9e0bf43e282ef14270e8c4c14a11885210ac508498b931627fc3c0498b8ede04ac214842b0b2a0bd44c587910f9d28463c881f293ff02c455649e3825604bc3c089e30f9d273e09785948d231cec4e7876f0a3610ac282822313fe142c08b8763042207dc34849ff93fe04b410d82170e921f0c06a80cb0e5a1d544efc9df0e7127fe3e884e309ce07ca4fcc7c908321f324c5c2f513160bf447ec8fd0f89142e28d850511ea083c28549e389c61f424ebc4e70fa1245e01989168f1f2abc53d8ac70e751cd6487816f008d1cc639887350f1d273e215842f027e04824e0c081002926ae06a8090933710ac217814302411f7e3ef87d29333266418483070fb1266651e87e6932b10a42168a848fbf1f7c223877093170c0c18487c892fb10ac2178a6c92f329dc1284963840a2a024a3c7ef0fa210c43b5492d81860314499492581a60942334c31d0cd11e26243848109d613bc3c4870f829e1c3a334c14d0cd1243e214842f11751eb638e87a7066e1eb23a2ca910e890d2609f890e85970d2416548fd885610b41de82ee8ecf07dc3b3479f8ed61e7c0fb874491eb10a4217817f11770514084473d8e3e24b43aa4699810e1a62387c31b0cd11c2618c83e68e0b0c644be470391be107446c44fd89fa093236bc53b05062652339c99b00bd199e0298059094e00da32ec2a3053a228230ac4b10acd11de0878a4884bb0c944b18667053d06a613f825c834706a423b81a28bd7077429682250bd5132e25c865c88af08bc4454381896209ac0af8a130acd0a7e29e861483db10ac2a382e90996115c28f8459011207b20d2c29f03490cc61988065070119c613e88668cd310ac214846a857f164433d863512d609fc15f465d850e18fc08b8991034919260a481088c7707a40b4825282a7054c0e586488c3b16145134615896e2492306c09f154228422c9c3f30ac914ce1338a0703c627cc39e89aa87db273c1f6453187b21c3a1c6c38d15310826018820d0412084a291c41b1175141e1948b0a8a07057c13388fc8a03130453144fb894e27e227ac0eb02d911b619e84e8889713a427580750729102e248835487af21a4218883a86f301b40d88b3885cb18ac4e040bf964a23d4205408b85ca0de2018c50916f600c4299808b0ce6198c31580bf07ae1a74219c5210ca90f5e49780bd08060faa1cfc28513fd02fe5bd85330062022c33986630ce20e7a045cb7b04ca022c5bd80310a66125429085050a061a1c27a80bf02be1aa457086a681172dec12d869c80632dec2998495011600c41eb8703094a14c4331862b08660aec592870907160ca45b943a187b20e82219c0310a422dec335898b0a661254219845b0cc618ac1eb87030a62161c4ad8b250e110f5e2998b7b0a4202fa1e5c2890da10e7e4a38688857f15c42b7847709f500c6018853316f612542908592817f148c334860d0cd6185416089d715be105c1cf403196f614cc35485230cd2104c05f85210a0e00c415f899912ce11b436a42bf92ce278c36b403196f614cc28086a90a4619a4306866b0c8a2964209865d017e07bc29085070da200c437889990d3612e429f811708960b4c1e583d507ae03541cf881305821bb2018c3ff07b200c205fcb7b0a6607bc2908501057e2c84591870507fa02fa15fc501165d02fe291897913ae0f6433486630c76107c306862b00622bfc1d083eb057e02fc30e838896f714c435c4aff87b20e7a32ac53b0ca9) (ReplayFast.packedGroup 6 0xf2e21784810a36041c108438588061cfa1b2c58d0b7e284c1ef42e781660f92145c5790b0d012e1d183610ef616c402540498b1a16642d385a50fd60e14024422181d2246209fc13f02390806340868b04b219fa001c36500050716400836110d506960998137107505c626581710795046e110811b15f212c43c081e503ce146c28881db0a2e161435d853b017e1aa4262894113e227dc0a881610d12005425e856d0516069408b86b505ce140208dc5110442071408d86bb0d0e265c2fc85910c9e1aa420386370d59046e28484a30ac6095411081db0a761a1c0aa8af312d6248c145867d096a12ec344896f0d6a1aa4202811b0d5907162c282210d7607940f381db0a761a1c12c8997038a2d44145896b0d4e12ec344867d126e1aa44b7838b07fa254a082c2010a12128c2b18585020a1aea239c40308e61452082c2210f02195439085290cea1acc2f981050643265c34341c584421e040aa8259093e265c491832112d612d4354867d0d6a07144b783fd080a2724356422183c61a720d2c6770bda19e42f181a504411e060f1877584f61a723b9c5430c211dc649b89308edf2964266850d1275192e28d864a8ecf161457c42cd80e60c4c53f40ed887a03b4166851e8ecb01bc05c8a228ec700c44ea475981e20482365c40307fe1b2a3aac3ff0de51d2e58180268e9301b40134745912e107444841438286009a168c8a305a222b232fc65f07e51cfe1ff86e88e7b238446d417782ee10c621886848c83106c20c88d48c4314ec11046178c920832206c40d14bd021610480310042051c042820e886f07ac061824c86730c8c1608437149a188432084170c2e0ce2310c2c10c4210da39dc149029e0842336c49b0cda24e21e8c1df07a10c5e1b68414859b0c5c15882cc8e6b052c0a3818c82fb01cc0be803715a51cbe1288a410a3607ac4f8447388ea11cc4dd472d8e1e100c4df472396ee1c3a390c40312991c7e05b8a688ae701f41d380a488f3051410643718a761c3c2c8840307d211d423c85730ca619d2186c30d06e22b8a387c4030cf62532385cb1b0b51113e22786508dc30cac15c46d7896a1262360c07d01810bb60918125004a004c17643cb8fea05cc41e428d851a0f2a0f4c51703d607a40af89f08d330c644b6411b881e046a1c6c3290719012e17b804a8ba30c3c2e8465b80622742106c0310419084e0188212841f00c4107443b806210ea07fc03101fd18660188b088463149c1184609854a2c622a9c31b0cb50b7e0188552825f04bc16f409580f20252268c3371475000e03c83ab00062a9222cc29b110508460188210866316cc2d3840114390b662328618800716b4304805f00060b620ffc0b503fd046e268854705d2116447c8331023625041cb80ab07a90b3e05b82ce833f067c0ce88488d231ffc3fd819b1015192e28b897312ad00460068011018d18ce1528b6e8c2700ec063446f88de15622e8c3bd0d8a00441774463894a13041c8846309d1171e2488356899721843f98177107511b60ab84ca889711b422545af822e1b5a216c403057e2d6a1e8c42113010f3e16b83ac86170aac00c86130d820b62167ca17006202120e7c00105761d120bac50d0a320f4418683ce8253171c4c1404b85560b62002c2f90b3500060028a55000a10a42168abb0096000409487e7025e25f43b941298002073c0978005025226540ba841d0ee105d64be804a8003012c0028129132a2664214842d06161f640008ab1016a1c8c2fb8759116201fc3a54001861605d43ea8005025226543f38999085210b439f89690b2a16942da82cf066a0d4400087228617001409489951332073c214842d0b2a168c16780050252265420e87dd066a0d4439085af15b203443974001809600140248001012a07bc5518a8c839f001409489951555012e002812900962654214842d059e0d44391841d0e41012e0028129132a26642148aab0ba22a9c0e7879700960c2c3ea404b827600144b485a50b2a16d4214842f085a2a341678025066a0124025800102de02540848766839f001409489951556143428c842b083a1e5409d85af02ea1f4c4b485a507b2073c546872f004a1a6454b83d10fbe1c2a0bac175000916be0028129132a192c2d781750fa516be0168429085a25a42d285af009117460028129132a10a42168a8d059e0c2c01183350bee192c01680490b4a17444b487d5083a1f4a2e8c5d1027618ca094c005153e0014214842d090204a42468359059d174609d81350f2a2abc3b24129800a04a454a45af866a0b3a165c487090213b2123c14f122107ce243848109d1073e214842d059e1f6c19a835115b21c820c8c5db0b5d05d6214830a825310a421683130595026e090877480af0d341fd4005800a015c3e885790a1a18441fa87ca808f026c02840058fa2161c3e580af0abe1e9c002873b091e146c3438259008e1a744bc871e823f0d3457b405780ae001439d89f901f70c6439540578f8e106c3e6404782ee05d43b1890f0f01001600280570f26024c09b81330f02142c3b14005800a1d2403c811f00ae1e4c04984870902011c04a81ef03ee1d8c2858a9309d9011e02b87930b72166c0f9821b13361dba002c11f0f8e015c3c98093025206442dc85950ba2011c3b181f70eba02543aa8077000a03ec53a871f02e6)) (q (ReplayFast.packedGroup 6 0x4214871d0ec205cc3dd41b380020aec240842f028e041a0d5c1ab03650d5e0c3800105761234240835708521eb43b086a50d1a03e434146f38292083230bc51b085210bc057855f0c2d062e0a4820d013100de0c580368ddf0364126418183022942375c073069a199a374c4a314a51b964818a2909291b8e1c583f28dab000415d848d09021d62366c2750eb6078c497873c8ac300c42b046458e3208643224235817228e411a46cb867a0fda35fca150af2286234acb5313cd0d2e1a5833d0765002e005800902c227c2342c84b0efe209a33ecb1f0c6519761a68a7c8cab008c235423f847e09ba322c21d1089092e492824a834f12f40d3461f8d861af423686cc8143028408e4615890a264a050c2d90249027e0e880af0079006e050809f00362afa29ec9b9162a04921acc95d06b225cc12944b988061baa1ddc84710b2067440342e185c2106430a43b38a9e2cd21ccc39903d602420dac3bb07650276011809c82db01a40b681b4858b02bc0af84b1058a11fc24944179132224c20b888e88ef14fc25c8476879f14f41e74615883a22aa2b8c29314b21444596456d929213a225bc22f0c6511f6142856d123e263223bc1170502077411285ee86d30a0425c847c853f12dc16b852b0c8a0da423b829e8acf09dc12545659436280c3634531921a0bc2159c2b315cd0f0657e83c10a0d148611288e6895f12944098b650a0d12560b28b5688f70cf4304427384e609d40f281010421116622c88a088e7195407142e585ca2204152885e88d3146c4878212886711a4233802687a303ac45d43a18626271a1c2c38b098a1f945414317910a2144152886285cb0a8c150885485330b14578428f890a122c276427f8cba218414c886683e30f6435641e980e62bdc4e5833e83bf231c20c88c083530f6436a4193893a125201bc493006e13d20c7c18f0a0a12042b383170f69063e3e381a90a96128c2b2876303be1ffc3ef84d509ce063c0c986cb141e0a8c438419384c20e143ed418f82be063c0be819283bf1f1c0d484a30aca1d8c5a5850907fa07a40ef8531141e07c4478828f04f20364117841d0d1212f40e585710cf2178c4c6810f0cfa139c44782a1115107c606989af0d120a140e587e7113d077e2518763045e22bc150889283531f1c53881a903be1d5437986f507b2205446e89ad082a0a8414c86ef11be224c02688c083bf077c0d486f10352100c0f888150d86098436f41f18a721854290881508e60b9430f86df03e20e820d4c1df035209fc37482570a6222ba13fc1a90d2a20520d4c1a9095e10cc2b341a988f606a40efc031169506a613f8a7108061c3c2c881a90c8e1bf429481de835309fc3878591080614e449c856f0cee19d42f981a907a21afc1ec8259115d11ee13f8615069e1484201870f0b22191c0efc6ff080609fc29c856f0cea1b940ef825708f506a637181a90d0920561ec88ae9017095c21647ff915e106445a47fb915e107445447df8fbe106420d88d28fe30e4c1c880268fcf0a644608865083a139c45e47df91ae107446e472f91be10644714209820208220f4c4150a9e057c25381e90e5e034c4e947db91ba107415188d709ce21d23e6ca0701a627323e3c7cd062f161c46f8299083a106446488d911c60c5c20a88cf01a6036406d835d105a0ea43e347cd8b0e22da304c4d50c11102e253894286b701bc19e8b7900d1013e02783930f990146252849102d6102c1ad839300a1182626e84928bd318242f48b1c8fb30c7418c84f08faf119450047cd894a1f32120c1eb048227c23eac1d503ae009a3e9c3770bf717ec592472184fe100c39082bf0cea11be1f4858f08dd1f462528b448f9f09f45af47cd948613ba32cc659164918e617286388f970a0c1b847c98cea1c8224ac4950d09152656c854900b91f1e406882d037220e23e2c0ab01aa2682094c2f902511f0e15582f705b91e5e03e80a483d3146c0f441ff93b61e5a041c08303fd097e195825e8a0f131428341ed881e07b20a9c28102a5021e072808700291e16433881f0432215a319c6330f0a219a176c45105d90dfe207837e8487153c121892d0a3d0a3620084030d5503d624880f512810a1e14687c3050e1bea3e1c28d0db91e9e20183ff0d611e5e37b812503ca08323cac35b092203d449b47938f2602e41074793841e26cc109478f8296205215ac2b50735111e223887a8f0b0a6c42b44479082111c435477f843a086c4454719904e205c10b88208d23089456743df87be267c150885687af0f5c43d4195832a1a4438c88648eb7093c13a475986ae0fda33ec67d1039015601a80548b8f12142e34045865a011239fc989041d1946328875904211cf60b5806886ab120424683548e33068441f468b8a9a0a4c588468185320a6c43f467f95ca083a33ec853043620fa2f4c29d110d067e0a68748832b067c34841878902123c0ca417b82f6061c24940c7806a0204063447f890617a2162c47f058919563eb80e48317062c56b464f81661f5a1bec37f061e0df2320c001031a1c643bf878502ee1d6a2cbc4131551102e242840a8a03140443e82a3109d0df6266832f86fa0dfc19782ee8a2b165c26781628a030a84152885a8997106c20e88708863190439e436380560d8a1f2c145029608421efc1c90546267a0b9c1730861) (ReplayFast.packedGroup 6 0xcd443b835110d20f5c15582c30c1618142ed85f1147e1ddc0cc835d15520712166c86f029e0434093801d0baa20c42c685a70ef6121a0b8c857004a0154437841b083a21e443983b513610156064802500aa197443b405590ae03241ae814f021a00740938959098a24fc02a8a0d106229e4400410d90f60c1c18182fd10de21a443582cd055a0432064c857029e21ec3f980c902e221e406c80d301b6207c418880106ca0c1c184830305fa21bc439886910d60ed41b64365824e0074012858d1162023c2d3886f066a1fac1ae839482e3215c0a7887b02e20c1c18182fd10de21a4435874310ed05c60938857004a00840a3841910e6032413c859b0b2a16e42e785a302e220c40658757103e0d9440741718fe6215c016875302e2258c407807b162e17fc06040c990ce0a04064412f81a221e2064c867003a009401089071082032410e881e81931fcc093801d004a0084483814f028e20ec42080e710ce123c40080c91062035c43c887b088a169451d841908360cd4439886f16ce0c341ae80670f46114c4358447025e101436c44458bb216644b48119061221ac22285d110e5123e420887b005606843c185ab0bb2046410e8445088e207c2e88b5d10e50c4e18c831316e112360468b12890f1ec4400436d86da26f2182c30505f20bfc439886b10d20dd41da89bc801708dc08f865d094e002a241cb690dd1120613c8480830301c40c0404980560122240c0bd0e5911f620a88ca88ab130423084548323064402e44098a721264204864c88f714ec2a086b085df2c9c51b82ee868f02cc59d433b868e0cec0f9446984f61a82197c4c5065d11760188b008897129c121442f961e22ec246442b88d613a2045c94101160052214c25513f6080201dc03b15d10b2e24a82ca8697029c00a400180020d2a005c0010015102e00086ea87ab000423d43b380020eca0dac001036905b6000816c84130004104417b800205ea0f4c00103d10f46000860887970004205435b80020d6a01bc001006d0906000824087630004345439980021dc21c2c001166d03b600080ec810b0004042417d800205f20c1c00103050b3e00082ce86af0004333435580022cc2021c00100850d2600089a8867f0004523403d800200f219cc00115c10bce000865a835b00040d6408d80020232165c00109b1022600080888583000419f428b80020ec2121c001121507ce000849282eb000428f4117822e05d20ebca1b0c3d073e15582dc8317121424584e8830f127424d8682830b02d4103896082f3089437340a1827e02820bbc13f0a7905d625e847c82e70bcc298410d870a13c2028c15f00a102be13586be8137096c390404f83ae013a04cc17907a1021e241844a808f021c071401b8a520ce2000c01b0132000415d879b13ba026c013831906aa011a04dc01b085610bc05c80b30f321d3410d809a808f000421480470d4d0266000801b152a1f8c1ec839d0e8201fc0ba86ac808f0b04359401b808e026400d80af09ce0d22057c01b0fba026604c801b0a1a14641ee872b061e01fc1ea4099803604340c38173015e243c234845d015e11a404c878f0fb905ce00d810d02e6061c0bb84e70da905de0c281f3069206cc2858176830f043447a851b031608440c3801b02e609dc2af84870a1a15f428c850504de1fb4121848f0a36094c14687a7133a1f141cc8932831704340c3801b02e6061424384810316157c27481b3039d062e0c2850d0a3214140c5824304e9061e08688f50a360b2c10880af02e6000415d84290516061c27389470f3e1a3a165c10d00360b2c27381b306931fb420c87e8859702bc0b986d48517139436a4173821a10a42178a2102e6146c109822f08b9061633484e50fb905ce0868071085210bc510801b0a1a121c28d8481030a047c0b984e90abe161c13b8275042227d419941738cd21f7204cc4810a0a13b200dc047003605cc04c82cb121e0b2c214842f1442139c21586b509f60d2434481170ef1006e1e58173008e144c14580af121e146c106801b06ae123c3068200851705cc04c851303e60a2c3984513879605cc023851b0a0a2abc32044ed89ce158a0d9c07503650f2e023817307ea02bc48784690d1a11720b9c047013205cc47a82cb89ce000415d8429128e1aca0d9c31912f5062e00082bb091e146c13b875b07ca144c1e541738132121c24081730abe13a20b9c099008e05cc36a8487091e120457784e905161d6a0b9c047030a1b5204cc04709ca138c33487e0808f0fd40868047013202bc0c5811f0e6610a455781728317011c1654099890e12042af84ea808f04341fa81b3090214142b1842b0852011c27686170316195404c4047821a0fd40d98047090214142b184e1085202bc2178649091e146c12886f50d4a185a37ac20106ad1a9608684ed816a2912023c4810a0a158c05784290856006c30b80b50f22007c023410d87ea1bf424080af090e10a435284ed021a1bd237ec3f50367157c3c4410d8a3610a421781b302191bd608f81728d4b02bc399851b085210bc32482131539144e0a5850d0a32146c2898505146227bc4d341b38366083a346c90f0a361414320c14b0e4d1236556820c88bb11743494187815e1b520bbc187000210a43df87ef0e4a05dc3b540ad80ee02b20c5c51b0042062a0b9c6410546)))) (q (q (q (ReplayFast.packedGroup 6 0x3648a80670017104c14987a3164e133459984e707ee0df43ef4009846e002c004809c8007000c400804910e600340128830801b000c40080550fe600342e5804910e600e440f807d005a030420c887901b609ec4334055800620043d8804910e6107402a886e804b0344012400d8072207c00188010b820034035808300b202944c1879700ee203c41885d5120a23fc30985030ed101662e0805910ce00e440f821d108200340248873000620043c583a7075221e44358375155206dc0dd808f083a21ba047c2c10619020e2e0863300b301244398039103e000c40080cf01b620c42b98878801b0034024887300062004319841901b621e2006c7f3009221cc01c881f00062004006841910f2034406d883110ce09fc016827b144a1b0408685cc8093000c400804910de106c43c80db00721e1400689888093000c400800d0e0a02dc05c88570c66203c01c881f0006200406780db106221e443b8049061a0cd41a687f3147604342d240498072207c43583ab130613e42e081ef03ea07dc2d188611076056409e821b108100e6001880101ae0322001c04910620164001881f019609fa001c08310f20164024883100721d5c40783df01720f9c17a830f000621aa041c0590092023c4184059809220c401c8757101e01641d18083019a034c40f84f903de19f2041c05907460124418803910ee1d5c407805b10f2020c40f80e5130613e42e081ef0b46106c11f886f02de2bb41fc87f2810700e40248831001a032c4c4863280b30f7401cc0491062016443c80d304fe01244188877010621bc02c887901a618cc01c8b7101470d141f9408f81a609fa041c41d10e5016620c88728093012408a881f014601640cc802f001a020c2e685cf0b8616b43cb805f01ce0d741d1800d0446086c1ef88410416047441d801312260bd416a8170810701240f780bd00b6045406f83fd103e01f40888279014600bc060808f037228742a085ab03c2020c42b83df054208a4105812f1075023e08a881f00fa00bc06080a3001a039c02c84bf022a207c0888279011d012602c8049097e044408a881f04f2028c0068157052626dc42b82250dbe023e0f0821b0542249c4c88b5e8093044408a881f017a016c06f83fd00fa09e40518059033200bc0dc8a1d0b5616a42a085cb0182023c34881e110ae086c1508229108204bc02441578222045440f80bd00b6037c0c4807d00b20664017841506ba28740ab85a8831302f402d811501be207c03e811100b2066401783a308221e5c2e081578b96030411c8296822b01fc0514111814602f402d80e301ba016443381a1108206640068a6b0822047431d828681470164017880f00f6028c40f81110b660cc42e488790182036433841118146207c4078b1703de044406c887908361064437887306262972088c00d0c5218ca051c80f00f60164017810d0b56173402f80c1014617042da87d3162d028e02c8157097e02f402d80a301ba09e403d802f0f2e15040f08691162e16e408889270bde17841508a8682230e8c1ae8111022a166c00382f505aa0aa40b8c2eb10d5043640785b70b862c5c3cb83d903de08941d188730466215a02cc0bd00b61e1c39c85ab0b6e170c02c810f021a207c06e879704f215040b8880f0bd62c5a0b8c08310ae1ce42d485a300b20a844308171034a20ec086881f0b56170c10a87970a8202f402d80dd04f2037c1fe807d0b9600bc0608225025d05c6105813d02b305bc0c487530fe504be1d185d302b2166411d83db0bea21cc313871f075a0bdc4344083801a020c0478207040a1172086c07f00b21ce42d585b7101e2c5c0f7810d0bba18ca086c0d9019321e420d841910de21cc18c8a5c80b31ce42d585b7005e016c00688410d1206f414a80c9101e2c5c0f78059103e036431488790972215a02cc80f0b5616dc58b85a90b9601ec06082570a5a1e1c10f805903f5032600680c901cf2acc42b40c99082086c03f881e811f02d4006822c80b316a42e585ab0b6e1e1c407807b162e1d7406082570ca609ec15340498dee20ea006c0e713ba21cc006883101a6009620c8878801b0094006804900ab0d3443b4049819221bc20d841d10f221cc1da8a38804b003419a805504461fcc0128a3b0b4a170c31980d501b6207c43c807d07fe0292012c8010fe6003419a80c9024e0084012855d011e0d741c3886f094a0b6448e82f110d218dc1818301051a21ec439855310f100360648055024e0074012878b021a20040068395038a0d743f987eb0b5616a42cc812f10ed0036093801d004a21bc0b88049001a0d7453c404980921fca006c05900a6003417583a30556207c1e383bd08610aae03e80a50b8a0a844898861031220ea0e2ca7d06de0d5a0b8c2ff151621a2086c0c9061a21bc3d887f3024e106c43c80d7021904be3a182bd10d1043640f83051161032643b80c907e5039e02a82230c65032643b80c90fe60cd4435812700420094073886f068a21a417b808f106217dc1f38b7081cf21ac17c808f0b1a20c42d380e70fd6106c097880081cf21ac0e2835f025d0326435805504460d341a8886f10d203240e2835f10f2036c06b878481930bfc093858d0be200840128a2d0616295a02ac021003a009442b8907028e053c420883b10f6039c064810d00aa21bc0b8886b059a) (ReplayFast.packedGroup 6 0xdac0f940a1854a1e3204bc0970e52035404ec29d0f41025e2138423033a04642cf858c81130224047c4e70f79022604487ab083a1eba044c9ff0f1a1eac059831501121ee40a6819f12be1ca4038871b07c610941d183b9077a1edc3d483630b622b52044c0b3084e109409d8307011e1d7c0a280270e9201c4394871b0b1a00ac04480ad0b11023e09d80890c9e29ac3a88737011e16ec3ae408f884e10840fb80fc811b108c210813b0612117a044c3bd0f52022417e8aca8113109421183a3077a1ea417e82dc810f0e2c26284a50ada2562012c687004a1ad2041c53b0a41016606284ab01fd0156280841d062d0146251858512410116261844a8087273422b401f894a000400f85790aea0bcc5a4858503c600c4261854d08260fd40218051167e094c0b5804505620e6c04480dd0b2e2ba41ac40518766023415b4043894a000400f85790aea0bcc5a489cd0b0a078c261854d165629941268903086e0b7c02180ff008a0ad44f684aa803f130c00f894a808b0fd40284039899621b2010c0211186107445f40218832148a00fc0010a8a0f7400f858500b1007e000858507ea0004273838b0a8615dc2a2801f02d605945b18ae907ba06540d486d311b9007e2a2800107ba16142708577139a00c4261854d1206093c19d8255158202f402a81930ab2198c315800c80031294261854d003e00e4000894f09fe08f40f9833d07ba1cba000c29300720e441c9838b003e099c52d84c303c6129456e898f0002009c0108a6b0bee021a010c73b07ca2daa000c02112e22b0c13381e30a9a023c02280b10406021c00080c30105023e13381e3041629ac04b83f50106021e36680dc810707a419a824501a20cec3ca812303321fdc2a4880c808b143c0f18211008a03341ee80ba808b099c0f182530c761b340b5810901ba097c1a5403983c600c42a68039008a0a2c27f404587ba00e652d83f50e05007e01c8637003d0106415841d105100e631b84c312b2129427584ef06361534149894f131e25c45048a650a1e28ac02180d100721e4412f80c3002900e618d81e3094a083c106814913da1fc423589d90dc2025c081801503d2010c0b58044803f078c59584c3094a007c5208a0704a20284587842f09222ab401c820d028a07643f884df13da13a200fc04100621294261801f0a860ec200fc54d0986129412481f306560ce402181e3165600c40ff801f0a6618041cc81d5076202042bd867f146a262423580870e5d007e2528b0f155a083c1068081028a00540ec87f10206007c2154041898618f45048041131e143c5328971139a253c0f18b2b082610bc58782c7155a0bc4107825f1381019e135825080cb18e420f406191da15aa026c539168500e623084c88047104c266854d00460e344aa88130716129419c850700ca01842c2800b02da03cc026803904e208040338077844a1a4a033c881083621f2026c02312aa104c40980650a9a13341c68507094a01842c2800b02da004c1998a35009a1f42030c02308262714030404d85de1794026403989ea09d410640238826008c033803904aa120a033c077004500e601c8413004613342c2858105261a7201cc0830072150c0334039882629cc011c00b145e008c590808f0016020c01c809d019225ac33781d68193265c31f86bc813b008c5908a3706e6002c041841305c61f5c5a682e914021384271837f0e96035457a83f1131202dc139885c8073008c1b98b21146e023c209800b0106027449e82e30fae2d341748a010dee03c427084e306fe1d2c06a8af507e2262405b82110071027636d846d0e25019e344846d0d69008e011808f001628bc472896512d619bc03389750d71019e047800b145e008c472896512d619bc3638a030d9d008e20984cd165e0a54513854300ce11cc0118021065e139c0b1408f811e002c04185510d861bb424e8323013a0dcc51b8b2104f21b442b281530cd61a6c2f1893d05d2280408784e10346016c1bf409d801619b4378408f80161a7a041c083013a1b3c04e808f0106002c37c8a37132e17e42c8870d12721c0204ec09d04ca039404e81cb011e020c00581c9082628dc36880670a2a0084239409d8106002c36386c304b6023c51b866d0d91023e073808300161b0c073809d011e0a5435e80c90c7d039e04e808f052a020c00581cb0da203964cb896b0cde286a064c96b0cde159204ec295010602740e586da813b020c367408f8106002c517408388261614513868903961a1a03bc4130c3901864098329099a15344ad858112b20dcc0a689ef02f60f0202cc3f50fbd015635783d907fe2372024c03115ca05d201cc27103562172006ca8f0d59002e006800a804b072c23b400d8ede0a4c012400b801a1a24005841312a22c1c13b400d87ee06641498413099a002c1178a590a222c9c2a6800d02be274c2c183cb018600e42f4817f01e900e630785e8801b0664149800b14b2144420984cd0f462c9c599800d16c6159a006c22f001a00e41ff81788073231c10b884c801b066442188870342066c401885300c2139c0ec8a39082d002e006800b0d11003601c800c801713345998413052600e41fb8199001617a411a828103bd002e01c841305261e8c1fb84cd16662734273800b0fbe018451c81d880730a4c4e6802588262c9c2668b33095d)) (q (ReplayFast.packedGroup 6 0x1bbc005801909ce022403f80530066206c15188228067078c12680db007600cc3fe82a31011014e005807f011201640c7403b906a0a8c4174033847201f401780c10b9e16b402f835d0829006600580890032139c3d382e48033002c00c807f0112063c0f1803304a205ac53580df00a60fca019c019040e186200cc00b00fe02240c7858709ba138427384d503c6153c1098147003200cc01d805987e6030c005807f0112063c270854f00b20f5201dca410146041a005c08503c62cac2a181ff003e00c437482930016240c4f0803b07ee02540ca8688810b153c01881e302ea130c00f83a10526273448189e114ca15fc0428619090a138408340899692022452d81e3011e0232044c1e3011e0944481807f0a9e135427083d1160a032c0448618812b078c03a807b092901660b4815f00b1023e01881e3134a151c29a816502be1a2435d8687022e1ad2046c07f04960fd439740898dee2794125836b079901fe18c81e30e561e4a03dc14b08f101e62c38a2f000901ce13a800480e30a0c234406f85021a22036c7d516a901ae0e68a1e80d30f6429c840311f61024312847516c101762098077045e225200ac2b90029015e2148a2e8053152c014405387160d6a024c517048100ce2a782c48037125c00d402d8ae2002a014c4b1013d00660be81e8802f1914342400995ca01241048396800b00144d18383000a22cc0048811167a0e7445b8345002e0b42002c009102200a44568019104a01e41ee83a3014a13e42e281ef083622e41da88a5000a08ac5a7402987ba0e8c18c80091022006441283e70172220c11284f8801300b441b80291166006441287c1116e268c00487f50066012e1d181f080671e5c2e085a3149e28ea015c02b00622a82016caa1006222dc015c65f07e9002602b811f15f20022014c3dd00521f041db82ce805322e420d8419115a03ec4594019803222e401480b3003222e420d8709115900a620c88b28033006406c88a101620a7455688608033036422c40178ab60fea003c007002e1e9405187b2800f1eac04b800701121ebc3ab873707ba02243d787ab00f61d1c1d183b500561ea2003c7ab00f61d1c3a8807d000e1ca40178018800f1d440038029005a1c6c035801700a61e92003c07b0e8e01f43d580170f4a109c2128589000e16842e7804b0e3601ac019805395721eca025ca3b0ea6106c56680c08057109421181288033005c3d2807b0e8e109c212858b003217041ae8361014a1ea41d189bc8033109c2128672802f006400b87af08421094180802a802f005c3d583190096070c3c6404b802e1eac152808f0ef9005e212842100320bfc16183370e36005c39b833500f61d1c03c8427084a1ec4394879b00a600a42c585a903f1005e21084250032005c3dc830300570b0c19a83f30f65005e05b80170e121eaa00bc02b0f5210842128019002e0b0c19a80b7066e1c6c2fb87510f621ca40258ab4805702dc38b88a7059d005e00b82ff05ee1eac3d480b708e21df401587290eca0282015c0b708e21df418e807b0e8e01b4213842300e61c6c015876d033a064408c402b871e0c440098a6e803318142fe85a70b7a006417a830105fe0c0c17b87af0f561ee43d4802b0efa01a439b807100de01cc394871b00ba1fac0cc819d06ba0bb43b6407180f61d1c05b806d848e050c3c6821b0ed901a603d8747012a07bc11281970f1900ae00c83030f720bfc27287aa803300ac39b85fd00d21ebc00c806d0efa04dc095813902621e343b687b90ebe24241038a3280db17f400c812700d21ebc0158737016e175c34c87ab00da1ca43a4831d0f72273c09a876d0ebe06c437b406d80d21ebc0158737016e180c2d286050be201b43d4807f00e21c6c26887570ea101b62128423015100ae2fe80690f5e18142df85f100f61d1c2138425084601e42c4898307460064036808d0e521df4015871b00e202743c681b312f61eac18787a901530d8416d409d80f61d1c099812d04321d7c3b682210f4101b603d874713060e8c2de8019011a1df403687a1019e1d4458b81ef044e08cc3c6406d80da01ec3a38219043a1e343b681b112121bdc3dc81350ebd023609b81390f1a2adc3dc406980d20e7439b4089883a1eaa034c42300f61d1c30285f101121ea42fe860b0c0e01a405a878d011a1ee400c8133025a04dc3af876d0efa03a422881af04321e82044c3a90f8501a630285fd00d217dc3a840698b7e01ec3a38427084a1e5c03e857307460ea42c487b70f5200a4017802d0e521c6c1ba806b00d2036c3d0821d0eda06c4480877d0f7204e400c407f8bfa2b44093801880f7109c212807f0e6e02243db80d701b2033439487a10ea200bc03d8b6d0b1616a413e87388113022420d84190f561ebc18c82e6811302243d28423074602ac054809d0f6e106c20c87ab0f5e1ef436287a905ee073c2f884e715921df43dc81390b19027603f873701121e941dc839d0f5d025e20d87b68113025c3d580890efa106c04e4097812e0d1c3d74097812e1ee418480890efa04e406a80c4812f02243be87170192025c3b680ad0f52035409b81310f1a1d7c074843b089e03b206ac425084616342f882dd074a02763db80d9013902b6156844d087202b204bc12b012d032617d80c58f520ab42ef84190f6d02b6537845101de) (ReplayFast.packedGroup 6 0x15840038781029a09e4004854b002a035c1bc8063035a005c5948341055d005e1018016802b03745358987014e194410881c713da03ac248816700290066251800704f208e41aa8165063e0ffc00c86650d6a0fa43188591053e19ec35486d700da1aea00cc00909e61a4c34384350d65004601186a8800f001c1ff80090d0e096400880850d750046004868704b208e40118010800f1a7425183ff0032008400386950d761c3c2c889390d4e009434484c706aa0594325831f14c2094a012c0090d261a1c34a80830d75001e003802507fe02f41f586310e5a091425180190012009c2638355063e1aec3b986b500460a7c35440278bc61a2435d80090ee61a1c1b486b4804b001c2af869307fe00641d180090c76009c129815102ca1a241f080290ee60092014c55f00320e8c004841507e60f64043874f1189009e25185110092184423e40078d260ffc00c83a30012042c23d86bb0d0e01342b78075017a19dc003824d03b6270a010c019023613cc13489af049a161434480bd0bce1aea00cc019080a1c3c2c883e9064e101c02685390ade19d42f989390c46012c1d78065075a0be403e80090712186c2e483210181006635d858505260024251805700460024008c69d0d0e1aa40aa85fb12c9002600884b10012006413585850b2500660138009803202f400486ad0d760a0c02640198022008400c80290d261a9c34e880b0d7500a600880948043008405780278ece002435680110d261a9c34e89390c6a25ac1bb86890b0a074414a84b68043004400480190d5a008412a826d0d261a9c34e8939085a18d435d896b06ee1874344402180220064008800907e60f741a787ff0d26095c34e401987e60e02008c0110d761d9c00c86a9064a004435d80090d5a0ffc34981f107ba14b459286590cae18bc15d80930c4e0f3c35a85430b0a24ac4c7804f08c60364013822f0175006600886bb0032002435683ff03e20f7402e401980221d9c35d401180121ab41ff83350a9614ec00886a906920ca4344839f050a12f433c85e300321a741c581f100d2018416982f906f625fc02d806a8033152c0af83388023002447986ac80130024349802116ea004414686bb0d3a1aa412b82bf1649004600480210022142428e854b03da2dd400c4021801200845908411005a0a4c34486a900ee08bc200828111110086004801d8d261f2c35d401196ea004200cc22f0d2601dc35d86b5080612d429b828303ba19e433b852b0bda18842d7810f02261a240ad86bb080605bc2a581bf03a2131c19f81c1063e016c3448b5901b61aa442a898506cd004635d80090d2600440388370802309ac4e9848102be019a004c26d069e12c42a58009003200440f989f7004200dc0bd840b051e046c00e4021869e00a437180090052103c57c854b096200440f9815d02c227dc00c8585052e0a1c01889450116079c0da80208053152c2588009002207cc4fb801915f2161414b826d006200d4014802b0a22151c1db8039146a28a439a89110e4e060c4f98791051d00e64f4818300a900a601a854b0962002400881f302ba05841cb8af90062139c01c802902e900e657c8009002227dc258854b03e6058457480190b0a0a5c14383c901ba02f439686ba806b152c2588009002207cc0ae816113ee006457c8585052e00d4574803b01c500d62a584b1001200444fb801915f2161414b826d0056144401a8385015602041078a2915f500d614b828701c20efc010402b8a9612c4004801103e605740b083970062046c0ba402984da04140c64011891600640048af904da00c42a580110b0a0cfc1e583d10056135c14b829915d62aa407180dd07920f0c082817480230064008826d00be122c0048af9006207bc1d1854b0b0a0cfc1e583d1005605dc26b8287052e0a6424680c7162600d455480ab008e0f1434486a907761fe427c82a3103100660048af904da12c42a58a0503c6057c50387cd048600641e584d700a60b8414682a300710026136834f0012281c02f80c3126e0fca004c489063e0d3c13680090a22143c29a854500be02541948937065a0cac1a18353015611fc14382970052025c0488047017a0ff41f686ba812f020406e409587e60d3a004c34f00120cb41f940098a9609b41a7800906560fca047c4410886119c164407f8a5e12a403f408d8d561adc16b86b080db00b434e40278982009c232806c8113096c2f9858f0f9e13dc2ab408585122bcc474894c80ff1154250843e805b00b4011407b84de0804002407584c21a4a039ca2f00e5017e0f28601020208340a0845c80b3133c49440538eae1e4a01dc011008d00ce2a0859d151d006e07c801a8057134c26d81f2803b08340a7845c801700740f1800b005618541258430803b078c005802b09e21f6401980b7007600744c4802b07bd00ee01382470de500ce0f1800b005613c439d873e805700cc0f1807b005602dc3ab825103fa1252015c00b0e0600cc0f1807b0056061422e402b8066078c01d802b04a100ee0058a5b03c608340b2818b0132060421e85c707ed00ce0f1820f00f600cc503825102ca2c32019c1e3041e01ec37280d30066002c218403383c6083c03d89888017078c2a7807f0112002c00c8a5b006601d403d82cb0d96063a019c019000a0a8c0014019811200640f181f100a6))) (q (q (ReplayFast.packedGroup 5 0x130c00d8255017a011418f802280272b9c00582b30026200c4438abd024a06844214025894e001c117807702be153c129863b12e6002c44385e903a204fc01e86891086068440140218d52005400386bb0a7612ec2b586750b1e004401080050aad008e008802111ee0fba003c00702be099c4818293002d00660e880188043149c349400d8806003200dca6513a607ac1cc401985220162000c00107a500560008293131d0036002800d0f910016001826304ca1a4c3438255000a281c00082f300be24d40224005802e001a001c01100061a7404d86ba8007000c34e825b16421ab43ba852480071a74344827d0006259c3598231000a12b4349400584fa08c434980890c86259c35a84490d65000e00a80030d3a096c00286890c7e25ac33789fc800b001400a869d04b60a54007889f16420a74340885d09ce08d43fd400d8c5a11ba000c00d0002006400d85430d6a002c3b783ff0d5223bc317801f14161a4a000c0190002004400685430d6a006c2a283ff0cc21a9c3b784b302e62334354400d803200442a185450a221ad434385550cd6198c2f1862b06d21a2400688ea8033004400d85270d26006400f86870d4e099433640198022149c34982931399000600880210002149c349801f0015003605e800c800300842ba857b003614440058001045e006403b86930f3a02f40ee8032804315d42a283dd03e2237a00dc5450d59000e00180788033000c27e40178006161a00ac00304e9004600186b8801f000c1fa400b80060fda004c00304ed001e133800a800b01cc001c00300121a1a001c0030d5a00145ba86bb0a7602fa002c0030d5a00142a586a90672054420686bb000e072c4f58688800f100c354840f1682204c344805b050a0e7c48f81a6800b1a9c002800700a21aea003c5690e462d1c0384005800a1f2c34940058d261a9c00d852d093e0c8c00286b30b0a26d2002c4a304c20024388852f00fe1c542118a0b0a7e054c2fa81fb0dba265c07b86fb011e0d52001c007001e001414e8002801f161400a4005800e003c2c280070746002400284c709821314261803f0d121c1c20a82f1050a023446840058946001c13c83a3000a13a400a8971129e2b0c3ba800704f225c400484f300ee08bc44686b505ae004200ac007001f0a0c35d4005800e01bc272814d08b6001c13c8019000a01c44b8846b153628d414d8744800b116c2728019000e01c42a584e50cca002422d801900f6128c02b8005000e1e040a68279074618444a7850f00460054066800f070a04840408017042208d4020827b043a1a6c12e8696802b1394332846703a610cc25183a305e2) (ReplayFast.packedGroup 2 0x3c117807710fd001e003800b07fa000400e400b802600b42a7801300321a241a4800700ee08bc00b800b11350066009835d000e08e40cc8077045e005c037889d0086034c06c80db10662084402807d005e1c2c50e4013800e01dc1178021002e130c02282930002009406880190d12004c00380170526)) (q (ReplayFast.packedGroup 1 0x600180070002007c35d4001800e00140018009002e000401683fd0f9a15940c386630c56191c52586a28013000c00a86ba800f000c00380050012) (ReplayFast.packedGroup 0 0x4400082830019)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16438 : (runProg 6 (evenMask 217) (s16438,get4 s16438 0) p16438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h46 h60 h64 h78 h91 h96 h106 h109 h112 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4037 u14 14) u60 60) u78 78) u124 124)
  have u66 := (R (R (R (R Z4038 u14 14) u60 60) u78 78) u124 124)
  have u3 := (R (R (R (R Z4039 u14 14) u60 60) u78 78) u124 124)
  have u67 := (R (R (R (R Z4040 u14 14) u60 60) u78 78) u124 124)
  have u27 := (R (R (R (R (R Z4810 u14 14) u60 60) u78 78) u91 91) u124 124)
  have u42 := (R (R (R (R (R Z4865 u14 14) u60 60) u78 78) u106 106) u124 124)
  have u45 := (R (R (R (R (R Z4880 u14 14) u60 60) u78 78) u109 109) u124 124)
  have u48 := (R (R (R (R (R Z4886 u14 14) u60 60) u78 78) u112 112) u124 124)
  have u15 := (R u48 (R u32 (R u16 Z768 16) 32) 48)
  have u12 := (R u48 (R u32 (R u16 Z777 16) 32) 48)
  have u8 := (R u48 (R u32 (R u16 Z778 16) 32) 48)
  have u41 := (R u57 (R u45 (R u42 Z2089 42) 45) 57)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u79 := (R (R (R (R (R Z4748 u14 14) u15 15) u60 60) u78 78) u124 124)
  have good : Claims4 f s16438 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6981 u64 64),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1319,(R u48 (R u45 Z2403 45) 48),Z3615⟩,⟨⟨(R u65 Z418 65),Z7694,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u32 (R u27 Z1558 27) 32),(R u117 Z2738 117),(R (R Z4754 u14 14) u78 78)⟩,⟨Z895,(R u4 Z1833 4),(R u121 Z2930 121),(R (R Z5705 u60 60) u124 124)⟩,⟨Z1114,Z2029,Z3261,Z6462⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z7247 u64 64),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u27 Z1363 27),(R u57 (R u53 Z2512 53) 57),Z3710⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R Z7740 u64 64),(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,(R u32 (R u16 Z1618 16) 32),(R u120 (R u117 Z2780 117) 120),(R (R Z4825 u14 14) u78 78)⟩,⟨(R (R Z967 u67 67) u91 91),(R u53 Z1874 53),Z2946,Z6006⟩,⟨Z1146,(R (R u42 (R Z2159 u41 41) 42) u46 46),Z3372,Z6533⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z7577 u64 64),(R u65 Z218 65),(R u65 Z218 65)⟩,Z1478,Z2608,Z3782⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z7787 u46 46),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,(R u42 Z1729 42),(R u120 (R u117 Z2833 117) 120),Z5086⟩,⟨(R u68 Z1004 68),Z1955,(R u57 (R u27 Z3015 27) 57),(R Z6154 u46 46)⟩,⟨Z1178,Z2226,Z3424,(R Z6568 u64 64)⟩⟩,⟨⟨⟨(R u79 Z316 79),(R Z7651 u64 64),(R u79 Z316 79),(R u79 Z316 79)⟩,(R u32 Z1511 32),(R u120 Z2693 120),Z3868⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R Z7847 u64 64),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,Z1796,(R u120 Z2902 120),Z5338⟩,⟨(R u117 Z1059 117),Z1984,Z3205,Z6362⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R Z2291 u106 106) u112 112) u124 124),Z3538,(R Z6670 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6996,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1330,(R u45 Z2413 45),Z3635⟩,⟨⟨(R u65 Z427 65),Z7702,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u27 Z1566 27),(R u117 Z2744 117),(R (R (R (R Z4781 u14 14) u60 60) u78 78) u124 124)⟩,⟨(R Z913 u66 66),(R u4 Z1838 4),(R u121 Z2934 121),(R (R Z5751 u60 60) u124 124)⟩,⟨Z1119,(R (R Z2053 u8 8) u56 56),Z3317,(R Z6490 u64 64)⟩⟩,⟨⟨⟨Z175,(R Z7282 u64 64),Z175,Z175⟩,(R u32 (R u27 Z1399 27) 32),(R u121 (R u117 Z2538 117) 121),Z3722⟩,⟨⟨(R u79 Z526 79),(R Z7755 u46 46),(R u79 Z526 79),(R u79 Z526 79)⟩,Z1659,(R u117 Z2784 117),(R (R (R (R Z4856 u14 14) u60 60) u78 78) u124 124)⟩,⟨(R u4 Z973 4),(R u117 Z1900 117),(R u57 (R u42 Z2954 42) 57),Z6061⟩,⟨Z1154,Z2198,Z3384,Z6541⟩⟩,⟨⟨⟨(R (R (R Z250 u2 2) u8 8) u14 14),(R Z7601 u46 46),(R (R (R Z250 u2 2) u8 8) u14 14),(R (R (R Z250 u2 2) u8 8) u14 14)⟩,Z1487,Z2635,Z3803⟩,⟨⟨(R u79 Z742 79),(R (R Z7793 u46 46) u64 64),(R u79 Z742 79),(R u79 Z742 79)⟩,(R (R Z1760 u66 66) u106 106),(R u117 Z2843 117),(R (R Z5162 u60 60) u124 124)⟩,⟨(R u68 Z1012 68),Z1963,(R (R Z3050 u91 91) u124 124),Z6202⟩,⟨Z1182,Z2234,Z3441,Z6610⟩⟩,⟨⟨⟨(R Z330 u67 67),(R Z7666 u64 64),(R Z330 u67 67),(R Z330 u67 67)⟩,Z1533,(R u120 Z2705 120),Z3876⟩,⟨(R u65 Z840 65),Z1808,(R u120 Z2906 120),Z5389⟩,⟨(R u117 Z1067 117),Z2003,Z3211,Z6394⟩,⟨(R u121 Z1279 121),(R (R (R u45 (R Z2316 u41 41) 45) u46 46) u61 61),Z3570,(R Z6686 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7136 u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1338,(R u79 Z2446 79),Z3647⟩,⟨⟨Z436,(R Z7722 u64 64),Z436,Z436⟩,Z1594,(R u117 Z2751 117),(R (R Z4794 u14 14) u78 78)⟩,⟨(R u27 Z922 27),(R u68 Z1854 68),(R u121 Z2938 121),(R (R Z5861 u60 60) u124 124)⟩,⟨Z1125,(R u120 Z2068 120),Z3337,Z6498⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z7342 u64 64),(R u1 Z193 1),(R u1 Z193 1)⟩,(R (R (R Z1443 u91 91) u96 96) u124 124),Z2576,Z3738⟩,⟨⟨(R u68 Z580 68),Z7760,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u65 Z1694 65),(R u117 Z2788 117),(R (R Z4875 u14 14) u78 78)⟩,⟨(R u4 Z982 4),(R u117 Z1913 117),(R u121 Z2979 121),Z6114⟩,⟨Z1161,Z2216,Z3390,Z6550⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z7638,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,Z1498,Z2649,Z3833⟩,⟨⟨(R u79 Z746 79),(R Z7831 u64 64),(R u79 Z746 79),(R u79 Z746 79)⟩,(R (R Z1764 u66 66) u106 106),(R u117 Z2848 117),(R (R Z5232 u60 60) u124 124)⟩,⟨Z1023,Z1968,Z3158,Z6253⟩,⟨(R u120 Z1212 120),Z2239,Z3489,(R Z6626 u64 64)⟩⟩,⟨⟨⟨(R u68 Z372 68),Z7679,(R u68 Z372 68),(R u68 Z372 68)⟩,(R Z1548 u96 96),(R u53 Z2725 53),Z3880⟩,⟨(R u65 Z851 65),(R Z1816 u67 67),(R u120 Z2910 120),(R (R Z5556 u60 60) u124 124)⟩,⟨Z1087,Z2010,(R (R Z3235 u61 61) u64 64),Z6426⟩,⟨Z1294,(R (R (R Z2395 u106 106) u109 109) u112 112),Z3589,(R Z6805 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u4 (R (R Z158 u2 2) u3 3) 4) u8 8) u12 12),Z7229,(R (R (R u4 (R (R Z158 u2 2) u3 3) 4) u8 8) u12 12),(R (R (R u4 (R (R Z158 u2 2) u3 3) 4) u8 8) u12 12)⟩,(R u27 Z1347 27),(R u48 (R u16 Z2461 16) 48),Z3684⟩,⟨⟨(R (R Z487 u66 66) u78 78),(R Z7727 u46 46),(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,(R u32 (R u16 Z1609 16) 32),(R u53 Z2760 53),(R (R Z4820 u14 14) u78 78)⟩,⟨(R Z940 u3 3),(R u68 Z1862 68),(R u121 Z2942 121),Z5982⟩,⟨Z1129,(R u121 Z2125 121),Z3353,(R Z6518 u46 46)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z7394 u46 46) u64 64),(R u65 Z208 65),(R u65 Z208 65)⟩,Z1447,Z2598,Z3758⟩,⟨⟨(R u68 Z592 68),(R Z7767 u64 64),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1706,(R u53 Z2819 53),(R (R (R (R Z4901 u14 14) u60 60) u78 78) u124 124)⟩,⟨(R u4 Z989 4),(R Z1945 u46 46),(R u57 Z3011 57),Z6130⟩,⟨Z1169,Z2222,Z3417,Z6561⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z7643,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,(R u32 Z1502 32),Z2665,Z3841⟩,⟨⟨(R u79 Z750 79),(R (R Z7839 u46 46) u64 64),(R u79 Z750 79),(R u79 Z750 79)⟩,(R Z1787 u3 3),(R u120 Z2895 120),Z5306⟩,⟨(R u53 Z1041 53),Z1974,(R (R (R Z3182 u46 46) u61 61) u64 64),Z6274⟩,⟨(R Z1229 u96 96),(R u48 (R u42 Z2243 42) 48),Z3501,Z6654⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z7686 u64 64),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1553,(R u53 Z2731 53),Z3884⟩,⟨Z882,(R u4 Z1825 4),(R u57 Z2920 57),(R (R Z5584 u60 60) u124 124)⟩,⟨Z1103,Z2024,Z3247,(R Z6446 u64 64)⟩,⟨Z1305,(R (R (R Z2399 u78 78) u106 106) u109 109),Z3595,Z6892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z6988 u46 46),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1325,(R u48 (R u45 Z2404 45) 48),Z3620⟩,⟨⟨(R u65 Z421 65),(R Z7696 u64 64),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u32 (R u27 Z1560 27) 32),(R u117 Z2740 117),(R (R Z4756 u14 14) u78 78)⟩,⟨Z899,(R u4 Z1834 4),(R u121 Z2931 121),(R (R Z5706 u60 60) u124 124)⟩,⟨Z1115,Z2030,Z3263,(R Z6478 u46 46)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z7252,(R u68 Z172 68),(R u68 Z172 68)⟩,Z1394,(R u57 (R u53 Z2518 53) 57),Z3713⟩,⟨⟨Z493,(R Z7747 u64 64),Z493,Z493⟩,(R u32 (R u16 Z1620 16) 32),(R u120 (R u117 Z2781 117) 120),(R (R Z4838 u14 14) u78 78)⟩,⟨(R (R Z968 u67 67) u91 91),(R u53 (R u45 Z1879 45) 53),(R u57 Z2951 57),Z6010⟩,⟨Z1150,Z2189,Z3373,Z6534⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z7584 u46 46),(R u65 Z219 65),(R u65 Z219 65)⟩,Z1479,Z2611,Z3786⟩,⟨⟨(R u79 Z637 79),Z7788,(R u79 Z637 79),(R u79 Z637 79)⟩,(R Z1735 u2 2),(R u120 (R u117 Z2834 117) 120),(R (R Z5112 u60 60) u124 124)⟩,⟨(R u68 Z1006 68),Z1959,(R u121 Z3036 121),Z6162⟩,⟨Z1179,Z2228,Z3425,Z6570⟩⟩,⟨⟨⟨(R u79 Z321 79),Z7655,(R u79 Z321 79),(R u79 Z321 79)⟩,(R u32 Z1513 32),(R u120 Z2698 120),Z3873⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R (R Z7850 u46 46) u64 64),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,Z1799,(R u120 Z2903 120),Z5357⟩,⟨(R u117 Z1062 117),Z1986,Z3206,Z6370⟩,⟨(R u121 Z1268 121),(R (R Z2292 u106 106) u124 124),Z3540,(R Z6674 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7005 u46 46),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1331,(R u45 Z2415 45),Z3639⟩,⟨⟨(R u65 Z428 65),(R Z7704 u64 64),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1568,(R u117 Z2745 117),(R (R Z4785 u14 14) u78 78)⟩,⟨(R Z914 u66 66),(R u68 Z1848 68),(R u121 Z2935 121),(R (R Z5808 u60 60) u124 124)⟩,⟨Z1121,(R u120 Z2059 120),Z3319,(R Z6492 u64 64)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z7286 u64 64),(R u1 Z176 1),(R u1 Z176 1)⟩,(R u32 Z1405 32),(R u121 (R u117 Z2544 117) 121),Z3733⟩,⟨⟨(R u79 Z532 79),Z7756,(R u79 Z532 79),(R u79 Z532 79)⟩,(R u1 Z1663 1),(R u117 Z2785 117),(R (R Z4858 u14 14) u78 78)⟩,⟨(R u4 Z976 4),(R u117 Z1903 117),(R u57 Z2955 57),Z6062⟩,⟨Z1157,Z2207,Z3385,Z6545⟩⟩,⟨⟨⟨(R (R (R Z254 u2 2) u8 8) u14 14),(R Z7604 u64 64),(R (R (R Z254 u2 2) u8 8) u14 14),(R (R (R Z254 u2 2) u8 8) u14 14)⟩,Z1495,Z2639,Z3806⟩,⟨⟨(R u79 Z743 79),(R Z7795 u64 64),(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z1761 u66 66),(R u117 Z2844 117),Z5164⟩,⟨(R u68 Z1013 68),Z1964,(R u121 (R u117 Z3136 117) 121),Z6214⟩,⟨(R u32 Z1184 32),Z2236,Z3443,(R Z6614 u46 46)⟩⟩,⟨⟨⟨(R u68 Z361 68),(R Z7672 u64 64),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1535,(R Z2716 u124 124),Z3877⟩,⟨(R u65 Z843 65),(R Z1813 u67 67),(R u120 Z2907 120),(R (R Z5416 u60 60) u124 124)⟩,⟨(R u117 Z1069 117),Z2004,(R (R Z3232 u61 61) u64 64),(R Z6398 u64 64)⟩,⟨(R u121 Z1280 121),(R (R (R u45 (R Z2318 u41 41) 45) u46 46) u61 61),Z3574,Z6702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7138,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1339,(R u79 Z2447 79),Z3651⟩,⟨⟨Z440,(R Z7723 u46 46),Z440,Z440⟩,(R u79 Z1595 79),(R u117 Z2752 117),(R (R (R (R Z4796 u14 14) u60 60) u78 78) u124 124)⟩,⟨(R u27 Z926 27),(R u68 Z1857 68),(R u121 Z2939 121),(R (R Z5866 u60 60) u124 124)⟩,⟨Z1126,(R u120 Z2072 120),Z3341,Z6502⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z7352 u64 64),(R u65 Z202 65),(R u65 Z202 65)⟩,(R (R Z1444 u91 91) u124 124),Z2581,Z3739⟩,⟨⟨(R u68 Z581 68),(R Z7762 u64 64),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u65 Z1698 65),(R u117 Z2789 117),(R (R (R (R Z4891 u14 14) u60 60) u78 78) u124 124)⟩,⟨(R u4 Z984 4),(R Z1919 u109 109),(R u121 Z2981 121),Z6122⟩,⟨Z1163,Z2217,Z3412,(R Z6553 u46 46)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),(R Z7639 u46 46),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,Z1499,Z2660,Z3835⟩,⟨⟨(R u79 Z747 79),(R Z7833 u46 46),(R u79 Z747 79),(R u79 Z747 79)⟩,Z1765,(R u120 Z2890 120),Z5259⟩,⟨(R u53 Z1027 53),Z1970,(R (R (R Z3179 u46 46) u61 61) u64 64),Z6254⟩,⟨(R u120 Z1218 120),Z2240,Z3491,Z6630⟩⟩,⟨⟨⟨(R u68 Z373 68),(R Z7681 u64 64),(R u68 Z373 68),(R u68 Z373 68)⟩,(R (R Z1549 u78 78) u96 96),(R u53 Z2726 53),Z3881⟩,⟨(R u65 Z854 65),(R Z1817 u67 67),(R u120 Z2911 120),Z5558⟩,⟨Z1088,Z2016,(R Z3237 u61 61),Z6430⟩,⟨Z1299,(R (R (R (R Z2396 u78 78) u106 106) u109 109) u112 112),Z3591,(R Z6828 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),Z7233,(R u68 Z168 68),(R u68 Z168 68)⟩,(R u27 Z1349 27),(R u48 (R u16 Z2463 16) 48),Z3689⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),(R (R Z7729 u46 46) u64 64),(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,(R u32 (R u16 Z1612 16) 32),(R u53 Z2761 53),(R (R Z4821 u14 14) u78 78)⟩,⟨Z956,(R u68 Z1863 68),(R u121 Z2943 121),Z5989⟩,⟨Z1134,(R (R Z2131 u106 106) u109 109),Z3355,Z6526⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z7511 u64 64),(R u65 Z212 65),(R u65 Z212 65)⟩,(R Z1469 u61 61),Z2601,Z3759⟩,⟨⟨(R Z595 u80 80),Z7782,(R Z595 u80 80),(R Z595 u80 80)⟩,Z1712,(R u53 Z2820 53),(R (R (R (R Z4902 u14 14) u60 60) u78 78) u124 124)⟩,⟨(R u4 Z990 4),Z1951,(R u57 (R u27 Z3012 27) 57),Z6138⟩,⟨Z1174,Z2223,Z3418,Z6562⟩⟩,⟨⟨⟨Z281,Z7646,Z281,Z281⟩,(R u32 Z1504 32),Z2666,Z3854⟩,⟨⟨(R u79 Z751 79),(R Z7841 u64 64),(R u79 Z751 79),(R u79 Z751 79)⟩,(R Z1788 u3 3),(R u120 Z2896 120),(R (R Z5310 u60 60) u124 124)⟩,⟨(R u117 Z1053 117),Z1975,(R (R Z3183 u46 46) u61 61),Z6354⟩,⟨Z1235,(R u48 Z2247 48),Z3505,(R Z6658 u46 46)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z7687 u64 64),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u32 (R u27 Z1554 27) 32),(R u53 Z2732 53),Z3885⟩,⟨(R Z885 u2 2),(R u4 Z1827 4),(R u57 Z2922 57),(R (R Z5585 u60 60) u124 124)⟩,⟨Z1105,Z2026,Z3256,Z6450⟩,⟨Z1310,(R (R (R Z2400 u78 78) u106 106) u112 112),Z3596,(R Z6967 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6991 u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1326,(R u48 Z2407 48),Z3632⟩,⟨⟨(R u65 Z422 65),Z7700,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u32 Z1562 32),(R u117 Z2741 117),(R (R Z4762 u14 14) u78 78)⟩,⟨Z908,(R u4 Z1836 4),(R u121 Z2932 121),(R (R Z5722 u60 60) u124 124)⟩,⟨Z1116,(R u48 Z2032 48),(R u120 Z3292 120),Z6486⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z7256 u64 64),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u32 (R u27 Z1395 27) 32),(R u57 (R u53 Z2524 53) 57),Z3718⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z7753 u64 64),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,(R u32 (R u16 Z1623 16) 32),(R u120 (R u117 Z2782 117) 120),(R (R Z4843 u14 14) u78 78)⟩,⟨(R (R Z969 u67 67) u91 91),(R u53 (R u45 Z1885 45) 53),(R u57 (R u42 Z2952 42) 57),(R Z6026 u64 64)⟩,⟨Z1151,Z2194,Z3375,Z6537⟩⟩,⟨⟨⟨Z225,(R Z7587 u64 64),Z225,Z225⟩,Z1481,Z2613,Z3789⟩,⟨⟨(R u79 Z639 79),(R Z7790 u64 64),(R u79 Z639 79),(R u79 Z639 79)⟩,Z1744,(R u120 (R u117 Z2835 117) 120),Z5113⟩,⟨(R u68 Z1008 68),Z1961,(R u121 Z3037 121),(R Z6166 u64 64)⟩,⟨Z1180,Z2232,Z3427,Z6602⟩⟩,⟨⟨⟨(R u79 Z322 79),(R Z7656 u46 46),(R u79 Z322 79),(R u79 Z322 79)⟩,(R u32 Z1515 32),(R u120 Z2699 120),Z3874⟩,⟨(R (R u79 Z756 79) u80 80),Z1802,(R u120 Z2904 120),(R (R Z5360 u60 60) u124 124)⟩,⟨(R u117 Z1064 117),Z1995,Z3208,Z6378⟩,⟨(R u121 Z1270 121),(R (R Z2293 u112 112) u124 124),Z3550,Z6678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7033 u46 46) u64 64),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1336,Z2444,Z3641⟩,⟨⟨(R u65 Z430 65),(R Z7717 u64 64),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u27 Z1571 27),(R u117 Z2747 117),(R (R Z4787 u14 14) u78 78)⟩,⟨(R Z915 u66 66),(R u68 Z1851 68),(R u121 Z2936 121),(R (R Z5814 u60 60) u124 124)⟩,⟨Z1123,Z2060,Z3323,Z6493⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z7289 u46 46) u64 64),(R u1 Z180 1),(R u1 Z180 1)⟩,(R (R Z1441 u91 91) u96 96),(R u121 (R u117 Z2550 117) 121),Z3735⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R Z7758 u64 64),(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,(R u65 Z1689 65),(R u117 Z2786 117),(R (R (R (R Z4873 u14 14) u60 60) u78 78) u124 124)⟩,⟨(R u4 Z978 4),(R u117 Z1907 117),(R u57 (R u42 Z2956 42) 57),Z6070⟩,⟨Z1158,(R Z2210 u41 41),Z3386,Z6546⟩⟩,⟨⟨⟨Z264,(R Z7627 u46 46),Z264,Z264⟩,Z1496,Z2645,Z3823⟩,⟨⟨(R u79 Z744 79),(R Z7827 u46 46),(R u79 Z744 79),(R u79 Z744 79)⟩,(R (R Z1762 u66 66) u106 106),(R u117 Z2846 117),(R (R Z5184 u60 60) u124 124)⟩,⟨(R u68 Z1015 68),Z1965,(R u121 (R u117 Z3142 117) 121),(R Z6218 u46 46)⟩,⟨(R u32 Z1187 32),Z2237,Z3445,Z6618⟩⟩,⟨⟨⟨(R u68 Z366 68),Z7675,(R u68 Z366 68),(R u68 Z366 68)⟩,Z1544,(R u53 Z2722 53),Z3878⟩,⟨(R u65 Z845 65),(R Z1814 u67 67),(R u120 Z2908 120),(R (R Z5529 u60 60) u124 124)⟩,⟨Z1070,Z2008,(R (R Z3233 u61 61) u64 64),Z6409⟩,⟨(R Z1282 u91 91),(R (R (R u45 Z2319 45) u46 46) u61 61),Z3575,(R Z6706 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z7139,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,(R u27 Z1344 27),(R (R Z2448 u109 109) u112 112),Z3675⟩,⟨⟨(R (R (R Z461 u2 2) u12 12) u14 14),Z7724,(R (R (R Z461 u2 2) u12 12) u14 14),(R (R (R Z461 u2 2) u12 12) u14 14)⟩,(R u79 Z1599 79),(R u53 Z2758 53),(R (R Z4798 u14 14) u78 78)⟩,⟨(R u27 Z928 27),(R u68 Z1859 68),(R u121 Z2940 121),(R (R Z5867 u60 60) u124 124)⟩,⟨Z1127,(R Z2078 u112 112),Z3351,Z6510⟩⟩,⟨⟨⟨(R u65 Z206 65),Z7357,(R u65 Z206 65),(R u65 Z206 65)⟩,(R (R (R Z1445 u91 91) u96 96) u124 124),Z2582,Z3741⟩,⟨⟨(R u68 Z586 68),(R Z7763 u46 46),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u65 Z1700 65),(R u53 Z2817 53),(R (R (R (R Z4895 u14 14) u60 60) u78 78) u124 124)⟩,⟨(R u4 Z986 4),Z1924,Z2999,Z6126⟩,⟨Z1165,Z2220,Z3413,(R Z6554 u46 46)⟩⟩,⟨⟨⟨(R Z277 u66 66),Z7640,(R Z277 u66 66),(R Z277 u66 66)⟩,Z1500,Z2661,Z3837⟩,⟨⟨(R u79 Z748 79),(R Z7836 u64 64),(R u79 Z748 79),(R u79 Z748 79)⟩,Z1770,(R u120 Z2893 120),(R (R Z5282 u60 60) u124 124)⟩,⟨(R u53 Z1032 53),Z1971,(R (R Z3180 u61 61) u64 64),Z6262⟩,⟨(R u120 Z1221 120),Z2241,Z3495,Z6634⟩⟩,⟨⟨⟨(R u68 Z379 68),(R Z7682 u46 46),(R u68 Z379 68),(R u68 Z379 68)⟩,(R (R Z1550 u78 78) u96 96),(R u53 Z2728 53),Z3882⟩,⟨Z859,Z1818,(R u57 Z2914 57),Z5576⟩,⟨Z1090,Z2021,Z3243,(R Z6434 u46 46)⟩,⟨Z1300,(R (R (R (R Z2397 u78 78) u106 106) u109 109) u112 112),Z3593,(R Z6847 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),(R Z7234 u46 46),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u27 Z1358 27),(R u48 (R u16 Z2472 16) 48),Z3691⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R Z7731 u64 64),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,(R u32 (R u16 Z1614 16) 32),(R u53 Z2762 53),(R (R (R (R Z4823 u14 14) u60 60) u78 78) u124 124)⟩,⟨(R (R Z964 u67 67) u91 91),(R u68 Z1864 68),(R u121 Z2944 121),Z5990⟩,⟨Z1135,(R u42 Z2151 42),Z3357,(R Z6529 u64 64)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z7530 u64 64),(R u65 Z213 65),(R u65 Z213 65)⟩,Z1475,Z2602,Z3763⟩,⟨⟨Z599,(R Z7783 u46 46),Z599,Z599⟩,(R u42 Z1723 42),(R u53 Z2821 53),(R (R Z5070 u60 60) u124 124)⟩,⟨(R u68 Z999 68),Z1952,(R u57 Z3013 57),Z6146⟩,⟨Z1176,Z2224,Z3420,(R Z6565 u64 64)⟩⟩,⟨⟨⟨(R (R (R Z302 u3 3) u8 8) u15 15),(R Z7648 u46 46),(R (R (R Z302 u3 3) u8 8) u15 15),(R (R (R Z302 u3 3) u8 8) u15 15)⟩,Z1505,Z2670,Z3861⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z7843 u46 46),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,(R Z1789 u3 3),(R u120 Z2899 120),(R (R Z5311 u60 60) u124 124)⟩,⟨(R u117 Z1056 117),Z1977,Z3196,Z6358⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z2289 u106 106) u112 112) u124 124),Z3506,Z6662⟩⟩,⟨⟨⟨(R u1 Z398 1),Z7691,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u32 Z1555 32),(R (R u53 Z2736 53) u61 61),Z3886⟩,⟨(R Z888 u2 2),(R u4 Z1828 4),(R u57 Z2927 57),Z5674⟩,⟨Z1108,Z2027,Z3258,Z6453⟩,⟨Z1316,Z2401,Z3613,Z6977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z6992,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1328,(R u45 Z2412 45),Z3633⟩,⟨⟨(R u65 Z424 65),(R Z7701 u46 46),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u27 Z1564 27),(R u117 Z2742 117),(R (R (R (R Z4765 u14 14) u60 60) u78 78) u124 124)⟩,⟨(R Z911 u66 66),(R u4 Z1837 4),(R u121 Z2933 121),Z5724⟩,⟨Z1118,(R u48 Z2035 48),(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z6489 u64 64)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R Z7264 u64 64),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,(R u27 Z1396 27),(R u57 (R u53 Z2525 53) 57),Z3719⟩,⟨⟨(R u79 Z520 79),Z7754,(R u79 Z520 79),(R u79 Z520 79)⟩,(R (R u32 Z1628 32) u64 64),(R u120 (R u117 Z2783 117) 120),(R (R (R (R Z4846 u14 14) u60 60) u78 78) u124 124)⟩,⟨Z970,(R u53 (R u45 Z1891 45) 53),(R u57 Z2953 57),Z6054⟩,⟨Z1153,Z2196,Z3382,Z6538⟩⟩,⟨⟨⟨(R (R (R Z249 u2 2) u8 8) u14 14),Z7588,(R (R (R Z249 u2 2) u8 8) u14 14),(R (R (R Z249 u2 2) u8 8) u14 14)⟩,Z1484,Z2623,Z3799⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z7791 u46 46),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,Z1750,(R u120 (R u117 Z2836 117) 120),(R (R Z5135 u60 60) u124 124)⟩,⟨(R u68 Z1010 68),Z1962,(R u121 Z3039 121),Z6193⟩,⟨Z1181,Z2233,Z3430,Z6606⟩⟩,⟨⟨⟨(R u79 Z327 79),(R Z7659 u64 64),(R u79 Z327 79),(R u79 Z327 79)⟩,Z1531,(R u120 Z2704 120),Z3875⟩,⟨(R u1 Z814 1),Z1803,(R u120 Z2905 120),(R (R Z5387 u60 60) u124 124)⟩,⟨(R u117 Z1065 117),Z2001,Z3209,Z6382⟩,⟨(R u121 Z1271 121),(R (R (R Z2294 u106 106) u112 112) u124 124),Z3568,Z6682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7117 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1337,(R u79 Z2445 79),Z3642⟩,⟨⟨(R u65 Z431 65),(R Z7719 u46 46),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u79 Z1593 79),(R u117 Z2748 117),(R (R Z4793 u14 14) u78 78)⟩,⟨Z917,(R u68 Z1853 68),(R u121 Z2937 121),(R (R Z5815 u60 60) u124 124)⟩,⟨Z1124,(R u120 Z2066 120),Z3331,Z6494⟩⟩,⟨⟨⟨(R u1 Z186 1),Z7338,(R u1 Z186 1),(R u1 Z186 1)⟩,(R (R (R Z1442 u91 91) u96 96) u124 124),(R u121 (R u117 Z2551 117) 121),Z3737⟩,⟨⟨(R u68 Z574 68),(R Z7759 u46 46),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u65 Z1692 65),(R u117 Z2787 117),(R (R Z4874 u14 14) u78 78)⟩,⟨(R u4 Z980 4),(R u117 Z1909 117),(R u121 Z2977 121),Z6078⟩,⟨Z1160,(R Z2212 u41 41),Z3388,Z6549⟩⟩,⟨⟨⟨Z270,Z7637,Z270,Z270⟩,Z1497,Z2648,Z3830⟩,⟨⟨(R u79 Z745 79),(R (R Z7829 u46 46) u64 64),(R u79 Z745 79),(R u79 Z745 79)⟩,(R (R Z1763 u66 66) u106 106),(R u117 Z2847 117),(R (R Z5190 u60 60) u124 124)⟩,⟨(R u68 Z1016 68),Z1966,(R u121 (R u117 Z3149 117) 121),Z6246⟩,⟨(R (R Z1205 u8 8) u56 56),Z2238,Z3446,Z6622⟩⟩,⟨⟨⟨(R u68 Z367 68),(R Z7677 u64 64),(R u68 Z367 68),(R u68 Z367 68)⟩,(R (R Z1547 u78 78) u96 96),(R u53 Z2724 53),Z3879⟩,⟨(R u65 Z849 65),(R Z1815 u67 67),(R u120 Z2909 120),Z5531⟩,⟨Z1076,Z2009,(R (R Z3234 u61 61) u64 64),Z6418⟩,⟨Z1288,(R (R u45 (R Z2321 u41 41) 45) u61 61),Z3577,(R Z6710 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),(R Z7226 u64 64),(R u4 Z157 4),(R u4 Z157 4)⟩,(R u27 Z1346 27),(R u48 Z2459 48),Z3677⟩,⟨⟨Z469,(R Z7726 u64 64),Z469,Z469⟩,(R (R Z1601 u91 91) u96 96),(R u53 Z2759 53),(R (R Z4815 u14 14) u78 78)⟩,⟨(R u27 Z935 27),(R u68 Z1860 68),(R u121 Z2941 121),Z5914⟩,⟨Z1128,(R u121 Z2123 121),Z3352,Z6514⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z7361 u64 64),(R u65 Z207 65),(R u65 Z207 65)⟩,(R (R Z1446 u96 96) u124 124),Z2585,Z3756⟩,⟨⟨(R u68 Z587 68),(R (R Z7765 u46 46) u64 64),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u65 Z1703 65),(R u53 Z2818 53),(R (R Z4897 u14 14) u78 78)⟩,⟨(R u4 Z987 4),Z1937,(R u57 Z3010 57),Z6129⟩,⟨Z1167,Z2221,Z3415,Z6557⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),(R Z7642 u64 64),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,(R u32 Z1501 32),Z2662,Z3840⟩,⟨⟨(R u79 Z749 79),(R Z7837 u46 46),(R u79 Z749 79),(R u79 Z749 79)⟩,Z1782,(R u120 Z2894 120),(R (R Z5304 u60 60) u124 124)⟩,⟨(R u53 Z1038 53),Z1973,(R (R (R Z3181 u46 46) u61 61) u64 64),Z6270⟩,⟨(R u120 Z1224 120),Z2242,Z3498,Z6646⟩⟩,⟨⟨⟨Z387,(R (R Z7684 u46 46) u64 64),Z387,Z387⟩,(R (R Z1552 u78 78) u96 96),(R u53 Z2729 53),Z3883⟩,⟨Z864,(R u4 Z1822 4),(R u57 Z2918 57),(R (R Z5578 u60 60) u124 124)⟩,⟨Z1093,Z2022,Z3244,Z6442⟩,⟨Z1302,(R (R (R Z2398 u78 78) u109 109) u112 112),Z3594,(R (R Z6880 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z170 68),(R Z7237 u64 64),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u27 Z1361 27),(R (R u48 (R Z2475 u46 46) 48) u64 64),Z3707⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),(R Z7737 u46 46),(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,(R u32 Z1617 32),(R u53 Z2763 53),(R (R Z4824 u14 14) u78 78)⟩,⟨(R Z966 u67 67),Z1871,(R u121 Z2945 121),Z5998⟩,⟨Z1137,(R (R u42 (R Z2157 u41 41) 42) u46 46),Z3359,(R Z6530 u64 64)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z7574 u46 46),(R u65 Z214 65),(R u65 Z214 65)⟩,Z1476,Z2607,Z3780⟩,⟨⟨(R u45 Z618 45),Z7784,(R u45 Z618 45),(R u45 Z618 45)⟩,(R u42 Z1726 42),(R u53 Z2822 53),Z5076⟩,⟨(R u68 Z1002 68),Z1954,(R u57 (R u27 Z3014 27) 57),Z6150⟩,⟨Z1177,Z2225,Z3422,(R Z6566 u64 64)⟩⟩,⟨⟨⟨(R (R (R Z303 u3 3) u8 8) u15 15),Z7649,(R (R (R Z303 u3 3) u8 8) u15 15),(R (R (R Z303 u3 3) u8 8) u15 15)⟩,Z1507,(R Z2690 u60 60),Z3866⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R (R Z7845 u46 46) u64 64),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,(R Z1790 u3 3),(R u120 Z2901 120),(R (R Z5337 u60 60) u124 124)⟩,⟨(R u117 Z1058 117),Z1982,Z3200,Z6361⟩,⟨(R u57 Z1242 57),(R (R Z2290 u106 106) u112 112),Z3536,Z6666⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z7693 u46 46),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u32 Z1557 32),(R u117 Z2737 117),(R (R Z4752 u14 14) u78 78)⟩,⟨(R Z890 u2 2),(R u4 Z1831 4),(R (R u57 (R Z2929 u41 41) 57) u61 61),(R (R Z5677 u60 60) u124 124)⟩,⟨Z1113,Z2028,Z3259,Z6454⟩,⟨Z1317,(R u48 (R u45 Z2402 45) 48),Z3614,(R Z6978 u46 46)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16438 ok16438)
