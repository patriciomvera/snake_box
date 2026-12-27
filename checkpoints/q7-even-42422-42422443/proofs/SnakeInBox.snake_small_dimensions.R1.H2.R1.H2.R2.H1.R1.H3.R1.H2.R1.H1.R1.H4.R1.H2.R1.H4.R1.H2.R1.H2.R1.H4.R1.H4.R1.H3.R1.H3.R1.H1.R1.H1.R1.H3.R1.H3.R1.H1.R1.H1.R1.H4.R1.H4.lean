import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s33793 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117656670355510) (lf 155653) (lf 155653)) (node (lf 3959775243) (lf 1144039658134208566) (lf 3959775243) (lf 3959775243)) (node (lf 62127843434513) (lf 140752723673156) (lf 62127843434513) (lf 62127843434513)) (node (lf 17248886969) (lf 828753601639153702) (lf 17248886969) (lf 17248886969))) (node (node (lf 1006739467) (lf 8926396506) (lf 1006739467) (lf 1006739467)) (node (lf 6936804533563976614036) (lf 9371972923417646891086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 7969840193544191967244) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326221) (lf 140753058922600) (lf 3326221) (lf 3326221))) (node (node (lf 83418980840614172431630340) (lf 113257214492700) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 17114325179) (lf 9372081023002843512934) (lf 17114325179) (lf 17114325179)) (node (lf 64328477483077) (lf 738678309751390228) (lf 64328477483077) (lf 64328477483077)) (node (lf 3211591) (lf 1153049060572987452) (lf 3211591) (lf 3211591))) (node (node (lf 14966546583) (lf 9298086853637220974644) (lf 14966546583) (lf 14966546583)) (node (lf 14027399365) (lf 1022435873004388378) (lf 14027399365) (lf 14027399365)) (node (lf 8523735119) (lf 8191102048734865047574) (lf 8523735119) (lf 8523735119)) (lf 3187075))) (node (node (node (lf 1204363) (lf 927843783054671879) (lf 1204363) (lf 1204363)) (node (lf 16040468623) (lf 954865383100809274) (lf 16040468623) (lf 16040468623)) (node (lf 14430134467) (lf 1022439175700070488) (lf 14430134467) (lf 14430134467)) (node (lf 1711436586065756268) (lf 891813892027105336) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1155211) (lf 1135032459349426276) (lf 1155211) (lf 1155211)) (node (lf 3825655833) (lf 1135023662652194900) (lf 3825655833) (lf 3825655833)) (node (lf 53332287332377) (lf 999920072951316492) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293463) (lf 7010609516003201613862) (lf 3293463) (lf 3293463))) (node (node (lf 14429659287) (lf 1135024762163740700) (lf 14429659287) (lf 14429659287)) (node (lf 14161584323) (lf 124809334849548) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 990882087907393556) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408215) (lf 7969930296323065118788) (lf 3408215) (lf 3408215))) (node (node (lf 2617548835) (lf 1026919677798645812) (lf 2617548835) (lf 2617548835)) (node (lf 13893197963) (lf 124809469231198) (lf 13893197963) (lf 13893197963)) (node (lf 958547) (lf 1153043560464629782) (lf 958547) (lf 958547)) (lf 98964972404764))) (node (node (node (lf 122887) (lf 963883579015348302) (lf 122887) (lf 122887)) (node (lf 3691421747) (lf 1135009369001033786) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237829) (lf 1152999579327774732) (lf 121510599237829) (lf 121510599237829)) (node (lf 14093884496544902398014) (lf 882809991307231294) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5436219409) (lf 1026919677798285340) (lf 5436219409) (lf 5436219409)) (node (lf 105016045559987) (lf 8486529212276024311894) (lf 105016045559987) (lf 105016045559987)) (node (lf 16980353237) (lf 990876589946519566) (lf 16980353237) (lf 16980353237)) (node (lf 3309863) (lf 1153030368069730352) (lf 3309863) (lf 3309863))) (node (node (lf 14563877013) (lf 1144039658134208540) (lf 14563877013) (lf 14563877013)) (node (lf 56630687948871) (lf 140752723230734) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257833) (lf 990896381558767636) (lf 15638257833) (lf 15638257833)) (node (lf 3375457) (lf 999920077514719312) (lf 3375457) (lf 3375457))) (node (node (lf 15369412773) (lf 1026922976333217846) (lf 15369412773) (lf 15369412773)) (node (lf 1695823) (lf 1044959919260631078) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 990893083426488346) (lf 1728691) (lf 1728691)) (lf 126452897726492))) (node (node (node (lf 1187975) (lf 1144030862511161428) (lf 1187975) (lf 1187975)) (node (lf 64325524299797) (lf 8412679181188222074958) (lf 64325524299797) (lf 64325524299797)) (node (lf 52232775721043) (lf 891800696545394700) (lf 52232775721043) (lf 52232775721043)) (node (lf 3227907) (lf 999907979665588294) (lf 3227907) (lf 3227907))) (node (node (lf 10403094675) (lf 927843783054671900) (lf 10403094675) (lf 10403094675)) (node (lf 8389107765) (lf 139646433362010) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 990896381156114446) (lf 17114587351) (lf 17114587351)) (node (lf 3473723) (lf 999920075904106552) (lf 3473723) (lf 3473723))) (node (node (lf 33537050976269) (lf 7600896326860307644468) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 1022407285433204758) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 109412288176133264657432618) (lf 6936669408524805292054) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3342697)) (node (node (lf 3825541157) (lf 1144030862041055286) (lf 3825541157) (lf 3825541157)) (node (lf 122609439695047) (lf 138003474776124) (lf 122609439695047) (lf 122609439695047)) (node (lf 16443547861) (lf 1153040262198132762) (lf 16443547861) (lf 16443547861)) (lf 98965106933812)))) (node (node (node (node (lf 548875) (lf 9060433974) (lf 548875) (lf 548875)) (node (lf 12685025421) (lf 139646433361974) (lf 12685025421) (lf 12685025421)) (node (lf 12396716465226540187664) (lf 124809335324742) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 140753864818872) (lf 1044926383753330726) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 2885902347) (lf 139646433181701) (lf 2885902347) (lf 2885902347)) (node (lf 9002857884217955877012) (lf 1144027563506401358) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976533143) (lf 7231979437793722482700) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260687) (lf 7010609514903689986084) (lf 3260687) (lf 3260687))) (node (node (lf 810731505810817156) (lf 116554273030172) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228325425) (lf 1022398488668962828) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076771388835266596) (lf 846764700808478740) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342663) (lf 1153030369009254462) (lf 3342663) (lf 3342663))) (node (node (lf 12819030159) (lf 954862084565925940) (lf 12819030159) (lf 12819030159)) (node (lf 15638077641) (lf 124805576917028) (lf 15638077641) (lf 15638077641)) (node (lf 17114718415) (lf 8191183113528157863958) (lf 17114718415) (lf 17114718415)) (lf 3416479))) (node (node (node (lf 1597587) (lf 963872583764852794) (lf 1597587) (lf 1597587)) (node (lf 104465417158798) (lf 8486466146488078221370) (lf 104465417158798) (lf 104465417158798)) (node (lf 46734814781461) (lf 138003609256030) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020088513050675347516) (lf 999900283084193848) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 9961593089371192508422) (lf 126451354222599) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12416622761) (lf 1144030862041284692) (lf 12416622761) (lf 12416622761)) (node (lf 119311441764553) (lf 1153049057351761932) (lf 119311441764553) (lf 119311441764553)) (node (lf 3375389) (lf 8191291208715307974694) (lf 3375389) (lf 3375389))) (node (node (lf 1677910037) (lf 126450683035676) (lf 1677910037) (lf 1677910037)) (node (lf 8338874188302428700867) (lf 140754333827084) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1044962122311188646) (lf 1153018271562596372) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3211609) (lf 140752253911108) (lf 3211609) (lf 3211609))) (node (node (lf 12013854883) (lf 8486529193584326639668) (lf 12013854883) (lf 12013854883)) (node (lf 14832722117) (lf 17181925536) (lf 14832722117) (lf 14832722117)) (node (lf 974899) (lf 936836693758705690) (lf 974899) (lf 974899)) (lf 102263507337244))) (node (node (node (lf 1171591) (lf 1026933973798649934) (lf 1171591) (lf 1171591)) (node (lf 12550840499) (lf 1035930176393625658) (lf 12550840499) (lf 12550840499)) (node (lf 119311307415701) (lf 7231790286609372577804) (lf 119311307415701) (lf 119311307415701)) (node (lf 141304358887615) (lf 999903581619077182) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14026940559) (lf 1144013269854748700) (lf 14026940559) (lf 14026940559)) (node (lf 9224227824150620029082) (lf 9372081014206750490710) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034767) (lf 846764700405825550) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244337) (lf 999920075367235632) (lf 3244337) (lf 3244337))) (node (node (lf 7969822190145161576596) (lf 138546787516444) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 98531217821735768226848774) (lf 1022413882368851988) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909421) (lf 990900779605344276) (lf 909421) (lf 909421)) (node (lf 3490145) (lf 140752254074968) (lf 3490145) (lf 3490145))) (node (node (lf 10847144904496058220550) (lf 1144016568389681206) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 52232104501263) (lf 1022425978875985968) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389566549) (lf 7969840201240773361690) (lf 8389566549) (lf 8389566549)) (lf 138547525812252))) (node (node (node (lf 1187973) (lf 117653784674311) (lf 1187973) (lf 1187973)) (node (lf 103916265447603) (lf 9371909873022863589454) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232775720983) (lf 1044923083876270092) (lf 52232775720983) (lf 52232775720983)) (node (lf 3547567) (lf 120960239009872) (lf 3547567) (lf 3547567))) (node (node (lf 12013723795) (lf 102261024309276) (lf 12013723795) (lf 12013723795)) (node (lf 139100906021045) (lf 1144039658134208608) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585320401457315920) (lf 1153035863346249742) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3350935) (lf 1153043562746331192) (lf 3350935) (lf 3350935))) (node (node (lf 10805797015) (lf 837768493180338228) (lf 10805797015) (lf 10805797015)) (node (lf 5973286983) (lf 1022425977131155478) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 828750302433181718) (lf 1859787) (lf 1859787)) (lf 3408241)) (node (node (lf 7046897705) (lf 1035945568885194806) (lf 7046897705) (lf 7046897705)) (node (lf 131405532684431) (lf 1022424880303865918) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523800663) (lf 1153043560733065242) (lf 8523800663) (lf 8523800663)) (lf 1026919680147488820)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726518) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11812503692) (lf 927843784262795322) (lf 11812503692) (lf 11812503692)) (node (lf 5839167571) (lf 140754334302278) (lf 5839167571) (lf 5839167571)) (node (lf 1024123) (lf 855780696961564720) (lf 1024123) (lf 1024123))) (node (node (lf 10403045515) (lf 8926396512) (lf 10403045515) (lf 10403045515)) (node (lf 31339772698647) (lf 9371909876321398472788) (lf 31339772698647) (lf 31339772698647)) (node (lf 999917878962077846) (lf 7969885229540465754124) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3227925) (lf 1153025969217847332) (lf 3227925) (lf 3227925))) (node (node (lf 954862087250813060) (lf 116555749425180) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 175926021685296) (lf 1022407284762116108) (lf 175926021685296) (lf 175926021685296)) (node (lf 1099004218327990436) (lf 972865490375082004) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490127) (lf 990910678028714046) (lf 3490127) (lf 3490127))) (node (node (lf 855771900466610318) (lf 963869283820683316) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 6107553867) (lf 124807187529788) (lf 6107553867) (lf 6107553867)) (node (lf 62129722695761) (lf 990896381692985366) (lf 62129722695761) (lf 62129722695761)) (lf 3539325))) (node (node (node (lf 172037) (lf 1026922978548154426) (lf 172037) (lf 172037)) (node (lf 130854635749518) (lf 102261024571450) (lf 130854635749518) (lf 130854635749518)) (node (lf 12544308436063486623764) (lf 1044959923018727518) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 139104664395965) (lf 882808891795603516) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 13892706443) (lf 1144052852743716988) (lf 13892706443) (lf 13892706443)) (node (lf 34638710399003) (lf 117655261102166) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564368585) (lf 8191020979543525720078) (lf 14564368585) (lf 14564368585)) (node (lf 3195173) (lf 1153022671488221232) (lf 3195173) (lf 3195173))) (node (node (lf 5972893717) (lf 125351037239324) (lf 5972893717) (lf 5972893717)) (node (lf 11953940565910847266820) (lf 124805308334094) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 57731273498665) (lf 990893083023835156) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359067) (lf 990910678565584966) (lf 3359067) (lf 3359067))) (node (node (lf 10773348921001831055364) (lf 1135006070466281524) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027366541) (lf 1022420480512458788) (lf 14027366541) (lf 14027366541)) (node (lf 2007267) (lf 1044923084815794202) (lf 2007267) (lf 2007267)) (lf 113258757996572))) (node (node (node (lf 204805) (lf 1135020364721520718) (lf 204805) (lf 204805)) (node (lf 12550824083) (lf 1144016568390123578) (lf 12550824083) (lf 12550824083)) (node (lf 134704470204565) (lf 990874390789013516) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153061709118554302) (lf 972885282389688388) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 11879587985) (lf 117653515976732) (lf 11879587985) (lf 11879587985)) (node (lf 1548349) (lf 138546787385434) (lf 1548349) (lf 1548349)) (node (lf 69825498701903) (lf 140748226936846) (lf 69825498701903) (lf 69825498701903)) (node (lf 3506485) (lf 7010609525898806263864) (lf 3506485) (lf 3506485))) (node (node (lf 50031738724379) (lf 927840484519755828) (lf 50031738724379) (lf 50031738724379)) (node (lf 127008023060679) (lf 1022424877485293588) (lf 127008023060679) (lf 127008023060679)) (node (lf 909411) (lf 1153035863748902932) (lf 909411) (lf 909411)) (node (lf 3424613) (lf 140753059414120) (lf 3424613) (lf 3424613))) (node (node (lf 15503515811) (lf 113256140750902) (lf 15503515811) (lf 15503515811)) (node (lf 100949364644899552838074382) (lf 140752723509296) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852433461) (lf 990896381961420826) (lf 7852433461) (lf 7852433461)) (lf 98965106638900))) (node (node (node (lf 1253521) (lf 117656670568534) (lf 1253521) (lf 1253521)) (node (lf 103915996995733) (lf 113257214591054) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038939215151174) (lf 990888684440387596) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 120960775880792) (lf 3227913) (lf 3227913))) (node (node (lf 7748434236364146507923) (lf 1135009369000722460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 138546787516512) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 1153049057485979662) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 8191237177614407335996) (lf 3522881) (lf 3522881))) (node (node (lf 10805764239) (lf 9297996781644673400884) (lf 10805764239) (lf 10805764239)) (node (lf 7047028805) (lf 1022439171270885398) (lf 7047028805) (lf 7047028805)) (node (lf 8389533805) (lf 936836693490270230) (lf 8389533805) (lf 8389533805)) (lf 3359091)) (node (node (lf 15637749927) (lf 125351037190198) (lf 15637749927) (lf 15637749927)) (node (lf 8781587041621250719886) (lf 1044959920871243838) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7986667575) (lf 828752502127525924) (lf 7986667575) (lf 7986667575)) (lf 1135006071070359604)))) (node (node (node (node (lf 1597573) (lf 139646903238710) (lf 1597573) (lf 1597573)) (node (lf 11879637135) (lf 9371873833230728282170) (lf 11879637135) (lf 11879637135)) (node (lf 5839151171) (lf 1044959922079203408) (lf 5839151171) (lf 5839151171)) (node (lf 2072827) (lf 1044931881311469616) (lf 2072827) (lf 2072827))) (node (node (lf 9887580933094851559428) (lf 138547525812320) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 93696104730989123407855638) (lf 1144030862041104468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603593) (lf 8191291194421656813580) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162391) (lf 8560081975002093977638) (lf 3162391) (lf 3162391))) (node (node (lf 10256777027746147745798) (lf 117654187327516) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4765294659) (lf 1022424876948422668) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 140748226986004) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375445) (lf 140752253861950) (lf 3375445) (lf 3375445))) (node (node (lf 999903581619536014) (lf 1035926877187555380) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 1695947) (lf 124808529707088) (lf 1695947) (lf 1695947)) (node (lf 13577312605488510795824) (lf 8191291199919214952470) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3441023))) (node (node (node (lf 1220741) (lf 1144016568860000314) (lf 1220741) (lf 1220741)) (node (lf 1369155862660448272) (lf 1144016568389943354) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 119311307530389) (lf 140753059471464) (lf 119311307530389) (lf 119311307530389)) (node (lf 1139548161054572732) (lf 120958896832572) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3288473615) (lf 954862082686615580) (lf 3288473615) (lf 3288473615)) (node (lf 94905178124558541550665754) (lf 1035945568885276758) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696389844703002650) (lf 7305586271203111387150) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162407) (lf 990896383437815856) (lf 3162407) (lf 3162407))) (node (node (lf 12416393367) (lf 139646433230876) (lf 12416393367) (lf 12416393367)) (node (lf 15369576645) (lf 1022424877082640398) (lf 15369576645) (lf 15369576645)) (node (lf 13282160193960348811304) (lf 7969840197942238478356) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3490139) (lf 1153043563685855302) (lf 3490139) (lf 3490139))) (node (node (lf 15369281699) (lf 954865381221548086) (lf 15369281699) (lf 15369281699)) (node (lf 114362766885004) (lf 140754334023716) (lf 114362766885004) (lf 114362766885004)) (node (lf 2056403) (lf 6936768489915630878746) (lf 2056403) (lf 2056403)) (lf 9060433948))) (node (node (node (lf 598033) (lf 116557293027412) (lf 598033) (lf 598033)) (node (lf 33538930286629) (lf 954876378217087054) (lf 33538930286629) (lf 33538930286629)) (node (lf 9002984002601856041108) (lf 792721504743063564) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249067261) (lf 140750643003460) (lf 17249067261) (lf 17249067261))) (node (node (lf 1543675923) (lf 126450682740764) (lf 1543675923) (lf 1543675923)) (node (lf 33539064504349) (lf 126451354222682) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364418639) (lf 1153018271159943182) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309881) (lf 990899682509619256) (lf 3309881) (lf 3309881))) (node (node (lf 102264984453258) (lf 98962489393204) (lf 102264984453258) (lf 102264984453258)) (node (lf 7896134315035445444742) (lf 1044959918052671508) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811083) (lf 1044956069761974292) (lf 811083) (lf 811083)) (lf 3408231)) (node (node (lf 3288670247) (lf 1144027563506122806) (lf 3288670247) (lf 3288670247)) (node (lf 114912858267791) (lf 1022425979412856888) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007221) (lf 990906277566218266) (lf 2007221) (lf 2007221)) (lf 963869285229969460))) (node (node (node (lf 1646745) (lf 1144031962157006934) (lf 1646745) (lf 1646745)) (node (lf 101716973625493) (lf 113257214640206) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 990893082486964236) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178765) (lf 127558114082920) (lf 3178765) (lf 3178765))) (node (node (lf 46732801155093) (lf 113255738097692) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823216705591) (lf 9371981942711529554020) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 1153003977911222292) (lf 1892579) (lf 1892579)) (node (lf 3260741) (lf 8191327249606954909756) (lf 3260741) (lf 3260741))) (node (node (lf 14966595727) (lf 927840485325258804) (lf 14966595727) (lf 14966595727)) (node (lf 13490512069) (lf 1022413882771505178) (lf 13490512069) (lf 13490512069)) (node (lf 8523751535) (lf 140748227002390) (lf 8523751535) (lf 8523751535)) (lf 3506547)) (node (node (lf 12416589993) (lf 7516979254) (lf 12416589993) (lf 12416589993)) (node (lf 1712209) (lf 1022435875822960708) (lf 1712209) (lf 1712209)) (node (lf 16443580633) (lf 120957286219812) (lf 16443580633) (lf 16443580633)) (lf 102263641554998))))) (node (node (node (node (node (lf 548869) (lf 6040240133) (lf 548869) (lf 548869)) (node (lf 1342104577679573002) (lf 126451354222646) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 62128917192777) (lf 140754334285892) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248755897) (lf 846768000148668454) (lf 17248755897) (lf 17248755897))) (node (node (lf 1812045835) (lf 7516930055) (lf 1812045835) (lf 1812045835)) (node (lf 9002857885867424759972) (lf 1035941171509903438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631495) (lf 990895281510252556) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162383) (lf 1153018272636338212) (lf 3162383) (lf 3162383))) (node (node (lf 83418980840616371656237060) (lf 1135020364117164060) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 2089151) (lf 1144052852273938544) (lf 2089151) (lf 2089151)) (node (lf 57731139018789) (lf 747685509006147604) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 7674728344649111994430) (lf 3227975) (lf 3227975))) (node (node (lf 12819062927) (lf 9371873829932193398836) (lf 12819062927) (lf 12819062927)) (node (lf 14564270277) (lf 138003474497562) (lf 14564270277) (lf 14564270277)) (node (lf 17114718439) (lf 8191147084731138834454) (lf 17114718439) (lf 17114718439)) (lf 3219847))) (node (node (node (lf 1335435) (lf 927843786880041018) (lf 1335435) (lf 1335435)) (node (lf 12819161231) (lf 9371900854828492554298) (lf 12819161231) (lf 12819161231)) (node (lf 14430134419) (lf 1044959922616074328) (lf 14430134419) (lf 14430134419)) (node (lf 14020088513050675347516) (lf 936849888300892216) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1187981) (lf 1144039658604183652) (lf 1187981) (lf 1187981)) (node (lf 3825639465) (lf 1144030862041153620) (lf 3825639465) (lf 3825639465)) (node (lf 103971162662587912732344344) (lf 1044956069225103372) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326231) (lf 1153024869840420902) (lf 3326231) (lf 3326231))) (node (node (lf 14429642899) (lf 1144031961552699420) (lf 14429642899) (lf 14429642899)) (node (lf 13624729795) (lf 138003474382860) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 1153012774004375572) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424599) (lf 8560226106682844512324) (lf 3424599) (lf 3424599))) (node (node (lf 2885984291) (lf 98963563479092) (lf 2885984291) (lf 2885984291)) (node (lf 14027415749) (lf 138003608764510) (lf 14027415749) (lf 14027415749)) (node (lf 958515) (lf 1153049058022850582) (lf 958515) (lf 958515)) (lf 98965106622492))) (node (node (node (lf 188423) (lf 113258623877198) (lf 188423) (lf 188423)) (node (lf 3959857203) (lf 1144016568389992506) (lf 3959857203) (lf 3959857203)) (node (lf 134705007239381) (lf 720657313635139596) (lf 134705007239381) (lf 134705007239381)) (node (lf 14093884496544365527102) (lf 936853186835775550) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 9731956877) (lf 1035926877187244060) (lf 9731956877) (lf 9731956877)) (node (lf 105016045559963) (lf 9371972927815693402198) (lf 105016045559963) (lf 105016045559963)) (node (lf 16913244372) (lf 747685508603494414) (lf 16913244372) (lf 16913244372)) (node (lf 3326247) (lf 990906279042613296) (lf 3326247) (lf 3326247))) (node (node (lf 12416458905) (lf 126451354222620) (lf 12416458905) (lf 12416458905)) (node (lf 98530627489893313900199942) (lf 140754333843470) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241481) (lf 8191210134026410508308) (lf 15638241481) (lf 15638241481)) (node (lf 3408225) (lf 140752254009424) (lf 3408225) (lf 3408225))) (node (node (lf 8412526037914533249156) (lf 1035930175722176566) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 52232238784583) (lf 140752723427366) (lf 52232238784583) (lf 52232238784583)) (node (lf 1126034062429536434) (lf 1153022670011826202) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 8926396444))) (node (node (node (lf 1253511) (lf 1144030862645379156) (lf 1253511) (lf 1253511)) (node (lf 93091568025198314593337380) (lf 8486466157483194499150) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106587207) (lf 936836692819181580) (lf 48934106587207) (lf 48934106587207)) (node (lf 3252619) (lf 1044943975939375174) (lf 3252619) (lf 3252619))) (node (node (lf 12013707411) (lf 954865381221548060) (lf 12013707411) (lf 12013707411)) (node (lf 8389107741) (lf 1144052852273938522) (lf 8389107741) (lf 8389107741)) (node (lf 17114587343) (lf 8191210130727875624974) (lf 17114587343) (lf 17114587343)) (node (lf 3506491) (lf 1044956072177893432) (lf 3506491) (lf 3506491))) (node (node (lf 1279055281468424212) (lf 7822257255745224917044) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1646665) (lf 1022408384944848918) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 7674539171474529533974) (lf 1958115) (lf 1958115)) (lf 3457387)) (node (node (lf 7046766629) (lf 117653784674358) (lf 7046766629) (lf 7046766629)) (node (lf 113813078204559) (lf 1044959920737026108) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443547829) (lf 999920073890840602) (lf 16443547829) (lf 16443547829)) (lf 98964972765236)))) (node (node (node (node (lf 286739) (lf 9060483126) (lf 286739) (lf 286739)) (node (lf 12684927117) (lf 1144052852273938486) (lf 12684927117) (lf 12684927117)) (node (lf 14027448465) (lf 1022439174492110918) (lf 14027448465) (lf 14027448465)) (node (lf 140753864687800) (lf 140748629737510) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 9597722763) (lf 139646903238746) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424645268) (lf 9372081009808703979598) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999917878962176198) (lf 990896381021896716) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3326223) (lf 990895283120865316) (lf 3326223) (lf 3326223))) (node (node (lf 954846693886673028) (lf 116554675683356) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4094107697) (lf 1022399588180606988) (lf 4094107697) (lf 4094107697)) (node (lf 128108474179749) (lf 855771900063236116) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408207) (lf 990906279982137406) (lf 3408207) (lf 3408207))) (node (node (lf 14966513807) (lf 9298113875234985246772) (lf 14966513807) (lf 14966513807)) (node (lf 15638143177) (lf 124805711134758) (lf 15638143177) (lf 15638143177)) (node (lf 2089199) (lf 7010609507207108591638) (lf 2089199) (lf 2089199)) (lf 3441021))) (node (node (node (lf 1597603) (lf 102263507599418) (lf 1597603) (lf 1597603)) (node (lf 130854635831462) (lf 963872582355566650) (lf 130854635831462) (lf 130854635831462)) (node (lf 64327403610181) (lf 127558584336488) (lf 64327403610181) (lf 64327403610181)) (node (lf 141304224719069) (lf 1044936279357980728) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1216014781417381894) (lf 126452897808486) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 12416622745) (lf 117654187360342) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 720657313769357326) (lf 14564384981) (lf 14564384981)) (node (lf 3490077) (lf 1153043561538371622) (lf 3490077) (lf 3490077))) (node (node (lf 3825410071) (lf 7516930076) (lf 3825410071) (lf 3825410071)) (node (lf 1613893) (lf 1022398488803180558) (lf 1613893) (lf 1613893)) (node (lf 1071983720075411622) (lf 6936804515414115024916) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3227993) (lf 1153049061109858372) (lf 3227993) (lf 3227993))) (node (node (lf 1017911383462019235) (lf 1026919678603984948) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 13624713357) (lf 1022408385884373028) (lf 13624713357) (lf 13624713357)) (node (lf 811059) (lf 972865490777735194) (lf 811059) (lf 811059)) (lf 102258473926663))) (node (node (node (lf 1237127) (lf 1035941173053407310) (lf 1237127) (lf 1237127)) (node (lf 12148170915) (lf 9298194943326812946490) (lf 12148170915) (lf 12148170915)) (node (lf 134704738771093) (lf 8191020978444014092300) (lf 134704738771093) (lf 134704738771093)) (node (lf 141304358756543) (lf 140750240350270) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10805715085) (lf 102258474139676) (lf 10805715085) (lf 10805715085)) (node (lf 1126004373065261210) (lf 125351037239386) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 69825498701915) (lf 936836692953399310) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375413) (lf 140752253747248) (lf 3375413) (lf 3375413))) (node (node (lf 1269787) (lf 139646433361948) (lf 1269787) (lf 1269787)) (node (lf 118210990497987) (lf 1022418280415428628) (lf 118210990497987) (lf 118210990497987)) (node (lf 893027) (lf 1153030366190682132) (lf 893027) (lf 893027)) (node (lf 3514795) (lf 1153043564893814872) (lf 3514795) (lf 3514795))) (node (node (lf 88859811120682653817520134) (lf 954876376337989686) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929465414) (lf 1022431476434206768) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389566517) (lf 990895282449776666) (lf 8389566517) (lf 8389566517)) (lf 139646903238684))) (node (node (node (lf 1253509) (lf 117656670437462) (lf 1253509) (lf 1253509)) (node (lf 101716973740197) (lf 113256140849230) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254343) (lf 140748226920460) (lf 65426915254343) (lf 65426915254343)) (node (lf 3383707) (lf 999913477223727184) (lf 3383707) (lf 3383707))) (node (node (lf 14161207443) (lf 1026922976333217820) (lf 14161207443) (lf 14161207443)) (node (lf 16980091067) (lf 126451354222688) (lf 16980091067) (lf 16980091067)) (node (lf 193520556818520) (lf 8191327224318187470862) (lf 193520556818520) (lf 193520556818520)) (node (lf 3375425) (lf 990896384243122236) (lf 3375425) (lf 3375425))) (node (node (lf 10805797007) (lf 8412553066105004310580) (lf 10805797007) (lf 10805797007)) (node (lf 7047028807) (lf 1022431474689376278) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 846764700942696470) (lf 2056395) (lf 2056395)) (lf 3441009)) (node (node (lf 11342766245) (lf 117655261069366) (lf 11342766245) (lf 11342766245)) (node (lf 131406606491791) (lf 1022425979815510078) (lf 131406606491791) (lf 131406606491791)) (node (lf 8523800631) (lf 1153049058291286042) (lf 8523800631) (lf 8523800631)) (lf 1035926879268028468)))) (node (node (node (node (lf 1138821) (lf 8926396470) (lf 1138821) (lf 1138821)) (node (lf 12617908364) (lf 8412643141396086767674) (lf 12617908364) (lf 12617908364)) (node (lf 6107603027) (lf 1022435876628267088) (lf 6107603027) (lf 6107603027)) (node (lf 1040507) (lf 936845490254381104) (lf 1040507) (lf 1040507))) (node (node (lf 13624369291) (lf 9060614240) (lf 13624369291) (lf 13624369291)) (node (lf 30239992635415) (lf 116554675732564) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917328870719638) (lf 990900779068473356) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3277077) (lf 1153043561404153892) (lf 3277077) (lf 3277077))) (node (node (lf 1237015) (lf 1135023662652096540) (lf 1237015) (lf 1237015)) (node (lf 175926021652528) (lf 1022408384273760268) (lf 175926021652528) (lf 175926021652528)) (node (lf 1892455) (lf 120957017686036) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 8191327250706466537534) (lf 3178833) (lf 3178833))) (node (node (lf 999887088542466190) (lf 9298122882434240004148) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 5302214667) (lf 124807321747518) (lf 5302214667) (lf 5302214667)) (node (lf 62129454063665) (lf 8191210135125922136086) (lf 62129454063665) (lf 62129454063665)) (lf 3359103))) (node (node (node (lf 303109) (lf 102263507779642) (lf 303109) (lf 303109)) (node (lf 1450033) (lf 1026922976333479994) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 140752387334238) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153060609606975708) (lf 891816091050360892) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1695887) (lf 98959670804508) (lf 1695887) (lf 1695887)) (node (lf 33539064422427) (lf 1135024762163773526) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564368537) (lf 1153002877996924942) (lf 14564368537) (lf 14564368537)) (node (lf 3227941) (lf 7010609521500759752752) (lf 3227941) (lf 3227941))) (node (node (lf 5973155865) (lf 126450683084828) (lf 5973155865) (lf 5973155865)) (node (lf 14295802051) (lf 1022413881966198798) (lf 14295802051) (lf 14295802051)) (node (lf 62129454243913) (lf 1153022669609173012) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391835) (lf 8191327255104513048646) (lf 3391835) (lf 3391835))) (node (node (lf 10773348927599102173188) (lf 1144013269855240244) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 14832771213) (lf 1022424878559035428) (lf 14832771213) (lf 14832771213)) (node (lf 2007251) (lf 140748227035162) (lf 2007251) (lf 2007251)) (lf 116557292929052))) (node (node (node (lf 598021) (lf 1135020364855738446) (lf 598021) (lf 598021)) (node (lf 837768498751226002) (lf 9372080998813587701818) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9003002018649834406084) (lf 720660612170072076) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153061709118423230) (lf 120959433703492) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 14027071633) (lf 6040240156) (lf 14027071633) (lf 14027071633)) (node (lf 4094124085) (lf 139646433230938) (lf 4094124085) (lf 4094124085)) (node (lf 52232909938767) (lf 8191093037137563779086) (lf 52232909938767) (lf 52232909938767)) (node (lf 3408183) (lf 990895284463042616) (lf 3408183) (lf 3408183))) (node (node (lf 10404368996933625331722) (lf 954862082686631988) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 118211393151171) (lf 1022425976996937748) (lf 118211393151171) (lf 118211393151171)) (node (lf 1007727) (lf 990910675210141716) (lf 1007727) (lf 1007727)) (node (lf 3457381) (lf 1153049062854688862) (lf 3457381) (lf 3457381))) (node (node (lf 1035920284480454790) (lf 1026933971449659446) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912858300559) (lf 140754334122032) (lf 114912858300559) (lf 114912858300559)) (node (lf 2072821) (lf 1153025968546758682) (lf 2072821) (lf 2072821)) (lf 837768495663366196))) (node (node (node (lf 1384593) (lf 117656804786262) (lf 1384593) (lf 1384593)) (node (lf 99517816152213) (lf 1135020364117262414) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 1153018271025725452) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260681) (lf 999917875270238296) (lf 3260681) (lf 3260681))) (node (node (lf 1220629) (lf 1144016568389681180) (lf 1220629) (lf 1220629)) (node (lf 4228341815) (lf 139646433362016) (lf 4228341815) (lf 4228341815)) (node (lf 827491) (lf 720658413683654676) (lf 827491) (lf 827491)) (node (lf 3547567) (lf 1153029269363392572) (lf 3547567) (lf 3547567))) (node (node (lf 12819112087) (lf 9371783757939645825076) (lf 12819112087) (lf 12819112087)) (node (lf 5973352521) (lf 1044959918186889238) (lf 5973352521) (lf 5973352521)) (node (lf 8389501029) (lf 972865490509299734) (lf 8389501029) (lf 8389501029)) (lf 3391859)) (node (node (lf 11879653541) (lf 7516930102) (lf 11879653541) (lf 11879653541)) (node (lf 8781650092566125297806) (lf 140754334236734) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17248985321) (lf 846766900637040676) (lf 17248985321) (lf 17248985321)) (lf 1135006071204577332)))) (node (node (node (node (lf 1138823) (lf 139647037456438) (lf 1138823) (lf 1138823)) (node (lf 16040468647) (lf 954865381624414266) (lf 16040468647) (lf 16040468647)) (node (lf 14430150867) (lf 140752723771472) (lf 14430150867) (lf 14430150867)) (node (lf 2089211) (lf 140749300826160) (lf 2089211) (lf 2089211))) (node (node (lf 1206973497100812292) (lf 139647037456480) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1515577) (lf 1026937269984690260) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 1153035863212032012) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211543) (lf 1153018272770555942) (lf 3211543) (lf 3211543))) (node (node (lf 84023517546404981246148614) (lf 1026938369496236060) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 5033730115) (lf 1022425976460066828) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798886) (lf 6789140490831622602772) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424597) (lf 8560289153779092930622) (lf 3424597) (lf 3424597))) (node (node (lf 999903581216882830) (lf 98963563429940) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1663171) (lf 124809066578008) (lf 1663171) (lf 1663171)) (node (lf 13577312605488242360368) (lf 1153035863883120662) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3473791))) (node (node (node (lf 1351813) (lf 1144016568994218042) (lf 1351813) (lf 1351813)) (node (lf 1450153) (lf 1026922976333529146) (lf 1450153) (lf 1450153)) (node (lf 121510330785989) (lf 140754334580840) (lf 121510330785989) (lf 121510330785989)) (node (lf 2089087) (lf 999902482107449404) (lf 2089087) (lf 2089087))) (node (node (lf 5435957263) (lf 963869282075574300) (lf 5435957263) (lf 5435957263)) (node (lf 94905178124558541550600218) (lf 117655261151318) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696389844702937114) (lf 7674521152677973508110) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211559) (lf 8191210149419573297200) (lf 3211559) (lf 3211559))) (node (node (lf 14563877015) (lf 1035953265466703900) (lf 14563877015) (lf 14563877015)) (node (lf 15369674949) (lf 1022425976594284558) (lf 15369674949) (lf 15369674949)) (node (lf 13282160193960214593576) (lf 990895282047123476) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3539291) (lf 1153049061244076102) (lf 3539291) (lf 3539291))) (node (node (lf 125906229436579) (lf 963872580610506806) (lf 125906229436579) (lf 125906229436579)) (node (lf 120960239353996) (lf 1022418281623388198) (lf 120960239353996) (lf 120960239353996)) (node (lf 2056371) (lf 990888685379911706) (lf 2056371) (lf 2056371)) (lf 9060483100))) (node (node (node (lf 598041) (lf 1026937272199315540) (lf 598041) (lf 598041)) (node (lf 33538930286613) (lf 9371900865823608832078) (lf 33538930286613) (lf 33538930286613)) (node (lf 9003002017000365523092) (lf 828750301762093068) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249059068) (lf 936857584882286662) (lf 17249059068) (lf 17249059068))) (node (node (lf 1812111379) (lf 7516635164) (lf 1812111379) (lf 1812111379)) (node (lf 68723570860085) (lf 1135033558256894042) (lf 68723570860085) (lf 68723570860085)) (node (lf 12913288357932668993614) (lf 8191183109130111352846) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3359035) (lf 990906279579484216) (lf 3359035) (lf 3359035))) (node (node (lf 15944730714125) (lf 1035926877187260468) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486430125394151096454) (lf 140754333892628) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811051) (lf 140752253517844) (lf 811051) (lf 811051)) (lf 3424615)) (node (node (lf 3825541159) (lf 116554273030198) (lf 3825541159) (lf 3825541159)) (node (lf 131406606508239) (lf 1044959920468590648) (lf 131406606508239) (lf 131406606508239)) (node (lf 16980549861) (lf 8191291202118238208026) (lf 16980549861) (lf 16980549861)) (lf 98962086723589))) (node (node (node (lf 1646761) (lf 8926265434) (lf 1646761) (lf 1646761)) (node (lf 134702591025317) (lf 1135020364117311566) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 8191183108030599725068) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195149) (lf 17181671584) (lf 3195149) (lf 3195149))) (node (node (lf 46732801187861) (lf 113256140750876) (lf 46732801187861) (lf 46732801187861)) (node (lf 1432213954964701238) (lf 1144039658134306916) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1859779) (lf 720660612706942996) (lf 1859779) (lf 1859779)) (node (lf 3293509) (lf 1153040264479834172) (lf 3293509) (lf 3293509))) (node (node (lf 14966841505) (lf 927840485727911988) (lf 14966841505) (lf 14966841505)) (node (lf 14027399367) (lf 1022424877887946778) (lf 14027399367) (lf 14027399367)) (node (lf 7584211023) (lf 7010510428015306260502) (lf 7584211023) (lf 7584211023)) (lf 3539315)) (node (node (lf 15637815465) (lf 138546787385398) (lf 15637815465) (lf 15637815465)) (node (lf 53331750412361) (lf 124809335308356) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443580601) (lf 999889287967916068) (lf 16443580601) (lf 16443580601)) (lf 113258623778870))))) (node (node (node (node (node (lf 155659) (lf 8926216246) (lf 155659) (lf 155659)) (node (lf 12685025445) (lf 1144040757645852726) (lf 12685025445) (lf 12685025445)) (node (lf 62128917192721) (lf 1022431477910601798) (lf 62128917192721) (lf 62128917192721)) (node (lf 15638143161) (lf 120957420437542) (lf 15638143161) (lf 15638143161))) (node (node (lf 1812062219) (lf 9060614234) (lf 1812062219) (lf 1812062219)) (node (lf 9002857885867424759956) (lf 9371981930616901648462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631447) (lf 8191201122429109239820) (lf 122609976631447) (lf 122609976631447)) (node (lf 3211535) (lf 7010591500505180471332) (lf 3211535) (lf 3211535))) (node (node (lf 117110136283283) (lf 1144027563506122780) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228358201) (lf 15235022971) (lf 4228358201) (lf 4228358201)) (node (lf 107598678076773038304280644) (lf 792721505279934484) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260743) (lf 990900782423916606) (lf 3260743) (lf 3260743))) (node (node (lf 14966546575) (lf 954862083089530932) (lf 14966546575) (lf 14966546575)) (node (lf 15638012101) (lf 1022439171539320858) (lf 15638012101) (lf 15638012101)) (node (lf 16040911055) (lf 1153018271696814102) (lf 16040911055) (lf 16040911055)) (lf 3375485))) (node (node (node (lf 1597579) (lf 954865384510095418) (lf 1597579) (lf 1597579)) (node (lf 16040386703) (lf 963872580879171642) (lf 16040386703) (lf 16040386703)) (node (lf 963886882651390098) (lf 140754334449752) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1711436586065756220) (lf 972878685319921720) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1171471) (lf 1144039658738401380) (lf 1171471) (lf 1171471)) (node (lf 3825639449) (lf 1035944470044786772) (lf 3825639449) (lf 3825639449)) (node (lf 12691760790363645214744) (lf 140752253452300) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3244315) (lf 8191210143922015158310) (lf 3244315) (lf 3244315))) (node (node (lf 963853893275631750) (lf 6443188252) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14161600707) (lf 1022439170599796748) (lf 14161600707) (lf 14161600707)) (node (lf 1071984270166999238) (lf 6936768486617095995412) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3490135) (lf 1153035866970128452) (lf 3490135) (lf 3490135))) (node (node (lf 11208532131) (lf 1135006070466150452) (lf 11208532131) (lf 11208532131)) (node (lf 14832771275) (lf 127558583844968) (lf 14832771275) (lf 14832771275)) (node (lf 974947) (lf 792721505682587674) (lf 974947) (lf 974947)) (lf 8925921308))) (node (node (node (lf 319495) (lf 113258758094926) (lf 319495) (lf 319495)) (node (lf 3959873587) (lf 1026922977138868282) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237781) (lf 6051198665889813790732) (lf 121510599237781) (lf 121510599237781)) (node (lf 115457101795695841518534718) (lf 972881983854805054) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805715087) (lf 98963563118620) (lf 10805715087) (lf 10805715087)) (node (lf 103916399648923) (lf 1135024762163953750) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 792721504877281294) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 1153035865627951152) (lf 3162411) (lf 3162411))) (node (node (lf 14563942553) (lf 1135033558256893980) (lf 14563942553) (lf 14563942553)) (node (lf 98531217785703672605851654) (lf 124805308383252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241449) (lf 1153025968144105492) (lf 15638241449) (lf 15638241449)) (node (lf 3440993) (lf 1153043564356943952) (lf 3440993) (lf 3440993))) (node (node (lf 1368103) (lf 102262098051126) (lf 1368103) (lf 1368103)) (node (lf 44535523106831) (lf 1022418282294476848) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007157) (lf 7010609509406131847194) (lf 2007157) (lf 2007157)) (lf 9060614172))) (node (node (node (lf 1384583) (lf 117653784674309) (lf 1384583) (lf 1384583)) (node (lf 93091568025198314593337364) (lf 963883577471844430) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587159) (lf 120957017620492) (lf 48934106587159) (lf 48934106587159)) (node (lf 3416479) (lf 140750777221190) (lf 3416479) (lf 3416479))) (node (node (lf 14161191059) (lf 963872580610506780) (lf 14161191059) (lf 14161191059)) (node (lf 68723570810909) (lf 125351842578528) (lf 68723570810909) (lf 68723570810909)) (node (lf 139652943757518) (lf 990900779202691086) (lf 139652943757518) (lf 139652943757518)) (node (lf 3522875) (lf 140752253812792) (lf 3522875) (lf 3522875))) (node (node (lf 1279055281468424204) (lf 7896044232040197341236) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4899528773) (lf 1022413882503069718) (lf 4899528773) (lf 4899528773)) (node (lf 2056431) (lf 990876590483390486) (lf 2056431) (lf 2056431)) (lf 3285391)) (node (node (lf 3825606697) (lf 117654187327542) (lf 3825606697) (lf 3825606697)) (node (lf 122609439694991) (lf 140752723607612) (lf 122609439694991) (lf 122609439694991)) (node (lf 16443416757) (lf 1044956070164627482) (lf 16443416757) (lf 16443416757)) (lf 1026919680013271092)))) (node (node (node (node (lf 548883) (lf 125353251864630) (lf 548883) (lf 548883)) (node (lf 103365905514636) (lf 7822347331036307374138) (lf 103365905514636) (lf 103365905514636)) (node (lf 114912791167120) (lf 1044959921408114758) (lf 114912791167120) (lf 114912791167120)) (node (lf 134155989614776) (lf 828759099197292592) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 10403029131) (lf 139646433181703) (lf 10403029131) (lf 10403029131)) (node (lf 34638441930791) (lf 963886874530332756) (lf 34638441930791) (lf 34638441930791)) (node (lf 999917878962176150) (lf 1153025967607234572) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3178773) (lf 1153024869706203172) (lf 3178773) (lf 3178773))) (node (node (lf 7822230218758660702340) (lf 1026937269984591900) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1441185969646010416) (lf 1022401787203895308) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1099005867797004484) (lf 882793497827508244) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3440975) (lf 8191291221909447508030) (lf 3440975) (lf 3440975))) (node (node (lf 14966841495) (lf 963869282344288308) (lf 14966841495) (lf 14966841495)) (node (lf 8560262142083443769540) (lf 124806382223408) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958095) (lf 990895282181341206) (lf 1958095) (lf 1958095)) (lf 3473789))) (node (node (node (lf 7158066364012550996100) (lf 102263641817146) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130853696225422) (lf 9298122885732774887482) (lf 130853696225422) (lf 130853696225422)) (node (lf 48933972254741) (lf 17181728988) (lf 48933972254741) (lf 48933972254741)) (node (lf 141304224719037) (lf 140749837697080) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1187983) (lf 138547391594608) (lf 1187983) (lf 1187983)) (node (lf 101716906541208) (lf 1026938369496268886) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384969) (lf 7010429358823966933006) (lf 14564384969) (lf 14564384969)) (node (lf 3522845) (lf 8191183127821809025072) (lf 3522845) (lf 3522845))) (node (node (lf 5972893719) (lf 138546787336220) (lf 5972893719) (lf 5972893719)) (node (lf 11953868501719538221060) (lf 1022399588314824718) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1908841) (lf 7010591491709087449108) (lf 1908841) (lf 1908841)) (node (lf 3277145) (lf 8191291226307494019142) (lf 3277145) (lf 3277145))) (node (node (lf 1351717) (lf 9371972909123995729972) (lf 1351717) (lf 1351717)) (node (lf 14832722061) (lf 1022413883442593828) (lf 14832722061) (lf 14832722061)) (node (lf 679987) (lf 120957017735194) (lf 679987) (lf 679987)) (lf 102263641554972))) (node (node (node (lf 1368199) (lf 113258624057422) (lf 1368199) (lf 1368199)) (node (lf 12148170899) (lf 9371981919621785370682) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 1153002877862707212) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203773386943) (lf 891820489096872004) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11879456909) (lf 113254932594716) (lf 11879456909) (lf 11879456909)) (node (lf 1126003273486450842) (lf 126450683084890) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690001999) (lf 120957017636878) (lf 53332690001999) (lf 53332690001999)) (node (lf 3391797) (lf 1153043562209460272) (lf 3391797) (lf 3391797))) (node (node (lf 32437539397651) (lf 1144052852273938460) (lf 32437539397651) (lf 32437539397651)) (node (lf 118211393167559) (lf 846758100450377748) (lf 118211393167559) (lf 118211393167559)) (node (lf 893003) (lf 990906277163565076) (lf 893003) (lf 893003)) (node (lf 3375461) (lf 1044957174105440350) (lf 3375461) (lf 3375461))) (node (node (lf 10847144912192706764806) (lf 963883575726948406) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 100949364644900102929465358) (lf 1022435874480783408) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852564565) (lf 8191201130125690634266) (lf 7852564565) (lf 7852564565)) (lf 139647037456412))) (node (node (node (lf 1384581) (lf 117656804655190) (lf 1384581) (lf 1384581)) (node (lf 101716973740181) (lf 1026933971449757774) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 8191093036038052151308) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 1044949473497514064) (lf 3178761) (lf 3178761))) (node (node (lf 12013756563) (lf 1035930175722176540) (lf 12013756563) (lf 12013756563)) (node (lf 16980091061) (lf 1135033558256894048) (lf 16980091061) (lf 16980091061)) (node (lf 193520556818512) (lf 140752253468686) (lf 193520556818512) (lf 193520556818512)) (node (lf 3408193) (lf 8191210156016643063868) (lf 3408193) (lf 3408193))) (node (node (lf 12819112091) (lf 8486340042399976734772) (lf 12819112091) (lf 12819112091)) (node (lf 5436416069) (lf 1022435872735952918) (lf 5436416069) (lf 5436416069)) (node (lf 137454927233226) (lf 855771900197453846) (lf 137454927233226) (lf 137454927233226)) (lf 3457393)) (node (node (lf 11879653543) (lf 1144031961552699446) (lf 11879653543) (lf 11879653543)) (node (lf 8781650092566125297862) (lf 1022431477373730878) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798679) (lf 747687708834709540) (lf 7986798679) (lf 7986798679)) (lf 1035926879402246196)))) (node (node (node (node (lf 1204357) (lf 9060614198) (lf 1204357) (lf 1204357)) (node (lf 12617810060) (lf 8486430117691059191866) (lf 12617810060) (lf 12617810060)) (node (lf 5704933443) (lf 124809335406672) (lf 5704933443) (lf 5704933443)) (node (lf 1007707) (lf 120958091526192) (lf 1007707) (lf 1007707))) (node (node (lf 909811796654784651) (lf 138546787385349) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 34638307581975) (lf 116555749474388) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 1153030365653811212) (lf 1777753) (lf 1777753)) (node (lf 3293461) (lf 1153049058962374692) (lf 3293461) (lf 3293461))) (node (node (lf 47832447000599) (lf 1144030862041055260) (lf 47832447000599) (lf 47832447000599)) (node (lf 175925887434800) (lf 1022413881831981068) (lf 175925887434800) (lf 175925887434800)) (node (lf 65427989127207) (lf 999887088139354132) (lf 65427989127207) (lf 65427989127207)) (node (lf 3211601) (lf 1153040264614051902) (lf 3211601) (lf 3211601))) (node (node (lf 999903581619568790) (lf 9371909858729212428340) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 6107521091) (lf 124807724400708) (lf 6107521091) (lf 6107521091)) (node (lf 13577312605488510992464) (lf 8560145016600784257046) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3383707))) (node (node (node (lf 565253) (lf 102263641997370) (lf 565253) (lf 565253)) (node (lf 7583703081) (lf 1035930175722438714) (lf 7583703081) (lf 7583703081)) (node (lf 121510599237843) (lf 140754334498910) (lf 121510599237843) (lf 121510599237843)) (node (lf 1153060609606975676) (lf 936852087324147772) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1187857) (lf 837768490630152220) (lf 1187857) (lf 1187857)) (node (lf 32439015923739) (lf 1144031961552732246) (lf 32439015923739) (lf 32439015923739)) (node (lf 977398781112287384) (lf 720658413281001486) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3309861) (lf 990895283926171696) (lf 3309861) (lf 3309861))) (node (node (lf 10268893333) (lf 7516979228) (lf 10268893333) (lf 10268893333)) (node (lf 15369543875) (lf 1022418280012775438) (lf 15369543875) (lf 15369543875)) (node (lf 62129454227529) (lf 7010609506107596963860) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440987) (lf 999920076843630662) (lf 3440987) (lf 3440987))) (node (node (lf 11342749859) (lf 9372080995515052818484) (lf 11342749859) (lf 11342749859)) (node (lf 14832672909) (lf 124809335046180) (lf 14832672909) (lf 14832672909)) (node (lf 2007219) (lf 990882088310046746) (lf 2007219) (lf 2007219)) (lf 117656670355484))) (node (node (node (lf 204817) (lf 1144027564110495822) (lf 204817) (lf 204817)) (node (lf 1482805) (lf 954876376740692046) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 990876589812301836) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445881521099197104318) (lf 999906880153960516) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14027202705) (lf 6442893340) (lf 14027202705) (lf 14027202705)) (node (lf 4094124061) (lf 125351842578522) (lf 4094124061) (lf 4094124061)) (node (lf 69825364451415) (lf 7305658328797149446158) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424567) (lf 1153024871048380472) (lf 3424567) (lf 3424567))) (node (node (lf 12550627475) (lf 963869282075590708) (lf 12550627475) (lf 12550627475)) (node (lf 127008023044291) (lf 124809334915092) (lf 127008023044291) (lf 127008023044291)) (node (lf 909387) (lf 1153040261795479572) (lf 909387) (lf 909387)) (lf 3506533)) (node (node (lf 1384489) (lf 113257214492726) (lf 1384489) (lf 1384489)) (node (lf 122609573945543) (lf 1022420481854636088) (lf 122609573945543) (lf 122609573945543)) (node (lf 2007269) (lf 990899680496353306) (lf 2007269) (lf 2007269)) (lf 927840488210939956))) (node (node (node (lf 1646737) (lf 1135024762768031830) (lf 1646737) (lf 1646737)) (node (lf 103916265447589) (lf 1144027563506221134) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038389123694614) (lf 6936804511016068513804) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293449) (lf 140751985180760) (lf 3293449) (lf 3293449))) (node (node (lf 29139004465171) (lf 954876376337989660) (lf 29139004465171) (lf 29139004465171)) (node (lf 8523341883) (lf 1144052852273938528) (lf 8523341883) (lf 8523341883)) (node (lf 843875) (lf 6936651393026784149524) (lf 843875) (lf 843875)) (node (lf 3195205) (lf 1153030368875036732) (lf 3195205) (lf 3195205))) (node (node (lf 14966595735) (lf 7822347327737772490804) (lf 14966595735) (lf 14966595735)) (node (lf 7047094345) (lf 140754333909014) (lf 7047094345) (lf 7047094345)) (node (lf 1957999) (lf 120957017702422) (lf 1957999) (lf 1957999)) (lf 3424627)) (node (node (lf 12416524453) (lf 139646433181750) (lf 12416524453) (lf 12416524453)) (node (lf 8781650092566125265038) (lf 1022425980218163268) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17248985305) (lf 855774099891798052) (lf 17248985305) (lf 17248985305)) (lf 1144013270325116980)))) (node (node (node (node (lf 1204359) (lf 927843783054671877) (lf 1204359) (lf 1204359)) (node (lf 12819243151) (lf 954865382027067450) (lf 12819243151) (lf 12819243151)) (node (lf 14295916739) (lf 140754334384208) (lf 14295916739) (lf 14295916739)) (node (lf 2056379) (lf 846777895753318456) (lf 2056379) (lf 2056379))) (node (node (lf 1206980094170578948) (lf 1035953267681312868) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 3825655861) (lf 1035944469373648980) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348761) (lf 990910674673270796) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227927) (lf 6936804525309719674918) (lf 3227927) (lf 3227927))) (node (node (lf 10256777044238889312262) (lf 1035945568885194780) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 13356277955) (lf 1022431474018287628) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 7010501419716539875348) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3490133) (lf 1153043563148984382) (lf 3490133) (lf 3490133))) (node (node (lf 10805772432) (lf 1135006070466101300) (lf 10805772432) (lf 10805772432)) (node (lf 1663115) (lf 15235514528) (lf 1663115) (lf 1663115)) (node (lf 13577312604388730732592) (lf 999920073622405142) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3506559))) (node (node (node (lf 1613957) (lf 954876379626373198) (lf 1613957) (lf 1613957)) (node (lf 1450129) (lf 1035930175722487866) (lf 1450129) (lf 1450129)) (node (lf 121510330785941) (lf 720654015100207116) (lf 121510330785941) (lf 121510330785941)) (node (lf 14093884496544902529118) (lf 1044938478381236284) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3288473613) (lf 98962086723612) (lf 3288473613) (lf 3288473613)) (node (lf 94905178115550791936065562) (lf 1135024762163822678) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696388194831515674) (lf 8191029986742780477454) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227943) (lf 1153025970023153712) (lf 3227943) (lf 3227943))) (node (node (lf 10805780629) (lf 125351842578460) (lf 10805780629) (lf 10805780629)) (node (lf 8412670170696942895236) (lf 1022431474152505358) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257893) (lf 8191201126827155750932) (lf 15638257893) (lf 15638257893)) (node (lf 3318163) (lf 8191327260602071187536) (lf 3318163) (lf 3318163))) (node (node (lf 12148088997) (lf 102260621656118) (lf 12148088997) (lf 12148088997)) (node (lf 120959836651660) (lf 1022424878693253158) (lf 120959836651660) (lf 120959836651660)) (node (lf 1859795) (lf 1153018271965249562) (lf 1859795) (lf 1859795)) (lf 125353386082332))) (node (node (node (lf 598057) (lf 116557158940756) (lf 598057) (lf 598057)) (node (lf 31339638464533) (lf 963883575995449422) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834291348) (lf 846764700271607820) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162371) (lf 972886381901316166) (lf 3162371) (lf 3162371))) (node (node (lf 1812127763) (lf 138546787041308) (lf 1812127763) (lf 1812127763)) (node (lf 68723570860061) (lf 1144040757645852762) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699579599) (lf 7010609502809062080526) (lf 140202699579599) (lf 140202699579599)) (node (lf 3391803) (lf 8191291218610912624696) (lf 3391803) (lf 3391803))) (node (node (lf 33537051025429) (lf 98963563135028) (lf 33537051025429) (lf 33537051025429)) (node (lf 8486466154191170060422) (lf 1022401787874983958) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1007659) (lf 1153043560330412052) (lf 1007659) (lf 1007659)) (lf 3457383)) (node (node (lf 7046766631) (lf 116554675683382) (lf 7046766631) (lf 7046766631)) (node (lf 122609573945487) (lf 1022424880169648188) (lf 122609573945487) (lf 122609573945487)) (node (lf 16980549845) (lf 1153035864151556122) (lf 16980549845) (lf 16980549845)) (lf 98964972716084))) (node (node (node (lf 7379454317793767374980) (lf 9060483162) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 134702591025301) (lf 1144027563506270286) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881991) (lf 7010609501709550452748) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244301) (lf 1044957170078908510) (lf 3244301) (lf 3244301))) (node (node (lf 83417800140907063963435012) (lf 1026933971449659420) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564859) (lf 1135033558256975974) (lf 1564859) (lf 1564859)) (node (lf 1859747) (lf 990876590349172756) (lf 1859747) (lf 1859747)) (node (lf 3342661) (lf 140752253845564) (lf 3342661) (lf 3342661))) (node (node (lf 10403111055) (lf 8486430114392524308532) (lf 10403111055) (lf 10403111055)) (node (lf 14564270279) (lf 1022425977399590938) (lf 14564270279) (lf 14564270279)) (node (lf 8523735143) (lf 7305658333195195957270) (lf 8523735143) (lf 8523735143)) (lf 3252619)) (node (node (lf 15637881001) (lf 139646433230902) (lf 15637881001) (lf 15637881001)) (node (lf 62128917192783) (lf 1022439174357893188) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443449529) (lf 1044925284241702948) (lf 16443449529) (lf 16443449529)) (lf 113258757996598))))) (node (node (node (node (node (lf 286731) (lf 6040240135) (lf 286731) (lf 286731)) (node (lf 11879620749) (lf 138546787516470) (lf 11879620749) (lf 11879620749)) (node (lf 12396644407632502259728) (lf 1022435875957178438) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140753864818904) (lf 999890387479543846) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 2885804043) (lf 138547391594586) (lf 2885804043) (lf 2885804043)) (node (lf 9002839869819446395028) (lf 1135020364117442638) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 1153024868095590412) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244303) (lf 7231952429390097743908) (lf 3244303) (lf 3244303))) (node (node (lf 117110136316053) (lf 963886874261880860) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228358193) (lf 1022395190134030348) (lf 4228358193) (lf 4228358193)) (node (lf 107598678076773038304280612) (lf 828750302298963988) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293511) (lf 8191246185913173721150) (lf 3293511) (lf 3293511))) (node (node (lf 14966841499) (lf 954862083492184116) (lf 14966841499) (lf 14966841499)) (node (lf 14564335817) (lf 1044959918455324698) (lf 14564335817) (lf 14564335817)) (node (lf 1958119) (lf 6936804516513626652694) (lf 1958119) (lf 1958119)) (lf 3391869))) (node (node (node (lf 1335443) (lf 954865384644313146) (lf 1335443) (lf 1335443)) (node (lf 16040583311) (lf 963872581281824826) (lf 16040583311) (lf 16040583311)) (node (lf 1744981) (lf 124809469722718) (lf 1744981) (lf 1744981)) (node (lf 1711436586065690684) (lf 120958628397112) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1215980696489771014) (lf 126451354222597) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 11511025036863824265240) (lf 1135023662652325972) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691792317210438467608) (lf 1153043559793541132) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3277083) (lf 8191246172719034187814) (lf 3277083) (lf 3277083))) (node (node (lf 1253401) (lf 125351037190172) (lf 1253401) (lf 1253401)) (node (lf 14161633475) (lf 1044959917515800588) (lf 14161633475) (lf 14161633475)) (node (lf 1071984270166999206) (lf 990888684977258516) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3178841) (lf 8560262135479863541828) (lf 3178841) (lf 3178841))) (node (node (lf 12013838499) (lf 1144013269855109172) (lf 12013838499) (lf 12013838499)) (node (lf 14027415693) (lf 17181728928) (lf 14027415693) (lf 14027415693)) (node (lf 974931) (lf 846764701211131930) (lf 974931) (lf 974931)) (lf 9060139036))) (node (node (node (lf 581639) (lf 113258758144078) (lf 581639) (lf 581639)) (node (lf 3691405347) (lf 9298185936127558189114) (lf 3691405347) (lf 3691405347)) (node (lf 134704738771141) (lf 7010429357724455305228) (lf 134704738771141) (lf 134704738771141)) (node (lf 141304358887647) (lf 120959031050302) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11879456911) (lf 1135006070465789980) (lf 11879456911) (lf 11879456911)) (node (lf 1126004373065261234) (lf 1144031961552912470) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690034775) (lf 828750301896310798) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 1153040263674527792) (lf 3178801) (lf 3178801))) (node (node (lf 14564139161) (lf 1144040757645852700) (lf 14564139161) (lf 14564139161)) (node (lf 98531217821732469624815622) (lf 1022407285298987028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1049465172316979368) (lf 990899680093700116) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473761) (lf 1153049061915164752) (lf 3473761) (lf 3473761))) (node (node (lf 10846928731713944436742) (lf 1135009369000722486) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 52232238784527) (lf 1022424879364341808) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389566565) (lf 7674692296060883664922) (lf 8389566565) (lf 8389566565)) (lf 138547391594524))) (node (node (node (lf 1646727) (lf 117656670388310) (lf 1646727) (lf 1646727)) (node (lf 93091568025198314593222676) (lf 9298122896727891165262) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 52232775721031) (lf 999887087602483212) (lf 52232775721031) (lf 52232775721031)) (node (lf 3514795) (lf 972891879459455056) (lf 3514795) (lf 3514795))) (node (node (lf 10403111059) (lf 102260621656092) (lf 10403111059) (lf 10403111059)) (node (lf 12685107381) (lf 1135032458745249888) (lf 12685107381) (lf 12685107381)) (node (lf 53332690018385) (lf 1153030365788028942) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277119) (lf 8560289150480558047288) (lf 3277119) (lf 3277119))) (node (node (lf 1279055281468375052) (lf 837768492777685044) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 5436416071) (lf 1022424877619511318) (lf 5436416071) (lf 5436416071)) (node (lf 1958091) (lf 738678309885607958) (lf 1958091) (lf 1958091)) (lf 3375473)) (node (node (lf 7046832169) (lf 1026938369496236086) (lf 7046832169) (lf 7046832169)) (node (lf 131406606491847) (lf 140754334220348) (lf 131406606491847) (lf 131406606491847)) (node (lf 8523800679) (lf 140752253567002) (lf 8523800679) (lf 8523800679)) (lf 1026919677798285319)))) (node (node (node (node (lf 548899) (lf 126452763508790) (lf 548899) (lf 548899)) (node (lf 12617908388) (lf 927843783860142138) (lf 12617908388) (lf 12617908388)) (node (lf 1728595) (lf 140752723689542) (lf 1728595) (lf 1728595)) (node (lf 140753059381432) (lf 846773497706807344) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 13624254603) (lf 139647037456474) (lf 13624254603) (lf 13624254603)) (node (lf 34638441930775) (lf 963886874932985940) (lf 34638441930775) (lf 34638441930775)) (node (lf 972895731106496662) (lf 990899679556829196) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3195157) (lf 8191210142822503530532) (lf 3195157) (lf 3195157))) (node (node (lf 954862087049461892) (lf 1035944469373550620) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 175926021685304) (lf 124805308317708) (lf 175926021685304) (lf 175926021685304)) (node (lf 1099005867797004452) (lf 936836693356052500) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3457359) (lf 8560226103384309628990) (lf 3457359) (lf 3457359))) (node (node (lf 14966841487) (lf 963869282746941492) (lf 14966841487) (lf 14966841487)) (node (lf 1663051) (lf 124806919094328) (lf 1663051) (lf 1663051)) (node (lf 62129856913457) (lf 1153024868766679062) (lf 62129856913457) (lf 62129856913457)) (lf 3506557))) (node (node (node (lf 106501) (lf 102263641866298) (lf 106501) (lf 106501)) (node (lf 130854635831438) (lf 9371909862027747311674) (lf 130854635831438) (lf 130854635831438)) (node (lf 12544308436063486623812) (lf 17181925596) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141304224522429) (lf 855787294031331388) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 13892722831) (lf 139647037456496) (lf 13892722831) (lf 13892722831)) (node (lf 1531963) (lf 1035945568885227606) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 990873291411587086) (lf 14564384921) (lf 14564384921)) (node (lf 3178789) (lf 8560118009296671146032) (lf 3178789) (lf 3178789))) (node (node (lf 3825410069) (lf 139646433181724) (lf 3825410069) (lf 3825410069)) (node (lf 11953940559313576148996) (lf 1022401787338113038) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243941) (lf 7231952420594004721684) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342681) (lf 1153035867104346182) (lf 3342681) (lf 3342681))) (node (node (lf 10773132748219717271556) (lf 1035926877858742324) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14832771269) (lf 1022418281489170468) (lf 14832771269) (lf 14832771269)) (node (lf 111830139851395718072385586) (lf 999887088542007322) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 113258623778844))) (node (node (node (lf 1630343) (lf 113258758275150) (lf 1630343) (lf 1630343)) (node (lf 12550824099) (lf 1135009369001164858) (lf 12550824099) (lf 12550824099)) (node (lf 134705007206549) (lf 6936651388628737638412) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153061709118554334) (lf 936856485370658884) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 14026940557) (lf 116553870131228) (lf 14026940557) (lf 14026940557)) (node (lf 1126004372998078618) (lf 7516979290) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701911) (lf 999887087736700942) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424565) (lf 1153049059767681072) (lf 3424565) (lf 3424565))) (node (node (lf 50029725442067) (lf 837768490630168628) (lf 50029725442067) (lf 50029725442067)) (node (lf 127007486189767) (lf 1022420479438716948) (lf 127007486189767) (lf 127007486189767)) (node (lf 892971) (lf 8191291198819703324692) (lf 892971) (lf 892971)) (node (lf 3391845) (lf 140752388325470) (lf 3391845) (lf 3391845))) (node (node (lf 15503532199) (lf 113255738097718) (lf 15503532199) (lf 15503532199)) (node (lf 100949364644900102929432590) (lf 1022439173015715888) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852564533) (lf 1153024869035114522) (lf 7852564533) (lf 7852564533)) (lf 98964972421172))) (node (node (node (lf 1646725) (lf 1035945570965700694) (lf 1646725) (lf 1646725)) (node (lf 103915996995749) (lf 1035941170838716494) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232641372183) (lf 6936768482219049484300) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 140751448309840) (lf 3211529) (lf 3211529))) (node (node (lf 14161240211) (lf 102262098051100) (lf 14161240211) (lf 14161240211)) (node (lf 138551150198964) (lf 1144040757645852768) (lf 138551150198964) (lf 138551150198964)) (node (lf 193520556769360) (lf 1153043559927758862) (lf 193520556769360) (lf 193520556769360)) (node (lf 3473729) (lf 1153025970828460092) (lf 3473729) (lf 3473729))) (node (node (lf 14966595739) (lf 837768494254080052) (lf 14966595739) (lf 14966595739)) (node (lf 5973286981) (lf 124809334931478) (lf 5973286981) (lf 5973286981)) (node (lf 7584194661) (lf 891800697216483350) (lf 7584194661) (lf 7584194661)) (lf 3482023)) (node (node (lf 12416524455) (lf 6443188278) (lf 12416524455) (lf 12416524455)) (node (lf 8191291231262545068174) (lf 138003474792510) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986798647) (lf 792723705108496420) (lf 7986798647) (lf 7986798647)) (lf 98964972896308)))) (node (node (node (node (lf 1335429) (lf 138547391594550) (lf 1335429) (lf 1335429)) (node (lf 12819243175) (lf 927843785336537146) (lf 12819243175) (lf 12819243175)) (node (lf 6107619411) (lf 1022439175163199568) (lf 6107619411) (lf 6107619411)) (node (lf 1007675) (lf 999895885037682736) (lf 1007675) (lf 1007675))) (node (node (lf 1155085) (lf 138547391594592) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855654) (lf 1135023662652145748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348821) (lf 990906276626694156) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326229) (lf 6789194543922755797030) (lf 3326229) (lf 3326229))) (node (node (lf 10256632912558071889926) (lf 117653784674332) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1597507) (lf 1022418279878557708) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 1044923084413141012) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244369) (lf 999920076306759742) (lf 3244369) (lf 3244369))) (node (node (lf 999903581619568782) (lf 98962489688116) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 6107521035) (lf 124807858618438) (lf 6107521035) (lf 6107521035)) (node (lf 13577312605488510992432) (lf 8191246163922941165590) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3408255))) (node (node (node (lf 1155205) (lf 1135009369605242938) (lf 1155205) (lf 1155205)) (node (lf 7583703057) (lf 102262098313274) (lf 7583703057) (lf 7583703057)) (node (lf 119311307530437) (lf 140753058463843) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445872513900345000124) (lf 972880884343177276) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1140973581) (lf 927840484519739420) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124558541550665770) (lf 1026938369496318038) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696389844703002698) (lf 6493929531958414721038) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326245) (lf 1153024870511509552) (lf 3326245) (lf 3326245))) (node (node (lf 10805780631) (lf 138546787385372) (lf 10805780631) (lf 10805780631)) (node (lf 14295834821) (lf 1022421578547707918) (lf 14295834821) (lf 14295834821)) (node (lf 62129454227497) (lf 7674692292762348781588) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473755) (lf 140752253927494) (lf 3473755) (lf 3473755))) (node (node (lf 12148056227) (lf 927843783054671926) (lf 12148056227) (lf 12148056227)) (node (lf 120960239354052) (lf 140752723410980) (lf 120960239354052) (lf 120960239354052)) (node (lf 2056419) (lf 990883187821690906) (lf 2056419) (lf 2056419)) (lf 117656804573212))) (node (node (node (lf 335889) (lf 116557158809684) (lf 335889) (lf 335889)) (node (lf 33538661834773) (lf 954876377143345230) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002018649834406036) (lf 747685508469276684) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1148555359906676926) (lf 1044942876427747396) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1204243) (lf 125351036895260) (lf 1204243) (lf 1204243)) (node (lf 8389107771) (lf 1144039658134208602) (lf 8389107771) (lf 8389107771)) (node (lf 69825364451407) (lf 7674638246268285353998) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277113) (lf 8191210153817619808312) (lf 3277113) (lf 3277113))) (node (node (lf 12550627467) (lf 98962086740020) (lf 12550627467) (lf 12550627467)) (node (lf 127008023109831) (lf 1022439171136667668) (lf 127008023109831) (lf 127008023109831)) (node (lf 909355) (lf 999920073488187412) (lf 909355) (lf 909355)) (lf 3359079)) (node (node (lf 2751782949) (lf 1135020364117164086) (lf 2751782949) (lf 2751782949)) (node (lf 131405666967751) (lf 1022424879901212728) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007253) (lf 990900780007997466) (lf 2007253) (lf 2007253)) (lf 954862085975212084))) (node (node (node (lf 1384601) (lf 1144031962022789206) (lf 1384601) (lf 1384601)) (node (lf 103916265447573) (lf 1026933971449806926) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110882003) (lf 7231952416195958210572) (lf 122610110882003) (lf 122610110882003)) (node (lf 3326217) (lf 122060555944030) (lf 3326217) (lf 3326217))) (node (node (lf 46731190542357) (lf 963883575726948380) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341879) (lf 1035953266137808996) (lf 8523341879) (lf 8523341879)) (node (lf 1876195) (lf 990874391325884436) (lf 1876195) (lf 1876195)) (node (lf 3227973) (lf 1153035866433257532) (lf 3227973) (lf 3227973))) (node (node (lf 12819112079) (lf 7896134304032744914996) (lf 12819112079) (lf 12819112079)) (node (lf 7047159881) (lf 124805308432410) (lf 7047159881) (lf 7047159881)) (node (lf 7584211047) (lf 999887088273571862) (lf 7584211047) (lf 7584211047)) (lf 3473779)) (node (node (lf 15637749925) (lf 125351037239350) (lf 15637749925) (lf 15637749925)) (node (lf 8781650092016033906830) (lf 1022431477776384068) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248985273) (lf 882795697656070180) (lf 17248985273) (lf 17248985273)) (lf 102263507337270)))) (node (node (node (node (lf 1335431) (lf 927843786745823290) (lf 1335431) (lf 1335431)) (node (lf 16040583345) (lf 8486457139288823463994) (lf 16040583345) (lf 16040583345)) (node (lf 14295916691) (lf 124809335472216) (lf 14295916691) (lf 14295916691)) (node (lf 2072701) (lf 855785095008075832) (lf 2072701) (lf 2072701))) (node (node (lf 1206980094371930116) (lf 125353251962980) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 31339772813353) (lf 116555749523540) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287332425) (lf 1153040261258608652) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277079) (lf 8560118003799113007142) (lf 3277079) (lf 3277079))) (node (node (lf 118207768879251) (lf 117655261069340) (lf 118207768879251) (lf 118207768879251)) (node (lf 13624713411) (lf 1022435872064864268) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 7231862348601457147924) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539285) (lf 8560181070686570725444) (lf 3539285) (lf 3539285))) (node (node (lf 1335331) (lf 1144013269855060020) (lf 1335331) (lf 1335331)) (node (lf 13893198019) (lf 16846127264) (lf 13893198019) (lf 13893198019)) (node (lf 974965) (lf 140752253534230) (lf 974965) (lf 974965)) (lf 3539327))) (node (node (node (lf 1105927) (lf 963883578881130574) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 102262098362426) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 990869992742436876) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544902529086) (lf 140750106132540) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5435957261) (lf 98962489376796) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124557991190806554) (lf 1144031961552781398) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825607806998102042) (lf 8559964868217642598414) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260711) (lf 1153029268558086192) (lf 3260711) (lf 3260711))) (node (node (lf 12416393365) (lf 1135032458745249820) (lf 12416393365) (lf 12416393365)) (node (lf 1630279) (lf 1022439170734014478) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 1153024868632461332) (lf 15638257865) (lf 15638257865)) (node (lf 3342687) (lf 8560262142076933308496) (lf 3342687) (lf 3342687))) (node (node (lf 15369314469) (lf 102261024309302) (lf 15369314469) (lf 15369314469)) (node (lf 120960239304844) (lf 1022431475763118118) (lf 120960239304844) (lf 120960239304844)) (node (lf 1859763) (lf 6936804518712649908250) (lf 1859763) (lf 1859763)) (lf 126452763508764))) (node (node (node (lf 79791760605869320014184452) (lf 1135023663256404052) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538661720085) (lf 963883576398102606) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 855771899526365196) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 120959567921222) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 139646432886812) (lf 10134659219) (lf 10134659219)) (node (lf 4094074909) (lf 138546787516506) (lf 4094074909) (lf 4094074909)) (node (lf 14967038159) (lf 1153024868229808142) (lf 14967038159) (lf 14967038159)) (node (lf 3440955) (lf 990910677626060856) (lf 3440955) (lf 3440955))) (node (node (lf 33537051025421) (lf 1135006070465806388) (lf 33537051025421) (lf 33537051025421)) (node (lf 8486466157489772093574) (lf 124805308399638) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 614443) (lf 1153049057888632852) (lf 614443) (lf 614443)) (lf 3309929)) (node (node (lf 3288670245) (lf 116555749425206) (lf 3288670245) (lf 3288670245)) (node (lf 131405666967695) (lf 124809335242812) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980549813) (lf 990910675612794906) (lf 16980549813) (lf 16980549813)) (lf 98962086723591))) (node (node (node (lf 1138699) (lf 7516930053) (lf 1138699) (lf 1138699)) (node (lf 103915996881045) (lf 1026933972255146062) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881943) (lf 7674692288364302270476) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260685) (lf 140752387833950) (lf 3260685) (lf 3260685))) (node (node (lf 83418980732527781374738436) (lf 1035941170838618140) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 17114325179) (lf 1144040757645934694) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 1153006176934510612) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 1153043563014766652) (lf 3162439) (lf 3162439))) (node (node (lf 12819062935) (lf 927840486801653812) (lf 12819062935) (lf 12819062935)) (node (lf 15638012103) (lf 1022431474957811738) (lf 15638012103) (lf 15638012103)) (node (lf 7449927759) (lf 990883187553255446) (lf 7449927759) (lf 7449927759)) (lf 3449251)) (node (node (lf 3959775267) (lf 1135032458745249846) (lf 3959775267) (lf 3959775267)) (node (lf 53331750412305) (lf 1044959921273897028) (lf 53331750412305) (lf 53331750412305)) (node (lf 17248887001) (lf 140748495519780) (lf 17248887001) (lf 17248887001)) (lf 116557158711350))))))
set_option maxRecDepth 524288 in
private def p33793 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x186c83b907ba0f6131c26484cb14d141ee83d8a7d09a62afa83dc4d509ae297a83bc61b20ee2b4c83cca6b09b22aaa83bc61b20e641d655a84cd14e941ce26784d114b941c657a8ad109aa2af2837c2990f321b563bf86d4a0db173c3bac77f0eea16ba366c7890d991cae3be872a8d071e04341506b85ea0bdc4e347158e2a19ee3c1867aa0d30514833c0d100f94196069807ca0c719ec3c1869a955b132c556506180be06c482fc6b10cdd41760a1905b81a60672339c05f0ce61cb238bc7170ce1416606890578286067282ac72b0e2f1df438b5053809208c2359c77d0d65414645188a500f9413e064807ca09b3d74186504b828e01f2824c4ab09851ce62f484d5082e12e439c874b0dc61e7415d85570c89411e7b085c90a9a188222ec1df035d115622a85b308b94116192831d08a5410e1718e38a08309441278ff29fff186c2c58ffea07f1b94379873aa07b186c2c18650a077185c17c90128c87185426582f50c851c8e3bf87228e231d2c388503981aa01f27e8c6f30dc91d763b7875c8f27185c17c8fd08c7f1e4c36d86130c7e16a415b503791521e1281ac61705e63f42819c417098e12da163c61d0c6a16d416350318f121d0a7eac4f51fa940be2f3857d0c793fb61a085188e931d247f6502d870a01f2815c67300bd1b6639e86d888e7105c23950298af24072813c66b0c791d8e2bc863c8ac31d8c2b04fd38c2217a432046658cca1e1a335c6150f261e5c33586650f0a1ccc7e9854d0c4d409605983f2a0470cec1db501d8c2a1d2480e8feca04316d42e08456a03f187417f858b0cad4076398863d0cd6167c3c28620a0371e543984fed8c2a12ec25c85551fd940663098642a02f160432142cb8c3a0b2a80ac7870f121bb2809c5eb0c811d2630887930f2e19ac33287850e66404a333c6670e91404e25d84b90a9a168431050118af217ac31e500f8e6219ac3a084eca01b177422b500b883a107c01650098c3a0c0432b50078e6219ac3b38598a00b0e841cf802ca007184c2f3857d0c7d147627a851ca00313e42c283570a553ffe17f86509ffb13dc2da8f631f1207c42874ffb8cce1ce27fcc4d70c263fdc31087850cd61cc43c98f769fef135c1c885810c26167c2d0863d0d5212da7fac7890e653fce1ce839b00591aa635487329fe30bac1074fef9fae1e627f6c5a70c793fae27d84fd00593fa62f484d90c793f9e3c387890ed13f967ad87669fc715e47f0c6130c7d3f7e27b85db0a1d3f7605982fd045d3f6e27b8fac9fb33f343c94fd78efe1d6a7eac3410a393f4e30a84b70b4218927e8c245056d18f6309863c9f9f1cc47e6c7950f093f2e2c381d29f93161c7c44fc780be1b5c339c7650ce53f1618e835a851700ec0f581a503850a0614085b505153f0e068819c9f83039407185c29f7f09241634fbd8072175c2ec81109f7711dc2e14e5d9f7639741b38e669c333ef470681e91c313ef60f281e71c553eee1b483731cb53ee601c813f00f93e7e290837f1f3d148e27c85230ad93ede2ec82849f63013c191839906b139b60f681eb041d395e7d88e5706da39b2726ce4d06ce0d947274e4d9cb60db47264fb5972e0d9c5cc4fb39f66398c1b28e569f670dac1b88e4c87c30f8419183589f630dd41b88e4e9f5f0f847aa4fad8c3a15b27d5c5851f530e642b64ded9bda38240eb8dfc9bdb07740f18dec9f3f01347cf4fa7809a07bc03e4fa581c204227d1cdf3040e383a7d0c0e1027e04227cfc1d300560d727cec4830b853e6e1bd83d508193e662c3822c9f2f013c1bf807c9f2b3a042c98e6e9f2713e430d85c29f230ab47c7c5d905113e3613a82ac9f17038413c81088d631e0c3584f8983d601340d281d28dff1e0437f46298cd61e143144f878c221b6c371866b0cce1e1439c84b9097616842a686289f0b0e2403e4f839f0618a43c2866b0db61dc415b855b0b5d3e0e2a5854f0b5e0adc3ba877f0dbd3dbe03884b49eaf104424b84708b8b171456c4aff8b1a0fda501c4ad091522a63ca86da914f3dd427446a98cca1e5a1a9c353005917164a18aff1eae19ac37585c502960544524861d05fa280c16745c595fe250c7ab866b0e821bac35485c51492132c45388a905aa0bd427684eb02c60594188830f06e604c405f8aa583ca198e02f86710cc61b2411c45c595fe250c7ab866b0f0a2a942e28afc954b2bfc4a18f570cd61bac2e98a0305d6187426586131eca0bc47b787970cca1ccc25c8413154a130431c4a03849226bc50182df05ee3e0614e830e9edb187417586349eaf132c3c987310c263db4320863d05e215547ab84bb02a229227bfc24905113df60ca821d03253dee24b84e88a1b13dc2864f798d3a1df43434f778c2616041c8863d0b4e12da378c79f062219a633486f09eeb3d6c3a04f698c4e153c15b45c58c263da431285c50b96171c2e489af15ee2a947b9c1c11ee313dc19d85109edf184c3208f6d8bd6280a7b5c7970dbb1e2436e4f6985c6250a7b3c6130e621ccc33586650f0a1e5c31085490c793d5e30e86130c7a3d5c2aa84bb02960b3a389c6830f021c4a7b2c61d058d3d8e12781d29ec3185420984b69ebf0c741bc85d50bae0cf27aec6eb1eb71e543c94f598bba18e27abca030bd6093c45586410c7a0bc42ba8581150602cc118822f03da074a7aac32306c1) (ReplayFast.packedGroup 6 0x18847ec863ca27f17443ba51398b921e047b384b70f2e44e289ec7430e8219947ad86210a9218f289dcf5b096e44e62aa863ca26f008c1295135867e1492899c53d225944c67fd84b8a25f3f64311512d8b0e1492895c31d06b14396872878ea253188c81bd0370571449e2c1837d07161492892c41b08a5448e29f8524a24304fc156511f9f8209b4084511d9fea12da88dc2e50c45446619686fd00bd445e2ed8632a22b0df41bf860686730ce428651138ee61e5a888c607221f07f42a3510d83f20ab2885c66f22131b040e3510788e21c8c39a5105827e0422881cfc1021144060e08282a1ff3f3c31147819fea19943c050fd8cbe1a1287dc11b21f31a6433050f78bb614327f6c077095e183c7f6860aa1eb162c32750f3892e13aa878c5e121df0cec28650ed9f9e1892875cfcf0c4143a63878736a1cf130431950e58cce13a286dc79d0cce13b2868c4c1067942568579091a036423e3a084eaa0fb174c304506783f6151a823c0fb13bd40ce1c884b6a0271c6c39a4ffd818a01f27f6c5d50a8d3f362c4864e9f1b1c8c23843ef8ace0fba7c5c31d06b93e0e01790949eef18448474f698c223e0a3cac6111ed11e2611e90da8f0713dc86847398c2e1ce23c0c611208d1dfe2f68fec8efb135c7bb451b89ea146a3bdc04320f91de627a90908eef07e483347718c263f323b7c61520651176019845c8edb01347fe476582720ab23b0c61320251d5e09f8f8a8e9f07d47c642bb8c2e0aea282c4f30a0903f601880fc8a3313d428c41b1806606c20d7c033035d0cbe01a832e865b00d4196409b805e026a04ec02f013902660178098813f00bc04f411b8086046a08cc04302310476021811c822f010c08b410180620402053c041014d02ae02080aa839301140e441cb808a072a0e3c045038d040e0188102866300d419841b3806606ca0e6c045039903fe01880fe868b011c1a24347808e0d1a1a1c04706850d2602383488c83184c320474b8f121d3a33ac7950ce91c163ca87568df31d9437c46bf8eca1afa33fc7650cfd1a263b286888e071d9438240118efa004237bc77d0ded1af63be86bc8d3b1df434e46918efa1a42379c77d0e051ab637986ac8e4b1d2c392471d8e961c72355c74b0d5515863b785608ea31dbc3b646cf8efe1b3a38dc77f0e351cfe3bf87508dd31ba439f46fd8dd21bf23afc6e90ec11cbe374872e8e131ba4384473d8e7a1d7a360c73d0d811ad639e86b48cbf1e0c32f46f58f061bd2101c781040519763c0865c8d731e0435c45af8ef616ba362c7790b5d19de3bb85ae8ceb1dc42d742038d8a080a02fc67700bd19be33a805e8cdb19bc02f46618cda017a008c6610021197e32f80108dcb1b94379879f0c891cce3cb87890e6612fa80bc613202d0ade30b82b6857f185c15f42b98c2e0ae215ec6170579188630886208c4f184431346458c26191225dc615097512fe30a84be896f185425b44b98c2a12e225ec6150979141e27985068a1313cc28450d9809e43627e5c04d1f953d6630c8f589f8b013c7e24fdd8b1a3f727f4c5811fd13efe30e8fbe9f5f013c7d743e1809e0f827d0c0391f413e7e0f88f9e9f4b00e47d241d3809a074a1aec04f06b90d86027836086b7013c1ad4359809e0d621afc04f06bd3d560278f548ca7186c32946518c36194232ac61b0ca9193e30d864e8caf186c32b4f63809a3d8a167c61d059d18de30c8636835713f40d5432989f60ca2087c039021d042e01c810a821300e4084452b89f214aa092c04b0249043601c810c822300e4088450f89ee143a294c4f90a51149e27c85268a4b13e429241c38076070a19ec03d06790b2630e82c8859b1874166451189ee144231cc6190c7118d630c86348c67186431950d58c2243527afc03d1ebd197632e8010a1c70d7427d83250b8543862e180f121b9437e2108423005943762b480951fd5146e2be851aa1b70324067822d1f12084286cc32306b5435e2d88606a1ab18543098ae2a18b4314869c04f0921434627e81c30421433e2eb84b30c15433624690cb8b66182a864c5d70956182a863ce530a0637e2862c491091a0c941ad50c388361162860c3a10162025285fc145033942f6257848ea17716d485cc6070c12051c15650b78bae10ec2e14dd587320fca6a3c4af0921338e6718f0d078a3c1a647cd471baa056c64750318bae12c430346298c2218a23c3d0310f0d42d62e385730c47184431150b385ee0bd43fb50b19d1a34fc12e8ed4a15f0e447b050ad82b62dda855c039007617647bf50a98be23e0a853cf5d061d18963088624a14b34640ad8c6aa1473464635815b1b653f3620b84d5097118fe7e6863e8e1f1dbc38750a189aa18f236dcc5d02b6369a314c6290db5427e23c85c2a13b01ac84dc0690339426612985c2a12f090414e8296a0ff41fc02f509580be41fc04f475b807200f422c849509d11cc639887950e8213a2386c75b0efe1c32849c4ab09151d4e3b787528153010405450918afa1462338c77d0ce2017a38bc71700bd417e02f905f035d423e2e3857309e60a1c14281ad05a2141c311908d8ea21dfc3c5508b827201f2844d06920ce182a843c7270d331e0434c50858eba1cda833c14320cd1dce3c487730b5d420e1e2908188da2102347c7830d1d41fe33d866ea0fb036408c5077986a)) (q (ReplayFast.packedGroup 6 0x2314461852f11814ba63cb86dd0571426e84d92e8a5b74b6c5ce92e98b621e0c974819d25db4b4c30652d985ea4b62975cbaf0a062f5a974c783217d4b9e499852f12694b6e5ce909ba5b6050c84d52e3828e01f40fc92e2a5cb16c496d90bf0c154b8e0fa8210a22b16c488a52e183ea070a83cc63b20f641e296fc4f709f2443a96ecb8f171209745a24c2189ee13e42a34b71981630842368b70a5b71e0c82b52d985ee26fa96bc1fd05594b56070808d1fd54b4e27b84f925a301e403b85468f0701cc06880cb0f054b3e039819ca59b11148d652cb8e763f4415c52c9872212ea963c389258b035420652c38bb618e28b6c5e322d94b0626a84cb144d289651284cf146119ce33984a2a57f06a412952bd8a1a0a2a8f7c13b23dd4aee06f8108a5730c7419e46f98df21cb295bc4870b854ad60f781d2a567037c09a8124a1cf177487352b183da07ec29452af849e3d92956c13d02114aae28881f70a194aa606680d507714a9e2fb85c2a2b7034c8ad52a581960eea951c04b0092066a950c0d1217d4a7e20b84bea53b17ac7f0529b85c242d294cc459252f0ed422b46a78d121a9a8c5c41b23154a562f484171ecd4a4e897863ca523105c947477f89ea1dfa947c621251b3f3c819528b8b12138c80447318e6240ca944c2410be219d2943d19b0e6914ce0f18532a50b384c72183091c451c163828784a5071e343a88594a5030d5c24550a18bd2428293fc3f90a5a165293ec4c11eb13eae27c8faaa4f73f443cf8fe09ee317847b8527985ee3f8293bc24d1f820a2293acfe10aae0ada15ac55b056a1dca33bc5610ced49ce882860aa4e314f4306526f86823fa426c879b0e1e0f2a936d0331ff61e3c313526b9f9e12e2934c29b092a182a933c4cb205d499629682330b2d498e29690f0a4c30ccc194524f8466493a92fc2491efe0a0c09f810aa4bb15c48ac525b8382083a92cc3890819495e7ad8fe0a4ab0b7431352538b960b6c31152519fca18f2927c1ad041d493616b8626a497172431052498b8a2baa923c5f90b85047e0138021023e46c2922cfc10df5490e12e81aea3430d741ac8fb1234103ae09280e981d603a42e152418732453a006c00d000a0f14054923f868648f6384868aa477111437d5239885a48de06c8100a46b159c1dc52338a56151a918c3ad0ad91bee09e810a8d6b1ad437d46c38a2e07221a4c51703920d2438486c2a45f1ae40e3522d805e02fc330522b8a3e0fa41ad5229804e008c0ac522784f20432912c37f0a423ea41ad52238e121a8a1fac42d06320cb21f7c3ef07e914d62c186568a67011401981a10a66072435c86af0cc214d40d851e581024794053522187120e1c03d8079055a1764303521f819e103290ec1170016071a90dc08523ca46e290cc37f06bd37562c48dd4a42f01d40ce52158ace0eea909c4e71d891a5e37e8696a423034c20680790339483e0a1874ea41b22a4830c6eb061d3d4e2c98f528a6700cc299852f20c1482e03d8073081948262d98606a40f14bc1975205819642fa901d1ad021617647e04f819f024054900c5710b960b8431145df8bbe18e28ffc3a70ad9111e0f08033008604ac8154437886e111c2e151fd81da02341628158a3f7142c19e51f981da170a8fbc0d901fd47d60d381c2a3e709cc08451f181fa001404c51ef890204928f6c5d50a1d47ae22f84b4a3d3038408551e781b6056c07f51e5a3ba026a8f1c2910342072a8f0c0810152477e04c91dd8cf61a128edc0fd234604628ecc4450215475e06e815302321a7435251d58b4a16ac8e9cfe11ed60ada1a9d0df2362122c0918352a3a307cc0e151cfa00a46828e6c241053a098a816c03d2059472e815805f0d3e1c2408d800d0685472621285c2a38f105c2088a96a38b17948058458a387133c26a8acaa38315247f051bfa11a14128dec5a9056d46ee05c8e12a373021405451b7817633128dac0bb0d6a19ba8d9c41708222a628d8d0df0919436e2f390031fde1de27c5c5c109192b0e1bc8f8a956f06840d74aad95862ab455b471fa1b64062356c1670d5a1c7a8d7d1ab1ed946b60a08110a35716d416651a99fb2189a8d3c2510599469624b80fb082210c27fecffd045d468e347869aa34316142b6519f8ba2467614e824101f609928cdc24122d546660f1902aa32f090c16982b8a32b03ec2195193a0561cb425247458e8a13aa8c8c5d30c693ffe32c8ffea31f17a432047158e2a026a8c6c29d04820a628c5c5e50b8546262c283570a49461e07d894aa30b157c15f51838ae629128c0c5c90c4945fe2ef8634a2fb104c25c517b83820a227c0c2e11f0145e616285c2a2ef0b8c71f51018bc644028bac215076a14428aec2dd02a245728a1c3990b0a450a8b9c559096d45c6045802c8e73054439c511b8b96446a8b7c33f07a145b60e0850ea2d713d42f787749ee717847b9516985ca459e2e58624a2cb19d43c251638ce21a1a8b0d03f0975457e12282b8a2bb3e1c15c515b81960ee28acc2e30c4d455e1248284a2ab162c32b51538d1e19b28a8c1c10a21453e2c6856c9eeb17a424b86411eea13aa8a6c2490b85452e2e484970c4a1e1c27547178e2e10228a4c5730b8e18828a3c1b7041d44e62099138a28b050c03e514386ae0fb2877c53d21dd45062c1864e9ecf3d9c25b854d0aaa) (ReplayFast.packedGroup 6 0xa9c9a981168133020404c52cf80ee4b3a04cc0b701314e2e0d081c6a71300d41b6902aa70f0df403e5385810a2d1a9c1c5fd1f814e06815872d094d4dfe0a182aca6fb17d4074537b878e02a28fcc0ef23f14de61c5936ea6ef0f6420651c58042007400a802723894dd608d9223068d4dce12a8100a6e33de408b536f828a1c529b6cfcb0a494dae29081d2a6d3056c9a45367870a0cf29b2c37f06b94d8e28681c2a6c30e0c25a535d817e02629adc1fd00f94d4e36c86a08a2b04a428a9352a69f02dc1e391e0a697020405b80a8a67b0dc4336533986fa0d62996c0e702494c9e23783428cab162432a532181c21ada977c5d904923eea973c015003a01f28fdc1a704a547c6009801b00f94426884810a84f73f04085426b84f609ac2e151d98cf647c28dac07100e609a41565119821244267de8fc0a137011c18c9118a0ff09ac0e14fcd821a09b413e85c29f0b0c7456183591edf16142934f5d84ee3e82047c08f0ad92f561c3813b08fe12d25a5c38523f52d1e1e280a8960b00c49a749a991d6230416d893e92d7020404d4715806e032c03e440986da02ec040871508110f4e1e983df0ad9243e1b2831906860cb437a87008fcf162432b44dd89ba3f322efc5eb05ee0a748268fe087d30bb42ef43e387c60fa42b64783844215b23afc46d023103f606d825d01f91cc60d0910883971b040e546fd806604b4021837723311ade0a091d88cef01d47b7453b883612ac2eb84588a2b468c07f40038e0640ac001834289e303547c2442b810a029a197c919126623ec1a0832e882b02447f5432f927224c449992e721b50c6e209873085672d1c5d78bd504be2d2a101c3b3265d02762d887830b7e0274101932726720a12101d34d213506ce10a9347042502762d887830c72027410a81b3076a2e520d9c09d17121e0c2d88635269a083c10a80cd121e2e940f18233160a2e4432c86390b7e13c427c84fd0a060dc43f381f90c062e6c4b5825505120aac0d9932d03a61abc35b8b7717161a0c35c875f0dfa06840e4853b0d86071c2bb8515172e013c9908b990b2226a47f580df16be0cbc19882930012105418d842b0cee0acc10149a980fe022c59880bb014d25ae14d8b9112d6097c5a2813f269525ae2df84f709f24bbc4d489ad05aa25ac7b282f106263d7480147e7974a0dc45c4850303c600cc10a8b910b7e13dc2d88b8f0506183412c92cd13561f9c4d081b3168a1ac4097866d080a4cf2487cb8900662e4427b84f90c02419c2ff92d303f63e5c5c7836307122e6c5cb825903c22e640998047060a2e4c10b821d17162cc48da8ab6813b1e0c5c885b10c6a02741038b8d121e2e94300935a921f41fc5ca809d040e2e343c18b910b6218d49a68639121e4d6e1858b8ea6b3164c5cc490f86e2079c01a84f9261e180c9ae825504f22e6c7c48b45085a243c5c5815d008a2ddc046935902021a4c81580c1267b0ecc5cc507f813a081c5c685b10f0618d432c863909ee13e427d90d1070a0e041bc8ba517322e5c7c485931716145c924409d8f062e442d886350c7213dc27c84fb04262c3c9a39361013a09e43008603168a2e945cd8f8902c20ddc4878b9521a20e0483f490f8b7a16c4195842d08b2243a04ec78304262c3c5c885b10c6a18e42b485bf09ee13e41428b8f013a1834833838507120ee204ec4f709f617fc9a1844502822e945ca933b02160dc40f48b5f01c2010c5bb815f01064cf433e809ca67b00bc338935b26794d862df85b126ba0a145c7812b02662d7c5cd935f888a4cea9aec2790c062d140988b9aa6b702dc10e8b30a6b3035c06c8feb00962d7a9abc25b025e03f29aac12926a7036408b532fa65e2ffc1b68c18a6a3097c55b534fa0561a4c07f534d807600dc10a533f8b7e13dc27e85b10426083c96a933ea69749f40885349810602629a3c4f709fa47429a2c079242d4d0e1c190d0a68306745c7533f850a070a99ec30517254cee09a80df02154ce699b813d1f86084a5d8c13d03392d3e0bc8230968f2ec45a78259168d2ec612d825d17614cde09e933581960672999cb8f17220c2c5c65331806a00cc5d9532f86ea0dc45fb505f8342417a996c0e10982042a83fcb91174a2c3c5a28b9917162e6c0178161017e027c02281dd026241fa994d3290cd94cae338866d0cfa47c634791f0a6531a3c08153278286067406880cb04254c96018803516a14c8e13c930ea643013c27c84fb06f60d741d98215042600ec0fa80d525c64c1c03e4e6d9cda074a97ac37d25e94c7e5cd8ba109ce2e6298ec69f02314c6e09e811082c70ae40b186ab0dc54c6608c908709454c5e070810ea62b16c43045313816e40aa988cfa500c64b5295dc13525754c3e27b84fd25c14c361ec835aa617140c5ca5309808e010c5b4530782720f562de84f909f6123c24683d506b54c1605783f2a60713e427e81d2a6030af497fc55f09794bf627b84fd03ee070a97dcb95085a2e6a97cc15125cb131c96dc41709711e0e96d862f05da1e0c97252f789ee13ec220833c8f0701a43c18ba6a5cb0bb496d862f25ca2e9a39ec73d0cdd4bd627c84fb08fa0d72972d09d25c91e863d087a300f94bce1488b5ea5ab00e496a52dba5b601a4035819d17394b6e17692daa5e304fc088490f89ee13e4488890f0a5e2432977c4f709f2))) (q (q (ReplayFast.packedGroup 6 0x521e8a48930a3ab1aa481945af8dbe47522adc55b0b5e1dd47e891d58f3249d22adc55b23a9521616b82d31349520e77d8ef3085a34fa04dc081016e026aa40c37f092151fe24685b90b7a15b2329c4e10ca551f616982d5117d405680a830ea8f70b8c17088bea8f342a44f754778b561dcaa3ac997287625eaa39c41121514e76271939ca8e30e641dc546f8322192c0c9509589924252a36d0f9023151ae181946989c61f9aa33d3ab283d314e0b08c52a8cb0bac7b25091a12245f2a31c2ff1ec951862c18524a8bf02742b6545d8b161384a2a545b807a00ec2885459899242baa2bc58b28ab0c0c32b545380c200b2a28c4f50afe0e442b0544f840e0a02a26c0fb1a1142a616b861105e609148544f69848a17247b445ab8ab616ac15b4f6988223da2a25c5931e3551260e893dea88f16cc306544586ea19c2a21c15b18c9510607d87f4a87f16341f9519da33a2062a1ec5b50c1950ee26990ae9f8f3f1c1534f698be23da2a09c151282550e6454901b08260544a125437809a013c29546bf838e1afc34f45e38bc64532a1ac24927f150ce1848e46a8630b8c476541789ea505aa17cfc1021d4266014802b213150b638e86d0a85710b4738542985e6457aa13cff50dba509625e82bb8abe0aeaa11c08d02b1508619e83bea603406c4549300a83f47e40ac541d87f20edaa0dcdc1262e34c2a0ccfc9041d505e2f68774a7b3092c9ec54158b06149aa09c413072212f2906d20d22bd50460e881aaa81f00ec01b820ca81b0e641dd517b8bc645eaa05c3071c8d50260b08e38a80f04fc8f4540584920b9c166540385ce3efaa00c391097d4ffe17f82caa7fb349c6dd815b18e14fee1d5856ca7f30bfc16753f78d060cc29fac38306794fce29e8526a7e33fd437653ef85fa3efa366c30f0d9a1bb29f6cd311b82056c63c410d828204329f5c04f06aa00b276fc093011a0eea76ccedf1a6210b476c53e9882612f29f3c56706514f96025804903310c9e1938424a30f461c4d953e3877e0eec01e8ff2a7c318542098772a04b1634812511d85ee4a72511c2fd059d2786850841709aa44743cb49b993720bd417989e09373288c17b89b8a7bf161c11592650a4d02be05783eea7bb17ac7ad88a91fc2155c81a53db8ae6171c28353d9836e06aa9ebca211222054454a53d585ae188c3c288a905ea17ac81a8557225d4f363c2855727994f161bf8358a3a308548e88212a25f44bc7f051cf89f2473a1a9c4df06a5474e2b891d280030da4000473183c21cc29c6c3792719426e1b2909aa6a704ac9a94fcd827e3f32936c4c924d90d261b58348a76713dc2b64f75899e3dd2871c04f21c51e4e2f58792a5df178c9e252c186ee4eca937c61d25dd28969608a24a43702dc90d400d8176003208fc06b023d15762c0926e856b157415a51d58aa247527f6c0791fd94a762bc929c800704b40014103825e040a832c04b20c903f609780fca70b02ec9c253d3817a026a5a3c0bb168d3e161bc8f848ebf04b43af496b817625aa9a8c1d726a1478605b91e087eb0da41fa5239825a48e2361c1dd0d85490e0f09242a7770dfc9dd53b583ee4ed29d4c37f27513cce1ce8f32a38b04148e2507f83ea41fa9b5c1f126d52ade0eb8ab6a44f04fc913522b86fe48aa3bfc57f0efd46be17591aea37702ec8dd51b7818246da877c5d521dd146e2f3851a8ef704a43bd47798bce1de23abc0390ead4f4609e91e8a5730de495c52f787064bda8a8c5e322a144ae1bc912a9f8b0de47e2527b8b1a02cc118479385f249ec3c953a7849a4e9a8e9d12f2539472e54f856f0ae22a6c55085db23a628747b6865923954f160e09151076a08528e5caa323962a7c8e98a1d152615bc54d84d714ae3f6e1cc858d1fb5472e2a48aa3153e474c50e857115420bac9e291cb1fc21e5c7fa8a930a9a12ec9e7c14b27970bf416551cba3962a8a8e9ca93121615342a4854f05aa05449e58aa305ea474c15d85a70dc63fec25e53cb953e15c4550890b1526054416a854d0a9e4f3c15d86e31ff64f2c32c84c521e94f3e17989dca79b22a415b53cb95264f260a884baa78f0bb48bf53c585ee27729e1c4d70975474e17a815124f60aea8e5c5eb13b9412e2a4854f23a51be60fc904a8d6b1be4252450f8ee61b4c14b427d827e044413e827a88a3143c19e433186e6030433041b186e2140c19886b5036110fe21f84510b85000e23680dd02350006023846d2396000c000869f02354f060138124a77f010c09686708363077428181a103614ef626f84908cf30f1405d867d0cf21bcc34180098686002405453bb8a420d6a029c3c701550146000805100a64ee6252908702314ede2c683f0a76b142c0e153b383d24ec609986708e271c4c203410384ba040a9d7c07108194eb606990be89e307ec27853ab812615b29d4c51f07ae0d6a9d3c24b0059419609b9064a29b18748a653a58b160c0c32853a3849609348024fe79fce16629d0d11b048245929cfc37b06b54dc68dc80dd26e118de2e98636a73b138452f539b8f2e1b748af5399837206aa9cbcfeb1ebe0c742e1824f00594e563c687530a114e4e27d84f706794e464538762a71f0be446a4f3d8ae2494a799c0a1012933ae6758f3d078a3cca28ac0d90a294c9e1b6831907864c9a8fbc12923ed4e367d4912aa6a7) (ReplayFast.packedGroup 6 0x47bc240802906b155f6abe84cf09aa2b3aabecabb09962ac2abdc5eb05ee425aabcc04b009e124aabbc84f109a00b2abac2f7200555ce17782149c8310b4720557189ce390aab7c46708da36829c3c04f270d52ae0e294aaaadb0e443b7956ba10a3f52a6fc5e929bd52f630a84130ba252f28d5c2eb235618e2ab4c2f91ed143a61c893db21d20f4215fc4d5082e537c8c282bf0f2e155c3225401882e5002a1fc399287d559e36785aeaacb0dec1ae4fd58bda3f52ab1c4110bd2156aab0c5e70c8944fe209913eaabf0e8405883f685770bd426a85e9082e0b540a884bf29be0aea314c6290579522e2e4948aaabb171c9ea555b85f24a72aacc5710c45555e7fd879d0e763f44aaac2f523794f16295852706464f12a03c24f059d3f562bf8fd4a787105c26a85e91ecd469e1c893c2a2f7043c98b91a6a2030b9ca02824922f644047b99406aaa7023401654d18b5a169c2d082d7279b0bd482594d1279a188aaa8c19501220662a7fd4ff11e60b8c529530588164c1283ad07b20e90a262ec828304fa0a22aa7c04520bd45be8b7852a8ceb16b425c446588ca19d2aa6c5ad097d52ee17194baaa970dfc1ad41a383be068c0d755498ae643aaaa3cfd1056d55162688a0ea277406c89d46a9a8b21aa4524474982a21d22aa1c2f70ec11d262658748aa833f6480c51bda03219042ab91bcaa7f43fc857553d89ae405aa5fc5eb297d52362f4948caa6315e480c552f8a5e1dfa925c3fd24961e1c7bd5529848a45aaa82c52f2a0950c62f5948ea6b73f3ca454a4d867e071428e4a498b02135c31e496d872225b239ec5d70c1514e639e8538947b196426e4a358b120fb2514c3ed143f0df41ae49c387124d6a476c8ed147925b62c089e091db25b480d8a492a5228a47ad8a4b149a23b4a948a290cb2439c87a8a35143e138c4e14a4b899e28562f48762938750ec50a496d91da292c37584c107d225b44e190e70cb2293493e82d12a620c3a4e1c29d1385292ea948a29143e125c3a09529145213ac2638a3491db292c51e9431149a54a451488ed05c628d42f484cf204e15e45245431949629242b89457147a54a451484e3142a28d420b943124d954a651e952f28ba2934a9489c309a217ac31e8a490f3a199c268953b87fa13b2a97d52f142a0e6492b8a14a273132c89c5539848217443b9553789860edaa97ca492a5e292aa9ac14500fa0df41c383eeaa6702cc2c680d1045d54be2b8952ea4f317ac93c553185ee270aa97ca4b1492517452689c311da447417191a8aa5b0b4493e552b883612ac2465529949215e4a2e8a4caa4f02cc1f8505f83ae417a90ec69d0d7a4872a92c081014d548e2e98632aa430e0c01e8049018e1be2a8fc5fd08f6170aa8ecec71a5210b475f551b9cb239d42168d18aa3304f47d251538262036c8a954bba02a42d2368d4bb0da14f6e20b84d3206542369ed908d2291545e0a8951589924b22a89c417215152862e494a08cf30d9c33c40538176014aa88c0b908554a562659294801b0d9c006411f80c6047a2f1c4f70bc514762f3851ca8bf1864a2f42c785d60b1a83fc1a720fd543e7cb807d00920fba9d0c04522154e5e2e593a09ec3013c9cb454b882645cc311854b0a9a1dd439a8f60aa1b07dc140550b9fea1dbaa84c0b315fd541e2bd83fd0b2954162bb8594aa071dac2ca5501a03651628edc0d923b540de16b90370c4953fe16a82d7129953f654a84cb153d53ee57884cb15bd53e68468620a9ef0b5416988b884c70b4c13154dd85aa5372a7ac2d505a6231a8c2c6dd1fea4612a79c5e10a1953c634891f6969f05ec5a754ef87fa1662a76c5790b2953960a88936a63304b498c440188020f2a932d16d24ca496a2f2c5e508a6115c19b94e4a30b461425f54eb834a4ed2a74c56707794a0626f9280a97f091430b84cb082652faa73c4d1202d495e30c9256a3ab535426b91d4a9cb041c03e54e38656116aa6dc58d29b553867bc842aa9bf3f443cf86e31ff6105c26a86450aaa12fa8a9d153020153760a8915ea9b702cc11654d986ae124aa6bc4d107fa13a2a6ac58109ae1912a47c24505f2523aa69c5870a4d0d461a8848aa9a3412c89751c18826470292bc58d28bd2bbe07d82d904c913d627a8aeea38347042a5855124ae18828e9c57923a5533e2b88620a99b48541de83810819497e124828901c2497a8b2c4f322ca4522a65c0fb1aad53262bc858114f1531e0258049032153162098411155552f607d8675297945ce3c587850eea406c8b954c38dca0afa97fc15125fe0afaa60c24513dd52fe81d94930f3215443ba54bd8d9609928e0c6110ee61dd43cb878b238152ee38e8430a9731dc435490a0a96f15e485054b58b1a519aa59d3ab02b1524e30a863d0f32524c3cb54b18eea1cd425b50138862404c25b54af816652b62c6822ea957029411854a98efe2bb2a53c0b303313e367c68798a94b090c2ad51c1a3821882a51c78524eb3d6c45492748a3b15f428e50eba1d642baa50c2dd0c49527e0d385c2a93b09bc2e15485a90a25a41708a40a9370b8c16a8a40a933356c7a4842d1e51525e0659056a8fb51f44b4547ba8f6269416f8936a92b135c85754938eea52467fa91728ab7184c2ad548fa0964f52a3bc6170dba51daa46c4d52271495e92b8784a9170b8c3125489926e)) (q (ReplayFast.packedGroup 6 0x16c5a880390ac615a427c84fb08be4c342338b6717ea012c1b095bd1fd5016e5ca805b178e07345eb8b1900b62f1c0e68bd7025e05b40b9817702f62dec5b38b3917fa036c98681190d3e1a24a884b1986122fa202dc1cd00b62f5a35dc4fd09f600dcaa941cd972a41745ca8b19181e07342b1822a839b303c5de8b19178e07640e686b10d760114600803102da2dec0b9817716ce2ce409491632a212c6682c8b948d772fdc06080bf178e2c64104820717ba4d445d941cd981e2ef40e68b6702523f1c01880450d364cbc33680f324862c645ff86bb17ed2ffe2df80c1178e2e540fc82070412050c7c846bba4862c6434d81cd265e2d9c5de86bb0e024cc41c3837b07122fe45fa8bff08da4d063618517001e0d1a998c1cd16ce1a6c06c85bf0b6e13e42d8933117f20f54871875f17e94cc60e68b670d3603cc2de85b1028e1dec22f84b50766116a997cb6709f213ec1b18c01265e18145ff836b17ea0d7422f877aa65f0d8c2df85b709f216c45fc836907aa56a2600cc0117ed490e0e68b67025203642b19243178e08ac9978b390d360464986818f17f94cbe05e86852a49490e342924324f62ce2921d243043a2fa2921cbbd039a2d9c34d829526a907360e6924317d149ee05b9524a48705cc5ca4c0186e64cbc3028bf8839b0bc42b1822b05e2158c0e687890cae062c11841cd980207e41788139177a011435d803109f218049218bff055a180c0ee8bf9026219b49988bf724f6500c5fa8517039a0be4476527b89f213ec1bd927b06b54cc605d8b9502e22ce27e3c1dd1f8e2ffa986c45f09f213ec234846f17f2287c5fa510b808a07743364fc78c02300202dd05300b62ef20e3c1450c19016e02d8133172a4a845fc405b838e4c3402d81db008a442c1039347163209540178fc6a21701145d993310342442a986d5e71729016e0ed84f709f20d8c9218b670522419c9218b6700b601641b18bff265e0dac06a8bf5081a0f041ec8b3901564874343524389ee13e41b1924320ce2ffa921c363261a0dac9838bf4850b16fc2d88205050a4d1a0e3c1db2bc22ecc0d095b7178e490c5ca86b9268257940e355b781720c24adb52438d5e57845d99243167202dcaf18b18abcf0a44af2c28d16ce05cc5f455e384122adc12c8bdca4872e5435795e1176606842df8049013a2adc921825504b22d445ee95d905de05dc16755e1abc22f1c05e830b1632082c5ee55e1840a081c5ee8b19060a02dcadbcb9517d205dc59c55a9a1c62fd29a0c1db0522071a98ac5630462414c11746f18de2400a5f8c56315f3012402682308f132be498a856309f22fc427e82f10456074c03b80732b6e1e245f884f90ac60bc411584fd03a601dc039830926812fc657c8bf1262b1e2427b84f90b6256a4304505389f213f40f681d296032c04026856305fa414c5804bf1813a158c98a8bf12bc608b40bb95e0abc713e427e81d32baa01cc03b819d1749578632d8ba6abbf458c21555dd89862e72580c5bf16014c5604e852d0cb64c52aedd0510c19576601c84fd09f60244070802cabaf0b0c1774bf18ac608acaea8bf0a62b1e2498a55d589f213f4ae9c1f103a50b66ae982e505b2294aae9c94d05b623ca5b9cb6316e6145c5b452f3971e4bcc5c555d1895646b2ae7c07900f60ab23c4c09d0f11572e0a182ad00e6415aae1d5cb172d1e263c495c325ee573632d8c2cab87570c32d90d6ab972e2c28b8ba4ab27061c1184bc3978630e29cac5730b8e4e548a4530d86e20ddc5fc52fb827e564a607c4f909fa4ad25e1cbc30a2e303a580d5c914451e263c4809d261e09d427c8f890076570c2df865b18722f945e194ff059a2c0428b8c0f009e5722580cb0105c6251a910d2fb16894456317865a976f09dc97847898f122be604e865a914b30e46008503176d1e263c484f909fa07e40e995c30ad213dc27d8c3918022edc5e1850321ae2be428b8c0f222a22941ad92f520492f469858ba48f13570c2b184f709f213ec61c8c01176e2f4428188a315f62be42c990d71836051c91087891f4e2f0c1168517261a303aae4c15502ae3faaadcd5b91799571e1798838ab8b061c16655c38c022e9c96f807520ad1c16382877ea8a713f427d806928a557065c48b8f04b22e42856d0ad16892eb60f081e5175956fe1958458a60f13e427d848106b92eae5d585031779414622495b0914b13dc45288a301aa07e42df85b709f216c41bd90510df24c1c871530ba6162e22adec0b107e553e6a7c8504ab77030c03e55b9969210b45e355b7833a2e32adac5bd0b7e16dc2d8817302da4382ad9c4f709f2569603a95a4aa9713e427d954aab630e0c9c955af898e2b5aad6c59317a14d665d29359171956ae2b48381077556a6305838b20cd105607384149ffb158c7fe55a78716151aad2c0730a8d3a2e12d825d1d15568e1c3840ca88351043e55187a30e2aa2ad0c4c31cf5413e1c3904eab3f15c47fc451da05e3fbc28e559d81f6266a204cf431ea23b2c7948ca519da3d3c1e385930811566e1b890f8ab3314f48f655978956181aacad5811c0d564e13b82acab2333a41e48f2eab1f3d1479c83c519dd56362c4839907ed562e81788ecab13326c6ee815b1aa1561e2c19436ab0b0df41c383ecab074094ab29508ab0339f428b8e60aaff0b94aac51ef86fa) (q (ReplayFast.packedGroup 6 0x158c0fd8716886702942b1856909ee13e421983f10e7e3032219c5630ad213e4604410380a6029402d85630ad213dc27c833f08662ce40818b1107e2306439fc8ff0e7e23f258bc5b10c192c468f083b1075e2c82081c33f070a040c05b80b916220ec45418b148207040c34380aa96230e1405285630ad22c42081c385067e010405285630ad247840818b1187e22c741da8b6f0f621c540fd8b8082070ec434884fb09ee4d9c213838509f2151c88781d503ee2c5c588803302062df45849051163d2e061c285630ad20fc458e83b50f622dbc38b871496fb0da49d84b3997321d561d891e1161d10ce19f8053014a158c2b483f907e210cc02d8b9d09ee13ec47e87550a5a0e148688b7112051d5627c88ff09ee23f45d2873f8a5e2402219c05b17ba10ca38ecb6f033910ce02d80530ad20cfc2b180a507f20fc4219871d25ee05bc2de848b02d22db447b471d8ad20eea219c33f014a0fe42b4856307e21ec402d803d21ba13dc47e85bd013a240c2b985c7167203cc828813d01be123c47b8b7d0eaa1cfc38e878b0c460b440d9810511ea10442194b7d89ee23f404e89030b8e15cc5be4b3989ee23f404e89030b8e15cc3d8805b007a16f42df85b70b62438409b8b3905a2188c3c6875316fb14240d68fc304212ce604e890309ee23f459c82148e2f07c4116405380b6014c38b8b7d16ff0ed45ce4b7d96ee13dc27d85b1161e42b40af9051173a2e442268bb726ce183238bc05300b62fec605871716bb11349c9807517612d5661c95ad18351c5e02d80a518162d7438b8569012a00f42de85bf0b6e16c45aa80f121c2514c5abc06303392d56052803d0096302c5aa8569075e158c5ae83f125ee56d40ba86570f122df40ad921b17f22d5a5becb1f163a2c94273907896ab2d7497b85bd16aa122a5aec3af007a158c2b485bd0b7e13dc27c804f1f8a2b0c95c90dd07e6113424480f08e2f2c3405b802f00b6302c1d78b7f25ee2e0402080a5007a158c2b485bd0b7e16dc2d883f116fa0f1438b8b85091e43848408b5c970b2df42b4805b075e158c1f8803d00964374091805b075e2dfc97b8b81170e05d45c24b8788ce139c52f471796fa0ebc5bf92f717020dcc2de84f709f213ec226936726762e1c2478b5d025a11b4530871714c5302e5b792170ad20eec06990bf0b7a4e4c2d884570ad22dec1dd4b6f807a16f403c807700c601c40a28b6e86a715a404a803d0b7a16fc2db84f909fa16c40278ac321ba048c1a9905121c130267e28ac309be0fca5fdc05b17bb0ed406590bf0196067401e85bd00f201dc0318b6fa72617942de85b1066e115c09e92e702112d560ba848e8a63415c306405397f614c45ee8c0b0d7613e402d85630ad202941d883f31f8a0ed40298c27181211bc5b7405396aa309c60a8b6f0ef61a7c34480529817016c2b485bd0b62302cad5939308ae4eb41dd4c1fa0e641e2605c0a500b6158c2b484f9075e0fcc7e28a6717f2301e60b83c51815299e02d92f709f23f142de848b02d22db427b8a6114c6297c5338c058a5e2992533c05b25ee16f427c8fc5091613dc53083af09f630141c290d114ce2dc62e38b70980b30c460c84e718452ffe9a290d096e315cca7c4b6d96e22db4233846916d12db6603846f16d92f7629880a500b6158c2b485bd09f22e845a383f317323f141e38b97173a4bdc5cd931f0916119c52f46bb8096039c35d4b47875e2e72298c05b0a620ebc5ff453182de14c2541c4f709f2419a298c05b0a624bdc5ce4531814a016c2b1856909f214c41f884df158514c65cc8b9b17f62f7402d85bd09f216c47e28b97078a14c435d80e7091e2d7c2368a6314fe570c607860c94ff16f427b84fb0b624a649b3453189f2016c7e28b9717362fec5a28b0f02c22e445ce8c05161e2e641b98b45026202ec0188531168a00c427b84f90a8e443c0f881f717162e2496e954e8a6302045cc83c506e602ec0208ba50a624d641028b8903c648b43418b468a6313dc27c8a7f0a622a0a38bc52f0a6314c438b4c05866e30065d38bfd8c5e130a5fdc05b01c22ff42268bfb17fe30025eecb99173602942b185690096013c5ee8b5f07e2420c5cb4c0181c22ff42268c2697ff05bc5ce4bfb80b603845fe844d173a2dec262856901c22ff422680a50ac613e41f98fc517f22fea5fed39300f2042a5fdd0510b7a131427c8fc50916038401e8c1f1812119c4208edf1fd52fe61e383c918092fde353815297eb0464351872f094d2fa61b984a697bb16f4025804f091d2e5606e811896a301248b8407f81be3faa02dcb9500fe016c5a88039027a06740bd807517af01cc03080d11ff92f1e22284c2977b095495d407f97f601fc02d8b51172a2dee09e905a96cf0124aec4b39835a4e520e6c4f909f6559203fcb95039a2fdc5fe805b16a2158c2b485bd09f213ec09e819d00ea031403f8b3907e62dec1e3835b02d22fd42498b6708de297a0e6cbf717fa016c5a884e717662fe203fc05b16a22fdc5fe803902962ecc5fc8bbd039a1c9c341869917ae2d9c02580df178e3fac045807f167202ec9bd4bd781ba4c3408c4bc78072012c06f817121b92ef602d8b51025a04cc5b38bd725764c8c13b821500b64cdc5a84bb3888a2c6604e84c2839b2fdc5fe805b16a20dcc253930d039a037c5b341cd97fa) (ReplayFast.packedGroup 6 0x2f405b80bf17322cf45e58219177e304c5b585630b7a16fc0bb8bed02f205ac14a8c17091a195c167846913760bd43c44433838e10cc05f8b99017a4a845e54433816a42fc219486f80a60cac2818bab25d60a445b04433870e071c05e80b7016a2cc45c6843307ba1032219ca7f14ce0864ae18ba5172e01245af8387016a014c19585bd09ee13e45d0849308de2b04437930b0df207cc1428141209d071e0e38b1b161e10cc97a8179160e02ec58e81cd07ab0dec1ea4433838e2c6c58785bd09f213ec219848d06fa0d6c0598b0701724a8458a44338ad213e427d81cd204a0d8220ac0b50339071e58585bd067e105458480d9038e1314249846f098a014c18c833f161e158c38e843316422c1a395c6570e561e220e3cb25161e071c0bc8b06838f2c3c05a80bb01722c7458a819d14ce16c40a181c6882b2c2c5878053065615a409e841508be11bc2368b25163e298458380bb163a0e1c25a84450779105602983191616105458e80bb160e2d9c58680dd14c62c941e1871c94c702ec5838a6182f22c3a20acb0f00a60c64585805500b22cac58380b9162a299c5938a61164a05bc58680dd02321a7c38183470a2e1052530ca67164e2c1c19f85630ad216f427b84f9098a0f2424983f714c230145314b2b961e014c18c833f1616158c2de8b67161a037438e8179164a124c590c72b0f1205dc32b4b1380ae0a54917471d80aa016438e4a7f87b229fa588c5eb048a0afa53fc4f909f64e7a533c38915051c7638e81188e630c641a146bf8d7e045a38ec69f0e060d0a360c69902391a562ff8ba6882b414c589410386d640aa03fc04b00fd016e1b9840720aa128a029c05b082a014c08180c50e39040e20a80530206016c97b85b1018a14c2029c05b00a6105408186950e620ed4029805b082a040c39883af167a1b0459585630ad213e4583815b165e05bc59f83f314ce3f141e18b3a8d2b1cc497b86c1165600f42de85b1268a4e4c21392990d2a2cdc53f813702862cb459a828f0a2929fe5eb819c8e631b04588819d0b7a16c403c814508ae4e4a360d05116ba2c4459c4103882a016c27b84fb26ce040c2268b11176119be06e93188207016c08184150cde17fc1c28a83007a158c53f822f0d2b05cc0b695b516422d5a337c415018a14e6969819c882b040c029805b166210541c28a830c022d1c02d8053166214e427b8415070a13e42a38b8f171a07945cc80c1168a04bc01884fb09ee4d9c2138385009200f42b484fd03e207dc5c58b8925ba01143378b9b25ee0eec045802d01ae0404349869520561cc47da8291260e2d7a337c045171a03045a2803106e6417a29cc4fb09ee10545b79366882b2d1c5d285391712078c01984f909fa2e641ba841520a22e6c3378b8d1702030436086b3277e2d7c95a8b8b177a2ada360cb6716ee19f45ce83b5161e020c9e9466f973219bc05f8b7f161d19be29c8b8904322e2c0d080c7082a41445cd8ba517320dd40f18033009200f427e84fb0cde2c3c045802d01be2d7c0968b868cdf2e2c0228ba517320dd45c481e300662f7433786c117e22e3c04b8b8b174a078c2b484f70776113495c933b2b86478c5af4bf1974a0dd45c481e3171601140198bdd0cde1b040d081f91f720de43618b9697bb41445cd8133025a2e3c5af81f91f720cdc99d4b6f889a2e7220acba517320dd45a28b7f161e02fc5b78415025e04c45c795211735105629c8b8904322e2c0d08045174a078c019803d0cda19ec20a936916ed105610c8b8b009210545af8b87a7422e1614a8b7d843a2e4a5b7cb7f0a7208425a0cb93171208645c581a1168a2d7c14a8209245e2e4435793508a732e940248569168e2d045c781e916de2df45a28285006204bc1dd80c317022e6cad8838317322e340609359174a0dd401e84f9095612cc561807d172e07ac02395c30a712e062d884950c192df65a085b12bb52dbe5a085b125ee18325a0cba5168e2e640fa930f2646095413a8b4516822e6c0988b9d076a00c45c88375161e084c05f816123b2442c10c8b8a9683012401e856907064bdc0a395bb0775040e0298103174d1cfe13f92fc8207016c2d8873f16820e140814b418e7e435a588c56901a64a9239fc14520b64bdc828803d0ad20eec27e84fb16820124045802d0b7a16fc0b8816b01e10d4e37c860882074b7c305405380b6014c081835300b61cfc9a293928e7f016c2b4873f162204f4226933507752ce62d88530964316f42df85b70b62018406590e0962316fc27c83c11f8a2fe4603816f02f616f40ba80a5007a16dc2d88b1117e24382588c5bd0b624a5c97b8569240a0eea39fc05b16f60ebc069873e8eab04a48ed473f8b7a16c485f84568e570f04268907888672c6c1e48b2486a713e41e08fc5007a2e5c1e283c917322e841c083af07624e4c5878427013219f4348872b06a641445cd836908662d7c236812d094910ce052804b01be060486e4353884e158c2de85b1168a115c8fb8b5f08fe06045bb91e709ca04bc0c68b8f0c061942081c05300b6040c1a98b970eaa13dc95c84f915863f1405285630ad20fcc2448b5f16fe109c2b48b0f07760264226867d29e22d121a9c05b08660ec41a991e116350d4e1c084f91f8a2b0c9c983b1014a0d4c0b484ab07a910ce27b805b08660e1427c8547014a))))) (q (q (q (ReplayFast.packedGroup 6 0x5400b806d00de1494156860d096a11e42e18b3304a51bc63e584ff0f8e01ac034803900da01bc2a386f10fd61efc07d8b468de3004c01b803b0f521fc4599934d04221f4c168823305ea1bc23d4c7d70fca0b4c16f87a88fcb004c2be87cb00d600dc01d806d055a1f942978813107208423f2c0391ab21f1c07d8ee3053a1e923ebc7cb00d601b41568b33115a205c297829d1dc51f2e3e58b270fc91f2e009803700762c9c44f8579269a0b4410882330bbe20323e3c7c70fae20643e587fe903300ec7b8880c8fff1f5c3e388190ffe227a40fc2331fb920662eb803b007a206428888a09033004c2b887ff223a1e5c33292010fca2cbc92688308fff175ca2d47d78f8e00ec01e8b4110b51f1e40c87d70f8e45243e588168f8f004c0358015007a00e429d812510561ffc3cb91490f96221c01e80390a7621d47fa806b082e4f6c25c87c710a2052c0a8883705fa3f740598fc303211ffe009803d007214ec415881e8faf1ffc40c87d7107e20923ebcb33165e217c94d87d6907f004c01b803b10ba15e42b7955d10be4d3417682d104221f5c41cc2330bbd207eaa1801290332064009881f0bd600f401c853b0f0a3d6c41c8579105618f241cc0130bd61e147ad88711122133c41c482b905621ac265886690730bdc320482b899e135443d481f807a00e429d87851eb6004c40088130af2428440248198f0a3d6c00987ff0bd6217417b8fe28feb08bc7e582288fb3010c87d47cb80d200dc01e806f0fe9004e3e58013111601a401b803d00de20643ec88b10feb130459d47e396720ef23ecc7cb002600ec7b888a3007a00e429d88770be2105c30a85c722ca544c1208839165e1fd23dac4f320d9004e18193a528d6515c32c909d098a00f401c853b002621d444b888710a222b43d7c3fd0eb7403c9ed401380d201bc20685d70032004c43d884311020ff43ad87dd165e201441582f31c851d6e1fe857b006e00ec900878d0ea2166411982108027175c00c84c5007a00e429d87af0f6a207c5978012803315cc2b8945b113d004e00a8013002e00643ec85cb0eb655dc94888708eb748043c2878f2036199c3f1886b107e0ff4936840f0eb51f8e034806f081a00dc01e8417096e0e3c1dc47d98fc61f543ec8829882e49b240fc06b00d200e401d806d00de0b4417182e11efe1e823dac03d103e20cc41485712522172c2e387d322a220c23d7c03b1ee21ebc7fd878f229249342b8889e8f5f1ebc41f87b52a2e21aa3d7c41727b612e40a887ae96f3105c2b8926c96df15c43134b6b9be2097c70e4b658b82116a5b0c2d729e920f62e084588f9720f43e54b498b9251ca42bd2cb097120f6035806900de2d249d2946b0cb220f42068857033a217426183fd1cd12cd62b88b34969301ac034819d16922d442618b5d8cb24e925a8c039007a21825a4c06b00de517425a4b3d89862cde68994431b592186729942b1a251f2e4308b37167a51049a682eb0f96222a5a3c19d1a251f2e41c87cb00720054009815102b233f43178cfe967b2cf43e54b418baa144259ecb3710c222c43fa82e523021e2c36785d123392cde59b8b3d0cb52cfe8638e78967b01a401b803d00de4d343178b3b877a0efc59cc39908192cde59b8861164e228c2b985c910322cbc41c95c7048a0b5c89487cb02a2222a59bd3c711612cd6266924a96670bac9a64b2f85ce42aa596c38f24ad2cae04080b723be5492593c5d528b52c961ad849296431f5426b87dc8dcf40ac3734b1f809a01242b38230963b0c6402f909b0e12109c8f58342962b07c41bf85210a8d2c4e6bb8041197a03140228d810446364c10c8d830612415c6c44b0d81922c22585c15504a2288a584c37b26ed2c1e0178041262529fe7e5822e94c7186430e82ee94c310e422585c2929f132c473472ba272239a29cc5eb1195072e26b954880ab072c02a8b5f016a14e20e5c05516be02d485f805516be02d459c405580aa02d485f80b5039601540ce807900ee308458b471d803a0422219cf6502b1072e02a80b520ad015602a80b500a60cac2b485bd0b7e10cc3958b770e3a2e6405d80c116622e340248219038e081c1048b8b01e20edc5c48b91059a072c9668b9b129e07e49788fb9084e06c45d2821d06fe2e4c5cb848f05620a5423689ba929f2e44ae092f3129e0b74459472b80aa1cac3838b988e57015402b872a8867015402b84330e3a2e64395c0bb01822cc45c68b67040e08745a0443388661c7602a870787662e72219cb7700aa16fc5cc80bb01822cc45c6821904122e2c04e8b91059a08745c982950562271a0e5cb8904322e2c0d08255156e1abc5898b7c838f00dc27e84fb16a101560e380bd086629841ea81cd00aa2f245b280bd179a11b40298319016e2ccc5c6856303962d9c5bc80dd02f205dc38e872b179d072e05e80b716662e34029832b0b7a16c422c8b492b72241c0ad816b16f101565308433038e02dc02a9053160e2d7c5988b851715015653181c7016e02d402a821920ae2cc202aca6114ce10cc1ea81cd00aa016402b805314fe2c1c5cd8b8b2b862e5c18c846d068e4dd4383800b03952c1e53390d70ac602745a78ac1a8ae196a53fca6114ce10cc1ea81cd038e02dc27c8b5f165a2dcc0bc8b6d13d1298e5308a6708662c5a1eac5bd07aa123a530c433038e) (ReplayFast.packedGroup 6 0x29c00280070d7d3dde0a0844926c13d9e20b956d06820a5423a4f618166064a322c5eb0e323fec2658613082612dc2aa85590c8a54e43cb4f1f8a7a17543044ee388fa139276fc5d90c111c66265879d0d9754c4365863b249240642ba943709961b2ca98863b2492405c32087610bd21c62440c5ad05711c664ea87ef13d51b2e2be956088631c6436585d101f6220493484309db33de49a54e8781aa4b1c19c840c9a430e6c1944d1f805e00cc01a80311a4231141da8d1e9b2f15c48d48a4a9b2707d41564d8985ae0bd47f087970dba199431285a30f29360e17b91d49b031dfc7f78fe8821b3f040864293852611d2699c5ad057934be175927c9a37055c0164ceb8c4e3f3c9ed407f8c3a4902009c01300fd31de009904e9603004c5804c3980265722618c013270d308e00995348bcb004c2f24c218026543a60dc01327d530660099064982f004c9d14c1580264e9a37cc0130df1302e0098f609813004c9714c078026473a602c01323612fee00990de97f3004c8704bf1802643725f6c01321112f7600990688eef004c3bb4bd7802641025e7c01320092f360098ff29797004c8054bc980263faa5dfc0131f4d2ef60098f96805b004c016407d802601f25d5c36516392e962de94e300a52e1e87684b88ee713cc2e782410ee52e162a785572a8218825c0c013070e40e208bc12b022d2dfe26392908a9718442a541cb86e6072a5bec615227d2d460a09202968f134c87442bf8bd20afa59dc0332a9d2ce62e490ea96671724a9f489f8b8e227a3fdd0510ff51fbe26f87ee887316e421c4b2f8c3a453a593c38918412c862b9955c9627159c9e24aef8b9655fa530c399260922062e888808e630d9439849c383ae4e2a458c5d922ad22b62ec914c8507176414148a380862c4a450c611272d227e3089164912f159ca6648918c2a45ca445c5d91eed10062bd840084c7090c13148878bb2497a440c24315dd21eea198e1490ef0bdc9ee4001825a000243ac035213521c62ec9276869307741a4486b89963d9a433c2f329b9217e009838b03f641a242ec50b064210ec9b3485b8252036423780092639072e27381ca90a3199436e824324a6153c15b484d85d64b0a421c5e9279920fe2e891a49073196c73f48378ba618e2419c399276d20ae20d882a8fbb106c25587dc906316cc247482b809e012c255848e904b445c2ff90f6903311b467548179b2e0f146cc43eb809e01247358ccf078a39821f2c3eb07ca15b2143c5d9050d204e20b91d4901f004c4e1480d8282298490140098d121c0c004480581b21d7a400c1ef0ec91ffe01780b70cc11fee2248141070612d42fe860527063f34913842108a11c3620d90928a33146438683ca8fef004c30390cb03fa45123f8c0b30b1a0bf411847ef802616341ab852b2a12557c0e8900521be048c24947eb9e0a33841e28f0a8fcb17dc8fc47dd8bae115a3eac36d06ea3c7a3e9c031005e310a21cc1410872480a3e7c41709a64a3a3e5c5d72b2d1f1e00985bb208215b2012c025005205623e1ce4b061238b2196c36f06591efe05c80bd187d1e9605082108de300cc8cc45a9825a046225ec6e31fa23fec3c884bd09e315343134429802601f437c81fb0c110d4e00980d509e20d4a132ce23198e0f1471041cb826211a425390870ef503e6009804b211502ae05d83c5015501be147935480db172487f93e880d7056c6de403d84821ed201dc7631fb2533a01bc3c923c100663cd875129d9005620991d480271f1c009803d002a4544597806b0032205c45688a1106e17ac88e84f30b9a09143df4019802a2cbc2ec87c70026172400c803710664f544094037802a004c59790b30f8e00dc3c2901b1eb622a488e8fe30fee169c2d487a525fe201201bc5c9006e00ecaac82d1042901ae00a82ed269901a60219380807317ac16b948e802f413480c401583961bc43e387cb0b9a004c0358037007601b41568017002a1e6c3cc87970f3e1d4c3a886cf0daa19a401c881716664d3410887f705a208cc17a831080731b74009806b00d201b403782f700721fc459987a10fa653743ee4039802617ac2b785790f8e17342798613006e00ec01e8241053a55eca9c8039085203e4743850518ee14cc12f80bd0bbd00e62b78039007600f468d8d2f04ca140c16887d70466503a00bc7c700721fbc4568813053a4d343e1862f01f634ca00ac7c7002600e401b8015002e00ec88e88170f9e18642e9809d16664d343d2821104a61fdc168862f01f60bd41218d452006558c10f8217101e200429585c308f2182a0e5c7c70f96173400991490f0a3d6c3ea911d002615e48a4878d0ea215cc3e385cd006e00ec01e8211100a08cc0e585990ff60fe4a3847d58f8e004c3f788130bd60bdc12091c111011bc63e586f10ae61f1c2e68013006e00ec01e87d505c20efc3118211077a0fe43c6823307321d443f285790b311f963e385cd002622040e5884c8faf15e42cb47d58f8e17340098037007a0ef41cc87dd164255243ea46f18f961f1c0358069007600f437887f12a4606748638e790bfe2d42378c7cb0de222b440b87c70b9a13cc00985eb05ee09047f187bf8f2e4f8444346f18f8e01ac0348039007a1bc4a9185ff0c02067476c829d0f4a1ea607d8d128de3174c30c86f10b0e13e43e3842700d6)) (q (ReplayFast.packedGroup 6 0x3a62ec91c5200a03a28ecc04d23b132e60208cb8a3c70ec422a51df817202f461e411b81b2046a8edc1ab17950c968958359064a116a8eccc15005a06947c74d73826204a46b951d58c364df40924103808e040a8e7c60d096612ac092450d8baa1432853c4cf098e24ba608cc11211346c45d45087a112421a612c77b234647da608d1b1214e304430d856b0aca30d42738c1f184a0fcc8e0c145234b03140ce4c11a14e18648d291b1185e130c61a842708be139c61284810882304460183c3121d46c630d86190cb5469630d86190cb616e42468c2f217e46762b58619098611048ad51998b7204dc0a2848ca32b28e417989f4a14f186c30c865b18393abe5bb8b8f168a3edc5c882cd04b6057445a809d16c13a7e2b483b89d3309c44064e97878a4e1491e873084e7176413985c2998701140208cc29c5738ac74b81e703b23a7a74bce2b1d2e07747574e2b83b607a40f28e989c0307740f48e009c1338240ed8e2aa07738140ed8e269d0b096c12f8e84a00f07a4a224ee78302122a756cead1dba164c7734ce788263dfa603c5850c3a50dc6034b7982ba057c62146db8db6342242dc3670786216a4a7ccd9078a3b024a1d58f078e0f0c673490d8b1619423a5ccb3078a352a035c06b18e5141e8038b79121a235428387970d96234a283c90d11b6070446b856f0b6a2de40d6900711aa16ec2df85c104d61d2c4a1859f0bce17a428388d911a214b48c4860d119a125426883fd214d250e3a581c1121a235c46d900716f23f8c3cd879d0ea2199c8cc490d96f2253c80381c107d208fc2f5890d126a24f427989430f2e130448891951255250e3e2903b2006133c2688943123e1fbc480490da00e17ac4a781c107d2556c3cd87970f3a1d4c3a88667233224c42f585bf0b76130448689270d52490447e5199a00e0fa42dd85bf0b8209ac11f84f3098246644929195121546662b781ad0b7e16ec8cc8ef12a0e490447a51998b7e08fc2dd85b50a5a183424a94d7248213cc47a88f9232b17349f051738996245a803d00711be459632c93c6a00f4f1c32c894b038225042b789390f9a0fa44a78617049609342df823f0b762f342608915125e104c2e6856d18ee495c2ba8947120a14bc8b583fd2a05253e124900711e223a48b2865911e609245bc88cb129e1e5c7fa900711e216fc2dd82ed24fa239c4719495248223828b2c249200e4f1c47850078492401c474510b866600b2803c24916f2232c80388f3129e1e5c332879b0ea223bc2bc910a929f253c3b0510b8ae2452431388eb05a24992803c58b04921eb48854b7984922de447788cb05e20bdc479946928ae51749d288e111ce131447288e9082e401c32c88f0a00f0ff42bd857124da40cc183900696f30bc48b2946928ba46548b982f305ae233446888db11aa2de4469519596ba45928b9c2f311b945c63b59506a217092c12685bf0b76442a8b2c2f305ea237a448c4171121441e20b910727b5413611b904ca2c7132caa185eb0ee61e5a8abcb01165d45362e89194a28b2f347d6480f8286034c40747c78b7e1f1a89fc5d9293931de2c3945e8de7012463b434586321bcc37b9207068944e606e837317e944de09881331a0d0fc62b4856307e144c621e84c2a2530f149c2923d0689445e018932a8dff1ae437f934092d7142c83f85c308361172340c36506320f144b583450e121a02888c1a504360134885cbcd0ad943fe1ac912b083a116287dc1450969210e12182d30b96210a7bcc2e322761e147bc50edaaae0aea2aec55d0b263602875c58727e543a62f888dea1c31634a9342bf82a20afa86bc02321ad074e0d481d2a1bf246426a892493d317ac2f385e913d1426e0c8819501661392610c0af184131ee063807c98db47e484d4c4b989631ec12e8c6c994332846f1815b1aad2a768018a9ca1bb4a8c0cd8195018a01f286bc02104a5434612085eb2925431e02681f100f910c6121841302a24c0421850b3a59a49ca855c5cd297d429e4539530a13b47e42e1909ba26e0562849c24510ad0d361ab834d2221422e0b08d14a113422426584cf131942264cb84d5131d421e4d3899f098e26524d6c5cd0ba226b277cc4d509ae23da62fcc5f1c5e05846854ef18b9a141a6f5cef11a7a10b477c4ddd9b7a37742c98deaa107274417c8a7ca0f75204303507982a252e2839c5eb052d307e83d8c1e9beb387c6fa825d1a1541b60a88f7ea0d300a40158252a0cb47c49738158a0bf01ec03b84b4983f307c83a8ad29a671b747fa8151279212e42af8d32a0bb0b7c2ef50518a9a168425b42db8b960b6ca18504f8a5a50f2744ce891da2097469a504d8ea21c3c1fe9507046a0f341e5836b2bbd410612182d3056d40e627687870c4d402e2e18453200b0cac02947af89a61eba7fed39b2ab53fce03882ac9fdf09440aa82c88e8b1c6c3a24feb85ee17ac16b82451f9b21dc825878524993f1e2e882432ac53ee60fb81fd050d1b268a88ae88d8f090c3da46b385ea3f847b5919688bb0e14190833c800f02e436486c70d661a0c22e8007014d3ed606c935697eb04b45fa4fa785ee429caa1485185b621422a8c5550aa252c27cbc0dd02a53e4627b85d50b853dfe38c84cb22612e1e2cf85a7170d3de631386250a92167c81346cb89961b2a35fd55722f900160ec921d0d0e) (q (ReplayFast.packedGroup 6 0x162c00586590cee023c43a95a30986398a43ac00b011e196426183be8daf172ca89435d817e3e0a19ed273077d080e893922e811f002c32c85ff070612d4031861b0ada0c7c19e916d05de2f5c9fc400b811e110c222800b0766109c25886030966080c36b808d075a028c85f887509f613e42b1805306ba1aec1ac92bd146a01540ea930690eb186c2c58c528daf1b5c0478603088a002c05190bf0fce023c005861b075a21d45a9c6490ad921d68aa82038dae12cc30184b10bfe002c047844108861114213861b0c96191c5bc818102de023451a83ad0146314c2df805325ea4c94101930900aa3d940ac92e703aa21d48158beb16a62f649428b6898a73eb4a334b798dae180c04784450016028c85f87e7011e002c1d686470c3615b23f3c5bf1d5d1b5e047800b088a0ecc2ff86030cb21b5ca2b46db8ae233aa36bc20b0412186c3258647246216fc8f9816f26b11ac6687816118c506be36d8b7918a633ea005c00b0bfe5054a3091270c363ec4291400b8fce023c2ff800b0882110c222861b0962180c25981af25421b5c45891bb05023edc1268c7b050a473c358864928ce51ba681c57105ae33aa36bc1af011e11042ff800b086a110c36b47e78bfe06bc323864b0016023c22084350886111430d86030dae0a047db82850ada06dc1268af917991b5e30d8d03042906be109800b811e11042228c49084e186c3179301035e4a8410285ff0c0612c425986b10c9239b412a82870b7e093412591db23aa15b41d28bcd00ca0124921800a8d63195c3f392c52469002e51a8ded24961a3c358800b0dae343a0d7d301011e10d430d81af261a51520d7d301011e18bc22084350886186c2ff82ef0a1a084470483010cae1f9c90592348017040400580d9035e359a986c563227e0842980c4b109c64c02985c64b045d4c06323864b2602103496280c9045d4c1e43a8b96a15b42b458753058f4a3052980c6470c96023c3178441086a110c30d83b90ad20e741cd85c315f230545eb82eea5ef4bdc406435d89f615a41ae52f784e24a3a975ce3918ca057c6d64e6da03e0bba047d46b011d0fc697a83f09cc70e641de44499c46390c1828e34811f17fc878808f28ae192c3238449217e03141174449a8ae191c325808f0966180c25885ff0c364bac73184491cd9398e259920b0de612c430d8ba51cc60e8c2b64e638bae0c9420680b500c2487c22d83bd083e08445e681b7034a398c9e08cd5146a31247238fb30ce21a1c70a830918b649ec66352eba8ae192c0478603253717fc93452858d3e01ba8f9c28725d53e9613f82109cdb487c10983bd0ad23a62066ce151cf2164c734408f896612c42ff85d70c364a849629457011e3e9406681f323e6081c94d8c7b09fa4bd47368680819b515c3258647096612c494280cd15f24bce11d807ca50b023c7d28214a3b707b40e94fa5889212c49628209077d2d967d292ea811f515c323864b09624b1432c84b30bae186c5d29285011e07cc2b6820715f20efc21b831f23ea0e7460a408f8c8e192c30d8215174a03340478cc315f215b41d58b6523b6116a942cba509624b14104856d15f20efc21b831f17ae0e7494252eb859e0bba971c3fd0f613a6674c9118a5bf47e416194b2a3e705047e091f310194b7604680e102b14b2e70785931c694af6973900902b14a96689940918c94a8e71e8d1702c231a294dd1271cad4a5e30d946686bf0df41af5291886e0efa947c14122051a0602995c316622e645cb8681161d395e30d941528c2395c2915285982a0bba934d26925094a0e70b83091c913a760d485c29bef0ff44ac49d793f60ff44eb4d879b0e3b4414a8e9c865300b45e583289a0300d40198df68de31bc46808d0704b2342272dc13b2659332e7358ccb0792396a04cc67d013149de2b892831f0b172caac4cd5808e01140208cd4989300c401a802f189138269b191f51f0932e60238cb8946b3824679812b1a0d0d761ae8a34a36f46dc06080bd18c531160188033005e3112939c3870fc51f561b387d4974b16c45d24b658b6a2d92936d09906b52f260788bc8a13313ec84c52699c2a164c73c5005a9e60a2a709ce131c460c2c71a4d7d808635f265fc58b045d1676802859c997732ec2c98cbe9be3077c0f28df0a34347ec2e15005818240127c2c4fd0b85398e95e8e2a9caf0c8c1ac47ff8ffe1a0c9a54dfd863a46824adc51712b535f602380451af937ce0f081e91bf9340e9a381f3293e4d8a65ac0431969330e02681ed00f92dae1fc8e5706ea0d9c7c28e628de32dac12d825d1be51b5e9348cf31a0e345c6808d03198604ac1ba86f10dae0a9a934c0bb1955497e17f82309dcf3b9c2474cb5808232d2929c0312651492e72b8cc31c0219b2704c12f025235a2700ce011c1131ee0248c7aa48702d461e804900f948f6026807ca45f0f84a30522da8d2196a153c291054d489e9138f4706d63cba913c37506ce3cea90eccd923c231ca8ddc1f303f20a028dbcc59017e384a57fcbcf15fd331666280b718b130f68db80bf017630f28dbcc63016e332a37fc36b0dfd335e02480c300f916768dd91b719ad166e2ce85490b35485e29e835aa407092c1268c1518360ca28f8c56b077546fe85a85c7237d479e8f38e3ea3d7161ca1b51e7861638b28e2c0ad060629fa802c0b91995) (ReplayFast.packedGroup 6 0x40246514f41a7ea4ae4210849299470bbc8b6831f877e0c7c1dd4ac196ba0cf4160817b0bfe4af45608ca119462fc664b83c7187d2b0698c8ac095ff034c2064ac19e823b242c98f4c85832bfc1608ac0863f0c7c9fa42c185822bfc19e80b3166e114432c93190bfe45ca57fc2c109be063c228929a85830cf4995932f23e6064c57f847b024618642fa8bf10b860b0430c83e923aa3e528f9c47f08be47ca998c5eb11654cbea2e865aa657064423f81969d2735747498ee89db332946ad8ced1db2367a994cccd1a2635d46328ed99db21dea19ec33d265205b49805329867a39ea90ecec5129e4872934cebd1b0a0a3c75847ff82fe449a19ec4ab0679114606495a2867b11440c2945708a217d432d85ff095a0cf43ff51558c320bac8aa47ff82d6060c934433d8c320324ad19313067a4e4c1e9445189561ffc85f85ff0bea114284fc3ef264a427a228c16d00ea01cc90284508fff1ffc2558b78a64b15a42b183f2a2ab45540ac531d89be0fba3ffcd7d09561ffa8bcc61d22f11ffe3ff85f5263a4c941eb83030586196c30c809d28cd4c963ff84df263a05fc24985b90b7a17d416194b4a63b52bc3ff4bd58c3a0b1461c85c28fff117c3ff8bd5070e487c8f9cd1318ca33346ba8e19a63a1dea228c229045e3f2c7e494e9005611423ffc5ff070e487c22f8e191a2631946668e271cf204bc020931d0ef635d42408e5f23e60dac3ff531d8d3e1a2493d5319a6324c7448284cb11f14c7626484d1125d4c6649c88fb09ae249296fc58725bd3c967958f251d7d3e5e0428f969aff0a3c1468d7ea627027430c91f9011a0bac0ac4e9384ba3a4a987c3091e313d4e7a28f531d994c3667791e1194d4c1e78e8ee906123b32980cf191dca0c247654df18b1229826f7cdf11bde078470652839c520c2c71d51c3a50638a277cd1c31df223e426c8916a387248c49784d312092ab655691c32b5e2ba2979c39924ad4afe1958053044e4fea7f2cfe31fca1f5a514c4fb09f215a42b18a289d773c34a258eba9bb34afc6ec51739cfa385c2c98e6aa1bf385c0608e6aa14f08f49794aff8096064a0d4c58d15fe06a41164d599ab224e485389229ab3437c853917299474a8485f93ad240a02d46ac8ca3187d356695f8c96994701048dc8687192e35640ad8ca318f1356669385931ab1328e018815b025e401c65152e7a40a32826f6cd131bda38e2283c2810a0e3eda965d1fb041d4afe6dd85931bc9494602681a9039906fe0df91ec8b3349442cc4c3f995e30fc0ad8cc0a57b034cad151f3a3e639da4a1c9432b22563a948c2ef250b082c14352738176030466c524b817a02fc76252438c660bba190c5d90c0a0aa413a83211d39477e2098856998b477c662522f8cee568a8f9ce5f079233328f3cde71ab6056c65251db8a22151a74cc1411d314756108930d23f547260ab824f0059455604e91f89c1738b46bc82911c153c962c98f24979302845e4856c99e3164c678454b8b92152a893c7c31c35442e1df83bb04220e6c5a58eaea04716c42df85bd17f13ec61dd844107713ea60ad815d1905368e0ad815d190d366e6d18d850b26366a2c4c56701a6032c2c4915a9f2b4afc1164d5fa3ce386a654c10901c62d92225c44b25ed326e6398ca90b26326a6a8cd291abe164c6a84f918bb209dc3044eaf9e863b2c2c98f509d3b170c3048269217139b627c84f72b4e2d52129c0c70851007e03e92e70a8e007c1298f909a9b150403e400b80164e9264bcd4d192e056c6ec4e639f2a386a221ce63088610d42208e9f0b85398e5d292909c0322b49474dd58732408a62cce0f18b205846824d7d8bfe0332002c12b000935be015842499730e7404a48ff8aee15ec47f4c639f12074c1434c53aaa205640ca4bd98612383a2c4c44124290ca69658e3c839b2f348858328836716fc636408f86123ad2005c1b30016028c047861b0c0642fc0e691ad16a216fc1418207266507360d9800b06ba417c2fa8603011e186c5ec8589073232e43259585096a04ec6b78c6318a64cfc0e6821d2b19314e1cc8c5298c7162430d83992766375410e8c629adf162430d80a11f522f262df85bd179132e632c922c97b30c0c5ec4c6386ba417c30d933f23f2083c2b68cb9228e2f325ecd15518c606cc00586590bea180c2ff808f0c96191c05190bf20be0d746b787e72b46186c6be820724624fec71c8d1317b237b60ae8dac9afb130c9344d6f830a35bc98182309adf186c94b91f9255e45126b3cc151f6d32e60e191f50056009c8e44c63836617fc30d850d0756162c9d94b6b85ae258a1aec06700c612d2002c2910009080e70a8e390616389a0d9d457011e002c325864720be180c10185bf0ad256c410981b315f23edc0a08b810771080e00586770c36080c92095a28407002c30d8b5100161964261800b0cee42fc30185ff0c8e023c30d92a5067a0eec10a8383271a080c25a8127027639a47c48d7d1c0231945b5835c97b30a043788b3f1181023e005808f17b256c433b90bf0e0e02745f5c5692a6d2f66047800b013a56c42b484c307792de60a091e896d3010c65c4875808e010c6b7432187060c84228408fa8ae186c005808f0bea47e43258647030a08c42b68af9179a0c9c74e408f8b16002c33b808f0c3615b41d390bf0bfe08241d680cc811f)))) (q (q (ReplayFast.packedGroup 6 0x11ec5ea909c8f87031c318862f006e12bc2568253254218643e190670dea0ea410285108f871f0c24083468f874b7c0c943bb8f860eea646d1dd24f5094e0248252975741f40fc8e9c964b0e647d840c78956031a42ec5271649031e01b885d018e42fca2e8b5589862d4e32d8e7a90bb4cbc01b80990986082411e90bf194a33b461e91e48f870e6ca104347843e085c29543458ae240a204cc037070e4b141cc80990c321e0c01b8387258a0e641a380990f86137c1a247c38c321bd610f856c8bf3186425785d323f210a400d81588a1712bc1a94099806e0e1c9628099068e137c0598345a75a066204cc037070e4b141cc83450132196a26ec5711fce2dba1a3c037070e4b141cc847f090254221a2d3ad0353412473d40998c362d4c26e403783523e5401b405f8b62303c3044037806e017c5aa93ad174d017e01b92d32b6606745d3403780be17fc255809900be00dc0a285f9035206748ce91f902da031490293ad02de1bd41a285c30f86217443a434582d2170416284931d8652cc8ad851f204a3f1204cc09900be00dc0d481450986067406280730c3217e41a2850b068e3eea285c0370352017c0a284c3033a03141a2809900e618641c590dd08f6491c1a3c1d304510d1601b805f028a02640ce95a5018a0184902817b02e60d1c1a28492868f0e2c1a3915b073243621a3c50b04210d167998bfb0372084204cc1a9006e051404c819d018a48149d6834510ea0ea463b4345868e017c01b8145033a03140309205275a15043028f1f071605ec1a28567073a2eac23c8bfb03a248ca5d5c4930a423e621a3c09900be00dc0a281a9033a031490293ad16ba181478f8513068e11fc2408173228621d49fa831712862eacac4806b191a334464a8cb3198a352a668c3091b8532560ad8c95188233161b39128991b3514646815b1ba501ae0358d2897574c649864875a46a08ba33cc56b07710c6e2709140806f017c1c581a9006e0ecc18d848126be11fc30285ff095e082c1da8d1f1bde19e42ce8d191cca38b44a18bab1cb11ffe0a88ce6806f017c30285ff06361ffc01b47c38f4a455201bc31b090206a49af847f00be17fc3e18db31cfe39946358cd1214a00da3e1c31b00be18142ff86798312449a1eed13f23f50c6e02f85f9095606a418d83dd0f8611dc8bc86788f870f740d4831b00be17e425587c30636017c30285ff0306449a3e1c199058619e604684c30c32507a228c36d0fb10f7618d805f0c0a06a499085ff08be386c68c8c6b1af21f0c70c818319a10c6e02f81a906360ecc25583470c0a17fc22f83ad098633c423e820b1a3e0ed451a8e6f1c3635e443a8e4d1bde030487c8ce8863706a4255805f068e17fc22f867908a20f74662831a88a3064c059845099e318640ca8193044e15b2674c77b0232037467d4bab825e2eaa37ad049035119e62ff845f236e0c6a1a3cd4909850d162558f4107710c6e68c8c6b1b66418c6bc40f789920c6a04fc15b1bb9026626181a880bf017c9d6805f240a027c240900908fe06a402f91c112863e446a88c9b0132120490e816900d5026604c91e102b605a46ee409f80be402404f92051935027e804805f013e489c6cd81a923823e446a8845f249603dc762894f1d823364160c77b00121a7a07bd00900be027c6cd91c108be026407b8f471e7619e404d40f7a012492c0d48f911aa204a4018845f0b26079c79781030d3e1dea04fd0091b3606a402f91c11f22354425784ad08be013c23e8f530252010c018809f1d8a3b3c66c83c724e60dd43bd869f0d1240ac9a581d50e2a326a04fc129008600c404c80b91c321dec64d869f1e4a3a547a3409999e233a202fd009095e12b40d4845f1e5611fc2408f911cc60ecc1d7809f198a3ecc3e98c6b1a323a0470d8e7f1cca396466881e70792017c160834501ee026204fce630de6075422883c11f661f4c6358d191d02386c7328e59058202f41a28bab0cfa03dc04f405f808e19b402f86f50e120d1a5d5c04717550d1e18c9207068d3cae0d490091f22117c7318d7907660ebc3e9804318d634647408e1b1cb204a43bd81e7017a566a74ac3b51e564e240ef820b1d293c960f3902b06e20ed47924f919f224b32831c77b20c64da2804c1a91f2b18bc82443dd87ba11427a6c15523913b6e30a94509db315cc8df4ec381260562757c5712a0d375e16f919e8a8b04a491b43f187e24c9208dc129023506fe2a281be86a70e1c1a94d7d8062454a28cc57f0a311d6e263875a981718746054ce58d321dea60bc20b03552f261f7909f07e6013c60b42c19cca243c72c41a983520b049d686030c0a3aba160c1a90c0639ea0d4c2c1240a06a473d43f7808e010467241a983524cba19ec4e10cb506a60d482c1240a35f20d4c2c1240a12ac1608387074e487c26f862d0c320cf45e4847b0902048c0d4932b038e0f4a0d4c04b031206a41fb85630b852f261608dd7070e487c26f833d1792064a6ebc2ed23592f261c3921f07be01241d386191791352630c8b50858312ac1608fa523590b0625582c08c93120476c42c1858219248854ca39a92328c6eb464985824eb473d42c18582503432442c1a75a0b02324c2c123821922560cec306123b6a324c2c10c924af45604ca382b6324a560d215045d192616092bd0bfe05ec560865b0c92) (ReplayFast.packedGroup 6 0x19e491a94668bf337a4653815b1ab9142e05081cc89df35046e8815b191510c668a8c6702b636ba1eecc991a9e056c6ed436590f6389a190ca3f05ea2bca063c3dd0421026670a80bd18c900e6029837106ca303201bc039013a00da01cc0370956130ca2e95cc806f00dc063803905d212ac30e8b51013212bc00f910d153e24d44d182fd28ba27e407d829d15e60bdc696405f8092013c1f74039a8ba026400f8039159e12ac54f8935147e054420982d115e610c417a85ff284e1e5c8018cd08073026400f84ab153e0b4457884c328ba196c579803900bd06a620990128133026417580c7a8ba00dc32d80c68133517404c40c7a54206a204cc4ab003e125404c8a2115520bd4a7e8c95152902662778099064218bc255861916a200dc06382ed25420bd428540c789de0264190862f0c06007c0638a3705da25bc66284df1dc20a744e2450b8956007c31886d10ffe567468944ef81320c8431784ab0c322d4401b801f05da4a843244321864210c404c4321806e007c25688af095e429a04cc65b0956007c04c8aa9154e288454a82d109e1026600f82d101322b8456f8a370b9250c44f940998956007c168850b09be0b4400f84ab0a1600dc24a85f90f0213bc2658321186a0fe404c47819606293ca7d82f51e3917e600f82f10bf21e0427745f985e2104c5818a4f20da2522285c5f90a162c0c5278a872aae5252657cff50cca32ba01bd45d006d32be31390510c4931362e58986970b17ac6c14a3d83320b0c0c9486b815a08ba278d4d105ea132c36595570f2e12dc33284f08f7f0bdc4de46bf855201f22facff70c4a1e1480d81639eb61df201bc4ab003e0b4424a80370cb6180c3178d4902c60ba42fa4649a30e344a2fac649230e26cc504829d1a61058e01b85ff0956007c1688163126a28fc54f8af3159e0bd42098151284e1e5c80192492312142c35f4163806e12ac32d8d490c5e180c2fa82ed0956007c24a816329fa288454a84eb05ea21aa0b1c2d1003e12ac31886d105ea1ffc4cd824301f6344c6938d311a82058c85f9205275a05ec06287bf054a0a740b681731aae2fc4657937119ed1b46063896f146e532c26f8cc48c63244451e88ee8beb00dc32d8619095617d46a4862f0c06007c16884951552252c5288ae102a24244262850b0c6216340598bc928ce4eb46d646319296461c4d9941b1a4e090c1848162806f18c401b84ab003e0b4424a843105d2192632494fd1312277c366c29d1f4d19263668935159e268c4fc84130ba203ec32446cd8da22e144cd89f31bae0a7417b86cc970b132c84a84eb0e823d6caa18fdd13a91b4649588c5170a236a218c4ab0c322d442e993c70956007c16886d1126a28fc54f8acf0862268a368c4ab003e0b4436894fd1222288454a8bab9a660bd444e46d1803e1b4417a8a3d0ffe266c07d8d191a8a48140bd91c102da31346ae8cb319fe134490d4a3d85ea24ac462864511b51b4647780c712de28dc66280fb09be3572318c01f15c2007c2558aa9129600dc24a84130c620ba48c389b314121744324c6d11bad18c6255801f1552252c01b85d305a2294421893c7136500de168801f095613bc01b8aa729fa2a544ef83478cd6550a01bc2d1003e12ac2778347098600dc4fc82f705fa3c6201bc2d1003e12ac2778347098600dca7d8bab24de3d3a1a3c4c3068e17e426f803929fa3d3a01cc4df0b923d3c06382f5007228f2277c4ab003e12545798b031552252ca45878f0cce13bc27583f9098a30445a8801f15e6252c24a8b031552522c3c7866709d6131427783f90f0a406c168845f09862b843188e7b28b242fc90280c50c9202ba51eca3d13e53346924918914f2142c80b4cc58996104c4b78a170ba2160486889c4992b13ac435c6670e3100de8c0878520363d6c7ee886b006e2faeaa189f290d71724209886b28b217ac4ea4bab96062bc45538adf1362281c5c2c2f70c8928f651e87811fd627e23c0c4cb0f0128f651f80c70f0118fea948a088bf3017c5548a5929fa288454a839129a2555c25b405f8c6218fc02f850b05ea104c2fc8a168c7f18c42e48a3d146e29c401b91810b022e1431f4a3d8a1628f43c08a3e8c6318c45704a3d8826142c318878114f2555c81947818f0222763cb86ca8c63142c2098a890bf34a348c0450b8a16132c26b8a788a172bcc2648a88806f2b8401b8ace818f28fc0638a50868f2c0c5538a4f15be53ec2099557096e157c2aa8793140d0c86872918084a750c44fc40c7899628da02fca3705f227ca01bc4d114e1007e00f809d003e12ac01b805306562faa01bc037070e4b1402f8a3d006e03541c3801f00a60cac25584c304121f8a02fc037003e081404e8a6700a60cac32d88a514ce13dc27c85b100be142c0278bc3113902661cc8783287d007e2558099006e031c175862f0c624a8425684af04a6007c995823d0bf1007e01b8321018e18bc31882eb05da186423e8477175612bc25681fb047a0d1c00f432189560c8404c47c38b0e519a04cc4ad018e026401b95230bfe082410291ed07750c8601b92a1095e12b4063862f0c62094c04c87c320fa08240fc86310c5e41f430c8c9505d209a474e83212a3e108c1dc8ec30325325625782ac8f87031c31793c70f86031c30c8037254218c425784ad0c5e094c0cc932b27ca)) (q (ReplayFast.packedGroup 6 0x11cc5bccaab157a15c480e44738af252e421882dd15a110c62f48579297218f476b8ad080bf515c02f442989a629e202fc32500be10a448c8d59124a10c424a89390bd224d42bc90a10f321c8c23981131ef910c6764842980be0c942148ba516f2186404e8f7d2676490460f84311cee48c410f8221032d2de672d8ba500be10a404e8b790ba618641928d6f0c72490460f8df12462087c11081989adf10a402f85d3064a35ba75dcabb15e62b3c51f83210e7135be175809d0c324554a33821f2aa12e9602f84291d762e9425884b31e4a439c6b783990bfe03543f18cc306663dbcac14f25898210a25d2c429064a307c5d24ebb841249f2214c3250cb65684192805f0cb612cc25885d71072377460f8ebb20e210a4171823309ba3c7e1fc8d6e885315e444d84289d7703546b7c3992049309e60f8e7e91631d940c9444b85de092c0db828680bf112c02f8325092a22c449c8919126a356449285790bd218f43cc872308e6044c0c98e7f126a0c942ff9173016648ba458c05f1162309c1928d6f1cfd309e19295a091630c94301865b116215a4999862f1e4a309a458c65b0c32180c225805f064a2d444588d6f1ced22c632d862f035e0eb41d98cc5204a307a225c14b089624e475d89188897112c795805f064a417c73f85d30c322de430185ff1e3e4c4c04e863923f222c2795cd6f08953c9692b8c1e9adf4bcc60f48b18c3202341da815921ee3fc445881c31ade382278fce770c5e37c66f88e3a88970c945aa805f80be0c942258ba5898239da225c05f0c3249f42608ba5013a112a5d2cc1f174a490202fc3250cb6017c774cd591cfd3b8685a893080bf0c9432d8e7b064a017c41c8c1f07323b84059858d2a123e7c1164ee1888a377432d8e630766428a764c9391232052c75dc9350af252e44924ead983e3bfa02fcead00be175c31984351eda4f1c04e86192139017e75683251d7639ec25884b31072307c10782131abe0ecc05181f5055a017c35f4ebb9d763ab42eb83251d9210d473d4ec985864f945ea4ebb9d763ab41928839183e19e43688be717ca490275dc2ef1d76038413f87a502b13aee1778ead096212cc1928ebb1cfe009460f8b250816419403282a9037a4c141434e9d8c120aa474e4ebb85de12c404691fd02b2028c948801d0d7d3ab61928ead0c060bf47ee8c1f23853ab62eb865b0c320c9404e91f91d5a18bc73b94b30b1a307a756c159011a084a755d44f035d37c68458c669bd3111477e48a39fc64a742f489e48573189c3c28f5b11520ae45218a3f253a26fa192c3250c064e9419286050c064a849d688a305e205ec6f48c1f1ea62aec5798a79159e17a44094de9914642fc0bd8df10ced374e2e082ce914742fc33b92a1018a162411743259ba60bf49508dd3060642fc05a9205275a374c0b9816d02f605dc19285ff287e307c4518f451bd236846538cef1dd23b34215812b005e00140f286871d5619c47cf83671e710c961928dd2865f21dc14e9060864b42fc33b93ad02da05ec0bb82f1287e307c19290e71d590c969d692051cca42fc33b90f10bae01d48d8865b24fa130497b92e7064a44b41974eada1e23d4c6e18af1147e27e4567824522b9374e9d68dd2800b02e40024e959d920c247704dd3a17e54cc85f86771d2a374c2c486569ba7374c74a92a1183e4c1a6e9d2052542196c6e982eb0425374e85f865b254217fc0628e951ba63c7c3178c1f004a4ce475d83211d5a0c247644f1fa17e196c93e86769d773aec6718a789ba742fc74a8073028a01d486e91b1217e19dc2eb80c500e64a840a28229260603aa64dca411486326c518456b8aca15ac1f94dc59ba62a3a6dfcdbf144e13645084dbfa10650c426c89e49a5716cc3044c7d9b8a34d40ad8c7c98eb31d4695815b1b7d226643e889910da224c44d866b1429370e86a8dc312713b5e2b891a89aa32b4c0a88a42993727a4813409f9aa2027c64d4ec395762bc451f89f91ed22a7a74ac1791d2a4a84a5684e49d3f3e945b24e9589c6002c0bc84c5092a3a549508647045d3a5681e8abb159e29e457585ed0682441a747cd731a213a062d885bd2b7e014a732c05306563a7a72ccbcb201939367138d1304ba37e270fc5b10b7e16f48054e1980f24eba6c3c29d1b0d3846a058e1497b32f6473a4c41810602146204e0d906e196a6f7c3b3182248c22fdc5fb0b852f6673f84e71cdd0c2e1858e2f17b23872353cf970d4e46e208bc28f022d06d666b90c7036a06aa6eed57d15e5376e49b893912322494a46890a9ba703ec4c74b1195a22af452089fb02a22c426e1c937123223a446a8935124a24c420b85e9048a285427985c7222535266d68e711aea352472f8e5301ba1cc491185a898d34b043434c6188da0b0262bcc5718c231a26cdc5e90bd623422f9c5f30b85006600c95309b0707441184c618a2e318216cc2d91191355e0e8822c9a9f17a42f589e49a9335d472f846d1ce1349e41b8b5299ff090c16994768d8f185c3634cfb8af252e2678c5c92ab11afe15586be99a339c473b84e71cd133169418e169967079c815430b86160c1c1828e0c8617387c1858e10993306dc144473387221ccca6a4c35a80a061ca01487b9ff61c623ffc5cf29491e0643389fc8da30b5c16a89368cf3289452146499a863b5c12e8e8e8c63) (q (ReplayFast.packedGroup 6 0x104605685af0bd210441f482ed05aa0bd439c8a93298a4bbc56585cd2982156a208c2d51d761e5417a85790bd23f8c359879702a22a4c20883248cf30d0428c45af8b5e02b45218679144e28c420b85e9147e15e431e879b0f2e1d7493e8a43144e17a43098619013a0bb492089691422228c47690ef14761dcc4df48a3aa5e36049318a3a91330544a0045af85aa16ba31bd2430c6d16be05686c90b5e27f417989a7053a354490645af815a1b242d748439a9e2aec4f28aab1fc63dac43346c989820fa22d7c0ad25b2353c44c86c91086090c2d782bf159d16be12185af0daa15e47f186b30f2e054436e89ef159a410482e957b0abe08cc0e2855d29b629aa44ccabb131e2aac2bc81510d65210e6a786c9048616bc36a88430aae15e48208acf02a2537a421cd4f0d6605444f7905d2af631dc11981c529b62c4a3cac98f0d93265c84390ec88c307147ea42b99ee62b2a056c0ad08c22bd4579857114860b7417889fd048a354415c4461815a0bc42308a3f144e29042bc85710bd23f843cd87970ea21994577896916de452416892651475118605682f11622118455d86c9249215f483c8ace8d93118455d805f13f2210c590879488c30b7405682f11dae228a056c0ad098a11845218af505ba27f46a88ad31f0e219a230c4610d9228fc2bc949b12b11b262308899015a13143648af124920b742be9027159d1b2623080ad0d92226426285790c7a1e5c33282dd16dd118605684c500be118451f8a27148228543cb866515de25a44d091491475118602f846115e227e416e94310b96171c3cac9a313422b92230c05f08c226843648d4f098a15e43ca863c9343176429e865b0c0d1e5616e8b5288c3353c26285790c7a1e5c332948508c21b264fd82f91621118657794a1216a261c87789a0815b02b402f949b0cb61e5455f8a4315ea27f41798eef1e3a3c54177846708c23c248548ac30b8e1b223cac65b29364b6478e8b111a9e37742bc8571114644bc3cb85a30dba19943ca895895d3490460f49598cf2326a190c5c9189902b602f949b0cb60c848f5858712b21764303852d0a7e14f435f80ad1a2e2ba45798a3f13f22c845724d1795ea41ac5884ae99a2e2afc52189fd15d20bcc2e38f1d1e2a11848544d178ae2353c68b85c714760bd47f28a9b846608ba4acd49b00be0bbc7778a9b25e226e469f80fb1b8a26944b489a72ad2256254dceff0bae181c96b81430272529c60f43218cb6017c30585d90bae0bbc7778321153641ac57a4a9b80be2d5454d8db1157e290c55189fd15d210442f88245113d36c66d88a272862279254dc5c90b8e2a6a6d8c5791a9e15c494984d50cf250c44f74d178af2353c2b8912f2ab24a4c6df878d0ea21f5c11994ae96ab17549384aeb95ea1b6c53e465589c648b432a442f95a2134c53d42bb9b62057468b405f85762d7402f41a9a2c2219a02fc05f0576138c00584c5092a24d455d8a79159e2bc420b93db07220b8c39a8ffb0e361e3c85a8ae515d62a7c2e481a9085e03ec195915113452bae17193db1ff61e3c85a8ae50e6e1d7487890ef0a5a1dfc57542bb80be1d8415d43258ba233fa15dc2bb064a376a448d3c312490c9615d805f126e246449c84c5126a28543cb8665064a30d490088be864b131449c8919126e24d450a87970cca23a479e88bf1ee6370a15dc3250576186402f878924821392192c32511222d52700c5f1048a1dd2448c2bb15ea017c7008c35134e172c4fe8241157e17c42628af3240222445694e0185762bd402f8e0114860b7425884b3157e226c26284e51aa22b4c5928417081612e403e8ffb037e1e3c85a8ae89c030aec57a84b109662afc02f84c514860b7444d80a31aa22b4c03e8417037e12e45748ffb0f1e42d255cc61d1c0122662f485e715710aee44c82ba9e4b35bc85142bb85760c945aa4ec985d64f2a6b7cb370c5e06ba5d2c39922ad2de617582ca85770aec44cc05f0ec34bcc2724473838a55ea15dc05f16f2017c27284b305760c9423985d705fa187416785bf01d60f940c84473864a196c71f805f098a226427284b109660bbc7b98473157a2b448768a4088e711cc1788b532a621d844fc4b538f2e19ac3328ba488e702cc23947819f0a409c4cb42bb85763b223b8c14b29710aee15d805f029613143b88aa315a645f439a873b0d9e3f443c08a43186a269c6eb89fc8ee30c943b88d6f16a6174c6f8c2eb0c7135be3b8805f030e0c9496c8e468ee3017c15d84e50732495c261443185ea4ba480c42bb80be10c415d8abb15e61dc416a82df1add1dc626287711a5e28fa3b8d0ed159d0aee02f84e5057606140c3889b096212cc23942bb80be139425884b3030a061c15d886d08e71634853822e8577017c2628187030a12cc25884e5057615e40a58771297212c425984728ee315e40a594b91fba28c215dc5e90af218f43cb8ff50b1a08bc15d847390fa429a218c05f029610c455d8af315e22b3c3b88ffb08e60b741728d6f947e30d44d144738f3a1e3c5788af3157617a402f84c50c7a1524313443180be052c262847308622afc5218af515a615c420b84b91ff61e3c88d8c35134d10c602f843116f351ec61a949a8863017c262814b08622de25d2d0b5159511ce2398abf15ea2b4c16e841709723fec3c78b6e96f315e45bc44738af2) (ReplayFast.packedGroup 6 0x6ee81f84d3113102b62c3886a80bf02b4a358087123202b402f847511f606ec149832112650a4e180842e837724d447d8499126624dc2b8892509a60e4420b861506021eec2088b391216235414985cb0b8e22fc49882490bc60b3c0a58157097e2f2c39b81bb0eba11840d54293868217b4311878d0f161d74391941705263f5224cc8fb124a24dc49a830111aa104424c85cb280622fa24cc5f109a615c459c890b0722105c30a90ef126213cc311878b0f0a1dd480d823f097e052c9fc4475810e23ec48c80ad00be12644998475064319642e98607124a14b4190877e893302b418180ad207a196423ac087124a24d447488fb1232340c49b4087815a2d74043442f8cb240f2200c4c10bba13e4589839d03a22f347e08e58868f11b46ce40e9a6b603a2190d08527b50b96440942481d3054415c854d0975021e05680e906024a2c172808715762bc45678a9f14f210bca1d4087815a03a4172928b09ea0c8455e889515a22a848e3834714f62bb42bd90af072217b41a087370e6a441c5a3870f0eba1c8c24c83cb08023f543bf84750b2207749df8edb0d0e021c053432181d20b940568301280615c4056928b064251ec311878b0f0a1b3c80d87710a6a15c43b98dd713ca1f3c4e845359526375c4f744f5815a4a2c1808535098a13d45688aa114f642bc39a86cf28061e0227ac0ad060214d4262928b0ae2500c190947b0c421b443b9878b0f0a1b3c80d8dd713de42bc4e842e581d202b4945830105ca2aec5788acf14f24f6c217cffb0f1e45a4a0189a285cb03a417280ad0602500c0568abd13f617c45688615082e4a2c53d8347134a090439c903285cb03a4056830105ca1046a01947a85cb03a4056928b06020b9412484110b162c0480f93f9115a13140a58185081e08c40e28b6f0f1a1e143ae901b09722aac5358fd515991046056830105ca09242eb85832b0e14d47c982cf02ae06146c18bca85cb02b4945830109ea162c5808b0b203e13142b88b6f0f0a406c172841110da297c1c884bb0296501c8a242e58ae22b34172852f085d13d6056928b0602160cac38535098a2c2c2b884f916de1e343c287512036156420884f514bd15663c6875109f229ac27ac57b28924512208c417096e4f6c2ac897b09ea2742172caab132e29ac5668705223503a607480ad293610441728a3f13f20bcc76142e58ae218a45138a31143a1724a3582e48c5315c4a359457098a1dcc2e494c5057251e455540e981d210465208ad102a202b44fd88670dc63fec36b42e58f9e284215cc6230f0a406c0a884bb0972157c2d6862881d302b4a4d80e9144e28fc518857119d651ac50840e9815a0b94a4d9457098a03a44fc8acf048a0bcc8ae40e9815a51ac2b880e905e61b6a074c0ad28d6017ca2b84c5060603a42b886270f1a1e143ae901b115210442d085a30b8e4bfc15c40e98b16186cac385710c4e1e1480d80e902a219d48ae40e98ae2189c3c288a90f1a1d4427c8aab13de29ac12285f122be15ec0a59449057215b444f839d07362f342078c1501d203c608280f08daf51ac36b4773951e2a4c6758a568ee3263ca3a89868daf0d1c45146d1931e265c3e7897a85cb02b4a42945728d613141728abb147e2bc44d189f90dae2b3a172c6d105ca289c5208a11146215c42e587ce85cb0b9456889fb02a2219c81f88a285cb15c417286db93de279467589d08da3263c4d289970db625ea208c4c508224e745558151259110462b884110f9e2b343bf952f085f14b48788aca882329ac0a892da868f10bc55e42e585e63e02056c34705ca215c05682e5126a24e42bc8347123222fc6ac89250bd218f43cb84170c262354120877312622134260879512150d1e05688e905ca246449c893505ea24942f48fe30f2e3fd430c809d27b6490447d42e5868e0b940568939123224d42bc89250ee250121a3c0ad11d20b9449b89191272356449286d105ea3f4ca468797121619947b98ee085cb02b449b88bf0b9602b449c8891123102b605682e510ae0d1c05682e511422afc4d382df05d649f41668ad3154645ec4fe823f01f62d342f8841091430d1c0568abf05ca2b4c4d382df05d649f4551931713fa03ec5a685f10482104227ac5f111410b961a380ad05ca1acc4d342e5815a0d1c55f861d15a627f42f8841715ea0b94579857115d622847d584f491472af4568940114f51e064d289fb1bae2a821a3c0ad068e1e0442bc2e927dd1c4e05d871323711e563cc879729222df23c0c795015a0d1c55d898f0c260bac6a789e5048234bc547917b298a0b7c3c0911c8f2b02b43ca957d068e17a44d18acf082e184c4fc82411a5e2a7c2e8855121a1210e2608b0105fa288c81092bb223204f484d47958af20d1c05682eb0f2a45ec42193cf2971210e549899713de03ec16f82f705fa34d23cac0ad1a5e0d1a3c0c7990ba203ec5a687748e731cdc39a875d0f6a2b9c87890ef0a5a52a21a3c0ad068e1ace17e94028b5f3bec6c784691dfd0d1ea3d83470cb602b430e8b0105fa16ba1a3caf12afa2b3c1a389f88b5f353ca3d85792482307c272863d1e3a1e5c17b86650f0227ea208c29d297902b620880ad147e28c45218a270af227841c88b2d142110462d78411015a2b4c16a8d51157e46cc3c4861913fa09141798ae910ad104620882f51085)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ba2bed3a500fd146623283f919a218bc71d84e71c6d1196734862f1c69066e181865480ff066c2be8465136a0b8c03f82ef0a3211942be807f03360bbc4da82e30e3501fe02f857d08ca265403f8781130501fe2be807e88cb15f40cd805f05be119455a8ac922d2172c3c786670b2203a42768a2f158e0ff403f8a688b23066c02f857d05be1e2483a863705de164231bc57d0c6e017a232c05f0afa190c2328637a0ea01fe3c4807e88cb1194321861d033615f416f87890cb618da232c19b00be15f43c486430c3a490427282fd16161d148b4878f0cce13ac24a87850b96435432d880310724ab423282cf0b6a1d6a232cc330e7205a42f8824108ca36823adc2cf0bf2170494c474782de0b2a3a2c6430afa066c571861d00be1e249208a8b0eb60ff4581471b8f12164632d8be72481146632d85188afb16442be819b210e264c4c682e30cd61c6a2c8c05f0afa164417184991b2e266a2c8c19b00be15f48438591133a25b45d289808b231b442c8898d175625922c8c59109321d144b3459192e216444ce47458bd20bd46c48fd30a921e5c33292548e37550c4aa46d185aa0b8c4b8457d8c8615f45d28c1e8afb017c16f86cd0c861b445d2857d13d51b463218ba50336017c16f86cd0da213b438d84991b2e27ca39cc15502d605a49568cef1b4235749aa869b0cf6026c653820b292e3a4a38dc9d7140d1b463a187410cca3d6c8b48a4b140d190e16f819b05de196c5f38be50c6f490428cc4e51d59066e0cd8086880305bc0bd8b78872701845ab434782b6354a152c2d51755066e1528347033626544d9899f0f5e2e944c1419b868e066c5708ac7098e1d145548d2f0549066e1a382a5072621e458582fd08020bf45858ab520ea139453483fd0af60e4427687470e861c3c7fa83cd2a2a02940a58197033604dc09244318b1a2be4200c2eb0da10e4e1a382a5174a34bc4014347854a0d1c8438393132226340b18ba512ed0e4e1c983471336421c2f4841722761d042758497054a2e944bf8b8508010e4e525879d0cce0d1c84382a507261ebc67d84eb0296125424b8619174a210c4ba439385fa255c17b8ba5210e13944bc8e4907fa4844786434785be0e4c218957d068d10c61c982df054a15e421884cb0a32307a2bec9e302c6273228cc9e3103e177a218c39305be0a9436689e302c62e944e6439385be0a9426786cd07263b240aa814b13e652e42be85810b8a27543f881d1180d1006152840102962e944ea89f30b0252e2200c4cf0bd20a9430c89f3082e44ec3a084eb092a210c4ef439394961e7433384cf0e8a0a941c9814b19f613b41fe8d2f174a29521c9ca4b0f3a199c26782df0d9a1d14152861909d613b424a83fd108615e44ed89e1071e2c0459789ca868f1b344f542a5868e0a944ca8a2f156a0b7c0a88400854b0d1c152899114562ac4abe82df17550a961a38579054a2594843898d05aa34cc3cb8642854b0d1c16f82a5144a0e4a0b1c3fd09da1d0c3a08ff502c50a961a392f305ea090c16f8579183e10c480c81510f361e5c3cf886910ca297436e866920820c3c152831088031f3c4f643938d9a26ea152c54f0abe0a9482643478c3202741a383931366267c3d7924113050e4e04e8619072616444b787af248225821c9d0870f2a49f416885e9013a18643ef899b0fc21f6c4b3857914960bd43cd879f248219a4272897906220c3c20083fd046e26649c88d8118d20e4a1a3c09d0c321c6c1a38a5114721ebc9208a18868f027430c92410c32027440382df068e2b840a887cf14110d1e272907509820b7c2e985190f5e05446998e7710aa378c3a1840102d213ac1a386368a33139483a888f14ea10041fe8add0bda0d0439c877f0a323f5c2a691708e7314b439c4807a482200e83a874515322aa43d78a5a8e370b7c04e8619099e1b3438d8803248213944038a1712da28da403c4cf14961e6c3cb875d1fea201c9ed89b6900f20b4507840111da3604a97852d21e228ca401c4cf05be1b342f4824305ea190482592750f2e1bac36e8311061e465c15b82a50aae157c92085e9099e0bd4320879b0b2227cc4e78803100e413238dc4cf10d6490438d8fe91496285a38dc7990f2e1c6c7fa883f14364f6c506486b85be1b342c882f51f8e276a3e7c2f3053a48323cac5e90f2a259c4b18417092e44ec84747958b220bd47ba89848e8b20fc24b87448f0326cc3d7899e8d831b04393477382b6378231bc6371e691006260809d0bba186463b85870802519c94792e71ced0f3e119859a87271c3c1a083cb079e0e4c05347718a5a3aba39cd0f10a5e2b5a31bc35f0c6d1c8eae7860c858f0b1c0c391ae8a8743c493f8dd4867317542a183388e0b37bc10946db837245d236bc6d709ae135453246d794e2136455846d1a4ae4abc5e746758bda17c4502403d8be200f231bd04506c115fe2bf83d186821c3c3ae83d129563f52314d16916de266a2f1c587045d164616a84d521d915662c084608a6b174c31b452b85ea3f1a230c1510722135c2304527a78e261225dc5d9097513d66528efd02c2356a1a7c585069e448a0e7c1cf0a82149a25dc6bf0c1504e609c80ea893317a426a84171ef111d67dc95a688c30b54aab954d086110be17185f4837706ec433441190ce2822190c58703a214aa149c1c12b31) (ReplayFast.packedGroup 6 0x1bc23e7cb910f0601fc22f81910242122488684490edb369c6648e311d2e38ca378c4e30cb649f418586030c021b466848e311c6e10b419445f389c6196cae58179240a18343c09345259e081c63b91da864301fc271865b0c5618bc30c84df1ade572c1c992cf268a05e40ba902308864a849e58cb90c1a0c842f982152132123c8fa8b5506b506c616a947d12e625844b7816312cd03d6271865b0c56186436882c503620bf407a44518c0243dc83f40f585be1b44271865b0c3218ac16281b102f6061c6b783ad07660ed4317817b031e138c03f865b0c320b145c886f50b3a063422f8451146a3874709829d01e911460bd84e30cb61864162818717221bd43008d0901f60ca66d3832927ad03d61518d091ad638c401880f508a10b169788111235a4bb4a1741b185be138c32d862f058a4abc30c87cf02de06143f983b5160248c42c381b10516081c378428b9eca08a43b6828b041d06c630087df045208cc0d8480393ba0bdc55141b19a123e8c7188e3d1c0603ec0d847f39992026c62e47e18b82180cae7848f009e302c5e687c707721f7c96282288f9f138c32d862f27950b1636884e30cb618ac31782c505be0614271865b0c321f3c0468159262a47e23e7c16f18be138c3e742678ba203ec8a6942d04cd1f7e0f78fca8f9f51344dc42c58da2138c32d862f058a0b7c27187ce8fb7048488647cf9a121e5607d89b91c5d0b1616f817502f201fc9a292cf2b96138c32d862b0c5e186426f82c5240a0eb43068781040e31dc8ba85468f0308a4a0c822e858b4d1496783932b9632e416292a10c1a0854190909917f2123c90b91f48643120c5fd83210db6151a3bfd27d0cb51d6e6d4815d1a1d1b4627186d10cb51d1e255841b1dce1b9e0ab8c0a8da318bc93e467385be1b4215dc2bb1c7910ce04684328c6f4aec966848c8c530dcc339411f8222043c8d6811e8bef0c24713459786fe49b22c8c4e71c6915f695792288aef0dec20644e3a8ba01fa1e8c30927f90c9e24890c5091a0dfca23407f80fe15f218ac54523464d5217dcdcd1a7a056c642407f80fe1b9a162d5cb0885099622683b880ff0994043807f09c619642fb82e3062a192c32384c50c360f442c882ef05f606140c08155058a2e4c5c78c3916be0a3c3e842c585de0b147d6857709864c5c1938e271c8e0d946ba8d130be60a3c10280d91be64d4a2bbc2ef058a052c2fb82e30bae45e420786290dda1c843a1876909d613b424a860d0a5a08bc1718233040a2be41889145282218dc2b883fd0b2e15dc4be4637933626444bf895d135e2e1c7b342fba98e0bea2fbc993133a26c43d789808b230c5403f864b07a2021c13286590c8e138c30d8e2f1c722e4470e84c3246216440c08d6b051e25544ab89510f5e25722c8c5d700fe186c0d7843d1f82170c16591fb04290f4603f86590c96191c132816f07260bec31b807f0cb2191c3258087072605bc17d8175062a099426283d109863b4c7758d8d051e25544af914b12a50f4603f861b072605bc17d8179262a1d1c1e8444398ea110c1848c7c862b573cae585f70c0601fc32c864b0c8e16447d0875b05de055418a84c3173a45e41938fac862b01fcae785910c8e192c32c86030bee572c7d0875b05de0b440c2814b053609942628e8122f2103c31486ed15360c523adc18100fe0994271875b05c61b443f98fef255e30e48a2475b9c6e38e46b58d090986109c2a2868d0d32201487f8e328b23572c03f86590c96191c13294c705f616445c8863785961b422c8c07f0cb2191c32595cb298e0bec30d86370c8e1642314cff50cca12e4314899c8e8b056c69d445788ae0ea422c473998b6331c04dcc8d01351c6e18484ee8ddf04f488146e7a8ae01fa32ac0731fe5099603f826528ad190ead292d10339110e6928c6f02b636e2132c07f0afa1964323864b04ca05bc1c982fb02f20b7c30d95cb262a110c32184c31dd63b4c69d8dcb06123a2c7d482071d69190e03f857d0c9609940bc86590c8e05bc1c982fb262a1d1c30d83d188860e4c17d83d0888704f488c43d187a24a842b682310e3655cc14590ef1f110f461e88425a40a084a1e8c2130e3615b217dc2ef059e501c2df82512289099603f857d0c96191c32c82df0c36190c13284c31c722e747d6839b0caa05541629317084a4a9c1b282051c990996321807f0afa192c32384e30cb2186c31d8b0116160f4413292af15f24512132cb0b1602175c157856d07362c7c32a87c7179a06140c0822f04620824102823d03a23dc41b0826519524bdc968860c84cb175c6fa82652b46110a132c7d3146a32d430692591cba30f417d82650ddd0bee14e82a30dce0bea377cd071ad238846638c611c490f463218b0b0bae01fc2be864b0c8e138c14d86030c02573c88283d127fe518c0ab81850b8208c422c912b24a10f46580807f0afa192c32384e3098a196416f861b0ada395c1c78655029606148bc822f081e08cc18a86ef0dda3fd433284bf22d22acc56d8adf14e615dc1e8471b9d020eb49fd84548cab531c5eb82ce8c8701fc2be865905be0bbc32184c31c71190e03f857d0cb20b7c1778b910c96191c30d85d70c860c2c32a8fc11c7248c410a843d23411956378820728ce06ba321c07f0cb20bbc323861b28ce164431bc13f2231164630d8ded2462)) (q (ReplayFast.packedGroup 6 0x201a087c0f509c6043c0da92a525d61dfc98b41b580fe00dc0da80f500fe0cc420d85d708a60cac0298489220a298c7e044898662175c07a807f0836114c1958053036a4aec247952b09be3f14087860d16aa15048f885c323ea08421fbcbd518d90cc60da84e314c6196c2e982c4836b01fc01b810f01ea01fc3ee8e151cd22cdc22f8e71036a180473c81e70b261ea4668818503021f4c6898cb51ae635d46728330836b2cdc0da8cd1030e0d920dacb370eda060c1b2410f89c603d40da87c31bda196c7ac810f0222009c03b92c30386083a0dac07f006e03d4271807f14c6196c2e981b525760b1420d952b1c3e114c24784df22323f1409f860d0a3e4fea0dac7c301ea01fc3ee81b50c023854734807f08be03343d48cd11cf2344c73881e7026212240c6818b07ed12263ed80431ae90fde7388d13026233440c8848907ed1ea654f87a9134506d63e180f509c6196c2e9860d1c2a389c0f283391cd201fc22f81b519a20d940c7818d196a1f6e6898e711aea00c4198869919d106d603f876d0092030c0458365031e06242468c05092205242e0837f03691db603f845f0ed90fde73483f7199a397c6898e71015600c49fb47c381ea138c706808d09c60dc432d479586e60d9c798476d867216747138d131cd238547388ccd03ca00c41b9876c8a47087c853801d29650dc63169154866b35cc747812d19e50c9e19a83271e7e0dc479043a987520f8c2918fc48edb01049c046d190863692358c75b1c6918ae1b9836d1ca10cd61b983348a7f08bc7e48228867344dc19c4407806200d468643399c4a04bc688433586da0dd479341ab840a08640d5432786de0ddc791428b86e6101c82a8be883634314ae7832681eb03d41cc84e324ae196a07ac4e30cb6186419a80f509f2161c91840f580fe03d4271865b0c3218ac19a8339075a0ed40d8808d0c5e0274a2f91f902b20bf47b292af27ca17047a68d21069614fc145819904420c2a145c2fd024205f4853828a8a7f180c41f81211809110e25784ad00f90f7629e850c867348141ee433589c6196c317862b0c3206c407a807f08860ce417e8f6527ca4abc7a687c704264744743833524690ce603f84e301ea06c432d86190c5e18ac2219229013a084c8fc946723a208f411d821f02b20ce4aa8812120c9118627c87c288870e4c967934502da05ac0b48aff1cca47e4221922928ce3f2c2c3822925424312221c157255e2fec5e684930dce0ee20d8c0f500fe06c41cc87db0c5e49f408f844307664092221c39900fe06bc1c992cf268a1634059902514c2308c60c947e8363138c88a81b0884b0bdc2f5906f24f10c8629f8d4c8363138c3ed8321084a17fc30181b1279617cc16f8e1d0e7226fc4fe832993f227444f7857908c106c69e5807f01ea49f408f87e7035e0ecc3b683ad0c32138c0d88e3b1a12110c07d87950dea0ca2212d3cb00fe1f6c190842501ea49f408f81af07660ed427185f305be1ac43688e1d0e730a742f946b193ba27f44e889ef09ae37aa212c07f01ea49f408f81af07661db42718519279606c616f81b10fc20b54265896686430c84950842488871ce43f084cb12f10c863ed862b24fa186403f80f507ba4f2c9a28aff0642138c22182df0be5110e9a28aff06420e4c03f811f09c6110c1198777214e183463a8121091a124421093bb0d620bc42f98311053a1bac4ee89bf287227ba358cc7d0d62361c432c9bf05ea27f2221d345072601fcae5860d088605dc0b98cb909224314602851f1aad0f769a292cf0726032c38a90570242183424890c52a96147c9184321a79601fc08f832109c621941ee82df05aa25cc268896090cb01fc08f832109c60b7c39c82d512c10c8619082fb09ce3724640815b1a711f6e271865a8da3180436887db1ef91b4608f86d0907f44346c9820e8dcf055437347e193060ff44d94739903e0ff441f46b198ea31f4190881f051e33d46b0815b189d119635884648de33a1468e82591a59112666e8d8b000a3a82190cdc71a6e056c63f40f589c6196c317832101ea49f498b40f58642061403f816f030e138c32d862f09be219407a8e1924160ecc62f82ad060a1ce207ac86509c601fc32d862f24fa0c840c0816f030e052c07a862b09be117c3f083b5100e11243018d0f1ae2393c3bd8e670de21a6a403c81f100e20fc1fe898312f225d417b8ce68fc3138c03f865b030206140b781870c32137c2628c5f1cca47e40d892af02ae0c1439c87e11ec92196271807f0cb618bc190816f030e03d431584df10ca0e9470c920b07660ebc62f82ad1c3a0c2462c92a9258e568c306486589c601fc32d927d02de061c26f8e2f1c6a207c17b8807107e0ff44c1476d8eb61192190c32102f603d403f84e30cb618ac317861909be131493e82c51ade0ed41d9876d05fa06c2403c807134d210e0ae8d04907f26cc4bf899b0f9e262240fc9511bee25723b6c4e300fe196c30c82c502f606340c7876c900f25ec4c389970fe7104c5c2476d88be34246b58e351c621db40948ce908fa1a6c71b86f18d1e48e22f9c9a712f6265c4b494c908c10c86271865b0c5618bc30c832124fa0b12190c0f509c601fc32d862f09be131419093cb03610c86271865b0c5e18ac19083b507660eb42f986f08f9f17ac35446f189c6196c30c87cf2796) (q (ReplayFast.packedGroup 6 0x41338051058e39ec0bf95cf075a130c2e98c770c0e121c230c12125ad0b1e03f82c90002014445881fd0c0e1f2c2e995a084cf0b24028871b00fd043e914822908c24ad204dcc43013632aa07dd5991f890006028810f0e4605bc0c382c91f42392c03f85f7058e138426f809d232200dc33985d30c0e1864a3382d1245206140c0814b053642743ef840f09061b9c9638c3d1cde18c419589b9100e03ec1338cf91a46352c6aa874b052a075c00046e79c9608444b5951b137119ce2e98619083642722fbc10f00fe1c8c0b782c91f4201442fb82ef2b42116e0aa87470a75043e3918051021e1864163809d0ba647e4a11410f8e4605bc1648fa100fe0144339810f006e56840bfc41b08b5043e0aa8181030e3e8426f8523255e043c41f85b500c6051c85e92990dce130c70c817e8ce71c8c0b782c900fe0144a1182ef0ce603b42118e7b17ca2f9c26185fb0f951c8e16495cb00fe0b2402887230c320b1c04e871b2b9e174c8c88535006e181c85183b5041648c42888587221d1c8e03f82c900a21c6cad090a30836175c25592988e374bc409f92d70f95074e028807f1cf6074c85142c98592014431b807e8d5b00dc30546378ba6182c01b863485930b2403f86ad02423f0c31b46ad85921c8c356805100fe4a8486646ad8592014435682ef0e464a840b78a230d8316d430546ad80fe137c164805108be1c8c068934502de05e40bd819d258a1ab409e8d3f1b1e337c77b8dcf0ef602eca70463780a21c6a291d5c51ec90b26028807f0e5a1c8c164803705de148c305816902e61ce2164c72300fe1cb408f8051219218dc26186c1219a182c0b481730b6a0b22360d20509e918de339872300a201fc86486c11daa18dc75b47398b6a0b3a396c05100fe4324261872302f64c02391c05100fe1c6e86495a08c6f05b431b46c180a24c6c26185408d5b0b2c339463786123bba316c3b30bed00562f580148c5305746d945f79c7e17ce63581611a31165e19d85e108b1164670c81088a83356c6f3815d1df9138e2718ec48a4700dc86644e39d82336475f8e971b7912262418596890f124424690c50b7216f41f141d383a618da22dc5d72531112620d845a823f4aeca95811e800b00146e043399da637040af8c7883a7106c08f4149aa56130a07aced108923aca063ce370b2238ea028c4e301ea38340638051027a0424071807f2636106c07a84e314c6196c2e984ab2015031e07a84e30cb6174c31c80510726138c07a80c700fe137c0b7817902ea05ec32d95cb006e46ac0a49345214e049c1048205188a4fb457f87dd08be13bc61f8c97067202ec4dc848705460a7407d8cfd1aa633dc1b980dd0fb10526271865b01ea0144063807f09be05bc0bc817502f60b44ae585d3006e18348d5809d268a2bfc30c92cf07261f7422f80930a7e08a42f180970e2a074c96885c31f3a1444207832b02923c2c6c887eb19c2350475c8f050f2a02e41604149937205242f98ac1090f1f8417b881e818f03d427180c71c19114e2738628836312440278c04818f0144ae5807f006e138c32d85d30c1a298c0d880c7091a16f492040c7a68a4b3c1c98a63024604840b88c19033a1c54610932501a2121c95b82eb018d06c602895cb00fe00dc271865b0ba618349a2839301ea1f7457f845303621244246835516aa4ae49dd85c108460efc60b817e88a74d149678393024205a40b9819d0e2a4fb4068871b27f910ce2d9848c87ef05b47a68f6487af02ec1eac3c723710e9e64187451b950dc67698d3102ba37020bfcbcd076d052607d86ad229900166b28cc11b7600146db40938a7e0842028c0f500fe0144049814902fe4bacae880cf25760dc42488b0903250dc606792bb09be3e6c1b8417f806e4aec1ea817f01922c249de83719c320424211848e82ff4aec0c984df1c32298c88c4149812603d403f8ded006e014407a8093166e138c32d8149074e495a0a4c65b0ba6033c90f92590e45024e07a84e31c1a01fc27180370cb6174c30c805101ea0bac1b8809d012602349d5814907ae48a444b83bd01aa08449da86550c1905260bf8e4724ae052444b80d51c290f5e1eb93bc829301fc90581b50bed014602880f509c63832087c5c1084610ca028c10f01ea138c03f845f0cb618643168037041205246b792bb058a109c20d952b1c3e114c24784df22063f14093813f16aa183458a8051043a39a47388ccd06e6319481d84a5160e1cb2028c0f51cd203d4723807f09c6043c32d86190c5a00dc10481491ade0b1441580f51c3e3f0495d841b091e440c09f952b09be114c7e28b5527c6067c3068b151c4e049c213845f1ce235fc1b98d7518ca381481d8051017e4e8219cc73910c9052603f84e3006e196c316861901ea0524162841b1056387c1fb900a829301fc087814909c603d43ee82090c02196cae782051fbe0eea198d55122a906d609082ac829301fc271810f006e196c31686190c1a06d40c3817f0586052424684910b7a0dfc29141b580fe043c01b820901ea39a472381b509be06040c280f51c4e01fc3ee833100fe117c6ba828f1a264ca440f83fd208d0cc603f845f0672389c7388d7517d20a3c36041b581ea138c32d862d00fe00dc72387dd1cd2052c30c8cd1036a529c0be83ef264a121c95b917918d906d64018d1301f6) (ReplayFast.packedGroup 6 0x4aec21380552612414c5cd8267172e2d7c2368738816302740e39332813b01140e38b170e7e027453383b3042102762d881c70c1618bc0228569013a0824132409d808a071c58b873f069a02c4087809d04aa2e2459d95d517150276058834d008a071c58b873f02fe13e427d92bb17362d7c021809d084e18a422f846d26ca2e5a04ec5b1038e2ff43054045877a071c58b85bf1f6e4bf415982cd1d0202745c8804516d6262a0e3c5b70da204fc24381c7089d121e0e386d10b6e387c5db85bd002620dc30085bf176e0b34991805309ee2ed45ef8487185516f661681c78da216f499183b3042a0ecc0e345bd8da216f47ae93230026085419ed2d5067a4c7c3dd45bd973a1b44991801300a60cac2df84f7174e18045e88931263e16f41668b9111d60b5c04e893e8b7b18bc39644878a0611d649f82d711d50fc6029832b0b7a16dc27b85b103ea09d470443bd9d0230021a6cb9901822e32133cb8903ae2e2a0bfc673175a077c5d7410f8d2e2e6a058c05306da0dbc609404580a60cac9104013808a004c028d2a10ac642fc03980c5260608b2022c01300a60cac2b480b100a20114243932107790116383804480a3004c02880b1808a02c4383826681632e7427c84fb002600dc50f85630ad202c45d0817f0c5e043a0bfc0b11742004c01b856302fe17fc04394550986109c27c84fb143e014c27b8789155a133c26884cb121e2ac4557852f181905fe0588ba109f213ec0098037143e158c2b4810f8c9e542460f40b1816242b40c38185262902c61d98045808a004c5d98b9c80a300045d380510cb22f1c5ce405185da196a022c0450026158c2de85bf0b6e13e427e84fb0b62000402880b1006e55e425682670bee3edc35f86bb256a030c5e4885c8163014c19585690772000400985bf016213e427d8013143e014400080450ac616fc27e85b10c12193c15492b5178649247368209040e3e3a028c001002616fc2db85b100a200dc13385f70a463edc7c78187030a081c08740519cca000400985630b7e01440c2818707e2139432880b18c061c8a028c01325ea00042df85f700a2180c94240518bee0114029832b09ee13e427e85b10c12082c10492b51cc62f0c5e88af6808b004c302838b0bfe01140a08051096a11146164045802616fc27b84f90089014631b90c92bb9011623a8000802701440098b7b00a60cac2b483b900264cdc028401380a205fc058801316ce0d3458b8045164e299c0fb82108e73014c01a836f0d2e464a022c5bd263e4c94022434d80a2004c0588f5d26460852022d54b0916021a009c0b102fe01445cd8b9d090e0d3431784c31cca109c0e38b17164e075490581f1008a4304009404580a60dbc2de84f909f6123402a804526ca2db431441c7827e4c8c0e3434d80a216c439c860a816305fc028834d162e1c1c2de931f010e122c246954b002602c4992434d973a0ecc1a68051264605fc029832b0b7a13dc98f8087091a004c045932517322f445988ba1078e29da1a6cb9d0b6216f40bf84f709f213ec30083b3263e021c245837f069a0d6a39cc277000105fe39c8b1700a216c4305817f067a014c1958745071256cc969840d0fc647a4260818724591d16028817f067a399239cc05102fe2d9c2b184f909fa4ad4ac9462980a600d43149192867b4c4461a92dc82ff16c419e860b02fe2e74243862f162e01442df873914ce4b4c32d864b1d3d1ce6732817f82fe2e7219ec051027e4c8c5ce817f090e071e13b910d042105fe04e8051174e05fc2618105038e1ce419e92b28e7351bc32d472d827e16fc13b8b650c964452028c05100a60cac2b485bf0e5a2c5c0008fb9164e0ee2396c6d100a60cac2b4915b20ad014636885bf0b62525c30580510e470a1c1058fb68e37133c26888408dcf10b408046d1973a3a0458c469782662e3a339cbad178918a60968b5e808b01140218b628bef2e445bb815d1689121e5c88b0f02be2dda230c01d00c6042a227ce1f23d110fe5c7812b16bd108e64f87731aa9108634f85a887b748e434b83f4868f468c2a243358bb203aa164c43f04f50b1e64e83471bbd099613284c281db16ec07694b285170444227910284cf2c3c5c88161168908ae0698f9a83a738fc3148d1883570f6c57f417d8da2383a0a4c01f0015000616495cb000102462488433091a013c83d87f680ff346c165400180fe01441648001012200dc2fe86348123014473d807f20920006000807f059205f40fc81b5086601440e9809123223df40c183308123074c000807f059205f40fc81b502fe014408f8423091a2cf42e08091029206c40d592a483a7000403f82c902fa07e40da8491086605fc028845f11623e8419a82670c3241ec303848d0b7a108431a8a3d28ce4ea428f8bd9187a43141e08e6f051639d20bec07f00a20b240008423023e05fc163817d0ba6181c0fe81b5092212342de842103a6060c9158619244a08aa0e9c00102fe074a0becb3d02fa052473d4423aa5611843e542c780fe00040bf82c900a20b1c13386190ba6181c0fe81b5092212340cc85bd0842108c31a82c302b21e94a33896b275248d2133c05100fe0b24133812125ae1f2cad04267858e01fc000811f02fe05240cc95d7254905fe243807f00a2099c73d85f702fe130a2fbc5d3262618d2243c2c900fe)))) (q (q (ReplayFast.packedGroup 6 0x16842d185cd0fb612da15ac56f09e6532428288fb05ea54c43cd86170722158417a95310f2e3fd44858413097e1fa415a450585ea54c43cd8753095618643df85d30ade13043ee912507d213e41959105209e14123f0c2f52a621e5c33287f70fc20b5caac47e18fc229ea3fbc5a10b46171ca7291848eeb131426f81a9064a2b3c56582f52a621e5c332877515a20b5c2e395588eeb06a456782f5098a54c43cd84df064a2b2c27987530f3221f430b86190ba61fdc17683e909822a4c2e687e7159a31dc4f7839d073617ac1228c150eea103c23a47e78ade179c2978fe5249e3bc2192d4c9064a2b3c17a95310f361e5c33287e70fef000449247e78ea21f9c49247ed85ae33c23f3cacf05ea0b543f382ed15a21fae2b8924c8fcf0a4c56685e713de09148259264864b532419282f50fce0b9680c87971fea1b740a882d505c91f9e3f3893511f60bd4a9887971fea1faca4a890a8fd7186420d84ab0ad21304806827125851f9e49a893711f615c459c8f7312150c960008935117e1f9c9c795310f2e1fac192890a8fd7175425584c106764492192c413064a1fa62f588d48fcf0bd4a98879710a224da0d4c4e1098a137c4fe8a7d15a60e4456982af127235440d447e585ae42bc599873b0a9e3f4481a47e396b61d545ba466b85ba19aa3f0c559126d1f6e2af8391056e295ca968a7a8fb34fbc00047d388be017a3e8c14b19cd1f0e0b69404854b132c15247bf8bae106c23a47a9836e17b23d2c41b09561f7423a848f04e24aea07bc49701ed1e562b88b7e8f130c4437686eb0dba3d6c8de474784961d1a3c3c26d087a1c1a3c1c5c1087a3eda3bfc5e92142135420b8f8c8ee70e8c243400981760f14004476d91e60bcc46f474b85ea1efa3a3c1b7050517b65fd85c281db17b433c4013802603b2145c01305150b2600982c8866b004c19a43a980260ea2377c0130ddd04e600981388e0b004c38247458026440a39fc01315711ce60098e9c8e5b004c8a74723802637ba2fdc0130bf509ce00982728e3b004c64c4631802618c238bc0131d311c1e00992a68deb004c37a46d1802645e235dc0131bf903ae00980ea8d2f004ca33469580264a5a340c013251d19d600991448ce7004c888466d802652ca086c0130219194600987e48c9f004c9fd43e580260f9221cc0130871190e009880c8c53004c5a8428980260a222fbc0132481170e00988ac87a7004c1e945bf80261e0a2dec013223116de00991f884f7004c13d43e380260f8a135c01304d516c600993828b3f004c884456d80264ada2b4c0132315158e00988708aa7004c9224551802648c2298c013248d10de009843689fb004c8ff44fb802642da27cc0131f8113de0098fac89e3004c7ce4487802615b223ac0130b85113e0a59404887f092416742b985ba0ae21f8c63d205e17a448e43bd85ee23721a9c59f299d0d368b681c10c020a0203fd2af00fd0cf67ea8ad8856729447fc8a16854f004c09f911f0bf50a168ec93d884fb0bd44654267802609f2132cfe1200617ac46c41cf8af2160448041c7a9ee238a056c23d015905fe16b84f0808b04ac022403f895a00fa0a3c5e90ce905062c38d56821f161c0e740b18c2a458a04ec23d23890146028949280ab170490140538bae473a028c5530aa101160ed82a6807f10cc83d40398bda204a009c03900a2004a01cc0130b6200e40698531002600e49678b26807300e42d8860d0026525c7324039802613dc27c86428027004c02980350b7e011404e80b1021e2e9c2ff814100ce012c01f804d009e01840318055087e05fc01c81470506081c0e395a31f060f0458e8b1a838f02c408785bf013a051c1418207008a2e9c2ff8141009a013c0248680828f004c04e80b1021e01145d385ff028201340bf804f0072014c01a803f0096015421f866d0d1e051c031871c828f013c026804b0b7e13dc27c8285050e0acc3e887e90fda21bc5b98bdb17c63ed45ac4141973a01140a3810f016202740a0417f82fe07a40ee8bba82ff2f6c0ed8bc0828305042df92cd0506081c0f98b811cc9051e029832b0162043c142809d056616fc1438045174e17fc00984f717a22302087c0450c0630b404e85bf008a043c99082cd264616c430186350c0a004c029832b09ee2f944528474821f02c427e809d0b7e043c7c7820709f24ad42d880450c0607e430281470026014c195856925520ee41a98c3109f22f0c3e0410f816201140a3910c816302740228ba70c064cca04ecb9d174e18bc022809d006e0fe416880b1021e004c0058935123e131c495410f85a20fe401b862f0162004c6ac40b1892a004c27b80b10f12002c49a893d129213a43c390b4816313dc05884f9205e24ec499891d128a13a42f485c7227902c63cb879d0cca199c2749488813b02c402285b1013a182401b862f05a2125400984f7021e002c49a893d1292247c2b985c7216a1e3c333817f145224ac5bf890082ff1314275410f8b62027405891150c1102c634a8044813b13e427d8045006e287c302860307e2004c029832b09ee303c5e188a5127501162b181c7162e027453380450da22d9c38b8b26813b1b44022801300a60cac2b4833d077101165ce81c7162e02740228a670766084a022ce65038e2c5c2d880b115060dfc04e80450b7e16dc1038283058a) (ReplayFast.packedGroup 6 0x1f240318061009a0074024804b00ca019c3d3824505da1e8408482ad053a28d41f087cd078617ac3cc87970daa1b748c685ab056e465c2ab855f0402052c0c984c50f8a005c11994db0f620fb47cc855d0f810fb63db91d710562df43d943e186060d0a1e1c7a70f9a44743e2438386320bac3e443438686007400d839302b2531a1a1c06300c2067418c87c927ca531c0a587b906863ffc3e64343898a0d0c3d88581234e3fec3ce863d0bd61e9a1a1c04d0fe10c661a187ad0f721f142b883190f9a01343f88ff90f610d0e3d387c506321f3488e87970cca48043d18b210fda1ef47b987b28633018c030819d274a0134024858b24be018c030804900960194033906528dd07c62bd94ee81ab132481940cfaa2e132480740af8b0a50dc8c4838b200207c406794d9027601f420580ae819f46241c5900103e21614a1b831900fa00dc1f680d5019e084a18cc47b1a8d075e179824505ae219c0a881d68583176460a8474845f4fc418741e38dc21e6c8de41d7a06e168425e41b580be2d740eb81b521ce10ba0dac9390ba6075c49a89250826464400f86070a5a06d426f81e311f506d649284130ba6075c3058607045e07f431a82ed036908be248833f11aa1eec17b8b8521b623ec3f7893283af196449c81d7045e24cc2f392f311f60b049e5814b124a29243cb8ff5234d0b0697988fb126a196449c822f1266179c47482f51fc61e5c7fa82c1085e525449242c183ae49f2117c6590f76017c3f78925127223ec0eb927d085e104c0f1cb8511a9075e17588e90c5e0b441f4865900be06a445f8243124a24e417a811f0fba10bc20985d10fd2156a0d2c4ab0015067e91f91b880d7147c1f39218806700cc70d405d84e211d2019c05d1d9a05e40bd822900d6117c4038d8500ba3b340b78dbd01ba05ec0bc8cd900861c0402681e30056067c0a081a5045e52bc741836100663b042368ec7028a075c03e858921f5078e380805d1d9a05ec0bc8a7e83af02141c383831d8a3afc9c2831921f901ae02e8ecd02de36f40bc8cd9100e361406e806b1d8e16a434f868903ae3b14939842a83af0174766816f1b7a01ac0eb8ec680d70174766816f02f605e438081450b6201ac069881680d70174766816f02f216c40a2870100d6013c618847d26de19dc1f08fb080d7017476681791d8a49cc4038d8502de36f406e817b1d7a33645e98ec109c60f0c1b3834305821a7c69481170ff63ac202ec8071b0a1c045e9805d1d8e05140f18dbd01ba01ac66c8049018a1bcc0bb8c3100fa3b1475e8ec1070611bc75f93270e121a8c08b877b08ce3b2a035c1e31b7a01747638145100e3614380845308be11bc760804f06fa30c49b790fb016a017c26384cd1d961a9c222806a88a702940f1805d1d8e114c2d8c38707060df42714453900e36140f18dbd01ba017476381450e022f4c229807d275a02d476283c723721a1c765869d02321dec09584679a523ac42d8923a88a7078c4038d851b7a037402780611d820f241a1869f1026415c75843438d121c0c9a593850e621b9c63941e380ba3b1c0f18d2926423b2a0f1c16b19b2078c76283c724e605b475e805d1d8e05144038d850e0204a406c885b1d82013c1be8c3126de31cc9a586870d221a7408c811708be3ac433b8655084e4dca0f1c16d02d6017476381450e02034c1c3881680bb201c6c2846903c636f40b58cd900ba04f4694877b03961a7c762868924f61f84639405da68a0e4c0f18dbd100e3614234812d00861c041a1805d033a1c549e88b7b016a31cc2138ec5005e114a0f1c8071b0a11a408e8ec503af201c6c280dd0b521a6c347814b092a2dec2338d2923ee3b2c1d7951c823b11a4273913880bb01740b688071b0a11a4096834303ae49a408e86a30e5e2dec90984a683af0d0c9e884c5100e1d5c74181e303ae3b3c74d804d101e3b14273952b00bd0d0e0b6816b19b2201c6c287011a5203640e58ec501a60d0c40bd23d0451204e4038d850256045c08c8ebd08de05ec76643c39d82253c1e181791d991c069678e1a8dcf3b141d88ebe88cf1f8403543439a520d8c1c3838106f63b1c75f951d1d8204c418c83c908ce0d0c380868f01fe1b9c406c2550001201e0b88cd9026e0674403816902ea3b3406580d318e601ac9a78ec4900f05a46de80df1d9648ec37d844d1d8e05d475f81711d9a0dbc66c8b7b1d8a0f1c273871290072fdc054410383d2040a2dbc5b728451fde0ca8193044e13f23f0c3b31d951f6e070808d280605621ead27307a91f4640b8cbc8eeb02dc66745ad82a241b438c85a70b5a3fec9e4855f0aaa530a23cc2f10fa111deae992b50c190fb623c847707320fb230fcf89034a4db22eac38b00fa07f4a8645619b323b741488ea88ab313e48594347868e1dea282c04b21a512fe270805e8933103c2e1442f885e0004485442f897e287442b890b152614145518aa12396216424c842f22b22a3c52b87851eb61fbc4018a9c8a0b12fc50e8aa1049217648e582ff28c6162c9fc86571216052c36884c5081e2a4c9359158897f0c9455189dd153e44743cb86dd1216219c5494325a8ba017a172ca1d082628c215ac5d50a7a44cc23e86068353137c0d484c5064a1dd415a8a790ab224d215ac2f529920b9449894c905ea0b94a9887970dba3fd43f0861f056a)) (q (ReplayFast.packedGroup 6 0x2412036c39105c201b21dbc00112990b6600088c8845f000446486a7055e252c11782d9129a130c27f86a7135a15bc3118785203624e4a2c890507321e3c333878d0ea22324209858916e20cac1db83f924ee54142aa8947096e0e4c2d84589873224e427f852d0a5e251c8c485850a4a248c6ac92b9283a3dea117c6191272237c16982f3053a17dc482822f28b10e5e00088f2872b0e541cb865c8a0b107c1288474893306b4acc416390ae058c000891082c73ffc24c85890c3210bc00089150996058c2fb88f489330bac2c485df2806501421782f10296221c24c86b31522055c28246b38c321ebc2fb8a5a893312647bf46a780022452344c857000119d66ae8161194d192e000892a807f00fc862464391ce238485788e28c5b028410945ed8096495a2d3c5a7096d03e60fe80f88bcb389471184e71c511756abe8ae1098e2b1a2d8c0011ab116ae26581628a4f149c16885890bca2a642d585b1130916ae2c485e515322a5c2f68a1b05b6276a293c5ed143618b42d582d305ae149c54b45ab8bca2a6431685d50f0a46442d5462d8bca196c2c4c5e5153210bc54a86190bda286c17a85f714aa13442c445d58bda17522f2c42f16ba2a5c2f68a1b05ae17922f6c9090d660002131c24305ea0b4cab382628bcb2a542b8861b0bca51ac52a9039099a517454645e587fa17dc52a45df8602500a2d8ca97098624242d88a1b280a0b9ca01816d208516c62d585b10f09175650d85b190ee276a2d5ca9716de2a52057c357015d166670b80bd18cd16262bc83fd0e3d0b0616087ca856f091415b45618092121a160c41b0bae432415387dc802b00541604529802a1752285c0150bd9141600a87a880ff005403f44bb802a12ea271c015101d0c8600a832087ef00541fb4443802a110a26cc0150a1511f600a86be88f700548534467802a359a0e6c0150399015600a805488c3005433a4453802a1f1a1f5c01517010e4e00a87ee870700549b7435d802a217a18cc0150bc9080600a8c1482b3005437c410b802a1c5203ec01526f1019e00a8c0880cb00548164063802a2fea030c01517d9013e00a8bdc809b00543bb404b802a2f3a024c015179900b600a8bca803b0054016401b802a01f200bc72309fa334200ac01d002a196400a801b21e9005600a80170092013c030801b07de21e423d80150092013c030801b07de21041c983ea802f0124027806100360fbc00b88550092013c030801b07de012c00a847b009a0054085404d8092013c030801b07de01342ff852907265654425404b803a0124027806100360fbc00a847b0706439c1ae40178036018402780491286018c4578017002a021c033804a80c73fa43cb8ff500c64f6c442406389b2012e00d801500c2005c027804d0096021c1fe80651e5a180c2ff83410ac214a4408401d802e0054043801d00c60124027806100360fbc00a815910820ff41c98cca82b30124027806100360fbc0ac84c7099a21120acc0150016042e024804f00c2006c1f7839308f9019600d8061009e012402583fd02161f42031c0170002019c024804f00c2006c1f7806500c61ff2033c049009e018400d83ef002a11ec43c84cd10a9019600e8049009e018400d83ef002a005c031884110aa214c2f8803b1b2e171c16e88492202208a031c01b00c2013c024865b12850076024804f00c2006c1f7801510e6213c4a1801d099a196c024804f00c2006c1f7884f00961f4400a804d2b0e080440a8ea7052a0c0c671401d802a017a00dc39300360054030804f00920c0c41984e48037006c0324015802e0124025839310560054000801b0a0a28f427186032322568200dc017186a000200ac06310560e4c0308017009e007400d804900964c740ac819103260bc42628067002a224c45788850b5a20d2033c017108e215441185ad10890056178801d0036005c0ac846100c20054033815106321ac473491151cdd019e41d882f105a1fe43e78826802b005441d882f105a339c4134015803a006c00b815908c2018400a888f10120c643ad8ffc802b019c217889b002a202a033c01d0036005c0ac846100c2114c1fe85ad048a1d6c8ef886280c70e4c00e801b0092012c0ac84e103250186233806300c216240ce806580c60184024804b00ca019c83281908b1301840338ba5081915763168e7a88cf0184033840d0732013c23381872a11119e1c9846700c2019c206855d175217da2aec04f0092196c325958c88cf15741f4801707661304233455d8002005a100c8730402213a2adc6431f6d138e415957908c217047db447d809e012c7308d771ce60fac840447b802e1c6c043446788c23c92229c0170ff2206c2d6880887db0bac16643e18af216621c1c04f00963d2cab78f388687229c31e431990fa0ff44424201868222aa085c8191e59005e0318061033a0c643e4801723221f143d3801706860c643e4806300c2019403382010cb21f342bc810b0f420e0c11985df05a60bf43d643838f760e0c00b804d0092084c11683b30b1a4b8c70943c3841e085410f85508217005c1c183190f92018c00e850724fa042a1c1c7a706321f2430c8063009e013403282ad22ca4f1c3e686010f8a1eec8b68529223a1ef43e0879b0ade14bc3a895070bee1ec2100c319106e1f2200bc3830f5a0b441a182f10632) (q (ReplayFast.packedGroup 6 0xd1c346869308be11bc34c8ef526aa0df406f8ed51dbe0a440a9406f81fa3bfc02d80291dee008469f800f1b1e38fc0b5816d19be3bbc05d885b1dea0df418b800104aa151434686930d3201bc1454317804234fc0078d8f00523bdc02d80fd1dfe38fc0b58cdf0176216c77a837d02da3bbc06c812901fe1454349828f0517037c76a40fd9c7e03f402d800f1b1e008469f80d9025205e466f816f1b9e10ac3438691024b03fc406810081fb38fc0148ef7017605e466f40df801e363c0108d3f025200c4021804d0c0a00cc78080c106ea32ca004c3670011016e2138efd008e037a014d3ad1c7d008671f81251c7e016c6e780fd016a031466f94e100b6373c07e80b51c7e031466f80291df6003c6c780dd0b5210ac71f80fd0196321c010805b1b9e02d40688033018a337c01780291df60dcc14583c1078a3bd48958ef300ea0d6418b8c410d0e1a1437b867b065a4d7424b80868517003c6c780dd23721a1c34e93bf0ebe079c0ec8ef5033f3c040a9cf9f1d4503f65d88e3e80b73bf40708e3f004248ec77d816f00be139c77f40219c7e008401493d101fa321c213800f1b1e3bec096845f02de05ac77f8cdf024a02dc27383c700b503f6a8c816d0fb500860108ef300523bec1b7800f1b1e04b422f8dcf01ba16a4351872f094e00a477d80fd1dfe38fc273812481fb373c07e8ef51dfa120c0078d8f01ba008477980291df60dbc22f8e3f027a2f9c14585d904e616a42788e8d0d3e09b476a8415088d03f60078dcf00520cfc4188153084e03f20a9c0211de6003c6c780dd00523bec1b7812d08be4ee2014cde9005104965bd8ef680532f9c31440219dfa113471f8be70df600a401080e5002a4c6a07ecefd01bf18d4261400f801e38fa023c5d30985003e0078efb008e3bdc1b986231dfe139c0b88cdf078e05a43898dce8107139c0da40478106003c77d81691b9e037c77e81230df634fc042813101b610bc07e80ff0d22011a07ec00122fe130a06fcb7b084e05a46e7800f1df634fc09880db1dfa037c07f81b50d2205a46e780478c463bfc1d98171190e011c66f40df8766368a042c3af2905011e04286870d4a4d2c2648152801f020c09180df070e30640b48dcf0106120422f81370c463bfc0b8817319be3bbc1e4800f1a7e48ec77e400f99be021406983871dea03cc02380330172029c007868706d61a4478084e30a5207dc76a800101fa3a32023cef503f20d748dd8cc3097e4ac476a8f011d4642c4146895a801f00c466f808503aa011c054819f0d0e003c338812f1daa07f40f78f0106923a8a06fc1691b9e020c2408ef51dee05c40918cdf01764e14342867b1dfa48ec9028d3f26d2321a041c137024a05a46e78673190e020c06f8d3f1b46035c3118eff02e205cc7f78cdf016e19e21e4c6231dfe0f041e491ef1de919e60da822f099a131c4014673819604dc0ce462382ea38fa082ced503c2041474645ef80920ee2082ced517ce076c0f281e91d463adc7808673005204122f1c2792241177e2fb92c68b3709341414105a9d62d2c339824d020a3eda2c4c3890816006a28dc5b11cfd12fe0f9804e83db07b4027419f8792067a1e7c2710e8906d619288d5126a24e42bc83cf11d206d42f58d88879f24d40da84bf1272146ca0183ce8a3712fc49c8935036a0f3c25f8939126a15e446a85eb05e23f843cb8665036a4404a4344bf897e407a1e6c58109a20f3227fc47b0426083c05181bd003511ce260833b10490f3e16c88be86a71e343cd83530ec50ef62978678872f131c47c42d9a4021e143328f5b079d09962bc911d05b2232c17a8fe11b3609941cb839311990e5e88e82d911960bd428d42d9a23a0f3c7fa82d9072e233216cd11d079e19942bc82d904ca0bc4a018b0b116610c490083bc85b344741c982d8879f447427f82d908e61da438585890bce23642bc82fd0726234c466839109ae0f2c1e6833f014a44b42f1852d079d162630e85790c7a234c26b85f71199146ea9e88d288e711cc27fd11d0af209f480c88d309962352239d11d0af211cc85088d107f24474239875909fe2924466839301661fc446c8a4d263913fe88e85e711b20e4c46683fd11a911ce88e88d287e30cfc87043b7849215a21cbc77d11a50b6646894b711a506d60da893680db01b44a0422f923e0e5c11788e512420b5c16c88d0872f08bc5ae892285bf1d1422a422f845e247a16cc2f31242248c16c90150fd50b664908571249a0a6c005829d1176176448c860d0a5a24842b8861b0f1a1d44a8385f711ed01fe7f7807e845f239411789211fd62342117c919045e1e6c88e88d0845f08bc30c88d105b21d7448e851b038a1d4438785790bee23dc1fe84d12a0e166c1f8854f0a9a15bc1198797079a246c36e80a504520bc417e88e5206a4104168925b11750b6648e85e70c3214b4297891b21e2241c2fb88f70d52245a117c6190c7617dc63b88d11b3623dc77c891720221aa43cc89070daa49f417688bb08e62c4a036c92f00da08bc1cb8ba505b21a9c27f89ad09e60b7c00084130c2a06d446f8947250e516216fc9d9150a2414120829d0bde0b7ca5e4397845e01b42c3845305fa5192117c22f072d01b6117839705b21a9c2098ba5076e15cc036814b0002237c12088df1446114c44f85870bde251a036c06d0002) (ReplayFast.packedGroup 6 0x4f47068540804300c40008003000e37b401081948063001c0bc8e39006208847084031800200bc0bc8ded173e176427c8560805f451c10c93d88043176406192b3026a4cec00284ff00f612a418c400782ee000410e8007041e37b413c8202800f000c0bb818f0312001c3fb92bf043a088c1058e051aea000412a8e151ca639a46fc836d01822cec09581291c4e09dc689400782ee2e7a001c003006236b2001c00300424bac5cf800704ee441407280e30e0e39ea003c02f031e001a017c0211c4e01147388133000e2e7c0c48d7501ba39dc02d8469023239a434f8c65005e2c3472f806f07120874034406f8192062420683c107be1dcc6a440699cf20264081405b9aea047473b4045800600845cf871725d500860bb80078042001c001804503de4bea022c00704320d94018c03100050086022800704320082022d2eb018a415a010c3390042057c0478eea800f000c0038031827a4692003c00100064bac70282771c4e001c1468e46800f000c00092eb04fe37e413b8e2703c209c45cf80071aea4cec3df92b2800f095406e9352800b106c13d4003800a2cdc06281710006001c0bb805b09dd001e67b815b18a1000e59b8171018a000c85f82c702ee05e46a08ca1000e124402f84e720ae4d1464b93ed06124ff405992c4800f2cdc0b880c5000a000c85f82c719ee05e465081771a82415c9a2811d27da325c18483d9258a4ff2001cb3702e20014062815b217e0b1c628800302ee05e40008ca104aa11a41a3842d191e0de482b811d0042325c1ec92c4800700140ad8c93166e031485f82c71646044c001869b0d1e05dc0bc80011942124412a9239191e017c2739057268a325c01083a30e5a4b12002cb3718aa33f40b88d6501e6025c59b80c5000a056c0bb800126aa13bc12a86a10db202140a193ed061201146dd82191b6d00160798097166e056c00280c5000e13bc0188d6500b70a3c82b93ec806303cc04b800502e22cda003c177166d00160798097166e056c61f800702e63594018934b000a0b1c9d68bf100b500160ad80f3012e2cdc00381731aca01a40ad80f3012e2cdc002800702e635940a18161074e1d3c6da8c3f016e1dec34f86fd1bca18048f3406981e6025c59b800702b601a2018c12902b6001c0798097166e001461f80b700821a1c34e877b00620b1c034c46900b705ec6f1403181e6025c59b8161074e056c01893ad192e415c06893fd0c0a016ca228de4800b03cc04b8b37000e30fc0ad93ed000a05cc6b2806f0d0e01a485f82c680df03cc04b927b187d01a60ad82911b6e02dc020809701e600c434e92c10ef620140348de4800b025c0798b3701a6325c068807327da04bc0038c3f010202dc020815b006205ec650800102e62fc46b280050152216c63186871946401c2908de4800f03cc04b8c3f166e056c277800727da0a3c6b2813700de02160798097033a2cda003c09701e605841d38b3702b6415c04b8b37016e0344069865527fa095413a8db503be001c11c8dd90c02379a037c0d107a101a6651845f1f3d016e59b81e503be4fb49078db480b30e2c0ac402198e2322c1848c78801f38fc02d8be700b2337c05d80b71dee321c00784fd268a06aa007c05b00b2337c05c8eb7016e321c05d8ef70052003c6c780211a7e16bc77e820720b20214858834680b3016c02c80291df6003c6c7802100d205ac6e781791dfe16bc77e83b3076a3bdca4184e70cdd01a602d8029001e363c0108d3f190e02fc77b81790b5e05ac6e78da31dfa0214612405b80b600a477d80df092e01bc77b84e71dfe38fc0348cdf001e363c0108d3f01b205bc2d494e11b9d037e0078d8f004234fc06c8129024a00a477d800f1b1e037c2368ef508be016c0378ef709ce3bfc1b980211a7e04a4018804317ce1a4c81580fd1daa076c0f48ea31e0214840358faf090d03f60078d8f0086008469f8031025200a477d806f1dee0dcc349902b01be11b477a845f1c7e416401981e703b2067a06fc0291df6003c6c780211a7e036406f868d0d3216a206fc00f1b1e008469f812901b20492037c05b00523bec0078d8f004234fc06c812901be16bc2d48efd0d361a8c042868f0e5e01bc25240df9c7e037c1158ef481bf00a477d800f1b1e008469f812900860da4236810501fa38fc06980df1de61ad41fa410580520084a4183af1df903f6018919280d300a477d805b00d23bfc2738ef7019238fc00785af1b1e008469f80d9025200c402185a90d361a7c347806f2056037c77994832472203407f40df8702037a037c0291df6003c6c780211a7e0364094849f00de03fa06fc1d5020a050c00d406982f238fa02dc7d3036a00a477d800f1b1e008469f80d9025201bc06f806903aa016c25187290d1e040412a937f1c7d01a60da806f00523bec0078d8f004234fc094803100d1037e0da806f00523bec0078d8f004234fc094803100864e0476a80291df6003c6c780211a7e04a40828ef32906128c39387290d321a3c08d829f247101be0148efb00420dcc1b78ef71de60ec41d784f48053003c6c780fd1dfe01bc6e7805b00523bdc0108d3f01b204a471f8153000203fc61285150d1a1a4c23786830d323bd41be80df1daa045c1488eef1d4605dc0f683d519bd054e0078d8f01fa3bfc02d80291dee008469f82550a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2c8ca403180622842053c61905da0bac000812b02b223ac3cb82f50dba465c820854f0abe02240ff85f702b21e6436a879b0ea21c3c0da857911fa13441fe81f12a0e0f341e58237014e1a1c0c486bd0d8655ea0f1c6ef08a9072609f90ce8287050c30541a185ea1b948cb41099256236c3f9890081c7534c89681d1183502d617685068117189431385a10b46153c25e82bc80b33bb40b68e3a80af15cc49e4017816a016486f820700b202d404590df174637ec1048e3b002e38a412c812b0b360a0c12580490b7d005e02c80b50116437c1048e3b1bf6005c73e805703f204ac00081a104be335c68a8fa10222042493e90f1066e038c72a82cd0a0626a205ac0bf1c0e01645d180b5044a13f205acccf017202d470b40bf80b22e8c27e80bf199e02e470b80590b1608241d98d26817f02fc00b8b0d2b0102fe05f8059174613f205fc2210b16161c70b823724910166a2b8c670eea02fc7358599174620e402c883701770e942df405985da0bac000821d02a6392200bc059199e02e470b80171746177a05ac21b09f9016600b80590b320ecc73b4059802e2e8c1e992c6802f2e8c73590df011602fc633821d1c92082471d80bb21be022c11080b500ae016400b80010369068612f82591a2a04fc71440bb860a38a2045ce6b0176333a02bce6b21be02ec66782191c0e087472480bf18ce022c1108ba300ae176412a8e7f040e121c6fd8ab703421abc35c89c303920a542898d770c0256041f18f55064608042b6405d8bb201720f0c5d904d211d20edc305018d057e06386b102be05746d584e71b5d0766301855a83ab038423341b3835e0ecc35841ab99b632c412e8cd2833f26f44df84cb1391066e26683968313066c0c48a0109c2279ca3589d313ee1ebc4f8419b8312515c500418991ae27dc0c48f5b0002066c17882f513823efca0289f105d2052c265834513fd066e36589f083131e1492e89ff13e20a9434489c082bf34542738d1082b72f6402f415984ca24f207ec2ef01f9054e3b682f704f904de26f870c826b10f41534133899254ea097c0790b0e2d04833412b800200e2094cc47085a322208ec2fd023904960b6811d859605ac3c0407d83ee01f208dce452ae2392208cc11914e2131c5324119899a132455841058f7e09c43ee4103a8d623ca057c2f9048a17ac7e640478bd2105c89d87850c4e15242a689e08073040c46488bd008e22dc0da803911724cc43544039808e22dc45e81031192231401c959f118d00e646281b5008e49f416884c10bba186445b83fd00a622d408188c9117a135c1c8858105ea1c640f188b30e221d442f582450796412c19f95070f4a14b445d912d0072230a029c053118e34bc02388b7117a040c46488b9292a23147fd879d04c9014e08188c9117a011c45b959f1189011e45e8103119206d42658047117617a420b913b0e82014c87988b880a7041402984c1118d014e02988b50206232445e81b50996011c45d84170bd244ec3c291491fb62302029c103119222f40da805302fe231a029c1b50206232445e84cb0732011c45d8417020a17a489d8741098222e424b84e907f20fc424b85e909963d5c3bf87210aaa542a023c4df008e02bc4618103119222f40da84cb205e1e743338f1f09d9011e02383931185011e08188c9116617ac0918113036a22f42658105205e1e6c3cc875d0daa046c19f84810ef2046429688b5048a0be414c829b0c1a014c023411b8732542208cc51d038a1fc2057c357015e4ef2082c10525e6231a082c103119222f446281b5099615e42b883530ea204142e485c71172150c4604105917a040c46484cb0209045e1328fd924990416998803a820722f49d2865903364e9432c88c7036a231408188b928ba22ec45b879527b6171c39b88c10ea21dc48784103a74a06d4a2e88bb0cb223144638b35033622da07ecb61001d03ce2da860881d3185c70040e585ae5552002c5b30009037e2da83ce819b132c2d640c383d6187a05bc4390e7d02a61cd9260813b18742824099895e01e409090c4811f16d40d940858a322f62040c2e301d101ee039809c80df0de435d4069896212cc00d405ba676432495940458d8216d41ae8608804316d441e40078de23a22001c04502e22e7c001804503160004003805f02e20cd403c813b018633441e9840c800f000c0108001008a05c402d818b011601a401b800700c64f64112864f002e21842174007800600840008045000e05c410485d908ea09a41b240698bb2112420d83330029016e000933b04e215a49594045808a05e46ba800300420004061817904aa0824105805b04ee11f470a8d1f00d2077c6fc406986c6010c689812900d239a40608663019a180473d406987622c341c38e531cbe0f6c738405b82f2000c0108209000e0d92022c003000e0654059805b1ba22fbc6c88f1700d2011460f8f0b0b1613f2034cf171b2248140228491161a3c2a02dc0b3000e065400180210002500c1f482090116030c902819d20ae04f422594570362307c74a4045a40a0474788403189965512017c201002a15a438e8062804300bc5cf8020805f0114001803100020fa400382cb018600bc30d8b8317de2f84614819d056253fc8cc8a24805f000401780c30ac22ec4000824d20ae3eda022c003018615942c58021033a) (ReplayFast.packedGroup 6 0x63423f817523f6033c6fa92d70c0e18bc72340cfa3f64b2c88680068137018c002802f0b82026c2458493140600dc09d812308f64b2a04dc09b2a5600bc2da8f8b006e18e41be833f25e62d7403180050256000483480bf06b606fc1ee8443076a08f4109409b867e00140008b5d25e6018c095802f0b6a048c8fd809b017e03ec28840bf82a64c640da806d039e40643cd87970e1e3fd436e8643208207e42af83cb07fa0424488409b800a047c26087dc80c73ffc031802f049e094400280010bda4c62031c02f0b6a3db4175809b00c6100405f8603095a12bc17e847b061502fe01785b51be2001430c80bf019b130416240bf85fa1004175802f0b8202fc165807f1a16391422d8ee7063a39040b140bf805e16d46f8824f05d6001400081b50b820bc4165807f08b63b9c0c28323063a0d541a5816308ee08a496283b9040e45d403682f70212234c2d588cc80c700bc2da8f6d05d60014095811f00c604747e192a102423e2a04dc02f049e09442f640639a2a38ec12f825b1bf638a430181f50eca3e2a02ac1b31bd900bea2e86190f7e0014000812b005e149c2e8892b000a000409585d30c3211d4207892f0c26099446987990f2e0bdc14e85eb04821b5467f87b5052e239c49381c507da4e64031402f800a04ac0008619005e245403685d10826176c23a805511e60bac1f6884d0db6018e0ab806280ab0b4c30a81b50c32237c2fb890501aa1cd4367919b239a12644a3402f800a04ac00081b50c32132c01781530e32013c7fd81c71222238c2bc85d3119e1e4c23a855f081e12da027c413036a132c38c86450d963fec3cb84b70dba157c82088ca805f0bac7b2816308f20fb2002c2ed0c3202640188005073a0e6c0174031a80a055c2854005a78e1964176803124ae001414d860328be15d402781a907d2130421781b5278e196402a8ad313fa29f4433903f282501560da832905ea06d416a861905da02641228877084a1bac089830d036208cc316404f948626fc5188a11170a49f41724005a4ae176430c80bf009e13e4002404f85da3edc2e080bf038218641f4809b0bb2013c05083b5014600bc02a84431a4218349688bbc809f0fa426082ed1f6e170405f81c10c32026c92b8031036a4f1c2ec8213009e0ee470c83eb258e1832027d2b9019a12b40279343004a06ba066c48b1dce123c0ba8d6e800b070430c82ed01320fa42ec86b704e618343c1845d00c6001470c80a1077102fe30c83e905da176410a820f050216dc99b83c30b7e064493e933a813717640de8563041e0a040fd86b70c1902660158023005d00c692b82ed24fa4f1c06786010c060bb41f4861900620ecc0a780a308f900c69e383e9019e186413382ed019a18041558603013200c432c82130b7e3f0c37a823d28be31dc101847b0aee08543ef88ed075e0d8c13580631e6602fc0a992a30136315c0b08e030a2e38ca094c4ad09fd033e176812900624f1c1f482ed0bb21834260821b18ee033a098d0670a8e06f4107409980620fa49e382ed0bb2130410d8c770132033c3068129895a12bc27f40cf8bb21864ad292d124b206742cf85070d6216dc2324099806231dc30c82ed07d213040668099278e196430186010556099c95a84ff06c64d1410183b307020dec10982150b7e1bd413580631e6602fc0ac80cf02a502fe66a82ed04aa117c62f931902521d5405f8d7b03023a92094ccad1656311a05fc45f0eaa07740988129017e12146b64131826239120eecf1b090a3652094cc4903ba198488b92530dfe04a4648420385da0aac27f93450c320fa42608267278e18043018659029e119410981530dea390a0a7c3b501420e341a5802e819b092c38e40998c2e4f1c32c83e90982086c0fc8203029d00c69e3865907d2130401884c500b20ff404c821b03f2033453a8a5b13b2054416a841305e6424a10dc3e905da4bba04cc3e9098228345078a19136e104c17b85eb22761d341f484c1141a0bb463b92ef11da1f9c509405987d24f1c32c84c100b2294410d8a1680b30fa49e38659098201644958099129501661f493c70cb213040a7805915522b84a09873b1fa2104202cc3fb07fe0a94441852710fe0bd416a90170f121e743cf86670cd213ac18784a1154900c61fc8031278e19641f484c100b24c64495894b11de0266480891105ea21ec85740598c320bb49e383e90982026432c814f00b2294410dca21146e1aa42f589c480b34f1c32c82ed07d2176430c805915c2054426482d51b9a38ec2db802517fe18c202cc3e909820bb42ec861909a20bd416a87891c76016477682330aa605cc0bb914705f63ccc90281b0829f2a2450b82a514e100c69e3865907d20bb430c83fd080a100c10d8a0f143223840188821103a130404c8a0d136e284c20982f70bd617342b78f7f0e32325489d8051029e3fec250874d047e091c25b8289072a06b433085371de1086e1fe93c70cb20bb41f486190c2e130404c81f90407033453a8a5b13b22a042098867048a173436f916b18ee2a120fcc8f9120a23d446690ab11f90266149834d0132167a066c2f50af20bb40668527139e0b542f5824510ee412c3a6876718ee499453787e714d907c6176934508f6416409e850683db09a436041eb920a251c1a0892281d704ec07541e9929623bc295891082b3)) (q (ReplayFast.packedGroup 6 0x1864047402f805e0bb41758016805f001c0178017024a00bc00b800702da055421894650b820fdc000812b0afa05ac96780052542018c0e18b551ec650f411893b524324f9a00bc001002e04aa031cfc3254220dc003816d0c32085400b8551076a5194097943c805f001c0b6857d232205ac967934510ae1fd49508fc3027a0d347db8013287a161c8334007800e4d14967802f00020bb49e3804f00c64a847e1813d069a3edc126824b287a419c0248c7680c7001c9a292cf005e0004176804f07d2496c10983ad240a4cdc63b8fb7026250f2027c2ab20b2042c109402f800e00bc09582ed03e2084c967934502164cdc15580b4805f3b24003801784aa00145ae8d5900be4d1430c85f709ca2bfc00b89051296572c46f83fd053a3b7200bc005045e09545ae8d5900be174c30c81530bd219043cc8017082e00bc02788cb11b6233c3638189098211cc19d81e2805f095432286cd2a5a071a00bc92f11ce234c169832e800f2d74002876100c60954003800516ba146a003cec9000a01b411780a705e2001c0da8b5d00c609542d8802f002e36bc7398d1501b6125c24e849b01fe1a4c33f934918ce02ac37686eb0dba3d6c042918f11e502160da8b5d000a09542d882d32aaa38ec04289150c5e478a055c01701560b4c71d830f041609746fd40ab8f5623bc582823505460c4a053c00700da2d74031802f16f201640cb80a700a306d45ae805102a6046a028c005045e2d7412a85b1161a02ac7238f131a863c1c317846b08c63bb4169826104ae239c02888f281572d740a940a782a6392a003c007106e018c12a85d30c320332020c4f923f611d2003c05900da06d4017800719a218bc5ec400780c6095495d8195032600bc05980411c32001c088406380c601b6000802f16ba00141f482ed278e01b46b7805f0766057c27283ad24ad01b603682ed07d2001430c805925663df40c98213044e1542036cb5d000a426c5ae800500da13949e383e90c324acc6b7858d0aa101b69e382ed07d200bc0028195256635bc02f83b302bd018e01c80050d9201b405a933b07d20bb45ae861900c501b61f4800505da2d742e986190272018e02a81b503260654113821d0e090106113945e805f00bc020860300c601b401c83e9088a02d2036c06d05d60b4403180410bfe00bc05390f10155029e06781ad000a00bc03682eb045e2d7406180a70b42105c49788e704c60a7446940a7805e01b41758063008217fc24a80b121e2029a058c005045e030c5ae8d59036a186405f81b516ba239c47980b11195033e002802f00da0bac02082d10c32018c25884b30bfe2d746ac91ed08f6084405585f700b2028cad1917281872d742f490e8814f2d740538940817f090c30b84f30b9e1ed436287990e4a292c238833f0bee44b40f540ab800a08bc5ae894b125623bc49e85e902a6105c3ff406d96ba00bc0028d590082180c2ff8063096612c441b844104aa2d74002847b198a083c272900529b5018e0208603000a2d740178d590c3219dc31480b50072018c03685f709ca568c735809b07da0b2c10f845281372d74002822f013607a416988ee813706d45ae83fd02a6241446688f50c8a23e2036c0050466180c30c8629016a00e42ff8b5d1ab20b44175862f0412081411791ed03d201b42f480a70ade0f841fc831e80c700bc02086030c3218a405a8039000a19dc2ff8b5d1ab2016466282d105d608bc0f491730bee568a02ccb5d000a1d82020cb5d000a186402080558bee1392020c02f000a2d74774402f805e2d742e980050c32180c2ff800107d20bb40ec940509821704126824b0c52012407580551ade3aac15d848701420ed40be805f0402164c2ea8d2100b20f9c7b0402fa78e0002003c4c10bba18641d18e1905bd001604d92f316ba018c0028001005e16d430c9069000e3b8c05580c302f6063c0208637287a18bc9dd84891f3208246328b2b1999010604d8b5d00c6030c0c7817b01564bcc0038ee3067e033c017800520d2435c30c808f000204ac2e085b508be1954ae78f9b06b6043c63b82ad2242049c22b80bf0c66333430080411656534c0718e79042e035c2ce8e1503ce319410583ab1a020c9c338946d0cc61a1c2c9842b1ac502fe31782b5017d030e0558b5d00c6001400081530186572c723862f1c95030e05592f301362d740038ee300c600140008153005e41a42da86190c6e50f431793bb0912147c5a78e4681574bcc04d8b5d000e3b8c19f8063000a0004017812b0b6a186431c80ab287a12245aa84c1017d02ae055802f0b6a18e431a8007019e018c00290690c32023c97995cb2b9e18040c8835b29a60ea410c8451041d02ae01785b50c7218d4979809b16ba001c7718063000a41a430c83c3034e02aca1e95cf25c211441da835b21d6085c10940ab83ee4dac24490eb0385001e0678b5d00c600140008153005e1864047809b25e64c6409585c10b6a117c24790bd0d0200dc25684ab0c6a18e430185ff000e05ec0c7912d08f60f0c1098a3516d23e249658e2b07660ed406b859d1c26143420387d5017e19c4a3686871ad602ac1698cb7197623ba003c037095612b400380c301ea3f0c0f98c7b265503d624a81b5061605e427580f50e860b4c7fa8642819f2d7403180050002054c04d812b005e16d409181212576) (q (ReplayFast.packedGroup 6 0x41601d82d716de1e343c2901b0ea21c3ca35861b0606162ca2e8487045e0e3c0cd876f11f215ec1fe8eaf0afe0f2c29691351251040e46d803b020600ec179824505ae51ac480892b28ba08bc9ed88290e76153caa34103929605fc49541018606046a01dc03b0369039e19086088077039c01d810281cf238401d88f301ce23bc08088e3166a02f2080c03b11e623bc07388e111ce04042e585c700723dcc47541018ae22dfc05ed45d045d00ee08080e711ce23bc01d88eb06760f7447691510bce00e42e580bc8077039c26585c70a7200ea080c0e711c614e439540cd8996133c06640f1849a092c100831d039903a6ab593da81bb0c04a0180008133187417380988183008444540bd899600ea044c2f723a5021612680f0802324bc08d80bd00020954008808501822ad402f91771cf639d417380cf092e3dcc04440c18022000404291771cf60b9c0678f7301ba2b5a05ec0bd00220304042803722ed02f600880c1017a000412a8085156a45dc06782e71ee6109c04440c1817a000412a80cf0bfe109c255843521e22ad42e18088817b046c05e408981122b5a05ece7b00232b4c04282e3017a0044067811b0181004608d80bd000202141718011001e30bc08240bd817a2b5c55a8001220228e404289f516923dcc29340bd800209540428ab513ea02f451c8b49011102f63e19402811328e404282e3216a1e44334878f0d561e14454878d0ea61e2c2b985c709e6222444689f502b240d4a1480e906220c3c04481ff029a10640f282a10cbe197434686af0202068c0b3908d0a1202f499e40118002095404282e3001e033c21382e71ee62b5c27985c7216a1e2c3c2878f0f2222a4355866901ba2ad451c808505c6222444689f502b240d4a1480e906220c3c04481ff029a106415080110cba19f4346810127a6059a06ec5d905c6003c356829b02b252ea060c00f001300dc0048f4881733ddc5d880cb01a619dc22283be8123307c005803f82322b3c2148aba806b081429f4009806a39ec0418113007e02e406881fb0122137c0bc816f02f64b1c78c80c106fe3cdc67680091e8503060688061097616d4167800102a502e6041812d08be00cc05c84e31e86139c0608f4f02f205bc6768de729c22e5205cc08302264334772817b261d00d6041811308be183c303883108663d7c73d817902de416409680431ea23ca46768de700660ddc01a80b901ba079ca3640839cf6367c090845f02ea05a40b981710ca6416c041843f1e923d3c6f38f1919da3d0c27383d7078e1a2c37484db05ee0bd40cf40839b3e04840ba905b00023d247a780831e85056e30584e30c0d00fea3584e1063600fa0aac08f142e28ac51b85c70ae62dfa0a7c08f048a02aa0a3c5c30836033a07fd299019d03f617182d501fd009e01180270509001600280fc827700142254131800a4a42097c00516c9049e002922c824b00148984123800a53fa08ec00529f5046e002865a822300144e34109800a2bc207fc005145903ee002892c81eb001446e40ef800a2482073c00511e1038e002891281c300144a240db800a240a06bc0051291033e00284c2819b001455940c7800a2bd2061c005129902fe0028a0a8177001456440b5800a294a058c005158902ae0028a06814f0014543409b800a2c0a047c005149d02160028ae280ff001456f406d800a2bf2033c005127d018e0028a46801b0014553400988da0024006842080b30614ac94051805a0052017c5d90c15005e2728c26800f0bdc4f54005800e174c30c801705fa16dc00b802f00a20bb432a95cf000e05b417e8059000a1864033806304221bd4886806d0a6a0e940ad4063802e014403182ed000e0bf4914816d00b200bc2e980050c3207d43a7806d0a6a056c03f80ef0bf60ebc9b1407f802e00bc02882ed0caa573c00382fd245217b4206406d80a2001c00b82fd245205b4002805f00b200bc30c862f0ca233442f68e1880a3023c00bc059005e001c5ae80050c3201b417682eb1eba16c400b812b000201fc73f86510c06314c0288801045101fe03682eb05da005c00380590ba60cc411d82ed0eca00ba036c059005e001c2e980050c324644328806d2846084c82c813918a501b60028b5d000e15f40178619232219442f68c1f0c06017c02c85d328061954ae595cf027210340cc811b018e0c1c70b822108c100be0038b5d000a01b401784e5030e495c1cf807f010900be003806d014e15f404d80e70bda001402f802f265a396c70c811b03b6179204dc00700da029c2be8837005e2d7400286190332529c60f80ab025600041858221017639ac93e85611fde026a055c02f014e5544036800710ae00940ea8c52814f01b4047c619000e174c17e808f043e16dc109408f800e0bf430c85d30d2d01b60038b5d000a186417682eb0b6204ac000806d04120814042808f0306087c33680e1014d023e175806d010a081410482ed000204ac5ae80050b6200bc047822103324aec053cc4b165606aa047c00716ba186433680e102a61922042c00716ba174c002861909ca163434b406d800e2d74002861900da13941f28187295901b600382eb05da04ac5ae80050b6200bc8e1806305e2000411780250296174c30c869708ea15d42c3858d081e0d840a38e6103d60684473873311c1018e17582ed000e) (ReplayFast.packedGroup 6 0x149c20d85c30c95023ea2e8a3713e6003457080af125501d6006806f0062149c332807480ff00c4293800d00eb42d400e8ad480af00744d5404b801a15cc00e8ae48063012c00680310b92015c03a8ae100de0bd431287851eb622a4a73900301ca29c492483930ba901d6006803100ae01d42ea804b055e1724040810280eb104c0188057009600342e4861100de05fc312878b0f0a406c06a8a89072618fc2e24057a8d60034018806f23021e1480d8057013627ca02bc00d28d6012c5a4945728ba131455887e514c9012e006806f0096003401885c900ae28dca358625142e54043c240578096015c0a5800d0b924fe480f943500ea08fc26286250a961e2c3c285a5203600c420980d528d651744bf8031082603545be8a650be22752025c057029600342e4811b0c4a003c3c58785203602547ad8031009613142ea9405144616d42e0807f0996023a04ec393249101fe08d800d0b9218445708a091366104c8cd80370d5a4924246860706a2195407c404b9eb6406ca0280011296288c1278b0b0c3a40bc924858700fe012c243407f806201fcaa1809b882603544ea4095806200342e48a3714a2104c06a92950166285c1c98a2a80af003401885c900ae18943c28f5b00ea2b8403f957d011f134453889f3072655d42e2407f97d62b8203ac00d006251aca2e8ab10232452a02bc00d082600c42e480570c3a18943c2901b22fa035426284cb203e17dc5444057801a00c42e486250f0a406c972917d1456132ca2e8a5080a74bc498b8075059d00c600685c9036a021c192800115e600c451f82dd04a500ee006805700a6247c0da89010b9624ac5bf800c803b3dc4878833b1ee6026c0dc801d083e00b402480a107720e2420680c90116055c04a401d813600ec03f8f7103723dcc87881f70676178422c90ef00d2486405180a9011e3ec495480c901160274109801d0da20252047cf710bc206e47b9808f009101fe03f809b9ee62e94045407f807643c487792191ee6178403f808f813a022a03fcf7103720cec26c85910bdd0156037800c8083061c323890c807700ec30e83b70076187420d90f10676178429d90ef0f7e16f408f809d054e093c7f684610c8e046a01dcf7308360cec7b885e10a76010430d800d000204ac01d88db05b6252a006c10900aa01fc06b800d0136046c152808f000202ac17b806d85fa5014725816f1e390036a2e800c80ab01fc02a80a70992042202ad46b023a026a006c0ab016203dc02a809b01ae0c04084946b014e01fc269839100024f6c2ec85c30e6e406c3a090f3001a02746e9841d02ae00742c5901f00b215fc0e8806c80ab03dc17e80b100fe135431d861d02360bdc02a8f1c81ef03dc04d80b1011e0be40a7807f057e035a07bd46b014e023c0588005037601fa068ceeb1a8205746e840758b6a04343604029828a00a403a84ad2b960134154847d0216034203ac14500ea180c3029031009a00a482b920501a3031404940758cee0672014c0f702ee01d43018605005200dc902905701a603448da867702f6195483b81e1086e10d4204407580ea03dc0bb81450c0617f4302834f1ede00a48c4804d096a2efc32a80d302f616142b583f30e720e840a0802c80eb03dc0bb86030bfa00a401b817b20ae01d406991b507de15ac87140f7a0ae572c168807300ea013a076c1f50bc502f6037800e815f0b7405740b380de132c657817f0f2e562a056c06f195e227204cc6c1071603ca045c001000901be03782e105c60b449f7805280630264018406f85c60012033c1510e9201467e7808a8033451c316801c800b001408d80bd020a001401d81b528d603ec00c80510be203d200cc0d728d6036c0da83fd01f603dc07185d708be002c306801901e9014606b860101b615ec1fe84cd08be002c30d8417072203dc07185d70c1a14b407680e10b0643bc033856f0b2a1dac24386c716260e6c1ce803903a2014200cd46b01b606d406b85f107fa133414d860101f6105c1c880f701c643c403383bd01c2160c181946b0be20bcc12280d7036a036c1fe84cd08be186c30b806709e60ef407094150a4a02b40e2806f0aee143c78785011e0500169d2803b000a041407a8105036a030c01d82f5048a044c2f484cf0c821e6436a879b0ea21d7406b801907f20ff406d8399025214b409680e10526019c2b787d7046602cca6d8b15106504b61f8877882531764304916d0536019c83981c51ede03842978c3b0bed006612282f50bd2133c32087990daa1e6c3ae85d90252036c00c852d0c1245b414d806720e654bc0e294d301c1006626780191b0215bc070829300cd04a62ec81290c0e182c0fe82ab0b1230742fb4129892a4e42089c105045e01e408980f480f301e403884af0975044e11785d90226182c3568128822704140da80c300760bd42f58245045e035c2bc8255053610940898755025a04cc3f1827709fe4d145d441338bee036c09980e30d5203ea099c41b0582078413583c2825b2fcc6a2826d0f7e099a090c5d90c160aac25d823d014613fc08bc2750421041608181b480af15c402b41038206041401d811b000a0b5c0078571022e2dbc008878f0cce04840998904824317dc2c680b3073230bc5a180cf16563dcc5948941041608241da872307662ee41168c0309be43842818f9f1875)))) (q (q (ReplayFast.packedGroup 6 0x9c00c808b04da04fc7de8021175211d40928e7a804f008400c8027001e046c02d87d91c5a02f46af82d5060a044472582171c15009e00e808b0bb2006430d84f90e8e162c2b04025803a022c2ec861b0c1600fc3144021a68a006409e92cf02163f0c01080ed0419008600c813d033a03147e18021060632fa010c019027a3ef408d860b017212ac2cf80cf185d006600c80211bda033c0d783b50a7600042ec802700ce002c0e9402180320004010801d0492046c73d855d019e116c02f85c3086a148c5ec4021808e00648448051000217642db80210082515a010c11b0be50066010801902da05bc00085d9268a009408d81270c36007401d4025804200640b6800109ea500c065808d004a415c233403b8cae2bfc2db9214804300640b6816902de00042ec8047019e54ac02f940301fa01649679345121a00ec091810b099e19d200cc00100d24b3c9a28019009e3eda00cc027259e4d14126804900320e0c9d68fb08033009c12680490b7600840788333090e3ccc110801880d30004067806900da032c82b85d9240a0404305406d80d2032c02380d120ae0c141b84069800201a49a28541069a049c57f83ba80d305ec2a08059a8ae046a023c00f00b2011c020c01d0116009c2ec80cf034a00ac03381af00821a52033c0cf01fe0284016402b819e0074045861b02de05ec0ba890d0062191c2b040278056009a02cc00f003a011c30d808b00a205bc0bd8179074e243479980a30c8e415c243839b08cd014604585d91bda16dc9524047a8ae003a01ed497026100e62ec81ed08e90016003800505fa00e407d8051000a007406180ef0c3a25b42fb80da80730144002801d00de500c01c8f850f0a406c16c89230f16172c3088059008e24bc20b806702960b3c11f88df282e00f49448947128214f461b406780a2001400e892f12461874036405980d20164168806700a2001400e861d1446052ca0180391f0a0b643c28923125e406c036cd590bee4a7c1c8890480d3001400e8047049216d429690b900ee03cc88680330b1e07bc03381bf007215c416c920112821e34297875127be251a033c52d00a2001400e804701de030c2f4826528061e6401c86d500ce42ec07980f500ee07d488682f72af646347488033022a08dc299406780a2001400e80c301de0b3c0a58cfb01f501667b2800480a300140238059008e0144067800903690146028804701790146028800501f6030c0da84cb008e09943cb8ff500b2038c06794591e9e137c06d40598c3a106c16085d721921f2c25585c30ab2115cae7865525ae03e42cb84f7217a147c8874047808e001202bc08b08fa04c2005c00b023501562438049036e0842028c01d0009012e03880730b120c748958fc527524eec1d793f30fba4ae2023c01d023500fe0d2873c801f046c007401d85fe4a2c01f9403000e0b4430e8001064a04ac2c5901f090e2c2ca2e845300920b3c0a5818500b200740e281d1046623fc0238f8509ba1e141fe901b11f24b9447b404781de036c07d80e901c100fe2c592af1eca0944230403b828a050a006c00d025d00c620f8084803b0bfc65f400d8b76037a003c00728ba001c0348031001a00742178aa9099601542fa8caf14b21e5c817809c803b001c20d803f0b86012c02b803b003a106c2e1804b00ae00ec028852d095601a409b9281067e49243bc8fd7036a1e64933401d808e007449e404780d200342b98ff9120100ee255841b001a011c924928116aa019c16e91830075019e034800d0bea29e40338a1680af0144025841b0b8612ac2eb800d0556046c1548057008e0b8c924800f0642078413a92fb047a30bc07f821080af06d420d8069001a01bc059817f0bea4a0450b405182361f2a023c00d008e28fc05789f8808f01a400684cb205e1e5c33586652292011a025c41b0b8601a40068a511412075c4a5403f800e00044a58001007212ac0258001083600fc006404b80d200342a4854d0ae6012c02b806d00de132c8b38caf0f0a1e5c80d85a70c7900fe2e581b500d200342658ff90c421e147ad902f24924a04480403b80d20acc0064007807e001c06e8051000e0c04a359403003a00ea028c031122100fe034800728d600fc006805f00620014171805102aa011c5104051810205442d080510971011e00e8a44800f017c03485d5001a001c4a58ac7000201b42b985c722920ae43c28a512036113c972400780be01a42ea800d000e01bc023400780be01a42ea800d000e02b2036c0311552007457d40578062015c4c4406980aa01a451b806d00fe1e343ae946b14e2023c55880310a4e407c2c5864b0b8650d40ab8059005a07140e8833c80db27cc57082f715c201a451b808f156227cc006806d133601fc3c587850daa3d6cabd8fd3038a1fc436b406d80d228dc047805f0baa046c036406980f6025403d8069011e2ac44f9946b14e200fc03a807f0e161e343c288a9056e0c0c2c585570abe08c42bf80a522de2b6203dc2f313e501a60e2808f156200c4293809528d629c403a809b0eb23f5456c810f03a201ec034409b93e6023c0188527012a51ac53881c5048a2ac42f885d7001a01d43698759052e425c7ea829b13362b643068b5503a214b456a807b1db20c8419581070181025657089f3048a023c55885f1294601fa047c08f0062) (ReplayFast.packedGroup 5 0xe741008015001a004c1088fc320b204f41434013836e070401683ba801b4b3c9a2810b027a00f2001c00f0016000ca2b84e1001a004c00b8b3704124c2c73d401780024acc13b946f0049004ea2b800d09c2000c00e800f0292186c00085d90016033c799855100220494016813b027251bc85140118bb2017423a80f108b10036323864d1219000ea2b80010016063c0c5890d0c8e186c00180cf006215842a893d9036e0864108400b801a18ec08d8011001639ec0b692a100524c02005c00b001a18ec08d80111cf5002e006863b0236000400885d90016056c0b781691ab63d246cf8f4f03963d0a008c0cf0022017c00085d9001a18ec08d8579001e0b4400c849509661104258801307f24eb400b840b08fa006c07392ab13d20d0c06684cb099e2ab44f185c70111004e00c84b1088212cc009802102da05ac96792a1021621d2010c0110962003431d811b0016003c0138021164a024473f4021a3fa00d2009c019096210d40088001001a18ec005800f09ca0e6401083e70b863ec400980358146015a010c00d0c760044272818510650066006863b0236000400781ed0022176400586070c163ee4155801902b6162400b4019802200042ec800d0c76046c30582ab265a003c00581ed0c0e3ee4213805f04aa006427d802102da05ac9a2949700c221d2010cbd91a3235e40c3831505ee392a00ccc1102de2ea2008c0010bb2003431d811b0016003c00f80790d5a181c1548009019e430c1c281208013117c3ee80091ab6020c7a4842f01b22fd4a4c836906e6019479b804b1e85003600c800f0022046c0108001003e07b401a82f1001a2ea473d8569019d00d600780110236008416880010bb21ab414d901516dd008601080bf02960b4400085d90d5a0a6c18786ed0dba50a405a82c3028e3c62010c0bf018e0bcc05a8001028e0022008c00f0042006400880b5004f0b9c00040118042006406380bf0176052c00782d128521b8c7fd92f9002100860108019803a0062010c087001e00042b882d10c4e1e14454901b0296004497289ed28520b9c517400d801e00042b882d10c4e1e3c355814b02ca025c08d800b02d64d1401a8093009a0114143400b801e002c161801d0c3a046ca01800d0392014a005c00b0033162c30d808b0bb21a5a005c00f1eba022c2ec800b0236182a005d321001e00dc05c800b1cf5003e0108019004e04fc7de800f0c3a007408d8d27016e099c09a8606801f0064013813f1f7a0084045826d0076003c30d847504ce10f471c403b804e0064045826d027e3ef407680210076046c300861b22da099c164878705aa01bc59f80628077)) (q (ReplayFast.packedGroup 4 0x36cc6bc8dff1cea3464a8d804303be35f2009c00f0016000400680030236004400485c11a56432c1c58439086a0a1c87d8013214500462e080111a56432c21c8e7b23ce01f4143401184ee39eca4b91e68013003400180010bb2003c00f841b019e046c3568079241209dc1548008801b004400085d9002e170c001800f002a046c9a2800d0d5a013408b4017800217640078003002a046c00b82770172182a00bc003002e006408d800b2145006600b80110006002c08d8019254242fc9d6809f23ce46742984019801e000c08d80170002006413a9059042100660178000802f0044000800f002a525c94240158022000c00085d902362ea423a40138416003a008c001001e09c42dd80030016046c01c80111cf648148f340118002176400782690006046c35685bb007203ac304824b049a09c400580112146033c2a884d900d6147c7b0835e802300042ec800f04d2000c08d809904de4b3c90280610421000e00085d9001e00740a48003268a4b3c00980110216003409e85c101fd00460098003268a51ac57f801d001e052400880230056515a008c61b0002005400b8011019d005e20e80ce802b186c0008015002e0ee421d80ce802f159c09280cf083e00b402a90590275004e001934528d62bfc00e800f0c3600042c584870736) (q (ReplayFast.packedGroup 1 0x3c08d8011002609dc13a8139002a525c82b802901a6108cac484e70bf2033c272843b0732456a00ad0a3076a0ecc1048e631cde00cc30284050c56) (ReplayFast.packedGroup 0 0x280070012017c00685b9000600042ec82550016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33793 : (runProg 6 (evenMask 217) (s33793,get4 s33793 0) p33793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h64 h78 h79 h86 h87 h91 h96 h102 h109 h112 h120 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u117 (R u102 (R u86 Z2789 86) 102) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u85 := (R u117 (R u87 (R u86 Z1053 86) 87) 117)
  have good : Claims4 f s33793 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4334 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u53 Z1043 53),(R Z5498 u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2040,(R Z6626 u64 64),Z2040,Z2040⟩,⟨(R u124 Z3096 124),(R Z7412 u16 16),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4634 u109 109) u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1335,Z5742,Z1335,Z1335⟩,⟨Z2224,Z6843,Z2224,Z2224⟩,⟨Z3380,(R (R Z7488 u16 16) u64 64),Z3380,Z3380⟩⟩,⟨⟨Z464,(R (R Z4855 u78 78) u120 120),Z464,Z464⟩,⟨(R u79 Z1595 79),Z5868,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2574,(R Z7068 u16 16),Z2574,Z2574⟩,⟨Z3644,(R Z7768 u64 64),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z744 79),Z5371,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u68 Z1857 68),Z6274,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2820 53),Z7224,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4379,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1165 87),(R Z5547 u120 120),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u121 Z2123 121),Z6678,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7437 u16 16),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u102 (R u86 Z264 86) 102),Z4686,(R u102 (R u86 Z264 86) 102),(R u102 (R u86 Z264 86) 102)⟩,⟨(R u32 Z1400 32),(R Z5772 u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2255,(R Z6878 u46 46),Z2255,Z2255⟩,⟨Z3428,Z7588,Z3428,Z3428⟩⟩,⟨⟨(R u79 Z526 79),(R Z4874 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u65 Z1694 65),(R Z6014 u46 46),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,(R Z7091 u46 46),Z2649,Z2649⟩,⟨Z3718,Z7803,Z3718,Z3718⟩⟩,⟨⟨(R u1 Z814 1),(R Z5397 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1913 117),(R Z6338 u16 16),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2917 57),(R Z7291 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4520,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 Z1239 57),(R Z5570 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2173,(R Z6730 u64 64),Z2173,Z2173⟩,⟨(R Z3234 u64 64),(R Z7453 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4793 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1474,Z5802,Z1474,Z1474⟩,⟨(R u102 Z2391 102),(R Z6928 u46 46),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3505,(R Z7672 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u68 Z587 68),(R Z4893 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1782,(R Z6098 u64 64),Z1782,Z1782⟩,⟨(R u124 Z2701 124),(R Z7141 u46 46),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3758,(R Z7837 u46 46),Z3758,Z3758⟩⟩,⟨⟨(R u86 Z908 86),(R Z5425 u91 91),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1977,Z6442,Z1977,Z1977⟩,⟨(R u121 Z2944 121),(R Z7349 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4586,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1307,Z5719,Z1307,Z1307⟩,⟨Z2190,(R Z6786 u16 16),Z2190,Z2190⟩,⟨Z3321,(R Z7471 u16 16),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z418 65),(R Z4815 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1513 32),(R (R Z5834 u109 109) u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u79 Z2446 79),(R Z7005 u46 46),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3594,(R Z7727 u46 46),Z3594,Z3594⟩⟩,⟨⟨Z669,Z5329,Z669,Z669⟩,⟨Z1817,Z6178,Z1817,Z1817⟩,⟨(R u53 Z2736 53),Z7178,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3800⟩,⟨⟨(R u4 Z984 4),(R Z5472 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2014,(R Z6556 u46 46),Z2014,Z2014⟩,⟨(R u121 Z2980 121),(R Z7391 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R Z4284 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4340 u91 91) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1116 86),(R (R Z5505 u91 91) u120 120),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z2053 u38 38),(R Z6638 u46 46),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u124 (R Z3100 u123 123) 124),(R Z7421 u16 16),(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4645 u109 109),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1339,(R Z5749 u120 120),Z1339,Z1339⟩,⟨Z2233,Z6848,Z2233,Z2233⟩,⟨Z3386,Z7522,Z3386,Z3386⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4860 u78 78) u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1611 32),Z5958,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2585,(R Z7072 u16 16),Z2585,Z2585⟩,⟨Z3651,(R Z7781 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z748 79),(R Z5378 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u68 Z1863 68),(R Z6294 u16 16),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2846 117),Z7245,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4386,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 (R Z1176 u85 85) 87),Z5554,(R u87 (R Z1176 u85 85) 87),(R u87 (R Z1176 u85 85) 87)⟩,⟨Z2145,(R Z6692 u46 46),Z2145,Z2145⟩,⟨(R Z3183 u46 46),(R Z7441 u16 16),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z304 u23 23),(R Z4695 u120 120),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u124 Z1435 124),(R Z5785 u120 120),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2270,(R Z6883 u64 64),Z2270,Z2270⟩,⟨Z3451,Z7620,Z3451,Z3451⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4878 u78 78) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1706,(R Z6028 u64 64),Z1706,Z1706⟩,⟨(R Z2663 u123 123),(R Z7117 u64 64),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3726,(R (R Z7814 u46 46) u64 64),Z3726,Z3726⟩⟩,⟨⟨(R u65 Z851 65),Z5403,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1955 102),(R (R Z6348 u16 16) u64 64),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u57 Z2922 57),(R Z7301 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4532,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1268 121),(R Z5577 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2177,Z6740,Z2177,Z2177⟩,⟨Z3246,(R Z7458 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R u68 Z367 68),(R Z4798 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1496,Z5816,Z1496,Z1496⟩,⟨Z2403,(R Z6936 u16 16),Z2403,Z2403⟩,⟨Z3547,(R Z7682 u46 46),Z3547,Z3547⟩⟩,⟨⟨Z595,(R (R Z4899 u78 78) u120 120),Z595,Z595⟩,⟨Z1790,Z6122,Z1790,Z1790⟩,⟨(R u53 Z2721 53),(R Z7154 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3762,(R (R Z7845 u46 46) u64 64),Z3762,Z3762⟩⟩,⟨⟨(R Z940 u23 23),(R Z5430 u91 91),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1995,Z6466,Z1995,Z1995⟩,⟨(R u57 Z2952 57),Z7357,(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4591 u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1315,Z5724,Z1315,Z1315⟩,⟨Z2196,(R Z6791 u16 16),Z2196,Z2196⟩,⟨Z3339,(R (R Z7475 u16 16) u46 46),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4819 u78 78) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1533,(R Z5842 u112 112),Z1533,Z1533⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7026 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3613,(R Z7731 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z732 79),(R Z5333 u112 112),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u4 Z1827 4),Z6206,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),(R Z7191 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3827⟩,⟨⟨(R u4 Z990 4),(R Z5476 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2022,Z6570,Z2022,Z2022⟩,⟨(R u57 Z3011 57),(R Z7396 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4352 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u86 (R Z1125 u85 85) 86) u118 118),(R Z5535 u112 112),(R (R u86 (R Z1125 u85 85) 86) u118 118),(R (R u86 (R Z1125 u85 85) 86) u118 118)⟩,⟨(R u57 Z2086 57),(R Z6652 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7425 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4658 u112 112) u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1349,Z5760,Z1349,Z1349⟩,⟨(R Z2240 u123 123),Z6864,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3415,(R Z7538 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4864 u78 78) u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5974,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R Z2611 u118 118),(R Z7077 u16 16),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3686,(R Z7787 u46 46),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z752 79),(R Z5386 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u53 Z1885 53),(R Z6310 u16 16),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2871,(R Z7261 u46 46),Z2871,Z2871⟩,Z3879⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4398,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 (R Z1181 u85 85) 87),(R (R Z5559 u109 109) u112 112),(R u87 (R Z1181 u85 85) 87),(R u87 (R Z1181 u85 85) 87)⟩,⟨(R Z2159 u46 46),Z6702,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3203,(R Z7445 u16 16),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z322 79),Z4730,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1450,(R (R Z5792 u109 109) u120 120),Z1450,Z1450⟩,⟨(R u124 Z2282 124),Z6898,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3489,(R Z7642 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4883 u78 78) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1738 u38 38),(R Z6042 u16 16),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2670,(R Z7124 u46 46),Z2670,Z2670⟩,⟨Z3733,(R Z7823 u46 46),Z3733,Z3733⟩⟩,⟨⟨(R Z887 u22 22),(R Z5413 u120 120),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u102 Z1963 102),Z6362,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2932 121),(R Z7305 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4546,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u121 Z1280 121),(R Z5583 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2182,(R Z6760 u46 46),Z2182,Z2182⟩,⟨(R Z3259 u123 123),(R Z7463 u16 16),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4804 u78 78) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1500,(R (R Z5821 u109 109) u112 112),Z1500,Z1500⟩,⟨Z2409,(R (R Z6945 u16 16) u64 64),Z2409,Z2409⟩,⟨Z3569,Z7688,Z3569,Z3569⟩⟩,⟨⟨Z609,(R Z5316 u91 91),Z609,Z609⟩,⟨Z1799,Z6138,Z1799,Z1799⟩,⟨(R u53 Z2726 53),(R Z7162 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3778,(R (R Z7851 u46 46) u64 64),Z3778,Z3778⟩⟩,⟨⟨(R u87 Z956 87),(R (R Z5457 u91 91) u112 112),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z2003,(R Z6490 u64 64),Z2003,Z2003⟩,⟨(R u57 Z2956 57),(R Z7366 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4256 u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4606 u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1320,(R (R Z5728 u109 109) u120 120),Z1320,Z1320⟩,⟨Z2210,(R Z6825 u46 46),Z2210,Z2210⟩,⟨Z3353,(R (R Z7479 u16 16) u46 46),Z3353,Z3353⟩⟩,⟨⟨Z436,(R Z4824 u78 78),Z436,Z436⟩,⟨Z1553,(R (R Z5848 u112 112) u120 120),Z1553,Z1553⟩,⟨Z2507,(R Z7036 u64 64),Z2507,Z2507⟩,⟨Z3619,Z7745,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z736 79),Z5338,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u4 Z1834 4),Z6222,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2755 53),(R Z7196 u16 16),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3833⟩,⟨⟨(R u68 Z1006 68),(R (R Z5482 u91 91) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2026,Z6594,Z2026,Z2026⟩,⟨(R u57 Z3015 57),(R Z7400 u16 16),(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4366 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1161 87),Z5541,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u57 Z2097 57),Z6666,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7432 u16 16),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z250 u38 38),(R Z4668 u112 112),(R Z250 u38 38),(R Z250 u38 38)⟩,⟨Z1364,(R Z5767 u109 109),Z1364,Z1364⟩,⟨Z2244,Z6871,Z2244,Z2244⟩,⟨Z3422,Z7576,Z3422,Z3422⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4869 u78 78) u112 112),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u1 Z1663 1),Z5998,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,(R (R Z7081 u16 16) u64 64),Z2634,Z2634⟩,⟨Z3707,(R (R Z7793 u46 46) u64 64),Z3707,Z3707⟩⟩,⟨⟨(R u79 Z756 79),(R Z5392 u109 109),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z6326 u16 16),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R Z2883 u64 64),Z7280,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4418,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1205 u22 22) u23 23),(R Z5565 u109 109),(R (R Z1205 u22 22) u23 23),(R (R Z1205 u22 22) u23 23)⟩,⟨Z2166,(R Z6710 u64 64),Z2166,Z2166⟩,⟨(R Z3209 u118 118),(R (R Z7449 u16 16) u46 46),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4789 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1470,(R Z5797 u112 112),Z1470,Z1470⟩,⟨(R Z2318 u46 46),Z6910,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3498,(R Z7656 u46 46),Z3498,Z3498⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4888 u78 78) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u102 Z1750 102),Z6070,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2691 u60 60),Z7132,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3739,(R Z7831 u64 64),Z3739,Z3739⟩⟩,⟨⟨(R u86 Z897 86),(R Z5421 u91 91),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z6400 u64 64),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u121 Z2940 121),Z7333,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4020 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4564 u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1299,(R Z5713 u120 120),Z1299,Z1299⟩,⟨Z2186,(R Z6781 u16 16),Z2186,Z2186⟩,⟨(R u124 Z3291 124),(R (R Z7467 u16 16) u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4808 u78 78) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1506,(R (R Z5828 u109 109) u120 120),Z1506,Z1506⟩,⟨Z2418,(R Z6981 u64 64),Z2418,Z2418⟩,⟨Z3586,(R Z7708 u46 46),Z3586,Z3586⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5320 u91 91) u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1813,Z6162,Z1813,Z1813⟩,⟨(R u53 Z2731 53),(R Z7168 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3786⟩,⟨⟨(R u4 Z976 4),(R Z5463 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2010,Z6506,Z2010,Z2010⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7384 u46 46),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩,Z4278⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4620,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1328,(R (R Z5734 u112 112) u120 120),Z1328,Z1328⟩,⟨Z2217,(R Z6835 u46 46),Z2217,Z2217⟩,⟨Z3372,(R (R Z7484 u16 16) u46 46),Z3372,Z3372⟩⟩,⟨⟨Z456,(R (R Z4851 u78 78) u109 109),Z456,Z456⟩,⟨Z1566,Z5856,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7052 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3637,Z7760,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z740 79),(R Z5365 u109 109),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u68 Z1848 68),Z6246,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2808 53),(R (R Z7201 u16 16) u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3840⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2030,Z6610,Z2030,Z2030⟩,⟨(R u124 Z3092 124),(R (R Z7407 u16 16) u46 46),(R u124 Z3092 124),(R u124 Z3092 124)⟩,(R Z4316 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4337 u91 91) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1044 u22 22) u23 23),(R (R Z5499 u91 91) u120 120),(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨Z2047,(R Z6628 u64 64),Z2047,Z2047⟩,⟨(R u124 Z3097 124),(R Z7413 u16 16),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4635 u109 109) u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1336,(R Z5743 u120 120),Z1336,Z1336⟩,⟨Z2226,(R Z6844 u46 46),Z2226,Z2226⟩,⟨Z3382,(R Z7511 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z466,(R Z4857 u78 78),Z466,Z466⟩,⟨(R u87 (R u79 Z1599 79) 87),(R Z5871 u120 120),(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2576,(R Z7069 u16 16),Z2576,Z2576⟩,⟨Z3645,Z7770,Z3645,Z3645⟩⟩,⟨⟨(R u79 Z745 79),Z5372,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u68 Z1859 68),(R Z6280 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2843 117),Z7235,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4380,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1172 87),Z5550,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u121 Z2125 121),Z6682,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3180 u64 64),(R Z7438 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u102 (R u86 Z270 86) 102),Z4690,(R u102 (R u86 Z270 86) 102),(R u102 (R u86 Z270 86) 102)⟩,⟨(R u32 Z1405 32),(R Z5773 u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2264,(R Z6879 u46 46),Z2264,Z2264⟩,⟨Z3430,(R Z7596 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u79 Z532 79),(R Z4875 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u65 Z1698 65),(R Z6016 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,(R Z7106 u64 64),Z2658,Z2658⟩,⟨Z3719,Z7806,Z3719,Z3719⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5399 u112 112) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1951 102),(R Z6340 u16 16),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z2918 57),(R Z7292 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4522 u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u57 Z1242 57),(R Z5571 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2174,(R Z6733 u16 16),Z2174,Z2174⟩,⟨(R Z3235 u64 64),(R Z7455 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4794 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1476,Z5806,Z1476,Z1476⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R Z6933 u16 16),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3506,(R Z7674 u46 46),Z3506,Z3506⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4894 u78 78) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1787,(R Z6100 u64 64),Z1787,Z1787⟩,⟨(R u124 Z2706 124),Z7142,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3759,(R (R Z7839 u46 46) u64 64),Z3759,Z3759⟩⟩,⟨⟨Z914,(R Z5426 u91 91),Z914,Z914⟩,⟨Z1982,(R Z6446 u64 64),Z1982,Z1982⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7352 u64 64),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩,(R (R Z4034 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4588,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1310,Z5720,Z1310,Z1310⟩,⟨Z2191,(R Z6787 u16 16),Z2191,Z2191⟩,⟨Z3322,(R Z7472 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z421 65),(R Z4816 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1516 32),(R Z5837 u109 109),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u79 Z2447 79),Z7006,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3595,(R Z7728 u46 46),Z3595,Z3595⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z5330,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1818,Z6182,Z1818,Z1818⟩,⟨(R u117 Z2742 117),Z7182,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3806⟩,⟨⟨(R u4 Z986 4),(R (R Z5473 u91 91) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2016,Z6562,Z2016,Z2016⟩,⟨(R u121 Z2981 121),(R Z7392 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4286 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4344 u91 91) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z1119 86),(R Z5508 u91 91),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u102 Z2060 102),Z6642,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u124 (R Z3101 u123 123) 124),(R (R Z7422 u16 16) u64 64),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4646 u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1340,Z5752,Z1340,Z1340⟩,⟨(R Z2236 u123 123),(R Z6852 u46 46),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3390,(R Z7527 u46 46),Z3390,Z3390⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4861 u78 78) u112 112),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 Z1617 32),Z5962,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2602,(R Z7073 u16 16),Z2602,Z2602⟩,⟨Z3682,(R Z7783 u46 46),Z3682,Z3682⟩⟩,⟨⟨(R u79 Z749 79),Z5380,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u68 Z1864 68),(R Z6298 u16 16),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7248,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4390 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 (R Z1177 u85 85) 87),(R Z5555 u120 120),(R u87 (R Z1177 u85 85) 87),(R u87 (R Z1177 u85 85) 87)⟩,⟨Z2150,(R Z6694 u46 46),Z2150,Z2150⟩,⟨Z3196,(R Z7442 u16 16),Z3196,Z3196⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R Z4696 u120 120),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u124 Z1436 124),(R (R Z5789 u109 109) u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u124 Z2271 124),(R Z6886 u16 16),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3456,(R Z7631 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1712,Z6030,Z1712,Z1712⟩,⟨(R Z2665 u123 123),Z7118,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3727,(R Z7817 u64 64),Z3727,Z3727⟩⟩,⟨⟨(R Z859 u85 85),(R Z5404 u120 120),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u102 Z1957 102),Z6350,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2927 57),(R Z7302 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z3995 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4536,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1270 121),Z5579,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2178,Z6745,Z2178,Z2178⟩,⟨Z3247,(R (R Z7460 u16 16) u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4799 u78 78) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1497 u85 85),(R (R Z5817 u109 109) u112 112),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2404,(R Z6940 u16 16),Z2404,Z2404⟩,⟨Z3563,(R (R Z7684 u46 46) u64 64),Z3563,Z3563⟩⟩,⟨⟨Z599,(R (R Z4900 u78 78) u120 120),Z599,Z599⟩,⟨Z1793,Z6126,Z1793,Z1793⟩,⟨(R u53 Z2722 53),(R Z7157 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3763,(R Z7847 u64 64),Z3763,Z3763⟩⟩,⟨⟨Z941,(R Z5454 u91 91),Z941,Z941⟩,⟨Z1998,Z6470,Z1998,Z1998⟩,⟨(R u57 Z2953 57),(R Z7358 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4594 u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1316,(R (R Z5725 u109 109) u112 112),Z1316,Z1316⟩,⟨Z2197,(R (R Z6792 u16 16) u64 64),Z2197,Z2197⟩,⟨Z3341,(R Z7476 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z428 65),(R Z4820 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u86 Z1535 86),(R (R Z5843 u112 112) u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z7028,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3614,(R Z7737 u46 46),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z733 79),Z5334,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u4 Z1828 4),Z6210,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),(R Z7192 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3828⟩,⟨⟨(R u68 Z999 68),(R (R Z5477 u91 91) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2023,Z6574,Z2023,Z2023⟩,⟨(R u57 Z3012 57),(R Z7397 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4354 u91 91) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u86 (R Z1126 u85 85) 86) u118 118),Z5536,(R (R u86 (R Z1126 u85 85) 86) u118 118),(R (R u86 (R Z1126 u85 85) 86) u118 118)⟩,⟨(R u57 Z2089 57),Z6654,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7428 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4660 u112 112) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1355,(R (R Z5761 u109 109) u112 112),Z1355,Z1355⟩,⟨(R Z2241 u123 123),(R Z6865 u46 46),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3417,(R Z7565 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z493,(R Z4866 u78 78),Z493,Z493⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5978,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2613,(R (R Z7078 u16 16) u46 46),Z2613,Z2613⟩,⟨Z3689,Z7788,Z3689,Z3689⟩⟩,⟨⟨(R u79 Z753 79),Z5388,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u53 Z1887 53),(R Z6314 u16 16),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2878,Z7262,Z2878,Z2878⟩,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4406 u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1182,(R Z5560 u109 109),Z1182,Z1182⟩,⟨(R Z2161 u46 46),(R Z6705 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3205 u118 118),(R Z7446 u16 16),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R (R Z4784 u78 78) u91 91),(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨Z1455,(R Z5794 u109 109),Z1455,Z1455⟩,⟨(R u124 Z2284 124),(R Z6900 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3491,Z7643,Z3491,Z3491⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4884 u78 78) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u102 Z1743 102),Z6054,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2672,(R Z7127 u64 64),Z2672,Z2672⟩,⟨Z3735,Z7824,Z3735,Z3735⟩⟩,⟨⟨(R Z890 u22 22),(R Z5414 u120 120),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u102 Z1965 102),Z6370,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u121 Z2933 121),(R (R Z7306 u16 16) u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4012 u78 78)⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4548,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R Z1282 u91 91),Z5586,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2183,(R Z6764 u16 16),Z2183,Z2183⟩,⟨(R Z3260 u123 123),(R (R Z7464 u16 16) u46 46),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1501 32),(R (R Z5822 u109 109) u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2412,Z6956,Z2412,Z2412⟩,⟨Z3574,(R Z7693 u46 46),Z3574,Z3574⟩⟩,⟨⟨(R Z621 u15 15),(R Z5317 u91 91),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1802,Z6142,Z1802,Z1802⟩,⟨(R u53 Z2727 53),(R Z7163 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3780,(R Z7852 u64 64),Z3780,Z3780⟩⟩,⟨⟨(R Z967 u91 91),(R Z5458 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2007,(R Z6492 u64 64),Z2007,Z2007⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7369 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩,Z4258⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4608 u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1322,(R Z5730 u109 109),Z1322,Z1322⟩,⟨Z2212,(R Z6828 u64 64),Z2212,Z2212⟩,⟨Z3355,(R Z7480 u16 16),Z3355,Z3355⟩⟩,⟨⟨Z440,(R Z4825 u78 78),Z440,Z440⟩,⟨(R u32 Z1554 32),(R (R Z5849 u112 112) u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7038 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3620,(R Z7747 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z737 79),Z5339,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u4 Z1836 4),Z6226,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2758 53),(R Z7197 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3835⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2027,(R Z6600 u64 64),Z2027,Z2027⟩,⟨(R u124 Z3089 124),(R Z7401 u16 16),(R u124 Z3089 124),(R u124 Z3089 124)⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4368 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1162 87),(R Z5543 u109 109),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u121 Z2112 121),(R Z6670 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7433 u16 16) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z251 u22 22) u38 38),(R Z4672 u112 112),(R (R Z251 u22 22) u38 38),(R (R Z251 u22 22) u38 38)⟩,⟨Z1394,(R Z5768 u112 112),Z1394,Z1394⟩,⟨Z2247,(R Z6873 u64 64),Z2247,Z2247⟩,⟨Z3424,(R Z7577 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z517,(R Z4870 u78 78),Z517,Z517⟩,⟨(R u1 Z1666 1),Z6002,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2635,Z7084,Z2635,Z2635⟩,⟨Z3710,Z7794,Z3710,Z3710⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5393 u109 109) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6330 u16 16),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R Z2884 u64 64),(R Z7282 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4420,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 (R u86 Z1209 86) 87),(R Z5566 u112 112),(R u87 (R u86 Z1209 86) 87),(R u87 (R u86 Z1209 86) 87)⟩,⟨Z2167,(R Z6712 u64 64),Z2167,Z2167⟩,⟨Z3211,(R Z7450 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z341 4),(R Z4790 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1471,(R (R Z5798 u112 112) u120 120),Z1471,Z1471⟩,⟨(R Z2319 u46 46),Z6911,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3500,Z7657,Z3500,Z3500⟩⟩,⟨⟨(R u68 Z581 68),(R Z4889 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u102 Z1755 102),Z6074,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2692 u60 60),(R Z7133 u46 46),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3741,(R Z7832 u64 64),Z3741,Z3741⟩⟩,⟨⟨Z899,(R Z5422 u91 91),Z899,Z899⟩,⟨(R (R u102 Z1974 102) u118 118),Z6406,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u121 Z2941 121),(R Z7339 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4566,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1300,Z5716,Z1300,Z1300⟩,⟨Z2187,(R Z6782 u16 16),Z2187,Z2187⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7468 u16 16),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1507,(R Z5830 u109 109),Z1507,Z1507⟩,⟨(R Z2426 u15 15),Z6989,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3589,(R Z7719 u46 46),Z3589,Z3589⟩⟩,⟨⟨Z657,(R Z5322 u91 91),Z657,Z657⟩,⟨Z1814,(R Z6168 u64 64),Z1814,Z1814⟩,⟨(R u53 Z2732 53),(R (R Z7169 u46 46) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3787⟩,⟨⟨(R u4 Z978 4),(R (R Z5465 u91 91) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2011,Z6526,Z2011,Z2011⟩,⟨(R u121 Z2977 121),Z7385,(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4281 u109 109)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4622 u109 109) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1329,(R Z5736 u112 112),Z1329,Z1329⟩,⟨Z2219,Z6836,Z2219,Z2219⟩,⟨Z3373,(R (R (R Z7485 u16 16) u46 46) u64 64),Z3373,Z3373⟩⟩,⟨⟨Z459,(R (R Z4852 u78 78) u112 112),Z459,Z459⟩,⟨(R (R Z1579 u15 15) u23 23),(R Z5859 u120 120),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7053 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3639,(R Z7762 u64 64),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z741 79),(R Z5366 u112 112),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u68 Z1851 68),Z6262,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2809 53),Z7218,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3841⟩,⟨⟨(R u68 Z1015 68),(R (R Z5492 u91 91) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2035,(R Z6614 u46 46),Z2035,Z2035⟩,⟨(R u124 Z3093 124),(R Z7408 u16 16),(R u124 Z3093 124),(R u124 Z3093 124)⟩,(R Z4326 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4338 u91 91) u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1113 86),(R Z5502 u91 91),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2050,Z6630,Z2050,Z2050⟩,⟨(R u124 Z3098 124),(R (R Z7419 u16 16) u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4636 u109 109) u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1337,Z5746,Z1337,Z1337⟩,⟨Z2228,Z6845,Z2228,Z2228⟩,⟨Z3384,Z7513,Z3384,Z3384⟩⟩,⟨⟨Z476,(R Z4858 u78 78),Z476,Z476⟩,⟨(R u32 Z1607 32),(R Z5895 u16 16),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2581,(R Z7070 u16 16),Z2581,Z2581⟩,⟨Z3647,(R Z7778 u46 46),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z746 79),(R Z5374 u109 109),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u68 Z1860 68),Z6282,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2844 117),(R Z7237 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4382,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1174 87),(R Z5551 u109 109),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R Z2131 u109 109),(R Z6688 u64 64),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7439 u16 16),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z281,Z4692,Z281,Z281⟩,⟨(R u32 Z1406 32),(R Z5779 u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2266 u60 60),(R (R Z6880 u46 46) u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3445,Z7602,Z3445,Z3445⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4876 u78 78) u109 109) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u65 Z1700 65),Z6018,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2660 u123 123),Z7108,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3722,(R Z7807 u64 64),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z840 65),(R Z5401 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1952 102),(R Z6342 u16 16),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u57 Z2920 57),(R Z7295 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z3990 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4524 u109 109),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1248 57),(R Z5573 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2175,Z6734,Z2175,Z2175⟩,⟨Z3237,(R Z7456 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4795 u78 78) u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1479,(R Z5812 u120 120),Z1479,Z1479⟩,⟨Z2401,(R Z6934 u16 16),Z2401,Z2401⟩,⟨Z3517,(R Z7677 u64 64),Z3517,Z3517⟩⟩,⟨⟨(R u68 Z590 68),(R Z4896 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1788,(R Z6110 u16 16),Z1788,Z1788⟩,⟨(R u124 Z2707 124),(R Z7144 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3760,(R Z7841 u64 64),Z3760,Z3760⟩⟩,⟨⟨Z917,(R (R Z5427 u91 91) u120 120),Z917,Z917⟩,⟨Z1984,Z6450,Z1984,Z1984⟩,⟨Z2946,Z7353,Z2946,Z2946⟩,(R (R Z4036 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4589 u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1311,(R Z5721 u120 120),Z1311,Z1311⟩,⟨Z2193,(R (R Z6789 u16 16) u46 46),Z2193,Z2193⟩,⟨Z3331,(R (R Z7473 u16 16) u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z422 65),(R Z4817 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1519,(R (R Z5839 u112 112) u120 120),Z1519,Z1519⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z7018 u46 46),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3596,(R (R Z7729 u46 46) u64 64),Z3596,Z3596⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z5331,(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u4 Z1822 4),Z6186,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2743 117),(R Z7184 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3823⟩,⟨⟨(R u4 Z987 4),(R (R Z5474 u91 91) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2018,(R Z6566 u64 64),Z2018,Z2018⟩,⟨(R u121 Z2982 121),(R Z7393 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4346 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u86 (R Z1123 u85 85) 86),Z5532,(R u86 (R Z1123 u85 85) 86),(R u86 (R Z1123 u85 85) 86)⟩,⟨(R (R Z2081 u112 112) u120 120),Z6646,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R Z7423 u16 16),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4647 u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1346,(R Z5753 u109 109),Z1346,Z1346⟩,⟨(R Z2238 u123 123),(R Z6855 u64 64),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3412,(R Z7530 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z490,(R Z4862 u78 78),Z490,Z490⟩,⟨(R (R u32 Z1628 32) u64 64),Z5966,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2607 u118 118),(R Z7074 u16 16),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3683,Z7784,Z3683,Z3683⟩⟩,⟨⟨(R u79 Z750 79),(R Z5382 u109 109),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1865,(R Z6302 u16 16),Z1865,Z1865⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7253 u46 46),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4392 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 (R Z1178 u85 85) 87),Z5557,(R u87 (R Z1178 u85 85) 87),(R u87 (R Z1178 u85 85) 87)⟩,⟨Z2151,(R (R Z6698 u46 46) u64 64),Z2151,Z2151⟩,⟨Z3197,(R (R Z7443 u16 16) u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),(R Z4714 u120 120),(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5790 u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u124 Z2276 124),Z6892,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3458,Z7640,Z3458,Z3458⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4881 u78 78) u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1734 u38 38),Z6034,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2666,Z7119,Z2666,Z2666⟩,⟨Z3729,Z7820,Z3729,Z3729⟩⟩,⟨⟨Z864,Z5407,Z864,Z864⟩,⟨(R u102 Z1959 102),Z6354,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u57 Z2928 57),(R (R Z7303 u16 16) u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4538 u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1271 121),Z5580,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2180,(R Z6747 u64 64),Z2180,Z2180⟩,⟨Z3257,(R Z7461 u16 16),Z3257,Z3257⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4802 u78 78) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1498 u85 85),(R (R Z5818 u109 109) u112 112),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2406,(R (R Z6942 u16 16) u46 46),Z2406,Z2406⟩,⟨Z3564,(R Z7686 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z605,(R Z4903 u78 78),Z605,Z605⟩,⟨Z1796,Z6129,Z1796,Z1796⟩,⟨(R u53 Z2724 53),(R Z7159 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3775,(R Z7849 u46 46),Z3775,Z3775⟩⟩,⟨⟨(R Z942 u23 23),(R Z5455 u91 91),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2001,Z6474,Z2001,Z2001⟩,⟨(R u57 Z2954 57),Z7359,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4596 u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1317,(R Z5726 u109 109),Z1317,Z1317⟩,⟨Z2198,Z6803,Z2198,Z2198⟩,⟨Z3351,(R Z7477 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z430 65),(R Z4821 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u86 Z1544 86),(R Z5845 u112 112),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z7033 u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3615,Z7738,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z734 79),Z5335,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u4 Z1831 4),Z6214,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R u117 (R Z2752 u85 85) 117) u118 118),(R Z7193 u16 16),(R (R u117 (R Z2752 u85 85) 117) u118 118),(R (R u117 (R Z2752 u85 85) 117) u118 118)⟩,Z3829⟩,⟨⟨(R u68 Z1002 68),(R Z5480 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2024,Z6578,Z2024,Z2024⟩,⟨(R u57 Z3013 57),(R Z7398 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4356 u91 91) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u86 (R Z1127 u85 85) 86) u118 118),Z5537,(R (R u86 (R Z1127 u85 85) 86) u118 118),(R (R u86 (R Z1127 u85 85) 86) u118 118)⟩,⟨(R u57 Z2091 57),(R Z6658 u46 46),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7430 u16 16) u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z225 u85 85),(R Z4665 u112 112),(R Z225 u85 85),(R Z225 u85 85)⟩,⟨Z1358,(R (R Z5764 u109 109) u120 120),Z1358,Z1358⟩,⟨Z2242,(R Z6868 u64 64),Z2242,Z2242⟩,⟨Z3418,(R Z7566 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z503,(R Z4867 u78 78),Z503,Z503⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z5982,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2622,(R Z7079 u16 16),Z2622,Z2622⟩,⟨Z3690,(R Z7790 u64 64),Z3690,Z3690⟩⟩,⟨⟨(R u79 Z754 79),Z5389,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u53 Z1888 53),(R Z6318 u16 16),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2880 u64 64),Z7263,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4408 u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u32 Z1200 32),(R Z5561 u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2163,(R Z6708 u64 64),Z2163,Z2163⟩,⟨(R Z3206 u118 118),(R Z7447 u16 16),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z334,(R Z4785 u78 78),Z334,Z334⟩,⟨Z1464,(R Z5795 u109 109),Z1464,Z1464⟩,⟨(R Z2290 u112 112),(R Z6902 u16 16),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3495,(R Z7648 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u102 Z1744 102),Z6058,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2678,Z7128,Z2678,Z2678⟩,⟨Z3737,(R Z7827 u46 46),Z3737,Z3737⟩⟩,⟨⟨(R u86 Z891 86),Z5417,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u102 Z1968 102),(R Z6386 u46 46),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2934 121),(R Z7316 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4014 u78 78)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4552,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1288,(R Z5709 u109 109),Z1288,Z1288⟩,⟨Z2184,(R Z6775 u46 46),Z2184,Z2184⟩,⟨Z3261,(R Z7465 u16 16),Z3261,Z3261⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1503 32),(R (R Z5824 u109 109) u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2413,Z6964,Z2413,Z2413⟩,⟨Z3575,(R Z7696 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z637 79),(R Z5318 u91 91),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1805,(R Z6154 u46 46),Z1805,Z1805⟩,⟨(R u53 Z2728 53),(R Z7166 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3782⟩,⟨⟨Z970,(R (R Z5460 u91 91) u120 120),Z970,Z970⟩,⟨Z2008,Z6494,Z2008,Z2008⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7373 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩,Z4270⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4614,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1325,(R Z5731 u109 109),Z1325,Z1325⟩,⟨Z2215,Z6829,Z2215,Z2215⟩,⟨Z3357,(R (R Z7482 u16 16) u64 64),Z3357,Z3357⟩⟩,⟨⟨Z446,(R Z4849 u78 78),Z446,Z446⟩,⟨(R u32 Z1557 32),(R Z5852 u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7043,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3633,(R Z7753 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z738 79),Z5363,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u4 Z1837 4),(R Z6232 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2806,(R (R Z7198 u16 16) u46 46),Z2806,Z2806⟩,Z3837⟩,⟨⟨(R u68 Z1010 68),(R (R Z5487 u91 91) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2028,Z6602,Z2028,Z2028⟩,⟨(R u124 Z3090 124),(R Z7402 u16 16),(R u124 Z3090 124),(R u124 Z3090 124)⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4377,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1163 87),(R Z5544 u112 112),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u121 Z2117 121),(R Z6672 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7434 u16 16),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z253 u22 22) u38 38),Z4676,(R (R Z253 u22 22) u38 38),(R (R Z253 u22 22) u38 38)⟩,⟨(R u32 Z1395 32),(R Z5769 u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2249,(R Z6874 u46 46),Z2249,Z2249⟩,⟨Z3425,Z7578,Z3425,Z3425⟩⟩,⟨⟨(R Z518 u15 15),(R Z4871 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u65 Z1689 65),Z6006,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,Z7086,Z2639,Z2639⟩,⟨Z3713,(R Z7795 u64 64),Z3713,Z3713⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5395 u109 109),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R (R Z6334 u16 16) u46 46),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R Z2885 u64 64),(R Z7287 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4514,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 (R u86 Z1211 86) 87),(R Z5567 u112 112),(R u87 (R u86 Z1211 86) 87),(R u87 (R u86 Z1211 86) 87)⟩,⟨Z2169,(R Z6716 u16 16),Z2169,Z2169⟩,⟨(R Z3232 u64 64),(R Z7451 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4791 u78 78) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1472,(R Z5800 u112 112),Z1472,Z1472⟩,⟨(R Z2320 u46 46),Z6914,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3501,(R Z7659 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4890 u78 78) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1762,Z6078,Z1762,Z1762⟩,⟨(R u124 Z2694 124),Z7134,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3756,Z7834,Z3756,Z3756⟩⟩,⟨⟨(R u86 Z901 86),(R (R Z5423 u91 91) u109 109),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6418,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2942 121),(R Z7342 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4574 u120 120),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1302,(R Z5717 u109 109),Z1302,Z1302⟩,⟨Z2188,(R Z6783 u16 16),Z2188,Z2188⟩,⟨Z3317,(R Z7469 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4811 u78 78) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1510,(R Z5831 u109 109),Z1510,Z1510⟩,⟨Z2444,Z6992,Z2444,Z2444⟩,⟨Z3591,Z7720,Z3591,Z3591⟩⟩,⟨⟨Z658,(R (R Z5323 u91 91) u120 120),Z658,Z658⟩,⟨Z1815,Z6170,Z1815,Z1815⟩,⟨(R u53 Z2734 53),(R Z7171 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3789⟩,⟨⟨(R u4 Z980 4),(R (R Z5466 u91 91) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2012,Z6538,Z2012,Z2012⟩,⟨(R u121 Z2978 121),(R Z7387 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R Z4282 u109 109)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4624 u109 109) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1330,(R Z5737 u112 112),Z1330,Z1330⟩,⟨Z2220,Z6839,Z2220,Z2220⟩,⟨Z3375,(R Z7486 u16 16),Z3375,Z3375⟩⟩,⟨⟨Z461,(R Z4853 u78 78),Z461,Z461⟩,⟨(R u87 (R u79 Z1593 79) 87),(R Z5864 u120 120),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7064 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3641,(R (R Z7765 u46 46) u64 64),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z742 79),Z5368,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u68 Z1853 68),Z6266,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2817 53),Z7220,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3854⟩,⟨⟨(R u68 Z1016 68),(R (R Z5493 u91 91) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2038,Z6618,Z2038,Z2038⟩,⟨(R u124 Z3094 124),(R Z7409 u16 16),(R u124 Z3094 124),(R u124 Z3094 124)⟩,(R Z4328 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4339 u91 91) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u86 Z1114 86),(R (R Z5504 u91 91) u120 120),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2052 u38 38),Z6634,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u124 (R Z3099 u123 123) 124),(R Z7420 u16 16),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨(R u1 Z187 1),(R Z4642 u109 109),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1338,(R Z5748 u120 120),Z1338,Z1338⟩,⟨Z2230,(R Z6847 u64 64),Z2230,Z2230⟩,⟨Z3385,Z7514,Z3385,Z3385⟩⟩,⟨⟨Z482,(R Z4859 u78 78),Z482,Z482⟩,⟨(R u32 Z1608 32),Z5954,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2582,(R Z7071 u16 16),Z2582,Z2582⟩,⟨Z3649,Z7779,Z3649,Z3649⟩⟩,⟨⟨(R u79 Z747 79),(R Z5375 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u68 Z1862 68),Z6286,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7238,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4384,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1175 87),(R Z5552 u112 112),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2136,(R Z6690 u46 46),Z2136,Z2136⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7440 u16 16) u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z4693 u120 120),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R Z1418 u60 60),(R Z5784 u120 120),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2267 u60 60),(R Z6882 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3446,Z7615,Z3446,Z3446⟩⟩,⟨⟨Z546,(R (R Z4877 u78 78) u109 109),Z546,Z546⟩,⟨(R u65 Z1703 65),Z6022,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u123 123),(R Z7114 u46 46),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3725,Z7810,Z3725,Z3725⟩⟩,⟨⟨(R u65 Z845 65),(R Z5402 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1954 102),(R (R Z6346 u16 16) u64 64),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z2921 57),(R Z7297 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z3992 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4528 u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1250 57),Z5575,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2176,Z6739,Z2176,Z2176⟩,⟨Z3245,(R (R Z7457 u16 16) u46 46),Z3245,Z3245⟩⟩,⟨⟨(R u68 Z366 68),(R Z4797 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1495 u85 85),(R Z5813 u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2402,(R Z6935 u16 16),Z2402,Z2402⟩,⟨Z3545,(R Z7681 u64 64),Z3545,Z3545⟩⟩,⟨⟨(R u68 Z592 68),(R Z4897 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1789,Z6114,Z1789,Z1789⟩,⟨(R Z2715 u120 120),(R Z7148 u46 46),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3761,(R Z7842 u64 64),Z3761,Z3761⟩⟩,⟨⟨(R Z938 u23 23),(R Z5429 u91 91),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1986,Z6462,Z1986,Z1986⟩,⟨(R u57 Z2951 57),Z7356,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4590 u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1314,Z5723,Z1314,Z1314⟩,⟨Z2194,(R Z6790 u16 16),Z2194,Z2194⟩,⟨Z3337,(R Z7474 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4818 u78 78) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u86 Z1531 86),(R Z5841 u112 112),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2459,(R Z7021 u64 64),Z2459,Z2459⟩,⟨Z3610,Z7730,Z3610,Z3610⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z5332 u109 109),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u4 Z1825 4),Z6202,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2744 117),(R Z7188 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3826⟩,⟨⟨(R u4 Z989 4),(R Z5475 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2020,(R Z6568 u64 64),Z2020,Z2020⟩,⟨(R u57 Z3010 57),(R (R Z7394 u46 46) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4350 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u86 (R Z1124 u85 85) 86) u118 118),(R Z5534 u109 109),(R (R u86 (R Z1124 u85 85) 86) u118 118),(R (R u86 (R Z1124 u85 85) 86) u118 118)⟩,⟨Z2083,(R Z6650 u64 64),Z2083,Z2083⟩,⟨(R u124 (R Z3103 u123 123) 124),(R Z7424 u16 16),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4648 u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1347,(R Z5754 u112 112),Z1347,Z1347⟩,⟨(R Z2239 u123 123),(R Z6859 u46 46),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3413,Z7536,Z3413,Z3413⟩⟩,⟨⟨(R Z491 u78 78),(R Z4863 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5970 u16 16),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R Z2608 u118 118),(R Z7076 u16 16),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3684,Z7785,Z3684,Z3684⟩⟩,⟨⟨(R u79 Z751 79),(R Z5383 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R Z6306 u16 16),Z1871,Z1871⟩,⟨Z2866,(R Z7256 u64 64),Z2866,Z2866⟩,Z3878⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4396 u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 (R Z1179 u85 85) 87),Z5558,(R u87 (R Z1179 u85 85) 87),(R u87 (R Z1179 u85 85) 87)⟩,⟨(R Z2157 u46 46),(R (R Z6700 u46 46) u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3200,(R Z7444 u16 16),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z316 79),(R Z4720 u120 120),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1447,(R Z5791 u109 109),Z1447,Z1447⟩,⟨(R u124 Z2278 124),(R Z6897 u46 46),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3488,Z7641,Z3488,Z3488⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4882 u78 78) u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1735 u38 38),Z6038,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2667,Z7120,Z2667,Z2667⟩,⟨Z3732,(R Z7822 u64 64),Z3732,Z3732⟩⟩,⟨⟨(R Z885 u22 22),(R Z5408 u120 120),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u102 Z1961 102),Z6358,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u57 Z2929 57),(R Z7304 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4006 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4540 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1279 121),(R Z5582 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2181,Z6754,Z2181,Z2181⟩,⟨(R Z3258 u123 123),(R Z7462 u16 16),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4803 u78 78) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1499 u85 85),(R (R (R Z5819 u109 109) u112 112) u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2407,(R Z6943 u16 16),Z2407,Z2407⟩,⟨Z3566,(R Z7687 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z606,(R Z5313 u91 91),Z606,Z606⟩,⟨Z1797,Z6130,Z1797,Z1797⟩,⟨(R u53 Z2725 53),Z7160,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3776,(R (R Z7850 u46 46) u64 64),Z3776,Z3776⟩⟩,⟨⟨(R u87 Z950 87),(R (R Z5456 u91 91) u109 109),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2002,Z6482,Z2002,Z2002⟩,⟨(R u57 Z2955 57),(R Z7361 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4602,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1319,(R Z5727 u109 109),Z1319,Z1319⟩,⟨Z2207,Z6819,Z2207,Z2207⟩,⟨Z3352,(R (R Z7478 u16 16) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4822 u78 78) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5846 u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z7035 u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3617,(R Z7740 u64 64),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z735 79),(R Z5336 u120 120),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u4 Z1833 4),(R Z6218 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2754 53),(R Z7195 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3830⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2025,(R Z6588 u46 46),Z2025,Z2025⟩,⟨(R u57 Z3014 57),(R Z7399 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R Z4298 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4362 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1160 87),(R Z5538 u120 120),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u57 Z2095 57),Z6662,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7431 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z228,(R Z4666 u112 112),Z228,Z228⟩,⟨Z1363,(R Z5766 u109 109),Z1363,Z1363⟩,⟨Z2243,(R Z6870 u46 46),Z2243,Z2243⟩,⟨Z3420,Z7567,Z3420,Z3420⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4868 u78 78) u109 109),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1659,Z5986,Z1659,Z1659⟩,⟨Z2623,(R Z7080 u16 16),Z2623,Z2623⟩,⟨Z3691,(R Z7791 u46 46),Z3691,Z3691⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5390 u109 109) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u53 Z1891 53),(R Z6322 u16 16),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2881 u64 64),Z7275,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4414,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u32 Z1202 32),(R (R Z5562 u109 109) u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2164,(R Z6709 u64 64),Z2164,Z2164⟩,⟨Z3207,(R Z7448 u16 16),Z3207,Z3207⟩⟩,⟨⟨(R u4 Z335 4),(R Z4788 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1469,(R Z5796 u112 112),Z1469,Z1469⟩,⟨(R Z2316 u46 46),Z6905,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3496,(R Z7651 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4887 u78 78) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u102 Z1749 102),Z6066,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2679,Z7131,Z2679,Z2679⟩,⟨Z3738,(R (R Z7829 u46 46) u64 64),Z3738,Z3738⟩⟩,⟨⟨(R u86 Z895 86),(R Z5420 u91 91),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z6398 u64 64),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u121 Z2939 121),(R Z7328 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4562 u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1294,(R Z5710 u112 112),Z1294,Z1294⟩,⟨Z2185,(R Z6780 u16 16),Z2185,Z2185⟩,⟨(R Z3263 u123 123),(R Z7466 u16 16),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z387,(R (R Z4807 u78 78) u91 91),Z387,Z387⟩,⟨(R u32 Z1504 32),(R Z5827 u109 109),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2415,Z6976,Z2415,Z2415⟩,⟨Z3585,Z7702,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z5319 u91 91) u109 109),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1808,Z6158,Z1808,Z1808⟩,⟨(R u53 Z2729 53),(R Z7167 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3784⟩,⟨⟨(R u4 Z973 4),(R Z5462 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2009,Z6502,Z2009,Z2009⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z7379 u46 46),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩,Z4274⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4618,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1326,(R Z5732 u112 112),Z1326,Z1326⟩,⟨Z2216,Z6831,Z2216,Z2216⟩,⟨Z3359,(R (R Z7483 u16 16) u46 46),Z3359,Z3359⟩⟩,⟨⟨Z453,(R Z4850 u78 78),Z453,Z453⟩,⟨(R u32 Z1560 32),(R Z5853 u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7049 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3635,(R Z7758 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z739 79),Z5364,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u4 Z1838 4),(R Z6234 u16 16),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2807 53),(R Z7199 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3839⟩,⟨⟨(R u68 Z1012 68),(R (R Z5488 u91 91) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2029,Z6606,Z2029,Z2029⟩,⟨(R u124 Z3091 124),(R Z7403 u16 16),(R u124 Z3091 124),(R u124 Z3091 124)⟩,(R Z4314 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4378,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1164 87),Z5546,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u121 Z2119 121),(R Z6674 u46 46),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3158,(R Z7435 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R (R Z254 u22 22) u38 38),(R Z4678 u120 120),(R (R Z254 u22 22) u38 38),(R (R Z254 u22 22) u38 38)⟩,⟨Z1396,(R (R Z5770 u112 112) u120 120),Z1396,Z1396⟩,⟨Z2253,(R Z6877 u64 64),Z2253,Z2253⟩,⟨Z3427,Z7586,Z3427,Z3427⟩⟩,⟨⟨Z523,(R (R Z4872 u78 78) u120 120),Z523,Z523⟩,⟨(R u65 Z1692 65),Z6010,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,Z7087,Z2645,Z2645⟩,⟨Z3715,Z7801,Z3715,Z3715⟩⟩,⟨⟨Z811,(R Z5396 u109 109),Z811,Z811⟩,⟨(R u117 Z1909 117),(R (R Z6336 u16 16) u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2914 57),(R (R Z7289 u46 46) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3886⟩⟩,⟨⟨⟨Z88,Z4518,Z88,Z88⟩,⟨Z1235,(R (R Z5568 u112 112) u120 120),Z1235,Z1235⟩,⟨Z2171,(R Z6727 u46 46),Z2171,Z2171⟩,⟨(R Z3233 u64 64),(R (R Z7452 u16 16) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4792 u78 78) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1473,(R Z5801 u112 112),Z1473,Z1473⟩,⟨Z2321,Z6915,Z2321,Z2321⟩,⟨Z3503,(R Z7666 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R u68 Z586 68),(R Z4892 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1765,Z6090,Z1765,Z1765⟩,⟨(R u124 Z2700 124),(R Z7136 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3757,Z7835,Z3757,Z3757⟩⟩,⟨⟨(R u86 Z903 86),(R (R Z5424 u91 91) u112 112),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R (R u102 Z1976 102) u118 118),Z6426,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u121 Z2943 121),Z7343,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4030 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4582,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1305,(R Z5718 u112 112),Z1305,Z1305⟩,⟨Z2189,(R Z6784 u16 16),Z2189,Z2189⟩,⟨Z3319,(R (R Z7470 u16 16) u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4812 u78 78) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1512 32),(R (R Z5833 u109 109) u120 120),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u79 Z2445 79),(R Z7000 u64 64),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3593,(R Z7723 u46 46),Z3593,Z3593⟩⟩,⟨⟨Z660,(R Z5325 u91 91),Z660,Z660⟩,⟨Z1816,(R Z6174 u16 16),Z1816,Z1816⟩,⟨(R u53 Z2735 53),(R Z7172 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3799⟩,⟨⟨(R u4 Z982 4),(R (R Z5469 u91 91) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2013,(R Z6554 u46 46),Z2013,Z2013⟩,⟨(R u121 Z2979 121),(R Z7388 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4283 u109 109)⟩⟩,⟨⟨⟨Z175,(R (R Z4633 u109 109) u120 120),Z175,Z175⟩,⟨Z1331,(R Z5739 u120 120),Z1331,Z1331⟩,⟨Z2222,Z6842,Z2222,Z2222⟩,⟨Z3376,(R (R Z7487 u16 16) u64 64),Z3376,Z3376⟩⟩,⟨⟨Z462,(R Z4854 u78 78),Z462,Z462⟩,⟨(R u87 Z1594 87),(R Z5865 u120 120),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2560,(R Z7067 u64 64),Z2560,Z2560⟩,⟨Z3642,(R Z7767 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z743 79),(R Z5369 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u68 Z1854 68),Z6270,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2818 53),(R Z7223 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3861⟩,⟨⟨(R u53 Z1041 53),(R Z5497 u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2039,Z6622,Z2039,Z2039⟩,⟨(R u124 Z3095 124),(R (R Z7410 u16 16) u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩,(R Z4330 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33793 ok33793)
