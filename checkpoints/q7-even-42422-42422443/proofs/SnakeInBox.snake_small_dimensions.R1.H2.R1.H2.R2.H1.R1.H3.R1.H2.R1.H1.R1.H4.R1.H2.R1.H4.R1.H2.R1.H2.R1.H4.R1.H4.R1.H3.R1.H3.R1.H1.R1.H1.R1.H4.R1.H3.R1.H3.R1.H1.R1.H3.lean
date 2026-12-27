import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s32877 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391797) (lf 90117) (lf 90117)) (node (lf 7046766629) (lf 117659421818926) (lf 7046766629) (lf 7046766629)) (node (lf 1597507) (lf 5903651734897633214476) (lf 1597507) (lf 1597507)) (node (lf 129757942939812) (lf 1153040262600785952) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 26941189349391) (lf 138553498501216) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893198019) (lf 6936696425724523053070) (lf 13893198019) (lf 13893198019)) (node (lf 1941677) (lf 1153024871048380472) (lf 1941677) (lf 1941677))) (node (node (lf 10134659219) (lf 13691297868) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 9371873825534146887724) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 140747421122580) (lf 48933972254741) (lf 48933972254741)) (lf 8523800631)) (node (node (lf 102264984453258) (lf 112159112134710) (lf 102264984453258) (lf 102264984453258)) (node (lf 855786745484361882) (lf 9298113888429124780108) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272217) (lf 8117360110635189665818) (lf 15101272217) (lf 15101272217)) (lf 3162371))) (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 3959791659) (lf 139650057355316) (lf 3959791659) (lf 3959791659)) (node (lf 112713432342723) (lf 1153011673955860492) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129454243913) (lf 6936768496512700645414) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1155085) (lf 3441009) (lf 1155085) (lf 1155085)) (node (lf 131404458762415) (lf 112155286749214) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114897932) (lf 8117360104038119899150) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114734831) (lf 1153029269363392572) (lf 17114734831) (lf 17114734831))) (node (node (lf 810731505810817156) (lf 15033491552) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447589) (lf 8265060175009817395246) (lf 103916265447589) (lf 103916265447589)) (node (lf 990909030104334484) (lf 720658409120333846) (lf 990909030104334484) (lf 990909030104334484)) (lf 17248887001)) (node (node (lf 2214846489) (lf 1144026464464650316) (lf 2214846489) (lf 2214846489)) (node (lf 103916332548268) (lf 9372026969911710318676) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101305045) (lf 6789149504627947126816) (lf 15101305045) (lf 15101305045)) (lf 3195149))) (node (node (node (lf 122887) (lf 3342663) (lf 122887) (lf 122887)) (node (lf 33538124898317) (lf 126456320278586) (lf 33538124898317) (lf 33538124898317)) (node (lf 127007486173379) (lf 1153029266142167052) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175145129) (lf 6936804530807277813808) (lf 16175145129) (lf 16175145129))) (node (node (lf 81604190059559036492267526) (lf 3441021) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3288719401) (lf 1080977167783411742) (lf 3288719401) (lf 3288719401)) (node (lf 12322920480632667160590) (lf 8117540248023215046670) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13577312604388730732592) (lf 1153042463637340222) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117657945956486) (lf 3624124421) (lf 117657945956486) (lf 117657945956486)) (node (lf 93696104730989123407855638) (lf 8855364995867386429492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 6936804516513626652694) (lf 119311441649815) (lf 119311441649815)) (lf 14020088513050675216444)) (node (node (lf 11476967587) (lf 11677319198) (lf 11476967587) (lf 11476967587)) (node (lf 8523341855) (lf 846767996055027750) (lf 8523341855) (lf 8523341855)) (node (lf 2089175) (lf 828750297735561248) (lf 2089175) (lf 2089175)) (lf 3227927))) (node (node (node (lf 79791760605869320014184452) (lf 3424597) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390243469) (lf 131955220676686) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047094345) (lf 6936651389728249266190) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 882802289357127728) (lf 1958059) (lf 1958059))) (node (node (lf 3288473613) (lf 11543814188) (lf 3288473613) (lf 3288473613)) (node (lf 8855234388183685070992) (lf 7527055302971760164908) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 101553901350691461164236816) (lf 8560009907512451268628) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974931) (lf 990910671452045392) (lf 974931) (lf 974931))) (node (node (lf 12416393367) (lf 810743599498428462) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665770) (lf 1144052852273938486) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287332425) (lf 140747555340310) (lf 53332287332425) (lf 53332287332425)) (lf 17249067255)) (node (node (lf 1368103) (lf 102266124582956) (lf 1368103) (lf 1368103)) (node (lf 17047216302) (lf 140750105829436) (lf 17047216302) (lf 17047216302)) (node (lf 15101304993) (lf 8560145022098342395936) (lf 15101304993) (lf 15101304993)) (lf 3195173)))) (node (node (node (node (lf 286731) (lf 3408183) (lf 286731) (lf 286731)) (node (lf 11342766245) (lf 138550143057966) (lf 11342766245) (lf 11342766245)) (node (lf 13624713411) (lf 6936696424625011425292) (lf 13624713411) (lf 13624713411)) (node (lf 65427989127239) (lf 6789194542823244169252) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 5033271307) (lf 3539303) (lf 5033271307) (lf 5033271307)) (node (lf 25841409253391) (lf 139653412798566) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663115) (lf 7969714093854136991758) (lf 1663115) (lf 1663115)) (node (lf 1957999) (lf 882806687403638840) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 13825064967) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286613) (lf 8855446056262632734764) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974726248130400632852) (lf 6789095455934860443670) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2089207)) (node (node (lf 18144022421519) (lf 123154228576310) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389107771) (lf 9371954907919625748556) (lf 8389107771) (lf 8389107771)) (node (lf 1810587) (lf 1153024869035114522) (lf 1810587) (lf 1810587)) (lf 3293443))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 14227767350) (lf 11745468587) (lf 11745468587)) (node (lf 14295834821) (lf 1153018271025725452) (lf 14295834821) (lf 14295834821)) (node (lf 13282160193960348811304) (lf 6936804525309719674918) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 81000834017446539126980612) (lf 3539313) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 123151745204254) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097464516) (lf 7010609502809062080526) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911055) (lf 140750105477180) (lf 16040911055) (lf 16040911055))) (node (node (lf 954862087250813060) (lf 16107044869) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 846777897163571364) (lf 8265069182209072152622) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 48934106488855) (lf 1153009475603660822) (lf 48934106488855) (lf 48934106488855)) (lf 140753999036632)) (node (node (lf 6509830169) (lf 1080980467727859796) (lf 6509830169) (lf 6509830169)) (node (lf 1135011022429913260) (lf 9372081019704308629600) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16980353237) (lf 6789194540624220913696) (lf 16980353237) (lf 16980353237)) (lf 3162383))) (node (node (node (lf 1171591) (lf 3490125) (lf 1171591) (lf 1171591)) (node (lf 33538124849165) (lf 113263388508236) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486466154191170060422) (lf 1153040261258608652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 7969822198936891752496) (lf 893003) (lf 893003))) (node (node (lf 113811198713999) (lf 3359103) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703081) (lf 1080980466318344222) (lf 7583703081) (lf 7583703081)) (node (lf 16040714383) (lf 5903633724897170210836) (lf 16040714383) (lf 16040714383)) (node (lf 141303419314353) (lf 1044942872669454404) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2214797335) (lf 138547391594526) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 1135009369000722486) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 7010609507207108591638) (lf 118211661586583) (lf 118211661586583)) (lf 141304224522429)) (node (node (lf 801734203301724323) (lf 13690830878) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 34638576082975) (lf 96765278289968) (lf 34638576082975) (lf 34638576082975)) (node (lf 1843297) (lf 1153022670414479392) (lf 1843297) (lf 1843297)) (lf 3195163))) (node (node (node (lf 1646727) (lf 3211609) (lf 1646727) (lf 1646727)) (node (lf 130304007577741) (lf 123159530176596) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012103) (lf 7969669057857863204878) (lf 15638012103) (lf 15638012103)) (node (lf 8389533805) (lf 1153030368069730352) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436219409) (lf 11677319175) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 8264952087519248678956) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 6936768486617095995412) (lf 1745107) (lf 1745107)) (node (lf 679987) (lf 140753058463824) (lf 679987) (lf 679987))) (node (node (lf 14563877013) (lf 954858787440328750) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559987) (lf 8265069188806141919290) (lf 105016045559987) (lf 105016045559987)) (node (lf 12691792317210438467608) (lf 6493974574551758274586) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 17114783935)) (node (node (lf 783718705347707014) (lf 117659287601196) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4228358177) (lf 7010402336126691033100) (lf 4228358177) (lf 4228358177)) (node (lf 123709890961569) (lf 8560172043696106668064) (lf 123709890961569) (lf 123709890961569)) (lf 3162407)))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 112162266251316) (lf 11879653541) (lf 11879653541)) (node (lf 945866985711370435) (lf 720652911562194956) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 108203214782563297027211302) (lf 1153018272636338212) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403029131) (lf 3309929) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 918828887084204062) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388872717) (lf 6936723447322287325198) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210991) (lf 7305766440476973973564) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161240211) (lf 14227767303) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 7527082325669036064814) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307530389) (lf 693636811356061718) (lf 119311307530389) (lf 119311307530389)) (lf 17114783959)) (node (node (lf 34636696870935) (lf 138547391594550) (lf 34636696870935) (lf 34636696870935)) (node (lf 4094074925) (lf 8486511193479468286030) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 1153030366593335322) (lf 1663131) (lf 1663131)) (lf 3383707))) (node (node (node (lf 172037) (lf 3227973) (lf 172037) (lf 172037)) (node (lf 11745452195) (lf 16107044918) (lf 11745452195) (lf 11745452195)) (node (lf 47834058006599) (lf 828739302619283468) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257833) (lf 7010609516003201613862) (lf 15638257833) (lf 15638257833))) (node (node (lf 774698310208405636) (lf 3539315) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781442908838841073806) (lf 1008908577555300382) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 7969849201842958352398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040714415) (lf 1153049060572987452) (lf 16040714415) (lf 16040714415))) (node (node (lf 47830836371475) (lf 16912523388) (lf 47830836371475) (lf 47830836371475)) (node (lf 846777897163456660) (lf 8855446057362144362542) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 103367511405016791359471638) (lf 747680006884605974) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 140753059381432)) (node (node (lf 15033704600) (lf 1144037459580928096) (lf 15033704600) (lf 15033704600)) (node (lf 4228341807) (lf 78071970005006) (lf 4228341807) (lf 4228341807)) (node (lf 139103053717709) (lf 7305703374689027883040) (lf 139103053717709) (lf 139103053717709)) (lf 3178773))) (node (node (node (lf 204807) (lf 3457359) (lf 204807) (lf 204807)) (node (lf 90673421238059478307651596) (lf 126457528238156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 4899528773) (lf 7010429358823966933006) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 7305757426680649449520) (lf 909355) (lf 909355))) (node (node (lf 927837190414786694) (lf 3473791) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 97318524526737) (lf 1035951066443415582) (lf 97318524526737) (lf 97318524526737)) (node (lf 44535523155985) (lf 7969669061156398088212) (lf 44535523155985) (lf 44535523155985)) (node (lf 1153054011731837104) (lf 972886377069412422) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 3825410069) (lf 94566925910060) (lf 3825410069) (lf 3825410069)) (node (lf 3825655833) (lf 1008919572671742006) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 1153024868766679062) (lf 135804116066455) (lf 135804116066455)) (lf 140754468700348)) (node (node (lf 10773132750418740527108) (lf 15033171998) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 69823216672815) (lf 855787289937690684) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332287299617) (lf 7969840204539308245024) (lf 53332287299617) (lf 53332287299617)) (lf 3490079))) (node (node (node (lf 1646725) (lf 3342681) (lf 1646725) (lf 1646725)) (node (lf 6936768500368374268044) (lf 139652204838996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 6493947546356924235790) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 140749300170800) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805715085) (lf 12080021511) (lf 10805715085) (lf 10805715085)) (node (lf 3691405347) (lf 8264979109117012951084) (lf 3691405347) (lf 3691405347)) (node (lf 14430134467) (lf 7010591491709087449108) (lf 14430134467) (lf 14430134467)) (lf 1728691)) (node (node (lf 1269787) (lf 1135002772535476270) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 8855392020763685584954) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272279) (lf 7305631313796454940698) (lf 15101272279) (lf 15101272279)) (lf 141304359002353)) (node (node (lf 1035923583015338118) (lf 138550008840236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4094107697) (lf 666609716033650700) (lf 4094107697) (lf 4094107697)) (node (lf 811075) (lf 8560181050895361425440) (lf 811075) (lf 811075)) (lf 3457325)))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 123157382692916) (lf 15637815465) (lf 15637815465)) (node (lf 97926090784102505085681668) (lf 1153009474932572172) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365787996326) (lf 7010609514903689986084) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 11476787339) (lf 3457387) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 1135002771930857502) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114947140) (lf 6936768483318561112078) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735119) (lf 8560145037491505184828) (lf 8523735119) (lf 8523735119))) (node (node (lf 10182981044251920580612) (lf 14362001415) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101716973740181) (lf 1008901980485500974) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 6789122477532624715798) (lf 121510330671253) (lf 121510330671253)) (lf 17249001657)) (node (node (lf 10551816850933027127310) (lf 1080966174076698682) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 103916399665325) (lf 9298194954321929224270) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725987057749) (lf 6936714450018637217824) (lf 68725987057749) (lf 68725987057749)) (lf 3260681))) (node (node (node (lf 1220741) (lf 3162439) (lf 1220741) (lf 1220741)) (node (lf 12550758539) (lf 113262180548666) (lf 12550758539) (lf 12550758539)) (node (lf 98530627489893313900199942) (lf 7969840193544191967244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974505) (lf 8117423167627042734118) (lf 1974505) (lf 1974505))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 1008918473160097822) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 8117459183229922230286) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992464) (lf 990896377800818750) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 84023517546404981246148614) (lf 17046741118) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 30239992635415) (lf 7600977391653600460852) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 792716003158392854) (lf 119311441748119) (lf 119311441748119)) (lf 2072701)) (node (node (lf 2617548835) (lf 1135039056553410672) (lf 2617548835) (lf 2617548835)) (node (lf 4228309023) (lf 846761398985261082) (lf 4228309023) (lf 4228309023)) (node (lf 2089185) (lf 8560081971703559094304) (lf 2089185) (lf 2089185)) (lf 3293461))) (node (node (node (lf 598033) (lf 3244369) (lf 598033) (lf 598033)) (node (lf 97318390292621) (lf 116562057658446) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416069) (lf 5682272792713718054926) (lf 5436416069) (lf 5436416069)) (node (lf 1958125) (lf 855780691592855600) (lf 1958125) (lf 1958125))) (node (node (lf 2214731791) (lf 245765) (lf 2214731791) (lf 2214731791)) (node (lf 132503030833321) (lf 1135033558256893982) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192781) (lf 6789122476433113088020) (lf 62128917192781) (lf 62128917192781)) (node (lf 958563) (lf 8560262136579375169606) (lf 958563) (lf 958563))) (node (node (lf 5973155865) (lf 1008900883457245228) (lf 5973155865) (lf 5973155865)) (node (lf 12416622761) (lf 1135024762163740726) (lf 12416622761) (lf 12416622761)) (node (lf 48934106603593) (lf 1153025968278323222) (lf 48934106603593) (lf 48934106603593)) (lf 14093884496544902529086)) (node (node (lf 12148056227) (lf 17046683678) (lf 12148056227) (lf 12148056227)) (node (lf 12819316910) (lf 972880880249536572) (lf 12819316910) (lf 12819316910)) (node (lf 1585320401323032608) (lf 7305766425083811184672) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3244321))) (node (node (node (lf 1384601) (lf 3408225) (lf 1384601) (lf 1384601)) (node (lf 8707709974640019669132) (lf 138552827412566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893214411) (lf 693632413309550606) (lf 13893214411) (lf 13893214411)) (node (lf 16175177933) (lf 1153049059767681072) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 442375) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 8855355984270085161004) (lf 12550840499) (lf 12550840499)) (node (lf 1744981) (lf 8117414150532183326740) (lf 1744981) (lf 1744981)) (lf 7852433461)) (node (node (lf 1270031589404983306) (lf 1080962875676033076) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 855787295844221098) (lf 9371954898024021098554) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101272277) (lf 8117315074638915878938) (lf 15101272277) (lf 15101272277)) (lf 17249050849)) (node (node (lf 3825541159) (lf 102266258800686) (lf 3825541159) (lf 3825541159)) (node (lf 1441185969646010416) (lf 6936651388628737638412) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 15637979301) (lf 1044923081460154400) (lf 15637979301) (lf 15637979301)) (lf 3506479))))) (node (node (node (node (node (lf 90119) (lf 3424565) (lf 90119) (lf 90119)) (node (lf 3825606697) (lf 123156980039726) (lf 3825606697) (lf 3825606697)) (node (lf 4765294659) (lf 6051252709085342334988) (lf 4765294659) (lf 4765294659)) (node (lf 15570862244) (lf 8560280130087163756576) (lf 15570862244) (lf 15570862244))) (node (node (lf 1006739467) (lf 3408231) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 139653010145376) (lf 34637904994343) (lf 34637904994343)) (node (lf 1695947) (lf 7010483402019495477262) (lf 1695947) (lf 1695947)) (node (lf 16980484301) (lf 855785089639366712) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403094675) (lf 13691314252) (lf 10403094675) (lf 10403094675)) (node (lf 837768498751226002) (lf 7896161321232462676012) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 51132995510293) (lf 1153049057888632852) (lf 51132995510293) (lf 51132995510293)) (lf 7986798679)) (node (node (lf 18144022454295) (lf 113258623778870) (lf 18144022454295) (lf 18144022454295)) (node (lf 1548349) (lf 9371900864724097204300) (lf 1548349) (lf 1548349)) (node (lf 8265118743802991411352) (lf 1153018271965249562) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3195139))) (node (node (node (lf 1335435) (lf 3408193) (lf 1335435) (lf 1335435)) (node (lf 3959808043) (lf 12482723894) (lf 3959808043) (lf 3959808043)) (node (lf 117111747289283) (lf 747674509326467084) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454243881) (lf 8117360117232259432486) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 42334217707533) (lf 3457393) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403519221903) (lf 113254932594718) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793849541) (lf 1153018271159943182) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194319) (lf 1153030368875036732) (lf 16175194319) (lf 16175194319))) (node (node (lf 954846693886673028) (lf 15435874309) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916265447573) (lf 8855355985369596788782) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 7969714098252183502870) (lf 1761367) (lf 1761367)) (lf 17248886969)) (node (node (lf 53328528793625) (lf 1008919575154917454) (lf 53328528793625) (lf 53328528793625)) (node (lf 1135011022429913260) (lf 9372081013107238862932) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101305037) (lf 7010510433512864399392) (lf 15101305037) (lf 15101305037)) (lf 3244301))) (node (node (node (lf 188423) (lf 3375437) (lf 188423) (lf 188423)) (node (lf 33538393350181) (lf 131953878499386) (lf 33538393350181) (lf 33538393350181)) (node (lf 127008023109831) (lf 8117459182130410602508) (lf 127008023109831) (lf 127008023109831)) (node (lf 909421) (lf 7010591507102250238000) (lf 909421) (lf 909421))) (node (node (lf 81605370651179753903570950) (lf 3473789) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3288719377) (lf 1135020364117164062) (lf 3288719377) (lf 3288719377)) (node (lf 13893198023) (lf 1153040261392826382) (lf 13893198023) (lf 13893198023)) (node (lf 132507192074417) (lf 891820483728162884) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117657878806662) (lf 9060139038) (lf 117657878806662) (lf 117657878806662)) (node (lf 93696104703966975552176150) (lf 8855392017465150701620) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415255) (lf 828744800177422358) (lf 135804250415255) (lf 135804250415255)) (lf 14020088513050138345532)) (node (node (lf 12013838499) (lf 12080021534) (lf 12013838499) (lf 12013838499)) (node (lf 34638576148527) (lf 91266109538342) (lf 34638576148527) (lf 34638576148527)) (node (lf 2089167) (lf 7969822190140798730272) (lf 2089167) (lf 2089167)) (lf 3277079))) (node (node (node (lf 1187975) (lf 3424599) (lf 1187975) (lf 1187975)) (node (lf 130304007577765) (lf 138552290541646) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047159881) (lf 7010438366023221690382) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 1153029268558086192) (lf 1663147) (lf 1663147))) (node (node (lf 5435957261) (lf 11543830572) (lf 5435957261) (lf 5435957261)) (node (lf 1080961229026328720) (lf 8264925065921484406828) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1728595) (lf 1153009475469443092) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 1044953867785797712) (lf 974899) (lf 974899))) (node (node (lf 14563877015) (lf 95666437537838) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665754) (lf 7600977394952135344186) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287332377) (lf 1153040261929697302) (lf 53332287332377) (lf 53332287332377)) (lf 141304358953151)) (node (node (lf 56628003282983) (lf 112161729380396) (lf 56628003282983) (lf 56628003282983)) (node (lf 139650796044462) (lf 120952923586640) (lf 139650796044462) (lf 139650796044462)) (node (lf 17248821465) (lf 1153025968949411872) (lf 17248821465) (lf 17248821465)) (lf 3260709)))) (node (node (node (node (lf 548875) (lf 3424567) (lf 548875) (lf 548875)) (node (lf 11879653543) (lf 139649654702126) (lf 11879653543) (lf 11879653543)) (node (lf 14161584323) (lf 7010483400919983849484) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 6936768495413189017636) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812062219) (lf 3178857) (lf 1812062219) (lf 1812062219)) (node (lf 34637770743823) (lf 138554572243056) (lf 34637770743823) (lf 34637770743823)) (node (lf 1679437) (lf 8117288046444081840142) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 972878680488017976) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013723795) (lf 13825531982) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 9298167914032467279916) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 6936669408524805292054) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2023655)) (node (node (lf 34636831121431) (lf 123154362794038) (lf 34636831121431) (lf 34636831121431)) (node (lf 33539064504365) (lf 9372081008709192351820) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832787659) (lf 855768596964950042) (lf 14832787659) (lf 14832787659)) (lf 3416479))) (node (node (node (lf 1597603) (lf 3457347) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 14362001462) (lf 11611234467) (lf 11611234467)) (node (lf 14295867589) (lf 6936804511016068513804) (lf 14295867589) (lf 14295867589)) (node (lf 1621357445551554600) (lf 828753596270444582) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 9887797121270329483268) (lf 3359091) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131404458745999) (lf 126450682740766) (lf 131404458745999) (lf 131404458745999)) (node (lf 990904631520952460) (lf 8117414147233648443406) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911023) (lf 8117540273311982485564) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 16107217008) (lf 1237015) (lf 1237015)) (node (lf 846777897163571348) (lf 8486430111093989425198) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 47834326425623) (lf 7010501420816051503126) (lf 47834326425623) (lf 47834326425623)) (lf 140753999036600)) (node (node (lf 10625756950164884619280) (lf 1008923973335646294) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 138551150149804) (lf 9372081028500401651824) (lf 138551150149804) (lf 138551150149804)) (node (lf 16980353229) (lf 6936768493214165762080) (lf 16980353229) (lf 16980353229)) (lf 3211535))) (node (node (node (lf 1237127) (lf 3359055) (lf 1237127) (lf 1237127)) (node (lf 90671650296583557193433100) (lf 116561923440716) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486466157489772093574) (lf 1153042460281896972) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 892971) (lf 8560118009296671146032) (lf 892971) (lf 892971))) (node (node (lf 783705509597364358) (lf 3383707) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7583703057) (lf 1008923970718318622) (lf 7583703057) (lf 7583703057)) (node (lf 1071970524325265550) (lf 6789077440436839301140) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1153054011731837160) (lf 140750642348100) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3825410071) (lf 138547525812254) (lf 3825410071) (lf 3825410071)) (node (lf 3825655861) (lf 927853678659469366) (lf 3825655861) (lf 3825655861)) (node (lf 16577650887) (lf 7305757412386998288406) (lf 16577650887) (lf 16577650887)) (lf 139104127525053)) (node (node (lf 1351717) (lf 13825064990) (lf 1351717) (lf 1351717)) (node (lf 69823216705583) (lf 140749300326448) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555800657) (lf 7010609512704666730528) (lf 53332555800657) (lf 53332555800657)) (lf 3244315))) (node (node (node (lf 1187973) (lf 3227993) (lf 1187973) (lf 1187973)) (node (lf 103915460010125) (lf 126458065109076) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564270277) (lf 8117243010447808053262) (lf 14564270277) (lf 14564270277)) (node (lf 7584194637) (lf 972874282441506864) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731956877) (lf 11678048302) (lf 9731956877) (lf 9731956877)) (node (lf 3691421747) (lf 918828887084285996) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 7010555462912068419604) (lf 14295916739) (lf 14295916739)) (node (lf 111830139851395718072385586) (lf 1153042465382170712) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416458905) (lf 963865986695086126) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559979) (lf 8855364999165921312826) (lf 105016045559979) (lf 105016045559979)) (node (lf 12691792317210304249880) (lf 6789122479731647971354) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 17114718399)) (node (node (lf 8486285992611741450374) (lf 123156845821996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228325425) (lf 639588118269378572) (lf 4228325425) (lf 4228325425)) (node (lf 141302345441441) (lf 1153029267484344352) (lf 141302345441441) (lf 141302345441441)) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3309881) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 113261777895476) (lf 12416524453) (lf 12416524453)) (node (lf 1613893) (lf 7969714092754625363980) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 7010591500505180471332) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476770955) (lf 3342697) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 1008900880973791262) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132727140365) (lf 747675608838094862) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735143) (lf 855787288662622268) (lf 8523735143) (lf 8523735143))) (node (node (lf 1220629) (lf 14228185172) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 7600869301964008489006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510599237829) (lf 7969687076654419230742) (lf 121510599237829) (lf 121510599237829)) (lf 16577781975)) (node (node (lf 34636696870927) (lf 139646432886789) (lf 34636696870927) (lf 34636696870927)) (node (lf 8389107765) (lf 9298167932724164952142) (lf 8389107765) (lf 8389107765)) (node (lf 120960373571738) (lf 140747823775770) (lf 120960373571738) (lf 120960373571738)) (lf 3178761))) (node (node (node (lf 303109) (lf 3260741) (lf 303109) (lf 303109)) (node (lf 12550791339) (lf 16912449590) (lf 12550791339) (lf 12550791339)) (node (lf 47834057990211) (lf 1153022669072302092) (lf 47834057990211) (lf 47834057990211)) (node (lf 16175145191) (lf 8560136018197622521894) (lf 16175145191) (lf 16175145191))) (node (node (lf 918813498284261508) (lf 3252619) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651726) (lf 1080966172666970142) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062970472097415308) (lf 8117423154432903200782) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9372026984762097385646) (lf 1153029269497610302) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 47832447049751) (lf 16912449543) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930791) (lf 9298167915131978907694) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419557713690646) (lf 8117315072439892623382) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 1024123)) (node (node (lf 15033704592) (lf 1080990363332509798) (lf 15033704592) (lf 15033704592)) (node (lf 4228341791) (lf 846758100450377748) (lf 4228341791) (lf 4228341791)) (node (lf 1135030266232471756) (lf 792721500716531744) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3195157))) (node (node (node (lf 335879) (lf 3490127) (lf 335879) (lf 335879)) (node (lf 90673421238059478307602444) (lf 131955086458956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436416071) (lf 666610815545278478) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 846773492338098224) (lf 811051) (lf 811051))) (node (node (lf 927837190347636870) (lf 3506559) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 132503030849709) (lf 1080987063388209182) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750412361) (lf 1153003977911222292) (lf 53331750412361) (lf 53331750412361)) (node (lf 1153054011731804336) (lf 990900775847329862) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 5972893717) (lf 918828890909671468) (lf 5972893717) (lf 5972893717)) (node (lf 3825639465) (lf 1135020364117164086) (lf 3825639465) (lf 3825639465)) (node (lf 9076770979996205891734) (lf 855766397941694486) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 139104060407996)) (node (node (lf 10773132750418941878276) (lf 15435874334) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 69823216672799) (lf 882808887701962812) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401323098192) (lf 8117414157129253093408) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3522847))) (node (node (node (lf 1253521) (lf 3244381) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486564) (lf 123159664394326) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302231115) (lf 6789095451536813932558) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 8117540266714912718896) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456909) (lf 12080701492) (lf 11879456909) (lf 11879456909)) (node (lf 3691405331) (lf 7600977387255553949740) (lf 3691405331) (lf 3691405331)) (node (lf 14430134419) (lf 7010609506107596963860) (lf 14430134419) (lf 14430134419)) (lf 16510501042)) (node (node (lf 32437673615379) (lf 1144009971790233646) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015911276699) (lf 8265105217603160948794) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384969) (lf 720660608143589402) (lf 14564384969) (lf 14564384969)) (lf 17249067249)) (node (node (lf 1384489) (lf 139649520484396) (lf 1384489) (lf 1384489)) (node (lf 4094107681) (lf 1153002877862707212) (lf 4094107681) (lf 4094107681)) (node (lf 811043) (lf 1153030366995988512) (lf 811043) (lf 811043)) (lf 3359023)))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 1204359) (lf 1204359)) (node (lf 15637881001) (lf 126455917625396) (lf 15637881001) (lf 15637881001)) (node (lf 11953832472922519257092) (lf 7305649320498383061004) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1108013067185733798) (lf 1153024869706203172) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155303) (lf 1144009971319816222) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344237589254090412032012) (lf 7010555459613533536270) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735087) (lf 1153025970828460092) (lf 8523735087) (lf 8523735087))) (node (node (lf 83418980840614172431630340) (lf 14362402902) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996995749) (lf 1144009971319881774) (lf 103915996995749) (lf 103915996995749)) (node (lf 990910679573217476) (lf 6936696430122569564182) (lf 990910679573217476) (lf 990910679573217476)) (lf 16577798361)) (node (node (lf 10551816850933027094542) (lf 1135009369605242938) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 139100906021045) (lf 9371981930616901648462) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725987057741) (lf 7010501426313609642016) (lf 68725987057741) (lf 68725987057741)) (lf 3293449))) (node (node (node (lf 1351813) (lf 3211591) (lf 1351813) (lf 1351813)) (node (lf 6862972516324592599178) (lf 116560715481146) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 98531217785703672605851654) (lf 1153024868095590412) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908937) (lf 990883183661285414) (lf 1908937) (lf 1908937))) (node (node (lf 43432789811215) (lf 3375485) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941189365801) (lf 1080976068271767582) (lf 26941189365801) (lf 26941189365801)) (node (lf 12322920481182758551622) (lf 1153030365788028942) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13577312605488510992432) (lf 140750239694910) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118207768879251) (lf 17046683655) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638307581975) (lf 8265060178308352278580) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384967) (lf 7969786155846221561878) (lf 14564384967) (lf 14564384967)) (lf 68727329235005)) (node (node (lf 2886000675) (lf 1144046255673950320) (lf 2886000675) (lf 2886000675)) (node (lf 8523341879) (lf 846764697520144416) (lf 8523341879) (lf 8523341879)) (node (lf 15101255887) (lf 1153018272367902752) (lf 15101255887) (lf 15101255887)) (lf 3326229))) (node (node (node (lf 335897) (lf 3260753) (lf 335897) (lf 335897)) (node (lf 103915460059301) (lf 117661569302606) (lf 103915460059301) (lf 103915460059301)) (node (lf 5973286981) (lf 5903633721598635327502) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 8117423173124600873008) (lf 1941707) (lf 1941707))) (node (node (lf 3288473615) (lf 1089566) (lf 3288473615) (lf 3288473615)) (node (lf 132503030833297) (lf 1135039055815114782) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192777) (lf 7010483405318030360596) (lf 62128917192777) (lf 62128917192777)) (node (lf 958547) (lf 1153040265150922822) (lf 958547) (lf 958547))) (node (node (lf 84628054252200188107210772) (lf 1035922481221517356) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416622745) (lf 1135030259721961526) (lf 12416622745) (lf 12416622745)) (node (lf 48934106603545) (lf 891795194960723990) (lf 48934106603545) (lf 48934106603545)) (lf 1720444884832141374)) (node (node (lf 11611218085) (lf 95669054717996) (lf 11611218085) (lf 11611218085)) (node (lf 139650796044462) (lf 990895278759051324) (lf 139650796044462) (lf 139650796044462)) (node (lf 1585320401054597152) (lf 855771895499833376) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3277089))) (node (node (node (lf 1646745) (lf 3440993) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488437388) (lf 139652339056726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980291) (lf 1153006176531857422) (lf 13758980291) (lf 13758980291)) (node (lf 16175177901) (lf 7010609525898806263864) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 1105974) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 9298077842039919706156) (lf 12148170915) (lf 12148170915)) (node (lf 51132995624981) (lf 1153024868632461332) (lf 51132995624981) (lf 51132995624981)) (lf 2023543)) (node (node (lf 10404224882845061103626) (lf 1135006071070359604) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 855787295844221082) (lf 9298239979323086733370) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564368585) (lf 6936768489915630878746) (lf 14564368585) (lf 14564368585)) (lf 141304224686305)) (node (node (lf 7046766631) (lf 112161863598126) (lf 7046766631) (lf 7046766631)) (node (lf 1441185969646010400) (lf 7010438364923710062604) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 15906414757) (lf 140748226428960) (lf 15906414757) (lf 15906414757)) (lf 3244337))))) (node (node (node (node (node (lf 548871) (lf 3522869) (lf 548871) (lf 548871)) (node (lf 7046832169) (lf 126455514972206) (lf 7046832169) (lf 7046832169)) (node (lf 97322144410151951708749891) (lf 6493974566855176880140) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15839297700) (lf 1153042461624074272) (lf 15839297700) (lf 15839297700))) (node (node (lf 1812045835) (lf 3424615) (lf 1812045835) (lf 1812045835)) (node (lf 26941189316623) (lf 131956831289446) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893197963) (lf 7305631307199385174030) (lf 13893197963) (lf 13893197963)) (node (lf 16980484269) (lf 8560145035292481929272) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013707411) (lf 13825064965) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 9298113870836938735660) (lf 1482805) (lf 1482805)) (node (lf 64327672045589) (lf 5903651740395191353366) (lf 64327672045589) (lf 64327672045589)) (lf 7986798647)) (node (node (lf 18144022454287) (lf 116557158711350) (lf 18144022454287) (lf 18144022454287)) (node (lf 4094124085) (lf 8855401037858544992332) (lf 4094124085) (lf 4094124085)) (node (lf 1810643) (lf 828746999200677914) (lf 1810643) (lf 1810643)) (lf 3227907))) (node (node (node (lf 1597579) (lf 3473729) (lf 1597579) (lf 1597579)) (node (lf 3959775267) (lf 13690830902) (lf 3959775267) (lf 3959775267)) (node (lf 13758931139) (lf 792710505600253964) (lf 13758931139) (lf 13758931139)) (node (lf 13282160193960348811304) (lf 8560081975002093977638) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015105904783) (lf 116553870131230) (lf 105015105904783) (lf 105015105904783)) (node (lf 112713566560397) (lf 828740402130911246) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194287) (lf 972880879511273532) (lf 16175194287) (lf 16175194287))) (node (node (lf 7822230218758660702340) (lf 15436128358) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 9298077843139431333934) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587207) (lf 8117288050842128351254) (lf 48934106587207) (lf 48934106587207)) (lf 17248755897)) (node (node (lf 2214846481) (lf 1080977169192976462) (lf 2214846481) (lf 2214846481)) (node (lf 138551150198964) (lf 9298167937122211463254) (lf 138551150198964) (lf 138551150198964)) (node (lf 16980386013) (lf 8560036935707285307424) (lf 16980386013) (lf 16980386013)) (lf 3260685))) (node (node (node (lf 319495) (lf 3391821) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 138550948364346) (lf 26941055082509) (lf 26941055082509)) (node (lf 7896134315035445444742) (lf 1153030365653811212) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893027) (lf 7305739412282139934768) (lf 893027) (lf 893027))) (node (node (lf 81605370723237347941498886) (lf 3506557) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7583703087) (lf 1144027563506122782) (lf 7583703087) (lf 7583703087)) (node (lf 13893197967) (lf 1153042460416114702) (lf 13893197967) (lf 13893197967)) (node (lf 141303419363505) (lf 8117459212916736180292) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1253401) (lf 113258757996574) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 8855446060660679245876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134471) (lf 7969822184643240591382) (lf 14430134471) (lf 14430134471)) (lf 114852565098911132447113276)) (node (node (lf 12013854883) (lf 442398) (lf 12013854883) (lf 12013854883)) (node (lf 34638576148511) (lf 846773493613166640) (lf 34638576148511) (lf 34638576148511)) (node (lf 17114521807) (lf 8117396142730743578656) (lf 17114521807) (lf 17114521807)) (lf 3522841))) (node (node (node (lf 1253511) (lf 3539287) (lf 1253511) (lf 1253511)) (node (lf 103915728511117) (lf 139651802185806) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512069) (lf 7305586271203111387150) (lf 13490512069) (lf 13490512069)) (node (lf 130857723052202) (lf 891809488611885104) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 3288604689) (lf 11677319173) (lf 3288604689) (lf 3288604689)) (node (lf 1080961229026295952) (lf 9297942734051098345516) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5839167571) (lf 7010501419716539875348) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 140751984590928) (lf 811091) (lf 811091))) (node (node (lf 10805780629) (lf 918829990421299246) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550600218) (lf 8265060181606887161914) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103971162662587912732344344) (lf 1153042460952985622) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 17249067247)) (node (node (lf 56628540203047) (lf 113261241024556) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228358201) (lf 17180680272) (lf 4228358201) (lf 4228358201)) (node (lf 15101272225) (lf 882793493264105504) (lf 15101272225) (lf 15101272225)) (lf 3309861)))) (node (node (node (node (lf 548883) (lf 3473719) (lf 548883) (lf 548883)) (node (lf 12416524455) (lf 12080037940) (lf 12416524455) (lf 12416524455)) (node (lf 13624729795) (lf 7231844329804901122060) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 792723699739787300) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2885902347) (lf 3228009) (lf 2885902347) (lf 2885902347)) (node (lf 34637770711055) (lf 139654083887216) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921869) (lf 1153009475066789902) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523751535) (lf 990893079265935416) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161207443) (lf 14227767301) (lf 14161207443) (lf 14161207443)) (node (lf 33538661720085) (lf 9371954890327439704108) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510599237843) (lf 7010456384819777716246) (lf 121510599237843) (lf 121510599237843)) (lf 2023639)) (node (node (lf 34636831121423) (lf 126452763508790) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860085) (lf 9298113889528636407886) (lf 68723570860085) (lf 68723570860085)) (node (lf 1728715) (lf 7969849208440028119066) (lf 1728715) (lf 1728715)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 15033172022) (lf 12550774955) (lf 12550774955)) (node (lf 7822338331541218279556) (lf 7010591487311040937996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175145191) (lf 8560118003799113007142) (lf 16175145191) (lf 16175145191))) (node (node (lf 112711552835723) (lf 3391859) (lf 112711552835723) (lf 112711552835723)) (node (lf 7010555477762724118670) (lf 138546787041310) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1062962225558880396) (lf 1153024868229808142) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718415) (lf 1153040264479834172) (lf 17114718415) (lf 17114718415))) (node (node (lf 47830836387863) (lf 16107233392) (lf 47830836387863) (lf 47830836387863)) (node (lf 828761849185206420) (lf 9298086850338686091310) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12618104419557713788998) (lf 6936723451720333836310) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 140753998905528)) (node (node (lf 10805772432) (lf 1135024762768031830) (lf 10805772432) (lf 10805772432)) (node (lf 1564735) (lf 846753702403866636) (lf 1564735) (lf 1564735)) (node (lf 123709890928845) (lf 7010555469509138186272) (lf 123709890928845) (lf 123709890928845)) (lf 3244303))) (node (node (node (lf 1368199) (lf 3408207) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 117661435084876) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8486466157489704943750) (lf 1153049057351761932) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909411) (lf 1153022671488221232) (lf 909411) (lf 909411))) (node (node (lf 927820697673220230) (lf 3408255) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 91882494582086001678942224) (lf 1080981565829988382) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53331750412365) (lf 7010438369321756573716) (lf 53331750412365) (lf 53331750412365)) (node (lf 9445818464107210014896) (lf 1153042464039993412) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5972893719) (lf 783720902088310828) (lf 5972893719) (lf 5972893719)) (node (lf 31339772813353) (lf 1135019264605519926) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430036119) (lf 846759198686937110) (lf 14430036119) (lf 14430036119)) (lf 140754468831452)) (node (node (lf 10773096719422698307588) (lf 14227767326) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 69823216705567) (lf 140749300523056) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332555800609) (lf 7305757417884556427296) (lf 53332555800609) (lf 53332555800609)) (lf 3277083))) (node (node (node (lf 1253509) (lf 3277145) (lf 1253509) (lf 1253509)) (node (lf 130304812884133) (lf 131955623329876) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012101) (lf 1153003977508569102) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 990888681219424304) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715087) (lf 12080021509) (lf 10805715087) (lf 10805715087)) (node (lf 3959857203) (lf 1144008871808253996) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 792714903646765076) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 1153049062720471132) (lf 2023635) (lf 2023635))) (node (node (lf 14563942553) (lf 1008901983103090734) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559963) (lf 9298086856935755857978) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709622509781) (lf 6936696432321592819738) (lf 123709622509781) (lf 123709622509781)) (lf 1153061708850118846)) (node (node (lf 1035920284480454790) (lf 126455380754476) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4228325409) (lf 1152999579327774732) (lf 4228325409) (lf 4228325409)) (node (lf 1153045214430691488) (lf 891800692518862880) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3375405)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 15637749925) (lf 116560312827956) (lf 15637749925) (lf 15637749925)) (node (lf 46734412128323) (lf 8117288045344570212364) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805189808295) (lf 7305739405685070168100) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13624254603) (lf 3359083) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510375) (lf 918829986595848222) (lf 97318524510375) (lf 97318524510375)) (node (lf 51132458639373) (lf 8117315068041846112270) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927759) (lf 7969849227131725791292) (lf 7449927759) (lf 7449927759))) (node (node (lf 46732801122323) (lf 14362001413) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916265447603) (lf 9297969756748374245422) (lf 103916265447603) (lf 103916265447603)) (node (lf 121510599237781) (lf 1153006177068728342) (lf 121510599237781) (lf 121510599237781)) (lf 17249001705)) (node (node (lf 34636696838159) (lf 918836587491065914) (lf 34636696838159) (lf 34636696838159)) (node (lf 8389107757) (lf 9371954909019137376334) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 1153042461221421082) (lf 1810525) (lf 1810525)) (lf 3211529))) (node (node (node (lf 565253) (lf 3293509) (lf 565253) (lf 565253)) (node (lf 11745452171) (lf 17046683702) (lf 11745452171) (lf 11745452171)) (node (lf 56630151012419) (lf 7010609501709550452748) (lf 56630151012419) (lf 56630151012419)) (node (lf 15638257865) (lf 1153024869840420902) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828891447050372) (lf 3449251) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 1144016568389681182) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695823) (lf 1153025967741452302) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 1153030369009254462) (lf 1974385) (lf 1974385))) (node (node (lf 84022336846697872777953286) (lf 16912539772) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638441930775) (lf 9371954891426951331886) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419007622332438) (lf 6936768487716607623190) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1040507)) (node (node (lf 123156108083344) (lf 1135033558861054054) (lf 123156108083344) (lf 123156108083344)) (node (lf 8523341883) (lf 846759199962005526) (lf 8523341883) (lf 8523341883)) (node (lf 1843415) (lf 7969786161343779700768) (lf 1843415) (lf 1843415)) (lf 3227925))) (node (node (node (lf 204805) (lf 3178833) (lf 204805) (lf 204805)) (node (lf 97318390292645) (lf 138552156323916) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973286983) (lf 8117234003248553295886) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 1153024870511509552) (lf 614443) (lf 614443))) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (node (lf 132503030849705) (lf 1135030259721961502) (lf 132503030849705) (lf 132503030849705)) (node (lf 62128917192783) (lf 1153006176934510612) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153054011597586608) (lf 1044943972181082182) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 3825475609) (lf 927836090164428844) (lf 3825475609) (lf 3825475609)) (node (lf 3825639449) (lf 1135023662652096566) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 7969849206241004863510) (lf 1777753) (lf 1777753)) (lf 2089087)) (node (node (lf 99517413499043) (lf 16107044894) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216607263) (lf 891816086956720188) (lf 69823216607263) (lf 69823216607263)) (node (lf 12986944727638820388896) (lf 8560136014899087638560) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3178785))) (node (node (node (lf 1384593) (lf 3318163) (lf 1384593) (lf 1384593)) (node (lf 8707655931444491223180) (lf 126458199326806) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302214723) (lf 7010456380421731205134) (lf 5302214723) (lf 5302214723)) (node (lf 1974509) (lf 1153040263674527792) (lf 1974509) (lf 1974509))) (node (node (lf 11879587985) (lf 442373) (lf 11879587985) (lf 11879587985)) (node (lf 3959840803) (lf 7896125292435443646508) (lf 3959840803) (lf 3959840803)) (node (lf 1728707) (lf 7231970434992514236436) (lf 1728707) (lf 1728707)) (lf 8389566549)) (node (node (lf 32437673615371) (lf 918833288956182580) (lf 32437673615371) (lf 32437673615371)) (node (lf 105015911211163) (lf 8855446063959214129210) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384921) (lf 7969714100451206758426) (lf 14564384921) (lf 14564384921)) (lf 17249067233)) (node (node (lf 2751782949) (lf 98967723868206) (lf 2751782949) (lf 2751782949)) (node (lf 4094042145) (lf 5903633720499123699724) (lf 4094042145) (lf 4094042145)) (node (lf 15906709701) (lf 972865486348484640) (lf 15906709701) (lf 15906709701)) (lf 3440943)))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 131953475846196) (lf 1400875) (lf 1400875)) (node (lf 11953868501719538221060) (lf 738667310071709708) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108016365720617126) (lf 882795692287361060) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11476885643) (lf 3375473) (lf 11476885643) (lf 11476885643)) (node (lf 97318524477583) (lf 1080962874132037662) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827885064449117683724) (lf 792711605111881742) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449731119) (lf 7969876248729490063420) (lf 7449731119) (lf 7449731119))) (node (node (lf 117110136283283) (lf 15033475168) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996995733) (lf 9371783754641110941742) (lf 103915996995733) (lf 103915996995733)) (node (lf 990910679573217428) (lf 7010483406417541988374) (lf 990910679573217428) (lf 990910679573217428)) (lf 16577798329)) (node (node (lf 10551816850382935736334) (lf 1080976069681348684) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 139100906021037) (lf 9298122900026426048596) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718556749) (lf 7305649331493499338784) (lf 68725718556749) (lf 68725718556749)) (lf 3326217))) (node (node (node (lf 1613957) (lf 3260743) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 117660227125306) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 1153025967607234572) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908905) (lf 140748629082150) (lf 1908905) (lf 1908905))) (node (node (lf 43432789794827) (lf 3391869) (lf 43432789794827) (lf 43432789794827)) (node (lf 3288719405) (lf 1135019264605519902) (lf 3288719405) (lf 3288719405)) (node (lf 100949364581849158054887438) (lf 990869989521752078) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312605488510795824) (lf 8117540274411494113342) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 83573018345606) (lf 17046757502) (lf 83573018345606) (lf 83573018345606)) (node (lf 93694038668630720082395158) (lf 8855355988668131672116) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16577667287) (lf 8117360108436166410262) (lf 16577667287) (lf 16577667287)) (lf 14020088513050675347548)) (node (node (lf 3422871587) (lf 1144052852743716988) (lf 3422871587) (lf 3422871587)) (node (lf 4228243487) (lf 855771896774901792) (lf 4228243487) (lf 4228243487)) (node (lf 17114603727) (lf 6936804522011184791584) (lf 17114603727) (lf 17114603727)) (lf 3162391))) (node (node (node (lf 598041) (lf 3342673) (lf 598041) (lf 598041)) (node (lf 95119232770189) (lf 123159127523406) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047028805) (lf 6493929531958414721038) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 8560145030894435418160) (lf 1941675) (lf 1941675))) (node (node (lf 5435957263) (lf 245767) (lf 5435957263) (lf 5435957263)) (node (lf 797232803100295312) (lf 1144046255204073502) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 101553310987325458780586000) (lf 720657309608706068) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958515) (lf 1153042464174211142) (lf 958515) (lf 958515))) (node (node (lf 10268893333) (lf 1080958477495304236) (lf 10268893333) (lf 10268893333)) (node (lf 101716906541208) (lf 1144037459110920246) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287348809) (lf 1153030366324899862) (lf 53332287348809) (lf 53332287348809)) (lf 1720444884832075838)) (node (node (lf 12148121765) (lf 98967589650476) (lf 12148121765) (lf 12148121765)) (node (lf 17047216314) (lf 1044938474623098940) (lf 17047216314) (lf 17047216314)) (node (lf 15101305049) (lf 7969849211738563002400) (lf 15101305049) (lf 15101305049)) (lf 3326241))) (node (node (node (lf 1646761) (lf 3473761) (lf 1646761) (lf 1646761)) (node (lf 1433647) (lf 126458870415456) (lf 1433647) (lf 1433647)) (node (lf 1679563) (lf 6493974567954688507918) (lf 1679563) (lf 1679563)) (node (lf 2072813) (lf 7305757431078695960632) (lf 2072813) (lf 2072813))) (node (node (lf 1812111379) (lf 12483338298) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 7896134299634698403884) (lf 12148170899) (lf 12148170899)) (node (lf 51133264076869) (lf 1153025968144105492) (lf 51133264076869) (lf 51133264076869)) (lf 8523800679)) (node (node (lf 12550627475) (lf 102263507337270) (lf 12550627475) (lf 12550627475)) (node (lf 855787295844155546) (lf 9298086866831360507980) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564368537) (lf 7010555466210603302938) (lf 14564368537) (lf 14564368537)) (lf 17248952545)) (node (node (lf 3288670245) (lf 113261375242286) (lf 3288670245) (lf 3288670245)) (node (lf 1441185969645944864) (lf 675616915288408076) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 15839592644) (lf 8117540257918819696672) (lf 15839592644) (lf 15839592644)) (lf 3309873))))) (node (node (node (node (node (lf 155659) (lf 3359031) (lf 155659) (lf 155659)) (node (lf 7046897705) (lf 131953073193006) (lf 7046897705) (lf 7046897705)) (node (lf 13356277955) (lf 6789122472035066576908) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1153049058693939232) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 3457383) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994319) (lf 138553901154406) (lf 34637904994319) (lf 34637904994319)) (node (lf 1663171) (lf 720654011073822734) (lf 1663171) (lf 1663171)) (node (lf 15906480301) (lf 1153025970560024632) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161191059) (lf 13825515598) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286629) (lf 8265105209906579554348) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726248130400632900) (lf 6493947550754970746902) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986667575)) (node (node (lf 34636831121435) (lf 117656670355510) (lf 34636831121435) (lf 34636831121435)) (node (lf 4094124077) (lf 9298167931624653324364) (lf 4094124077) (lf 4094124077)) (node (lf 1810635) (lf 7010609509406131847194) (lf 1810635) (lf 1810635)) (lf 3260675))) (node (node (node (lf 1335443) (lf 3522881) (lf 1335443) (lf 1335443)) (node (lf 3959775243) (lf 13825065014) (lf 3959775243) (lf 3959775243)) (node (lf 14295802051) (lf 7969786150348663422988) (lf 14295802051) (lf 14295802051)) (node (lf 1621353597059530792) (lf 1153018272770555942) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 9887797105876965343236) (lf 3506545) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015105872015) (lf 117653515976734) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793800333) (lf 1153022669206519822) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718439) (lf 990895278289190972) (lf 17114718439) (lf 17114718439))) (node (node (lf 954862087049461892) (lf 15436144742) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103915996881045) (lf 9371864819434403758126) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106587159) (lf 8560009908611962896406) (lf 48934106587159) (lf 48934106587159)) (lf 15638143161)) (node (node (lf 6509830175) (lf 1135020364721520718) (lf 6509830175) (lf 6509830175)) (node (lf 138551150198956) (lf 9298194964217533874272) (lf 138551150198956) (lf 138551150198956)) (node (lf 14832804045) (lf 1153012774809681952) (lf 14832804045) (lf 14832804045)) (lf 3326221))) (node (node (node (lf 581639) (lf 3457357) (lf 581639) (lf 581639)) (node (lf 33538393350157) (lf 139650460008506) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486430125394151096454) (lf 140746884251660) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1007725) (lf 828759093828583472) (lf 1007725) (lf 1007725))) (node (node (lf 96216999387275) (lf 3539325) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583703085) (lf 1008922871206674462) (lf 7583703085) (lf 7583703085)) (node (lf 13893165199) (lf 1153049057485979662) (lf 13893165199) (lf 13893165199)) (node (lf 141303419347121) (lf 8560181070686570725444) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1677910037) (lf 126452763508766) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 9298167918430513791028) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134423) (lf 1153022669743390742) (lf 14430134423) (lf 14430134423)) (lf 141304224653501)) (node (node (lf 12013887651) (lf 12482723870) (lf 12013887651) (lf 12013887651)) (node (lf 69823216705591) (lf 96763667677232) (lf 69823216705591) (lf 69823216705591)) (node (lf 139653010866382) (lf 8560118000500578123808) (lf 139653010866382) (lf 139653010866382)) (lf 3162395))) (node (node (node (lf 1384583) (lf 3178841) (lf 1384583) (lf 1384583)) (node (lf 130304812916909) (lf 117661971955796) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564270279) (lf 675618014800035854) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 7969885249331675054128) (lf 1941613) (lf 1941613))) (node (node (lf 5436088337) (lf 11678031918) (lf 5436088337) (lf 5436088337)) (node (lf 1080961228892078224) (lf 9371729710346070769708) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430150867) (lf 6789194534027151147028) (lf 14430150867) (lf 14430150867)) (node (lf 811059) (lf 140752253059152) (lf 811059) (lf 811059))) (node (node (lf 12416393365) (lf 927837189676056622) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124557991190806554) (lf 8855355991966666555450) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12691760790363645214744) (lf 1153049058022850582) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 17249067199)) (node (node (lf 88859811084653856798556166) (lf 116559775957036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228358193) (lf 5903597691702104670220) (lf 4228358193) (lf 4228358193)) (node (lf 17248821409) (lf 8117450185926272122912) (lf 17248821409) (lf 17248821409)) (lf 3326245)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 102266661453876) (lf 15637749927) (lf 15637749927)) (node (lf 14161600707) (lf 7305631306099873546252) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 8560081973902582349860) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9597722763) (lf 3260777) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 139654889193596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132727140421) (lf 738668409583337486) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211023) (lf 140749837041720) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013756563) (lf 14228168788) (lf 12013756563) (lf 12013756563)) (node (lf 64324987297813) (lf 9371981911925203976236) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 7305604289999667413014) (lf 119311307530437) (lf 119311307530437)) (lf 17114783975)) (node (node (lf 17044242358287) (lf 131950321729590) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860077) (lf 8855401038958056620110) (lf 68723570860077) (lf 68723570860077)) (node (lf 1728667) (lf 1153025968546758682) (lf 1728667) (lf 1728667)) (lf 3547567))) (node (node (node (lf 106501) (lf 3195205) (lf 106501) (lf 106501)) (node (lf 11611234443) (lf 15435874358) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 7305739392490930634764) (lf 1630279) (lf 1630279)) (node (lf 1908967) (lf 1153022670817132582) (lf 1908967) (lf 1908967))) (node (node (lf 112711552868493) (lf 3424627) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 139646432886814) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062970472097464460) (lf 855761999895183374) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718383) (lf 1153042463503122492) (lf 17114718383) (lf 17114718383))) (node (node (lf 30238650327059) (lf 16912449541) (lf 30238650327059) (lf 30238650327059)) (node (lf 846776247694688404) (lf 9298113871936450363438) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12618104419557713788950) (lf 7305658333195195957270) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 135255501242552)) (node (node (lf 123156108083344) (lf 1080987064797626464) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228341815) (lf 846754801915494414) (lf 4228341815) (lf 4228341815)) (node (lf 139103322218701) (lf 7231916398394055458848) (lf 139103322218701) (lf 139103322218701)) (lf 3260687))) (node (node (node (lf 1630343) (lf 3440975) (lf 1630343) (lf 1630343)) (node (lf 90673421184014633310388236) (lf 123158993305676) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1646665) (lf 5534689832924518449166) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 7010609521500759752752) (lf 909387) (lf 909387))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524526761) (lf 1135024762163740702) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843434573) (lf 675621313334919188) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919587504) (lf 1153049061109858372) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214797333) (lf 810742499852582956) (lf 2214797333) (lf 2214797333)) (node (lf 3825655849) (lf 1144026463994478646) (lf 3825655849) (lf 3825655849)) (node (lf 16577650839) (lf 8117414151631694954518) (lf 16577650839) (lf 16577650839)) (lf 140754468831420)) (node (node (lf 10773132748219717271556) (lf 14362001438) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 34638307647519) (lf 846777891659677752) (lf 34638307647519) (lf 34638307647519)) (node (lf 53332555735073) (lf 846764696245076000) (lf 53332555735073) (lf 53332555735073)) (lf 3359007))) (node (node (node (lf 1384581) (lf 3293529) (lf 1384581) (lf 1384581)) (node (lf 130304812884109) (lf 138552693194836) (lf 130304812884109) (lf 130304812884109)) (node (lf 15638143177) (lf 5903651735997144842254) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 1044931877553176624) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456911) (lf 12080685108) (lf 11879456911) (lf 11879456911)) (node (lf 3959873587) (lf 7896044227642150830124) (lf 3959873587) (lf 3959873587)) (node (lf 1761491) (lf 1153018271562596372) (lf 1761491) (lf 1761491)) (lf 2023603)) (node (node (lf 14564139161) (lf 1080959577006932014) (lf 14564139161) (lf 14564139161)) (node (lf 103916399648939) (lf 8265096210403906191418) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564384981) (lf 7010483408616565243930) (lf 14564384981) (lf 14564384981)) (lf 17249067261)) (node (node (lf 1035923583082487942) (lf 131952938975276) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4228259873) (lf 5903624713299868942348) (lf 4228259873) (lf 4228259873)) (node (lf 843875) (lf 8117459193125526880288) (lf 843875) (lf 843875)) (lf 3391789)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 12416589993) (lf 117659824472116) (lf 12416589993) (lf 12416589993)) (node (lf 46734412161093) (lf 8560009903114404757516) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365787996358) (lf 8560118002699601379364) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 10403045515) (lf 3391851) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155307) (lf 1008901980485435422) (lf 105015240155307) (lf 105015240155307)) (node (lf 59928551661581) (lf 1153012773601722382) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927727) (lf 8117423179721670639676) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182836929063844724740) (lf 14362386518) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740197) (lf 918829986595913774) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307415701) (lf 6493974572352735019030) (lf 119311307415701) (lf 119311307415701)) (lf 17249001689)) (node (node (lf 10551816850933027127318) (lf 1035930177802911802) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 68723570810925) (lf 8855473096552094679118) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555767885) (lf 1153049058291286042) (lf 53332555767885) (lf 53332555767885)) (lf 3227913))) (node (node (node (lf 1155205) (lf 3342661) (lf 1155205) (lf 1155205)) (node (lf 12550758563) (lf 112162668904506) (lf 12550758563) (lf 12550758563)) (node (lf 56630687948871) (lf 7305757406889440149516) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257833) (lf 855775194034716710) (lf 15638257833) (lf 15638257833))) (node (node (lf 918828891648401540) (lf 3187075) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959233624260750) (lf 927853678659469342) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523139599) (lf 882783597659455502) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129454063665) (lf 972881979022901310) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84023517438318590189256710) (lf 17046683653) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772698647) (lf 8264979113515059462196) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384979) (lf 7010555464011580047382) (lf 14564384979) (lf 14564384979)) (lf 1007675)) (node (node (lf 123156108083344) (lf 1135039056419192944) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228309039) (lf 82470016516118) (lf 4228309039) (lf 4228309039)) (node (lf 1843407) (lf 8117360113933724549152) (lf 1843407) (lf 1843407)) (lf 3277077))) (node (node (node (lf 335889) (lf 3211601) (lf 335889) (lf 335889)) (node (lf 103915728511147) (lf 139651667968076) (lf 103915728511147) (lf 103915728511147)) (node (lf 7047028807) (lf 1153002877996924942) (lf 7047028807) (lf 7047028807)) (node (lf 109412288176133264657432618) (lf 7305766433879904206896) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1140973581) (lf 1105925) (lf 1140973581) (lf 1140973581)) (node (lf 132503030849681) (lf 1144037459110920222) (lf 132503030849681) (lf 132503030849681)) (node (lf 53331750412305) (lf 6493974571253223391252) (lf 53331750412305) (lf 53331750412305)) (node (lf 974965) (lf 140750776565830) (lf 974965) (lf 974965))) (node (node (lf 5972959257) (lf 954857687928700972) (lf 5972959257) (lf 5972959257)) (node (lf 11511025036863824265240) (lf 1035945568885194806) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287348821) (lf 8117423158830949711894) (lf 53332287348821) (lf 53332287348821)) (lf 1720444884832141422)) (node (node (lf 11611185315) (lf 16912449566) (lf 11611185315) (lf 11611185315)) (node (lf 140200551866543) (lf 103360737443900) (lf 140200551866543) (lf 140200551866543)) (node (lf 1585320401323098144) (lf 1153024869437767712) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3211553))) (node (node (node (lf 1646737) (lf 3375457) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486540) (lf 131955757547606) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214667) (lf 7305604285601620901902) (lf 5302214667) (lf 5302214667)) (node (lf 16980517101) (lf 1153042462697816112) (lf 16980517101) (lf 16980517101))) (node (node (lf 792721505079378060) (lf 1089590) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 3959840787) (lf 8486421102795223040044) (lf 3959840787) (lf 3959840787)) (node (lf 1728659) (lf 7969840197942238478356) (lf 1728659) (lf 1728659)) (lf 8389566517)) (node (node (lf 10404224882845061103626) (lf 1080962875541815348) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 102816351084699) (lf 9298167921729048674362) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709622493385) (lf 1153009475872096282) (lf 123709622493385) (lf 123709622493385)) (lf 17249050865)) (node (node (lf 3288670247) (lf 11677384750) (lf 3288670247) (lf 3288670247)) (node (lf 3825606689) (lf 6051207673089068548108) (lf 3825606689) (lf 3825606689)) (node (lf 15906709669) (lf 990879885126402080) (lf 15906709669) (lf 15906709669)) (lf 3457327)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 138550545711156) (lf 3154485291) (lf 3154485291)) (node (lf 11953868503918762827780) (lf 7969732107153134878732) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1908841) (lf 6789194543922755797030) (lf 1908841) (lf 1908841))) (node (node (lf 13624369291) (lf 3408241) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155279) (lf 102258474139678) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947084) (lf 7969786151448175050766) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194343) (lf 8117450201319434911804) (lf 16175194343) (lf 16175194343))) (node (node (lf 117110136316053) (lf 15033171975) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 7600977388355065577518) (lf 99517816152213) (lf 99517816152213)) (node (lf 972894631594852500) (lf 7305631311597431685142) (lf 972894631594852500) (lf 972894631594852500)) (lf 16577667257)) (node (node (lf 1318945) (lf 1135019265209892940) (lf 1318945) (lf 1318945)) (node (lf 139100905971885) (lf 9298194957620464107604) (lf 139100905971885) (lf 139100905971885)) (node (lf 12839492374438441812044) (lf 1153011675298037792) (lf 12839492374438441812044) (lf 12839492374438441812044)) (lf 3178765))) (node (node (node (lf 1105927) (lf 3293511) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 123157785346106) (lf 26941055131661) (lf 26941055131661)) (node (lf 127007486189767) (lf 7305793435686459179020) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175145161) (lf 1153042462026727462) (lf 16175145161) (lf 16175145161))) (node (node (lf 43433863667727) (lf 3416479) (lf 43433863667727) (lf 43433863667727)) (node (lf 62125695688749) (lf 1008919572671741982) (lf 62125695688749) (lf 62125695688749)) (node (lf 12322920481182758551566) (lf 140747018469390) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13577312605488242360368) (lf 1153040264614051902) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 963853893275631750) (lf 98965106622494) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407855654) (lf 8265069185507607035956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384919) (lf 1153018271696814102) (lf 14564384919) (lf 14564384919)) (lf 14020088513050675347516)) (node (node (lf 11208532131) (lf 11543085086) (lf 11208532131) (lf 11208532131)) (node (lf 8523341871) (lf 846766896543399972) (lf 8523341871) (lf 8523341871)) (node (lf 1761487) (lf 7010591498306157215776) (lf 1761487) (lf 1761487)) (lf 3211543))) (node (node (node (lf 598057) (lf 3375445) (lf 598057) (lf 598057)) (node (lf 103915728511141) (lf 126457662455886) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973352521) (lf 6789077437138304417806) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 1153025970023153712) (lf 1958091) (lf 1958091))) (node (node (lf 2214731789) (lf 1105950) (lf 2214731789) (lf 2214731789)) (node (lf 1080961229026328744) (lf 1144052852273938462) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 101553901283135817486237712) (lf 7969714097152671875092) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974947) (lf 1153049061244076102) (lf 974947) (lf 974947))) (node (node (lf 10805780631) (lf 1135001673023848492) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 1144040757645852726) (lf 1531963) (lf 1531963)) (node (lf 53332287348761) (lf 990874387568263190) (lf 53332287348761) (lf 53332287348761)) (lf 14093884496544902529086)) (node (node (lf 6641602578041397330052) (lf 11543167020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139650796044462) (lf 140750105632828) (lf 139650796044462) (lf 139650796044462)) (node (lf 17248821469) (lf 8117423164328507850784) (lf 17248821469) (lf 17248821469)) (lf 3178789))) (node (node (node (lf 7379454317793767374980) (lf 3490145) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189349415) (lf 131956428636256) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758980235) (lf 6789122473134578204686) (lf 13758980235) (lf 13758980235)) (node (lf 1941709) (lf 846777890384609336) (lf 1941709) (lf 1941709))) (node (node (lf 1812127763) (lf 12483354682) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 8265069181109560524844) (lf 12550824099) (lf 12550824099)) (node (lf 51133264076821) (lf 882786896194338836) (lf 51133264076821) (lf 51133264076821)) (lf 8523800663)) (node (node (lf 12550627467) (lf 102263641554998) (lf 12550627467) (lf 12550627467)) (node (lf 846779546229620890) (lf 9371873843126332932172) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101272265) (lf 792718202181648410) (lf 15101272265) (lf 15101272265)) (lf 1157564759124345056)) (node (node (lf 3825541157) (lf 116559910174766) (lf 3825541157) (lf 3825541157)) (node (lf 1441185969377509408) (lf 1153003977374351372) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 15839592612) (lf 8560262115688654241824) (lf 15839592612) (lf 15839592612)) (lf 3375413))))))
set_option maxRecDepth 524288 in
private def p32877 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b4283ec7f710351fce46587f2a0b7416c030507b80c2416c05550798d461b2a83bc6a10ed941d634f8618a0e73cbc41050718b2e3c82837c039007a147c29085550b2a174a442c5710e51213e44288b5109d41b631c85fc8f53010445b87a9018541ae349860c8f2f22cc3cb80608fbb21740d5881f0fb941a614d81eaa0cf412c824872ca0cb219c3dec8b70f79418e2c0807ea09305ac82448ad917e22b43755051835641443e05061a0ba046482fc8690f6722e43d9505d88b615aa82dd04d0f29416607d81369eef058c09e47a19eee1e8282bc34120ab233c405c8b5101522be45a88af0dd5200645f880090d722cc4355053916e1ea2828c8b30fb12d261da83bb1691413e42b904d91721e82825c16d209303d403f50478f4222e43df504580c207343f08794a08715ac3ccc0610f3221b281fc06109c240fc3cb504190d640fe4598858a07b3be41fc503b82de01fa81cc2d30d4a0aca81bc14b02b214ba81ac4ef081e1112819c5930cca13dc27a822f045600b2818c40f080e146a817c671072a1d0a816c30105fe3ef27e3c6af1f8d40ae38786a70ed940a639b83c710fd402e383900aa04f16a43a65025834e17627fdcffb0ed9218e45a8862a0472204429502190522072443c8a5110d3e4639b83c71f21407e39b82ef078a0d8280ec4430c2d232646488150eb31cd43ac86e306c1406e45d88cb11921d5a80ccf2f1175405e39b83af1f2140563368fa4a02722fc43c484b9196212a7cac5ef1f2940461e08ff4a01f1bf43498756a01b03bc066500b82660d1a804c4370c19401e17f851b084600b2802c69b0eb9400e1ca9001857a0ff27ffc47d09d2169c2c94fbf83660dfc77982ff1f7d1f1e45b87c69ffb1e6403041b38cc608dc11c81b2902721d440947918f221fb27fdc6ef06f1226634687568caf226432b4ff98cf63fde2418fd09feb1ccc37f875a8f171e2c45e4ff3899e1af27f8c2330cc93fbe21584a8890b12144314fed90420ff23aec7350eb93fae11c817f06fd3fa61eb82de9fcf1a643ae4fe58e6619c41ca82bd0e860ff47f1c8bd117e208a795cf2b10953f863518f6c90ff1c043ad478d8f1a21fa7efc10902853f763468fdb8e021d5a7ecc5570a5d3f263388fc90ead0b8e27584ed00590b7e171807505bd3f5e3378fce9fab0ae435e4fd38d361cd438083d10eb13f463518664890b22d44674481890a12040164fcf8e6a1cf47e6cf9d1f971cd437e86930eb118462f786109f933e743a14fc787ae1db27e2c20f041217fa77ecefd0ead22563c888950cad3f0e77d8f41041e17fa7dfc30109123efa7e0c09f02fa3efe243802c9f7b11fc23d802c9f770e7434282729f730a6c1724fb7858e1aea7dacf99119d3ece1d5837e9f631bfc3ab4847914a211a7d7c8bd117e227a7d6cef711393eae3438f6c9f531a347d3c7350eb13e9616386bc9f4719f42ff4fa184660aca7cfc6811ed93e767c388c89f0b1cd410f8f849f370fc419f47f58fea3e6645a88849f2f088c1474897912e195a7cac4370c213e4e07982e49f0b0efc15e875f1f0a0a3a7c8c2ef06c13e3e32586550d7a0a0425f4f8d8caa12fa3abc7350ead3e2e46488cb10853e2606980d1012e03b40778dad1a6e060c6be4f87919622ea3fbc8a50fed3e163fb88a511a13e0e0f486ab03d93e0603088110f33226c3cc4f7f880e111a7bec0f5036d3dee026820b053607a27bcc7b31eef22e43eb4f75820e04143794f7385f20de27b8c5370a7a1bca6ffcdff1b52081c6dc4dff840608146e34df99bf237fc2308df49bf3118c22f8df89edf184c234854a8987130c6f484591bf1130e230845d1bc9103620684c30892101c25444c388ca12a2206c4c308193db611686649ed705bc2378f649ed31aa47b3c4790cc9000600580010a0610622a5c04d0a953d96026820d00fd3d8e08181209ec306047afc3751ebb16443324f5b8206059c0904f5984521a1c7abc47d0cc9152e0f6802b089115162a585450de53d560b581ac9ea7013c234807e9c0f381c35b8dfa9ea31d9c6dd4f4f84d602c27a6c32106b93d2e081832502413d2605880b30d0e09ca7a3c36d03013d1607881ac816300dc05847e191721f827a0c2091e813d0e0b581b49e8301340df81ec9e7f013410581ee907322dc41c4f3d8cfa1d3a79dc7350e020f4c3af4f399e6a1d1479bc8bb0f22205445583610ca61baa79ac6450c961bac1b088af116a2062799c0730b053cc627285570a593cbe465881486cf1cd4177870106ce3c2c3ac4f2d9e2e174a795c8cb10ed3ca62668473093d3c9e26685d89e4b0d2c1fd4f2385f20cba790c5570ba53c7e3e088b30f593c760e582b904993c6e23e85929e331a0c3a9482791aa0ff43c7c78f104d3c5e77b8876832f04cc0cb4f158e86192c1b04f1383ba3c4621586049e1f1bdc33883970e7d3c3627485929e0f1cd478648178e6a3c1c3c888bb1e02205c3c588cd1e1b1d6c3ae86d70c861cfa780c3630dba3c02785c8cd1e1322fc40b4f078e6a205446483630dc61d6a782c2ed06c13c0e26685d29e030d94325873e9dff1ea445b88549dfb195c4668897917e225a77dc2ff03d93be64108ef79196232277ac78d11a53bce2c986f106fd06ce2c984f509ee00b20d8c1b100e606ca206c40d08993bc6239843709753bbe039807905cd) (ReplayFast.packedGroup 6 0xe5439f5125890a14ba43cc87910ee1e2c77b91238e7a190c3ab51218362378a88fc61f223b10bc30b51118c5e444288dc47d2199444630b861b0cb21aac7e2cfc5222207a288cc4e90a35445e7ce873ea22b1aac30b51138386077a888c1bf0bfd443e2038444a21b166c83484cd1f933f24462510b8e7e40641b151098b5e4322883c4e70a3544160c18d58818f08d406382b2a207083c0f45101838a07a287fcf7521fb0c6409050fb8dea41a287cc419103e018287bc67d0e9943d645688cca1e719f42fe50f1812e032a877c10921db058409e50eb9dde43a610b835ca1cf0acc15a823103d943960b38120a1c708cc1bc50e1821e0c0c0118180a1bf025c06950dd87060df286dcf75024143660ee8328a1af13a42d3842b0a3543563c187aa827304e4869c7bd0f0d43462d6842b09ce15b428d4fef88f219fc2d68feea19f16943a650cd8cfe3fba864c6830e99431604b900ca177025c06650ab8af21cc283dc70311a2233c4438863113614b430f906b8aaa1cc2834c59b20b319bc39e50498cfe10ac2fe502f8d0616ac3a648b1899a22c2804c6830b621d32803c1850bb13f263c685d29e4316647904fc3991a062c6364f8f821204f27c2c66f0b363f3a7a6c68505bd3d2e431852c9e9303bc0684f39843e195a098c407089104b609681310f021e1a79ac301200d3c56017907a9e0b1a747c74f018e663f22778c7331e71232e3998f14917f012486448b9806e3d22323c6471e6922de3998f00916b1c0c80448b38d363e12206c04f08190d9e1e3836691631a5477848ab8e6a42ea429c5ef10a504ee09d90aa914b1cdc78248a38086416244dc5ef20d5224e02690689123085c824488f8e6640ba446c04d1f8521fe39a887e9103059c7a5487584263d321b2c73706c9045e01881168c1b17bc30641d1806607420e6c0330399073e01981ce883700d420d4419806a106220ec035083902a601780a8814b00bc05240a7805e029a055c02f015504e60218138826f010c09b4135808604d208dc0310235030602080c0818b010406240c38082030a0f3c04503cd107e01a841e83a700cc0e941198062046221dc047087510f6023843c8873011c21c475b8e6a1d6a307c5ef0c1d1fbe45f87ee908b22fc422479b91961e6a403c8cb100d1f3e46587ce801f226c0074833913620ca3f1c89b0fc51e9644d87a490e3226c44747af91361eba42dc89b10b520f644d883c8f0b22cc3c2483191662232414c8b310611f0645987c08f6b22cc3da415b9052056a407c829101d201641488048fa720a43e94849910221223e8c8810fa1195e4528656880b22942024861914a228a401c8b5100520de45a8860903f207c41b485d903e224a420c81f10e120be40f885c9057207c42047fd90ea22423f5c8750ff91fa643a87ea8fcb21d43f2478391721e0a3e4c8b9105d1f1645c87c88f0322dc3c0479d916e1fa2375c8b10dd51e6e45586ea880b20ac202415b8f8a056a030c79d00c11e563cd80608f271e5403047878f260182007c787001d1e263c4800e8f0b1e1400747838f06003a40ec81d105223547d34fe78e6a3f9a1b0c73706c10d8e39b83628e7b1ccc39e47458e661d123a1c7330e85422602490c49eef012c7bb500d80924032841c679211140d60279034a07308a481c4f83809a3e0a7bfc04f1efd3eee1168fba9fbf012c7ef4fb18d323ec27adc0391eb53dbe1078f6e9ec700e47b141e9809a07a20f5c04d03d507b602681ec83e301340f84449809e1122226c04f0899111e0278446888b013c222444b809e112a0f7c04d03dd3bee0268efa9e3316ac78c40b5806e02d2059c0370165049e01c8126824700e4091412180720482067c049019d034e02480d2827f012c09f41438096050a0a0c04b0281034602480d08197012406540cd8092033205bc037016d049601c8124827b012c09e4129807204a20efc03b03bd10b601e842c9e1f1ccc787506d8cea41b2610c67b2105090e12382431841432e0d38de2a1770f5485d47818f02003a864c0cb0132026e04d866489e308e411b86f309e213cc01650c79bae3aa42e88eaca0c3054c01a90609deb375c74083f71ca9214e349860e8ebf1cd434c84bf0ebe3bd442950c581360332861c049009a0ac2860c5ff0e56084c85450bf8c721ca285ec70d0d4618cc80e50bb8d2e1bf43af50b988e6133425f50b78afa1cb285ac70d0ade1cb2859d0630bd942c60b681b6a15713cc85550af88ce11ac20850638afe418a856c16302c21cb2855c5750aa542a6394872b02de0d72853c4e90de542966ec8c830972376a851c9d7034e2a02844c6a30da1404e40e8829211123262f786970e0a232245ed013117923260f2860e902b1ccc46447918f22205239fc7330e7d41de3849076a14318cc365497d87760ed44be509f8e123f1a7e6c3c11f991fc645287f092a30eec4a8509d9c3633ec1858e80a137202c4605099807200ec79150979df20fea84ac223202d1d0639987409e0b088c78250758c661c2c83a509384ae1992848cf8703c20ae41474f878c661a7c36648c98e7e3e1c4644851914a2142847c8c70f1e0fe27e6c7331f9a1cfa830c50120c142360f082aea1170c0c379508991aa3f2a843c70907b942161108387202d420e01b803b05a608a413a508185d60d2c19f507f8cc2)) (q (ReplayFast.packedGroup 6 0x49f609f927b821a042c3795279811e03ac05880b3242a032c93bc4790d624972259c0fb023512ae259865b09551f7607387dd09b949d617d835ca4e70bfc11b837ea4e30594091526f85524972936c1d724d71a042ff4f67885a19fc7b35269805e038c3c352678f261ecc08c52658cba198c2575045864a04923f5c7950fd60b323efc045037241140f3879d0fbe07323d3c419103e1e9a8eac07923a9498e172821704321cc2234c46908954986376851ca4bf196432f84aea4bb1a1c8d4525b903e1eea90bc0fd242d41160198621208949660848f76a2c703d48b182e4a4af03c485852558a2a48ea929c4570f2d494603e82e4a49f3c947f1924d8cd21bdc1c9873ea497196c3318272a4931a143a9524783fe00cc021814b1ff9491628786f2a48711f42575241821e1bca91fc0fb023148f618f8120a4773dd40915239841207a291bc517024548d62a0813ea437486c6f084611bb548ce21692318cfe17fa917c103024548a62b8813ea43748a490d8ddca45b476c08c522b81fa0462914c45f1bb5489e04880b28f731f943dc52258c5e04c2911c0830186029c910d04d0f550976340866504ba17fa90fc4070859487628a8122a4371c846f1521981fe05e409b87c10f95485e04280a502f21f1c3cf5215811e03ac06647599dee3cbc3ac5213904620847848ef70eb1484639b920d241f195c40d88d10eb1483636f86e724173e9c904cf0b06c1481e2408b8ea40b0bac1a58310a4071bd42cc8740a403223c80c9084a3ff2bc41ca8b768dc71b8c1b051fd81fe04d28fdc0db01b236ca8fcc08b018547de07380dd18f947d615383e0a3e71d9c1f051f189fe04628f7c0ef053e22fa315c7950ffa18aa8f6c6710dea1cfa8f4c223052104c62328130a3cf0e141c889e0a36f069c3ae91839e2e176211cc2390b2a460c2ef91e90b5216ac53f8a8d034e46dc469878d0bb2294c8f384cd0b7e29828f5c2f9226b0dfc89a837aa3d3460c2ef82390efd466e3388742a307460c2d28a7f230608e48cd85950b52479e0d38a8d14ee29b41e09146a337460c2d285bf14fe16942d581b1034e466a8f2c1690251473e116837ca33729848e78a52a2bb05b48ae8582a30708e48c185a10b4616d45468a8b0b2a466a8f1cf9d0e85466e1e08a770dfe294c8cd8a6ca3c312e429a5183a3c22a2c53f81b10b0a161c11c8595034e478c8f285c7070628c41e991b51bc623341f0836b0f161ac48c18742a3cb28c41e98de306d21c3437951e38b1208e40d381b11bae28c41e98de307c208cc1bf82f9072628728f0c239151947160af8140a2e7045c7fdc7b30f7d2e3e35486648bab1a6c7d34239971e16942d485ab0b12161c2e185c1234a06c451883b90baa1d243b3837d22e635bc11c82331a3a034c5c2c18f1905175651881b10b2a175435782331ff61d2c33245d5a34a175453f4b2390060c4a2eacb850baa2982432c39b05f21d3c32e837e8bab1c1c09983b914da155c7ec886510c61f4c43d819b0baa02fc2668b22970b2e146fd4b8f8b722e3a8e0c3b923812e3e2e08585234a06c45c787610ece28c41dc8a77026634740a190b786021bca5c7ca7f151628c41dc81b1234a17042e185871bc61da43b583d7171e169c6fd8b85026634a40a08161216d2e3e2ca85b31f5647125c2cb8f099a2e128efc2011ff947762ab85d6a3b71e943db51d985da0e141b151d7877228c28eac07305c9474e1198380a3a33ff48e851c182661c1c8e04ffb87ae3fea8e8c86d0acd473e2668dfaa39b1a141ce874ea3970f048df51c98cde1d0a8e3c109027d47168d289ef140e470e1de8fe4a3830d2c1758340a37f234c462875d0eb6190c36b873c96d704cc1a04b6796d613345b351bd871222da8ddc6850e9d46e60398122a36f46d4518501d8d521c4c80e51b587a621fa8d9c3d5200946c61c688a4a35f1bd43a051ad845209da8d5c229056546a61148664968307741974b3d967a13345a044f185f213c47b951a78f161d12792c3931e4946960d38a7ea3470dc4379519fa33e378a8d0cde31aee0db46eb519f86da35da8cec1e52015466e37a866f23331cf47ce875aa32f09e42538604a32b13c41bf51938e261bca8c8c67f0bf90e5e37b8671072d463e338873ca31b1a6479d518b826610dc29a518982ba04f28c3c1dd0bfd0e5e1cb8744a30b0be41bd4f398d3a3ce28c1c6670cc9460611c837ca2ff187c30c517d83ba18128bdc6f70e8145e6110838f203d45de05f869d052145d60c181871aa945ce0a18fdf02160dea8b8c79b117545be3cb87aca2db02fc34e90b8a2d704cc3838fd989ca3f628b4c66304ed459e1778362a2cb058c0a041ef841a07ba8b1c079035d458630f85fe9ff71abc1198ffaa2bf0dd4332515d80ee06d28adc4e70a394566211851aa2af0be4195426d84da19928aac15f027944fe34c8fe7099a44fc85c51538f661e4a8a8c1dd229f1a04302514d87361d4a8a5c38704420d928a4c6b10cc9451e37f8557228b1d6c78b85d6a2870db41ee4f3589d23ffc2d3817f1e6945061168378a27f06342ec513d85f21bca89dc6f50aae44e63a09137917a175a89ac23307c144ce466878b0e79026604c80d2a26308b47b951118e16444243cc6f50dfe155c43c85d6a25f18bc824512d87823f9a895c6f32253102c21651278ce2) (ReplayFast.packedGroup 6 0x23143c692e913fe3c8497352e992c2282c96e8a0325be4b3c50085c313fa1a3c26a86370d7a1ae430f9049223b25845058709140627f426a868f086a27ec23992e9141241a44618851116212ec88e8a04a5d32704501896114161dbc0d881a71c0d18de384889f113a1e2c42592e313f611cc45884bb140a10bc30b86370de54b8e97189ff250e4b9e50492e58ede40ba971c47d0e123ffc7d590a713b60be41b989f50eda3c3c3b78a08a5c336cc6ed83eb1b814b7e4b08a0b25ba170c50189fd09aa1d944e08a030362069c6fd52dd92c24b6e2dc8a0aa5b305840a052d79186218435c52cf92c24b3a96ac78b0e7d4b4e2c78fbea58f11cc25d529d8c3e1ae24b0c9611406402450486690d1a10d494e8757119a1e2c95cc73f119a0e4c96389f492c34a743468757119a1e2c4b08a0911a61e3446888610fe24ae496989fb09b219ac35e82c713b61a143a9859525821762969c68d0eae23443f88861119a1e2c4b08a0925723c62968c5ab0ea54ae61c1839d13b60b1c3368fb70d7a187c26a84d913fa27ec34184792572094c05085ab095d16c62d88752a59f170450552cd8362069c69452cb84220b72964c1331a914b1e17c878b258a1d5421a912713b608b41f08378a58b10d41cc912713b54b0e8048a08a583069c4e052bf9f4e19441b052bd858e09327dbc66d1f6d4ae60e585fea56f19dc86752b58c5a281294fc5a50ea140262d2873b8ef243da21ac4351406239c475873b13f619fc8048a090dea1bdc4ff89f50af216b4215851b0c0a13b40ec929e8ef71dec867473b8e762824804c67d086a280c80490cea16b1a341da9210a01310d43bc8a028e7710d450186f50dee27fc4fa85790b4213a42db851d0a3627f4214847310f6281c34784cf0e7640243ba8a0b216a28148bec70b0c5e1cba85ac9fd20f616d4500507b886e3ec446888510975402621a8a030dea27fc2bc86db0e6242d4396862f14021c245028437141641ec7d8473b93fa10d450186f513fe15e428d851d0dee27d418c83230de61c3438c870b1402443c50284371d461cec76e487b8efa19d431c85ff064a1cc221ac435141621ec50486f50dee27fc4fa90090ee6281c3348709214e0be44fb89f907124ad44fd859b09b21d0c46188bb108e3cbc842901713b61954340917d255f104c24c500990f6282437b89f50dea27fc21a8a0b0e1217244e081b1034e4abc4ed900920ee281c16f82c71b754abe34081dd1e2617fc4fd8639140e13646fd50099382282411e83951bae0e9c1b489f70de6139c2768a0102864a9243dc435141621ec34186850cee27ec4ed8a0709b21dbc16f8fc5858e39c243dc9c1086a282c3b7874d13ee3f142e089fd0b2a1b5c50081330b5240bc4ff89fb0aae3f64266886310f6174a7e2c4350b86282a418d07307f11e1616383f8886b3f14504867d256e27d437c89ff204e4adc4fa86f913fe3f14504867d20121b7436b88e911ce239447592af0eee23444668a07108e21444308f090d1a19ac26c86b90d7a187c10282c7059617fc2fe89db0826109c0eb85a90ea60e0c1ce89f9076a47641b08171011a1954112849d014a1e8c274859310621224241802d13fa03e425d878508ae10d431352b79f8a282433e90092572234495b886113b60e7c0ee8f3d0bfe1ddc30f8a0725771a3433584d90d714ae67e28a090dae4abc3a7839b13f20ed43ad52b7919a3c2446888611f8a28248048673256e1ddc50382c70d1a136435e52b78dba1d3c1c1839b13f20ed4958c22106c13f1680486f70b3627d47e288cd0f16258450386750c7217fc0ee888f13b53f1636b900f11322814503862f0cea3f1483a500993f6402446692b114121bd44ff912f201e2812958d009119a1b5c957902f13f54abe3bb8899140d40264fd878b256227fc9578a0920124ad686b872120914ac678489fb0dea1be450489f50d0616ac3a992b107360e7c4fc822113b54ace30f82b90d754ac636e875307060e6c4fc83b506c14abe4b08a07255b10ac83652ab87364aa62d487529e271a1c78952a787a6065a952c1331a514a8e3778328a517187c7d382c725162342950c2f925414a7e7de929ea5433c8c194816702454a660ee868104e54a5677b8fa692c3258483486690b361d0c37b9295253227d294fc67f09514a2e43086ba92c34a2c4b090d713f54a7638089f6a5371bb4397529987061d541ca929793b608b41f08f72a5231bdc1c6873e92c32c444b04b139f5a1d5a588c9c107a627da4b0c5550d1a1d74469878d252e27ec346928b16221d744688861252219a4589873f0dee2582589c3930d1a4a2c588875d11a22184948866912c313a494985170072412433f861f0e364a0c30286b91eea0be40e184d512c22c4c24084a89ddb182c776529789b2166c2e94b11a5224a2c334868d0b2a1d0c39e86d70dee3e9c469878d0706143428a85950aaa174c26c8b1113ea0be4941904896232c4417c86f30e3e0caa948c66925224a543a15291a51619a4346859b25224a561c489f8a5231cfc36b86dd1f4e2334784929113f14a4e2158520a5230d8c0b88fff13f54a3e1c48742a51719a4945528d89de1bca8c3c681230d4a2e94389fea5133eb435c52878b32440637a873c8c6f18dc880861ca50b042c08692838e361bca911c18f24454a060b0927f8e3e))) (q (q (ReplayFast.packedGroup 6 0x1bca9c6cf1f026915462a88564a71710f49a7841ca713184c0f653879986077a9c2c4a701654e0e07880b2a703148c0a0537f880e1194216537d88d6160a9bdc0e30922029a9bcc493014d4dde04280a6a0a305240c19051026d4c9e07681b49ff7051c7fd9326a6eb020c06b80c28d9b18e433a86cca0ef1dcc83b5373896a13729b8c46708894dbe04780eb01654db682687c9092a106400580a69173024445c521d82064872929c04724a5070e0e18302a6d7004400c807ea6d30c5c3795367892a029a9b2d27b1eed4d8e42c88570f6a413408b9361800e029a9afc12506321bca9aec14f245502561918f5a8127024c04a8664a5db058c29f858284130824976535b8972030a9acc18f050a03029abc18f23f1499e0189266a6ab00c40a9845f24cd48de08192368153020c24880a8a6a703ac0585351806e03c403f534f8f9220ea9a6c385076222929a5c3b504421d629a4c70107760d2c81e8fa6a68f0e7c92450798cea41e214cc299054619929a2c529026d4d0e07e830b022d094e015844103d5092e125864b04a54d062f081aea67f052407f818320a204d299ec0fd02a613fc99dc11920be15922a3c547021a04fa99cc4c5211148760b4921ca66f131c2224f3380ee3cca99ac5c70906164a10dc21b042617fa999c4c721754cc6273856f0a3d3fee7fd81189ef306ac7bc8118a65f1194263910ea65b022c0604c2d93b2271c1e589c0985730ac1f983ed186930ae61583e918594cae139827901e602ca994c147264f03ec09a532581d64c8e04780caa64300ec01b8278a63f037c98ec08501494c6e0ae810102454c660b281b6a62f059498ac0f1036d4c4e00c806301654c4604780cea60b037c0429304a61f03f4830530d82ca04a2985c13720ca1592984c103024d4c1e06b8ffc906705744195305814a1e863d081aaa607008405953018166008409052ff834e275297ec7fd0f2923be47788f300fd4bee47388eb00fd4be60b38128a5ef018440f841ea50305c478491d8a3cb2334784836299771e743c34c978a2a47923ccc1710b25152e021854b18d918563cc85648a97011c0228cbb192e152c30986150e521cac2a09280a5eb4bb4661c6810bf9152e0228c97008e32ec66181ed004e07142a4854b027d48d60b192349987011c65d807d00f24bd46618541089200a409f52f5808a325c106820f20d520ce08081208aa320cc43645498a921544379454b80f601e42a552f3841a07b2978c10102ba04fa977c6130c2a1ca2976c1bf03bd4bae07980b09c430a3471052e785fe08dc1bc52c58c3a440c30b52b98c0a08542fe4b1f89b2135458f52979ffe169c94b52ab8d0e09e28c0c17f23014a5e00b82f90de23cd42118521223b05a47b1501b8e321bca210c679084212b2502c0f521611b563808fa68c6f0e4c90144f18d32406a0ded11d141618dc50381bd14021b5417c9297140a1bf434988eb11ce1c344fb83bb1f4e23343c584f10daa0e6c9628a08a52f1c3495c46d58daa06f45008637252e281a850c69f21414a5e3868675162318e486046d5a23a282c0de8a010c6e281c94b89ff0daa27d43bb877d1412280c1c9920311763bdc8078a05217a27f45888fe68dab4a5c4ff911d141606f45008637140e0be436a8a090e1a1df450185992556276c44788bb1dee403c50292b98d3e18cc2a28616a55706f4500870d223a239c475839909e30f8427852978c6e281c95c9297141219dc9555297a23a282c0de8a0125720be49738a05201e23343c58435258a449c94b52e78e26239295cc9f50c6e281c3bb877d1412280c4e0911d1416069c1e089f7236a3be4792511d837a447295ac67711d30e6c3a748e589ce1bca0dec1bd138122d688b87568dab18dc3bb8a068da71b5432c86d2837b4b9c31b8a07037a187c45a85b90b6e282c4fe86ff0eae234444392e9256922d645a92e6837b4b9c0de88b58b7216dc505869913f906f697381bd0b6e27f20ded2e7201228243998637140e10d447488e50b72282c37f875711a2233c4668851110e218c3c5912713b619ec95c86450c9219bc4fd847d0b4641247cf84a913fe1a7c20984e5140a22bc21b88b520f618442608535080a11840fd81bd017602f409652b9919a1e2c21a92b8a5d317bc45a52e78a464b9c2e38a0b25d2282497788bb1dee4bb2974d2e90a464b9c2e384830c6e281c3518a0b1406239c4758677204e27fc1e081a70362378c8a3915f25d54bbe2418637140e1a8c501843520d227ec33c91271eda276a976d1b513ed4ba629192e70b8e282c37f8a0307821d6c466878b25d14bae2ca81b30cc94ba631b8a07086a4bac4fd906925d14bae2418637140e1a8c21a8fab13b6449c974c77714114b9e31b8a070ee6170c4fe8637140e1a84501852313ee4b9c0a181410052009c03d807902be11140f481a707724ba43b4861d140a10dc6f952e9a056376421b8a04a5cf27dc09992e892c306c4694463792c2282c31b84ef09ee280497389f70286270409985b90ece4ba69668a02a5cf18dc47388eb25c71bc42c2858f03660e0296fc78b24994b768938faf1f6d1e6e17587070f351f7e10087dea59f069c6fb511d8b82280231bc961141618dc334866b14124b944fd4637a59e4b7496f8a0312c2282c2e189fd09aa1a3c50086370d721af430f911d25c6) (ReplayFast.packedGroup 6 0x52be30f84130bf952b61168399253152a627c92a187060e4ca548a2102fa077495054ab872a27caa54c393072a28844f99461148d529e377872ea94b16742678eb89f033e041ab5499a3f20554a4c54a38e0e3bc230ec04d009e1872a50c66304e9527e1628691291a47a40c283fca93b0ef48bb504fa09e13723c2d1271fc61e1265dc341068a0bc40228cbb03cd526e07e8116a2e745cc09a450b806200d428546018cfe18023c2c3950f095266230916ea92f1a3c35d547f8bde51faa4ac07326051fa67ba81268f131fa43c4508b805200ac84554898ef25222a49c235046200b2a48c4cf27bd523e2718707115d52361d8822306c9459e1d79166a91717bc34a8656a91316e45475487a0a20feaa41c68f2905521635884830cc937561f883f71ba9520e26786b8a90316d453d547583ba51d4012932aa8ff1c0c45747f5851e1fd4307517f8fee218414786bb03c245fa418c223058a20c41b0542585f65092a3ec46b085950961159424a8f7196c3318278a8ab1a048a8945528e951e616383fc891b123435e54738c0a51cc2ff5477870e27c2a3ad151230e51ce236842ca8e311e4257546f87ea0f9c6ef546d8cf23d5aa35c07900e60b728afd45703aa3f048af54698ce6195aa33c21705b95196a139226a8c7059c9175461845a0be41cc837ea2630e648984ff38d1e3fcaa2fc3d728bb08cc1be51d387ae474aa2dc5a5268d51669028a349c8739ec72183f51b7d515e995809104f151562048664a8a703cc05b54518d221aeaa27c62f0c331c2c30c4cab9956374c0c48d4ea89b1024216482f80c220bc26e544b80ee01ec0d653b388c24ecaa24c2af055a1ac485d54479dde511607a81ac9c9339241f583ed1b69392672483ef1b85510e37883710b255106157900d056d09463368250a87f03bc17352b98c0a4ae40ef543d98763624a1dc091016950e67db8895113950de11182ef03ca50d619f828f28671fdc40654318c3e1aeaa17c2331ee550b60c28cac82bb4b640a0815d065550ae3808ef71e5e3e9c3289016a85311f433c915ea7471a449d1542788fa3eaaa12c1d50391407e39f9019203d508e33d822d04e550863468391058e4d22a0fc39113cd50761c4873f11763cbc1da8701202e194488b540d91761944a065091a12241d2a0dc2290cf61992a09cf9d23693f8633d84831fc14f1634d80bf278a3e9a958c69b058a209c3ae5117a22e3e9a8d8d291203246c21c5c2ed07164ac2096c043025944ce3349132a7bb19a4a0951978cfe465a9afc16726bd3de60a78f78a277166489d4f8980923e2240ec70110394f6633493dca74719a49ec42b5831e0ad29a5c3872695414607f9050a72703fc9d1536d81be4db29acc08b26b14b4e0a49392a447035c91151898202462283dc69920f548362c292d28c9b193490654198b5a446aa0ac2ef28291b5634686d4a68705449a153a581ba4e929adc0dd26b54d160a693448153037405454178bce06c29e0c487278150060a78118880b17c4202538981e6500291bc169246d11ee1079388884311ec210504582ce4112974c69525d147ee06e91faa3ef03a48fb48538dfa214a09dc70d0275228e0a388a291371bf444d48938416224a440c039110127e60de89f8a6a71de4884408f811e4d4a988c165245d152e020854aa21f03ac98845b18d0616c27c8c465221d3dfe2328f7e903b0f1c40e8f90a82b08841e38360a8230e141629410a11f0e4c162908f249944ce89986d4a7d30bf49f45413a22e1b529e9d02127a54cee0a9933aa8230ec4418934ca81f0b4c8d6540d9e5e0d82a05c39f0e9d502631c906d0d3e4dfc30b54078eee4732a02c5ab268d500e321864b241540ee10b903aa803084413082e6a7ff08440ef53fd915a202419f53fb82ce48ea2a8c5cb0aa14196021814d0f2d031600580c4855308d4154809a8acf159c8328136a7f31ac426551f181fa054c8f853f782b21e5a9fac67b0d9d001601a88290f2e001420c53f381e64efa77fceff09b94fc682693aea7df0a9433253ed830a4cb29f5c6590cc209ca04fc09f013a19929f4c2fb005948e60df9238a7cf1a8c23c86790cc94f960be802c8aa3116427e848f0aa210629f1c29927c303bc45f53df88e612629eec2c7224e4f6e7d786bca7b30b1435d53d78dda1cb29c6c16503590ad69ab80ff27190ab615a866105590a463488290a7ab19f43a953d391aa1d729e8c8cd1e12459a9e7c6f711694a9e2c984ef0b8d1f4e95387d311aa3cea9ddd3bb09514f3633f84aea78b4f140cc53cb9e2e176a9e4c0ed2175151e2a391c70b254f1e8da92a7278b1f4446953c382ca048c91781070b254f06012802909ea06042c953bf812202c29deca690b3a293a1b3c22306cd4eee34380b109554ee677b8fb09ff703ec7fd523f828e48fa9dbc54d027d4ed68269376a7674bf43135241822249029d8c493275f020c9d74f118cfe3c429d7c0d7014d4eb603c807503594eae01a84591ff94ea60a4818324311e8606f80850f42029a9d3c46700fd4e96045935aa747021401780e70292060c02187870f8e05e29d0c71f1ee94e7e2639214a73b3ff44368568a73720ac03053998e16185a9cbcffd0fb606aa9cac71724f54e4e0c181aaa72317940d8505b831e05e213dc08501c6416c9bd427184e2197413d538f8e3a)) (q (ReplayFast.packedGroup 6 0x9daab5c86110355456a8a82b0aad303ec933556788ba106aa3bc38928ed4d6606d9358a52f007c94b54af8cea52baab2c6ff29cd184637e8610a9f31bd4a7c55638bd62812ab0c14f24cd546e177951b2129532638794c8aa4319c4a90555f9422167450f555d8c3e554aaadc67d2981556646188472aa9555e3c88360aaab13349ef55538d1e135435c55518d161ae23fcd0230ff132c66ee81891961550e0459542aa9f104c30f90f2aa9b19ec16986d0aa97088c1b04ff38cd63fcaaa4c389151d551e16993f4aa8b0e1450f5543831e4862aa0c6a3099554fe26a86bcaa7b136433586bcaa771a3435c54d18d563d62963c4cd258d52be34f94d0a61705349854347808a010c1a352b38d7252bc24e5299a30e4acc94c553982e23ffaa9bc59714a52ce626c8b38a8171a14a055121a1464482a9ac2290d4a0b4c1575533a2a6046aa98ca19073e27aaa0ad41520422354814477b8cee1dea596c69b1659534e17783c729a554be11482b084c74dbc158425584aa098c3324b2d8d322cb21b3c69b06cd54b633f8fbd005a1094254552b845a0b72a94d403222d549e35891a8aa4b104c9ef47138d3e1c4c3168616aa47042c0a15521871e45e480c8744a7bb1a349ee551f8cd21cf2127c66b057e12341274b23964623028c9c4ef23255476110881caa37079440c880b067d447e23986b9223e12eaa8cd27b0285545e82c8f9d1f6154569b78274aa27485425755118d1a44caa87c22311295436241941a91d30e6c7b9865d11d1542e39b822128d311cca34538381224e0a905c3cb0d36088c9055509813e0602a83c2bf0d75225634e8473112954163308276aa0719d42fe52bf9dee3cbc95f55018d321d5a308c6930c2117561e585d4a9ff0e3c8f6517185da45c494854fd81da0332a7dcfe1045a1a94169942304ee48541588b459e8218bc9fa4b3b968a2ceaa7cc59d20b153d6a7a8a3ea9ef0ed440b54f587122a02a79c663090e1224990802c968b2d142678b3e8e231c4437954f18b822a0aa77c3c1233153b69a587eca9d719dc3b8874ca94b0c6c37948979e12529444b54e994320e444f554d9807600e419754cba99628fa221c4430e261aa49624fbb877e17525a3cdad1a6e062464d4b09a9d227aa364c6851f761b242ff4ae395c62c2415e8b30966f2d1c59b839316ed47fea6c91fea9ab535454054e9872a2a02a73c6991f4d53967859166a9c71a8c367464d8e6a1932a69d4032839524e39b8f0929a551c6a498592a217442ca3854e18d1a19a488b46eb8d4a3d62329c8190ca5193632686eb115e4084329c8cf257d1936329864c968f0e241c28b4695d32ba45a3839116152ba61c9839515d1537e3528ff0a9bb3ab4750850119f5536e3388395222d506e352941aa9b30e241c38b0aa4a301dc92854d78d5e3d62a6ac3931431105620a8380a9a7529445654d18c5a1b3aa67c3b306c10d961d98364a92713d427b94930cc951c633c9470a99b32cc6ab81891bbd39ae2e78e6a95c70b1c1628ae2a2e703ec0a39172a9970e1c4f554c98d4e185a8d4c685235151461629450a98f218443e54c58cfa1812a61c2c50d221af2a60c03d00761812a5fc1a707720ffaa5ec1a707720feaa5dc0ed117d52e624480b482e71df40b954b7845246aca209215037e09d2a51c5a32485523e0b381249e3b19d43678f1d0bfd201640288c6a9131a941f0529d87262882885c08f09953cde3da88589603024c05a464787121ccc1d782ef0e0e191c79b873e958b0bbc37a94a282e705cc49dc5b91519105611683aa844b4a743974175a7d21bca0b9c5b913b22b14a44838907661bd433485b902e605d439f88bb1e5e52944608733221605c451a8a570b4611f42da8593291e29ea0b9cac5291216e40b98ac50766177c5804173847a05cc0bac2ef146905ce2ce83b30dea19a41c4873f11763cbc4618861108e442c1b0817502e61954112893b126e10542db8a64a8ff1bd439984e528fd529632986e706c110562678ff305961052580d4890b3a16e4562835f07ba1bd433483890e7e231c3c788bb1e5e2c04163914b07fa396c0c18eef0b6a05046ab4b01a9120d7c1ee85b7294a2c02a51c4e52945105624c849f082a0294a5ac7810f3d52b630f94ac958b2b142dc89d929670ee451a54b187020df417c83aaa95b0d2439754ab84660e041be82ff0602510c32f8489090e5104026802ca54311849cb52298b0248a2562c5b9158a291a8f0c3dd1bbd4036099870723c20672562c5e30bbe522433485b90dea2b1495085b50b6e52ac39f88c3118e21843c794b1201a0fe41a489f314ae299423e868f295a164aa58c1710dea19a4a55873f11761f3c460886313e6276437a8a7b14ca28d427281330e0e1a3c0ce853509724f62a56cfb70c3e4a6aa54c4610f2d4a8656285df291216e42da85b7254132ae6558ddea5431bd427c8a5714ca29ec23e868709ca12a47c88a7b13b219a451a81330e0e4a8439f88c110c614d45b5c43722222a22562d4890b722b1437a86690b3a1cf446188610b6e2dac806c2c713e532ae1b68dd296d73fcc5324ac5a9121bd4334859d0e7a230440585e70bbe16e4a5485b50b6e2dac17c8399295a05747f58ea7201a133c6558ac496d728d4a588a7b13b22884175870716d552c61a48a350696288417c839921b1) (q (ReplayFast.packedGroup 6 0xab2b37c4e90b42164ab36c5a12a8b00e401e9544acd7010c09c52d789d2147a387c4d925ad005e3878017127159a601c803d09d216a429056678cce530200bc01711b544de89b8742accb19a43a1565b876651dc6e55575807200f4ae686f10a4155162748520a49f0e24aa250e78de2147a5c2c3b9249d005e2dc95750ee600f401c93310e1213a428f8721002d185e6b78b851a39005e357806b0022005400b806f00e21d9cb2d85c3088a185c0f690e7288208a4173557580da01ac0da803d00724cc448e88f7034e004c036813f254a245a89cc1a712391c3e49c870f121d3c863348f208e1f01b403885b90e1e16e4aad891d11b6069c036806b035e00e401e85c11262245c37a85990aae55d489c913b1bfa1d9c47e83830b125172b31c3150e9d59861cd9098acbf556c4cd565daab62642b2dc06b002259662e180ccacaf0e6484c52218106035c910957cacab1ddc3a656538cfe5302b28c7790e993f3e3348fce910b1de4442532184521a14990504fa75e12e48275307805e0104983564f8f724d0a58ec3c107662c72b26c0dd2755592e28886f2ac931c045115647834e44eab22c5b71471016602c80570ffa189ab21c29f019557ce82687b32be6029a8edd1db26ed58760b1961cac83114c7fe562781de589a9dad3b50f2558fe07c813eac7b299c535843714b1410622f84dd20821592b1dc185274958e6294861495f7124c1238afaac6f1dcc1ee5569828e55a29fbc45527ed58d6078938cac6703c4b18c16d035958be03281b69e3f3c7c4515221a4420292b16c5d113a158ae2e78a4eac5304047bb5627853e43c2b12c16b21d1588e24980aaac43020c052561781fa585ab0fc16b2889587629f8140ac37039c0d55619808a07ec3c9400980120292b0bc14f022d5856024804d056d584e1dc83af156958461d78a34a2df45bc996560f81da4e32b06d5f11505582e1b683a4ac131bdc39f560782da17a47be5605841e07b294ed29d151d50de3828697078650dab01c07b00fa0d72b00c16b06ba57fe03a8f42abfb29c4547859915054e76294939c96372c6c1dc8a9aabf7083c0f555f980de01ac16e55f78cde2e6e2cd87428d171a2c3478b9aabeb1cac39785710efd57ce0039400abe3069c4ec55ef81ea519a308d00f1f6a1842af6ce051dd617447734415882a0deaaf5c6810c5e17fa772c5cf0b9a3b92af4c2bd058e25ba591cb230e89213e2b787288c8322c442792e88c7f18fc320807eabcf1a8c027804908f2132a83dc47320f51c3e2e085828d4f1a9c387861c9bdf06246f784b91bed4f8635184830d9e4f8426555e58c664e62af1c467246a150401484449863303c7bf8c0c9847308c618820d03d1578638083bb21013f5e4d486f5133a3f5c4d950d5a1aa030a13cc3a504f14f1614c88bea74f0f549e24f9b809e4e9a7cbcf9b1f2d577e23c8407099550ce805943305254366266859b1dcd3a7e0b091c699f33a7c67c85011d550e2e1da838a9057069c86c40c580c21e5c41587ad018a10eaae3c6972b8d577634d8814abb73f2c7da8852aaaf1bfc7d3551b8dba1cfa7cac7031f2905d624481748c9b139437f864ca8731c14a8d4ef187e20a3a373c66d28711b9633695572579128637286d90dbe1b9c778449b8942192424d55d9918e23547835209876a205640a95d90dba4822aeccfa70dae2052aebc3c70da95756334873eaba70ed437155c7878642540f2907d051d4a5617f82370701400e34d90032b8e208436b9294aba332a46e581891a91573e6a88189195954a621385209f2b1a547ca51618e8e458435d50d987723c92847c3b7211d2d061cc946105f22d0486c8f1328c5457e1cc915ea81b1ba437086db07120ed4a019529281a1cfaaa4d549148d573601d80390659572e19493fb065d457e17c94d922bd406633594c29d3b0e0c78c4d47a032552a67bccf70a063a72644cc89032a348a653cca71a8e06246e455c983060feaa5ec387210a41cca5e515fa2be5182ae3d1271fc6400aa07c67b281d543e39b950eab67175c0cc85952b65457e8af9130962f0f4c58b55c591763bdcadc55c38b2e2952ae0c75b2b7f0f041dd89c4ab7b0f541e889c4ab771a1c25455b9877621faadbcf9d0eb940161df90048dc71d743ad86510dc556d646891b2a41f1cd434c8473241d56ce0b88f1aab631a343ae4f2189aa4a1c45e8f20a387069c8e155af8e02534aad6c6a528d956ae3349286a273069c1c49138a2bf0dd48af55a9808e011430855a78cf2537aad2c5a31e35568e1da83891f4e3e7490155a1a26e480aa14d4290b65567e4618861274556762bc872cab3718e436952fd8d425652314d2fd0c5145160d383c12289566623384489e4f069c7934ff3858a3fcaacbc70d0e5d4a2634692891131565633a86390d95564e1638ff2a0e3133483855918dfe2262958c3bf2561563e26a86690ba622f439e48ad85d61be4456558d858a0ff2ac5cf9d29f156267ce8fbaab0f08a494c55858f161d0aac1c34b211d560642884c0aaff0f04523557d81060302abdc141027a55e6386927aaaef39d467785011cc555d66f58e010a02338aab9c39d249155c60b28f629d0f0fbc743553382a603f4a99556f8f6e046aab6c073024145261199148aa2b1a9411482d32a2909de2d4934684c71a9411482d304c6) (ReplayFast.packedGroup 6 0x4400b80cb073257e4037807125f623dc46d8907076e02fc64d8c7d18ba0db40c18c7083d701b400a806b007200ec79181ad002e0e64afc806f00e223dc46d913925f60edc4cd4015802a187c01d803d0c0500567eb8015128e07ac00a89512ab609fcb29899e84ff567c92641eb802e3f5c00a860112a2556c4b8896f12ce259437b868f25ba253448783a5123900de32c876c802b00dc3008017002a259c7eb89a50d22556c4d3866f12ea254492682c51186218435e84d90eea268a01bcfd7002e01ac01b803d00de07ac13f82e5229d09fe30080151fae269400b8967057e255c4aa41eb8c0200547eb89a5002e259c162806b1fae005c03782e51ce1005600a80171fae25bc34789512ab625c437b84cf12ae4f644a6401580d63f5c00b806f12ae0b8434e8951007200ec01e849704fe02fc00a81eb043e0af45e48e6119da38345e3830d28d2230c18741eb92ae3f5caad895d03d6257a24bc9751fae133c25e430f807638344a8803919da0c3caad8497092a1d144a44015802e00e401b801500762fc460e8c2506160a14611427f80d63f5c00b806f12ae0b8434e84730c02004406789512ab600e401b803b007a32dc5f58c8f18a609fc64e84bf092e0914186830f109a469c4af44bd899a16e44d741eb899e19ac4a88039007600f439986f703d61cfc39e84bd092a38741868cfe897b00e401b803b17e20c3460e427f806e00f465b849517d507ae267866b0d3a11cc035860112ea004400b80cf002a01bc46188bb10a2218435e86b90c3e268425e8bb1085e2254a64827f03d6324a4d0c4cf0cd6005c00a806f05020a1444a81e9178525ce37b951e8c03170c4808fd71376556c4de801712e6254492688c310c24e8c33494c30c0216dc4d846018c3e24044dd84d90c0226824cec18d032a345a4cdcf511b5924c6aad8930933314ec2c142499caa30a41248e10932b0ebca1c4991802e57a4162894c931f1d3434283a09303088cae3497592722406aad890092d33bdcad84963807600f4a6086030cce50c2495c67712552406480893092571ddc3a74601807600f4300491d8d0e00dc01d803d13292406b298900921f005c0358037007601bc343822d05ca09d2480c90f077e2402487c92b002e259448e896929f222ec77b8fdd12c52406480891d121e24ac34686f50b3a44cc47b49538796263a48ec017123a254c45d8ef7132225947e9898092a72474aa28595125619a4346803b2a3e1bdc4cc88d110c23c4400b803b007a25944ba860322a2187ca838952933324acaa2859512d7547c36b8898923b2474495868d1332564400b8039007a4cc44b5499989b219a401d803d11a2218483786b8923b59b448e49878b361364773496b92d63f4c4c3492b9fae24aa4cbc69f2bc92656a3d84ac932300f401c84e90b4e14824c7c2232bb926361c7881493130794af0497d8726445a4bbc89912b33e74a8f494f8d1a0f4c8994947aca62672492d5a90c4d245e7978ef7079a1b8a00bc9251262253c48b96571842251c00b86f52cce25644cc941d131d256648b894f002e595c114894712b222ec77b897692b31bd401b803b2baa53e41c1838925562652492c917129e0e7c990491791c2253c4a38017122e1bd4b2e892512fa597cb3082f912b257344c1c349207925f64a78925002e59741dd942b113a2622492c383070e4264b2f491791c2253c00b891705f225f4492838711f924964708917129e0be400b892511ee547447e492585d2253c17c8925128e005c34686990d262644326899b130e263c4c190bd1319264617c89991322265a4cdcfcf002d264637787770cee18ccb31872a924b26cc4a380171322266c5a483872a3a193434686990d2626b44db89a7217a26d248bc01711c226cc4a794d911ee0eec1c189471262598447e951d05de1a4c32689252326245a81ec3bb058e40f47ee528b87763f3e842902111aa21fa4d9c8f72b8a449a4bdc7010712534a4bbcfdd11ed1aee34686ba92b719dcb2a495180da01ac037807111dd253e4a38017007600f44a8955b20da180c4ab897b12ee187c4a786f50d1a4b724a8c9b3128e1be400b803b007a556c30186050cfe18bc4ab956912a6256c4af859d12a23f3a4d9c0171366556c4ac94211321453e73184911851262600b803b007a556c30189590c3e26224d9c03b007a3c3c461888710c23f5c302867f128e005c01d803d1366180c2ce861f131226727ebc03d20d926ce32e8659047a251c27c801700d600ec01e806f05ce180c317861f13123f5c4d983ad211a214a4c4c68d1f6d255e01d803d229d251e4ab89892cd2251a4c4c03d00724cc400b803b130e180c788906d0c3e26044c796670d1a564446888612cda1ae426c8988928f255c4a3956925162562b3ac1e120e94a2e00b8701007a00e401d860320da18bc4d983bb072a1a4ca6d951d0dee26644bb82f909d24a0c28f4959807a41b44db4947928e256400b506f8c3e180a4acc66d0d1a1c0401d803d0c060eec9454947807a00ec3018f110c0a18bc340895309d259b44a3895911a613643c6906eaad300ec01e906d0c0a1a044ae4985808655a24abc017007600f44c2906d1352180c302861f0d02255c3468fb71f5a3f72b39c70b0c661ca24a3c017236a403c4a356718af21df439455c5ab8a005a159c2b31f06))))) (q (q (q (ReplayFast.packedGroup 6 0xd6c0b6832b22ae1bbc1ee87730e5933fe03281ac997b07946474cb79ca6394425c8c98848b30ec1228e1a99271a84a444c8f9f2a3ed4ab24c238dda546239ec64b0ca256dc39e4c218d321bfc3ab8f1720e130767e18195031a34a25f8c14b02692f260a685290972410249fc047127d2f1e06f95f2978705a491d4bb1808e4fda5a4c4932c55269e33d951484c719ec131499b8d46269a04ec09d133523f626788fc937b0104b2649bb8776584a4dcc15f268126de2cc95c2800b051c00244bd85f212f24dac0ef2c8526ce06c93ec9363035cabe49af82ce05a4398424f8caa093a4d5c3c9293d26a601194b6813f027c7b049a788f2442a4d2c68128e9262e32d94f28d931b248e6497f8cda4af24bcc3bb285521e62cc887892db19aca484945802211bc10c904a800b03ec08b4003892200143d180a70006002c009459f8b3e13e4822494384c24fca49fc0e72c8122ae24889308963375c1f68e8083c71e2c78482ed2522192c1b041af8e1a23920d1c011085613b41718fbd015a12c209cc6831ed10076024804f003a120c26586a3125a2484455893d127e403c466878b0272068c0d78934834724f446f893f201e234c3c681e3120613640d185971225078e024804f003a078c49e8483115624fc80788cd0f1604e4032801b00323c340c0893509d21d4c813839b2886048437987170a3904e6ad59069027124fe00e804f0092120c26586a9124d22ae00e804f0092120c26586a9124e1b7400e893d127e013c02488df09064fe44a189ab12da22ac1ea88cf101646744c54943927e246c36b804f0092007449e889911a2218424193f91286240c26c866b298623aa4a1c6d7127a226446781af0dba446c489947f126906be00e804f0092120c0f184af127a237c9fc806500c6006c00c804b1e3226941ce81af03020f7c4bf81a70c2d24fe2df801c8e27359466281891c09135e6b2818f19891346273856f0a39078e32c865b0995007600e893c836b06340ca8d20834701240258d5f197a06242ec41158922379a00ec90b003a134449081150b3204e64d48902822b237c26889211286012402585c7022a357c0da8cbc822b0194031806700d223bc481806500c6006c00c847d0cfe43349218125016211f486684ef1e3605c426984d509ae148c027804d007e012402588d7122624b438986eb124e23ac37e80bf274e31ac64a8c550346078c0f28115027113464908943003a0124025859b099a357c65e85c7036a24fc37b910d0aaa13420dac06500c6013c0da494392420074026804b12f2166c4d3894521b213346af8e3b0b8e250c19b8e8d0e4a13424d3c01d12f224842cd806500c6013c024804b121613346af8cbd036b06d46f7497992f2269c2e349a988fa4334489497f87a60f344bf49a789de006c00c81811e36240a4bcc2f90b8e252e386928c803b007449a8063003219f49a380b1248619f49ea801f0b8e13bc386928d134e0c6ca39401d803a252c2e390f7009e012c277870d0aa6269c39089a8803b00749ea893489a3013c02584d0803b2484485806500c601240258979135e00744dc84d51ac232fc0da81891bf5007600e80670c72005c369825f03bd26be4858979003a007c03380690efe19d4836801703be09ac92185c7085a26b627789a692f30e0c490804f009643dc4d788ff122e26b443b877712f2069c26a85db0b8e155426849af8cfa43dc03280630036006400e801f00ce01a41ce80b12572077c0909243085a17fc27487210a39134627784d0935b43dc34c83cd122e0bb47f3889d119a3c24452836306c205c410e864b254e197c23e88eb12061ddc86184cd1faa24b24d4d3d50cfa007400f806700d243cc919842d03be09ac92149a7809e012c2b784d18e1a154a05dc47309a202ec25f49a580c6006405849a3997a06246af49a1a1ee1c84879499fab563e74ac8499b802208dc9f2499182d214544b889758e1a160a4b8c16924a925be1d383ab06e20cb24b3c71924f5259681188a692c705a4b25923a8f1301143c481e692bf00bc9da483d830604da21cc393072a2772061c7af107a030c005843892bb03ec9a249578806114420e495582ce43f24a8c02f01c61e524a6c459006a039c0aa87929293145c822846b0e4e1c7c919840b26bd251e0d391832b6124e61fb83ed1cad24c606f9376923b11642308ec6921f00c40178bee920f05a4288923a92031a3c4308851099e447a47ec4730d1e12ea47bc287050a38e2473cca1192a0a0c65948e1951e166c541484f8e1a213a46dc011205a3fc2300c221070e533a25ec3990651125e1878de307d63722187c3f71d0d0b8622d841884ff1a1c11780ad04e907ae0b0957a80e300cc8ef406f829a04da036c4d9099e2da2035c39b1e4500f63be86d28073004403f903b04321caa00bc6750c7217fa00ac3352651004e01a849108b243e2008c01711ce3f5c00a803d002200e48a8801280730ec4498838904460054b3380390e861cfc2ca86dd0dea552c40d8f2f10c220841fc83492aea26a434889628023004447e403b87b241da01cc0151176231c797878f06c20fe417483492b99004648080111271004e00b95e913222572008c011002a00e401d8f230732005c036806b00de01c497d82bd11c100460f585bd00da004c09e801500d600e401d8f23035a) (ReplayFast.packedGroup 6 0x561a1e4c3c90ece0be49be85c114794df617c8a2305fa148c0a1937d0266271a9bec2f90b724b3651f92cd138d1a760f284370d390f2617c8a2326960bf44e385b90b82050c51e8133147e271c0d881a71a390f162d3911a87870f0c1e483c513ed0f0e4e083c313894d2e9a583b3075e27129a5c2f9138e0ee45115333871e0884338951b06c1447e165911ea1a7434c09a44998cd6218442384992a9e1ae2990c77325f93eae71d8faa9f0b1bdc7c252fb8d0219924c6c22113194b8e35591a8a57b08841c7881c901b1dc4a05469d817e1a748059433101a1954ac041d3880620a420d411b829603ec184811a83a3084412f82e6801300143db87a50fc6074c0e8805700110006247845901c6137442c8857105241340009366a5731bc428d52ab82da160a8b8c73322e122961d8838511494a9e355944ea06f40dc1fd814902ae14ba948cc711ad20624683518b89ca1c1c8c552098046482293dc1c503d949561e18a34a24b28c40998a76a04f16a48929026a4234f5c28f4b578e021bf437f8b5696cb13645b2520d88be15aa11dc0ef00fd071e0e3823b241300841815207922e21dc2eb51e39e1656c28efc04d041e01fa598cf2d2b611d7e05f875e96532cc42678b28a37313642668a6096cf29fc52784cf14b92d962678afe96c71354509406d80da2d9c5ba406d80da2d9426a8b629b2f360c6c986b71b2d26c665f89b1188d469e32e86592c294676380833ea32b081c9c94d9b9b7e366c1858cdaa32701f403c8582a3231a647d395651f961c045ab462b88ba18aa8c1c6ff233145be26c9182871b1bdc1c695ae9c33386473d830b19e5453e243848900591c462778710a27347146ac5133a9ca3f72892c65b1e19447e430885109aa554c16484bf0976115c8b7510b85da0e141b050fd890e05d286cc59b213122f62ec88bd0e85433e9e895d6a17b572c03c821324760caa859c07306b912363468221058e0ed41c3934b1892484444e848ca1330eec380838905de425e4bc940311764a3a326c6f905da1932843c3950442482283cc66b09b255427d2c6731f4925664ac95909e031a4c780506f876a3e9c78591d8a0b702140bb4fcd81da4cca73ec14d08aa14a42b44e4581c64dda70ac3bb212e56e20f1c38d03c530c634784d518611e9e9bd84910f4d37c607f905a9bdb05a428b937c9b63412438d90d69b3b08441944cb7915a23325acc70b0c5e1caa296c5550a592d4e5ac90bd16a53126110868d058e53b41284c338dba5752452c3fd20e62292618c5d3298e1ae225bc4a104461ccc3348691058a1d0c46188bb118e1fdc43086571e5e1e3c148828f29865144a4689ab07fa0fe406e84b703f65262617c3b9034e0ff2615c427023a00b260fd187183e129c8c84c1f816a02dc01091b897ef1c5c5e149938cd2478cac841a383ae068c28d49398e121cb2125c02f00660b1c12549378c72461a47ac8f520de15e42d084e90a3a44642db8f7f0b6a24dc48a802f12521df443d85a10af213a428e8833183e58d42f649378b6a245449189370b7216842bc84e90a3a44642db8f7f0b6a4bc44918bf7227a264c6158939086e2412615cfff2cde5184a5c4939ac6a49e435a8033120a17b438a8719127236746f68df127121adc6d84939985612f49518e1527e60db449c4c2ba7120c9c6158cb707ee39f2615c3f507e639124c9c5b71efe248c017803513260c941938c1f0bce241421b8c31185e0fcc61b4c1f97fe31242948c4497ef16842bc84e90a3a16d4978811d023e00bc60f8fff1836264c5fb8325064e51142f38c3318760fc46144c1f8b4215e4274851d0b6a4bc488c8c1f2c6a264c2fc83250bce1cc260fc5a1278215e4274851d0b6a4bc408e8bf72626306cb37865b091205d405a802d0bda075438a85fe983702440c04bf7805e264c192832707ba30ac6078bf50a52304a4c9c02f0066306c60f852917ed24de2dc88ed072624da4a0c21306b924de33480330dee49344608803240a264c7e6894091970e241da8fa7119a3c243c587410dba232a47ad06f124641e448685b5122a1c0c21b89371f6218444678ff111e924de2dc8936a0f316dc4824831876220c2837d009125d419e9a587ed12fd418e3bc90cea0971a14867503b87765592819c02f006a11cc33584cf09393ed69748fb51f6140b609991251e75367e2fc8d9ea04718e483c4ff190c61394a3f83390a6932f61e88cbc9faf1bdc9024b418d0208b41cc946103ba2d04a2b4fd5866e45ca7e7c1030301310e3db80048c7f3b4c2488c428023004431f4175802205d27cdc0111f353f0e008952c9f830044a384fbf802252aa7dec01127d13dae008903a9ed300449714f65802248327b0c011240d3d4e00891949e6b004479a4f23802242ca78bc01120c53b1e00890669d1b00448254891802222420d9c01103653a1e00890329caf00447df448180221202728c0111f8138ee0088fbc85c700441714e3980223d9270ec0111ed538360088f52805b0044016407f802201fa6f7c14d2c7133fe67f9311036215e443d4cff99fe0db40d885b907b933fe67f80f501da324c6f383e107ba0dd479182b1295e3d026f3c5b9036133fe6f38cff1bde1dcc384872b0e5217947a14def9bce0f747aa91569bcf3d541b681b1035a1df42c090870e5933fe0088cff0c7e)) (q (ReplayFast.packedGroup 6 0x60c69c53759946360c0c78d3ea3f736ec65181891a7d47de6dd81831a7d307660e8cb51bc606246ac4d8d89224dec3d1841f9052107a689cd13031636323d3c4590f4d35be0a8814f028e3462686cd6f1a193b7e22c841c9daf039c7384c59988e588465f423b809208ea455cd83185222ac7314bb790fe2edc0c6818b18b130965f38ee908ae3b5a5f3c46108a63b7a06cc0d901be039c61240d9980a038c6d940d781b22f9c06b4ab789b2135455b4e6b9cd6321a5f3c0e301ba2f9a06bcc1101ae321a06cc0df01ce03645f54e599c8e0fb472c4c8d9aee32340c78d289ce734546b08c6d2c763572736cdb31b72345c23089849cd706d46ed4e5d9c960fb472e4ceb997e06246b04ccb82aa05246654b2b8c162caa666c04901d601fa64ed1fb23ee3272628cc511cd639ca628c5d10b9a39b2627cccd18a2313a673c211042e0cb2360cce719d60fb466b46bf8d82190c35f52cd8b9e39c2962cb571f4d333e23684070c5e111a204cf0d081205d2629ccdd199e062462940c9819203da816c2b9205a3bd230ec6ab0c394ade6c98dfb03063582816c3f507e23722594ce8f07ee37ea590c14f2059026e11a809b05612c7e35a8b1f16522c82945c0db190d496e6a183f71a413b662298ed8a24b013c232807ea21331e4865c1891a210cbe93d8f41065d103e7c88445081e14826f7c0431bdd331e6b38189198d40b60a981471a4533460a4815719a133360c4818d19993fee9ca813e9ec30a9c91c4c5183163142766c54d0285349e67089851a4d3b160218031130a1e1c27c87bd0b06148c4514e2f806a43e2716c7210d9d09ee22c827a9c4b116420187a69c3f0c744b14e1381c61e1c3cb90530f464dd426680a69b4b3694709820503ee38b2709cda51c3e07ec7254da583f2081c1018e249b4338bc0fb8e4c9adf07ec1038da09a1b36940fc8dc698eb06fc7bd4c6386120c347094c5ba4b6255a062c0410972114c0624c4b840e52a2620c29d162f082c0f44a958dfe40b21e8cb1715420f4454a4b1787aa2c5a24dc0a109350de635483791ec21bbc30e4c3fa3ce283c1c389dc976f34346b7818918e921fe43f8193030e064462d487f8c2e06140c18c6281330a9404c47919386069c50c400da0c21404003800d0f4d18fe3c8863f1d891e46249848f187d120628184951495110e3b794eb0e9a1a14173433f831e3fea124c249067e312c2478c40867f12442498ecc84933b2c62384951dcd091665184b91cd1000e22c800284870924121824485fb1e445db82fd04ee29b217ec3c90f22502c3bc8bb714fe21fc9a385950ede2a3481488d30f1a0bf453085ab14a63c9c4ea42fda6960f245db879128161de453f887f0ede2a3481488cf10c61c0449682fb05fa1bbc17484812a4e281c111869b24160cfc0f28a8508861aa49628a77085e3cc25dbc79112771ddca05487f8f22502c3bb8a308f231e443bc887f256e28c243fc7910ef24adc3c883c913de421481088d512764d2c38085b729ce29823c8c6e50f22005c53f47918f2221fc4ea47918f220f2417e81b1034e21fc51889ef210a408446a91b5151a40bc2e185c114a646e489281431a4121fe37280168f230f243bb876f146227bc9458a8c8dcb0f2443f86e503ba1e44518928b13dd1e460ee86e503960f243c88bb6a0cf0fd41fb8e7e8f234d2c37281dd06360f2479e93d50ef216542d5879113c627ac26c8947137d1e460e58790976f1a344ef8221070e419a372cbb7146a1b94617c76f28151b9643f8bb71462072c1e4934b05d2277c11083870dc92ede43f831b03960f240ee8bb70ede3cf25dbca8d13e61e461108387210a1e444bf487f863624aa1e4c2f907922914511934b10fe1de42dc940b148e27843808bb70ef6290a5dbc779221228dc7d488d110c2564cb22487f85f20f2452286f10dde28fc5db876f0eee291c52190cb10fe187c39793691f4521fe17c934b144621fc46a878f11a2218495d8c2ea1970be49a58a23147e0f245228bb70ede291c43f88d50f1e234c3c68777148615548658a3b259a30be6178a36a59b13642cb85d2985f0be41e48a45144616ac78c9347070627841638c2f138d432e5db82f92696288c51f83c9148a1dbc523887f11a221843bb8a430d1a0bf413b85a913c219b416386bd09b228dc3418fff1836490a5dbc2f926960bf45db8a3f138e06c41ee90ca976f288c2e08a3d138e050c09992cc87930be451183c9148e4d2c5db8ef1a74622ea5dbc2f91de228fc51183c9148e1c04399934b05fa1bc4174937d271228ec37a85b52b4a16dc4e38143147a05c451c875b0266139446788d310c622bc3e8900d176d4e269c4937ca7473bdc43f538985f23bc451f85ad0af210ac95c537d85f2288c1e48a470e0223fc9a58a370cde53e451d937d111e1d0c4f0838322a2077421380171f7a290c1178fa90d1a3eb494c537d85f23bc451f85790792291c37886ef0b2a147418c85b70e5e28e42da861f0c5e28f47da8a408847108c0164ef185f24d2c51183c9148e21fc466878b11a221842e4938926fa16642cd8a3b146e06c49d19048867f233c40588d10fee3bc419f53a3948e172439c861f0c72290c3bf86690d1a1ae42e78de2a6fb223c4f091870c3e18e4521868d27464df44fc538985f20f241ee537d8cd2223c3a189e10706) (q (ReplayFast.packedGroup 6 0x39c46fd8d930cd611cc838868f03520b1488f887c81371abc154809a84af024c79991930e122ca422181d11e66464c6b686b505ce0b94132825f04ce095c7e386af1f8209e49e0858d02e92ca659481d121ed2ca60e8809322ba321c39391651cba2ca46bf8e16990f0744049915d1b8e428c72e8ee71c2e069c9de4aab830a060c6364aa3a5222a8c0c2818318b92a8e63e818f1a2d239e07780388127074481384e901261c2420446ad9a42321c0c78d7288130eac89e83a6867f2ca4738426fa3ee360a049c5c322ca0744813833f0ed61c243568fc7074a024c024826f0a264542137c4e908121482049d027074a0c142bc81b10afa15ec85383150e563974049829b1ac2340495b8e3d1faa3a3a049c22921860ac46d7826f012619942438fbc8d5b1c24853836907b10cfe38481d10eda197c2748f0d22ca144c19f45eb95422a8c5558aa90c822a9a19fc5790e121db435686af0cc2196427c81b1067e485406880d31e9209d403a80231ff64e1c3938e5d1b890cfe0d88617180e358465f8d011b263aec4e083b7067d0a362f588e7051a396a6e3ce071b7536e618d911299d334940ca8c8a993b376c69081911ae52ede6d681911ad125be18283a2923b11e486641d18b86074223fc49317f1097673684c284b711fc9e641d184b636e4693891d1b72096c2f1876f0e4a1c843b287610ece074412e46c18b9e4a8212ec25d0b1e44f433f8e7a84bb0eac79990b10d6a464c173858f0de61f6c64e911304ba1adc67486c0923b096c6dc8d2704b6178c3b78db903a21c943b08f330d6a464c17390b1123a0eac4b7858f29492a965db8aa49b8b4b847238e58954b2aa45568aa3154e3c845524db984b6178c3b787210eca1d9c0e88f330d6a464c1738db901a203340128023046a4dc415794c903d936e679990b122ca392a6d7d1df054e03da6a1cf4124f60cb25b1c5ff0bfa143c9b443a9a8860ea21f5c3eb1b55108e21c89f10722287a207c40f2482108a12dc7212092096a211ce3b0846380a12ecb631431096e392871704ba1d9c47b825b1a6e15e472e428d851a388a12ec5790ede1c5c39281d10ece09740d89093075625bc18d90a684bb1d9c2bc876f0e2e1c9439081d10362424c1d383ab05f252c4922865d0bf907460e88daf0e42330c252876504b932766ea8d43193a36e2674cce9061a0c247044d6d80d201942c14c0983aa00b2603cab71ada133c55f4c05981230141f88c06917f36dc6e983f11b8907460e885e30ede3ccc3b287610ece42c46e385b30d0e3d642c485c3117e4d947254dc79b5e1a1c9214daf83a21c843b2876119864e247cf846b225210b48c3908a9a4f05a49174cd78fb2371c9cb44c399ae349c26185031bd236bc35b8de4a71311aca26440b88d6102c919523d805607b2725c6171c2f272c4e689cf13a23c844eb4ce199c2385c70482011c95349e6938df6a2d3161c33250939cba34da0e8c1d10a261c846614ffb8cb21984a5282749b83099c84948f792c60c74729488d843208ea2f5c8f711cd07462e181d085c7272426c89d084b717ac0d841d18af206c439090490af239743b2876703a21c846618f91299249ac0eb8717248a145c8c386810ede15f43928dd504b60e947fd8665111a0c045db88fb09120b8a48ece5d0fb724743ed41d18af21ad439090491986461c93587252ac6074472e87671a6f34dc6e08ddb07ca373a833d24b18363c32764c4d51215387e70f90da9d87145c742860484d3096413486649d0b05a47ba923d12c53a0e9dd80b29cff419c3ed4e298cb645a266cc6592a090b8e1718e289997332c66c4e7ba482542272ec6b516ce46e426a8a488897119c225426d84b609b2729c16921b5350e6a18e5c9c8f0fdc1f78e829c6f1a1c2574aaf81ee4daa4ddc9bb153e0ed4557468b8d1a1a2a714d5290059382e35782b099d3382c720830b19d135066a08e7b067638a2715c65b29412c7e1628b1e914b0b144524e03805a0b8c2084dd59a6e4b826e3c45d08ae3b0a69bcd371d060fa473f4281847e0a049104c1182c6471a3b1c3bd034e36b215bc21104be444c37941d183a2097c10880ef0412077c16f911304621abc9228763056d036606c8c109adf3b542288ec89a6f0fb41f98e92995f062c0c48cae99b335bc664814b19b1341e6838187030634da683cd7d0316341a6b6cab715712d965b28aea96731ad459d84d51671350e1f783f71d09338670b8ce081b3039406c4c1181b203a40708c109a630dcc3794bb7976e3a0c6a983371c6d2ede5db8d43066634c25dbc335067638aa30bcbb70c2d34be0c88d6c9a4f36dc35b8e029a0b330c10444c38986335a64ec6b71baa371a48ece531cfe0fd472344c3898637fc69393888fb736cc6e083f11b9d06d663381b51aa51f6607381ab0fb21f6c3cb893f123931be0218d2e90ff039464e46178c2e21fc63781951a09335e66b8cdca5eb0a6416f4e6d9cda3272665c14f19954a2e135826f0bfd43e61b486f29cdb03a49454e17840a07f41018e0f1c2d125601a87970f4612549b3800b21f133866708e0f83e64bd46d24ce183fe081c7074cd799ae1adc6704d279a4e1adc7364dc79b521adc6e34e5387e60fdc72952f78066117497b53a388ae3b129c4c4c3130a3482697c047008a34ba9bec04d041601fa6bfcdb31afe) (ReplayFast.packedGroup 6 0xfbc2cb8b308903314c2fa89a309023a241fb8e60934313bc204856f0b264e244d04c1b99961ab460d8ca488131c3427792430d061a1c2044b1d877a2c7269cc5752af533b61d9957e99c3478c1b14cd78d6a331e2e0877e994b34e46768e65274639ba60dc3f724b63614652808b24312ff631e872a97d7411c4984b658e0228325b1ce0f19c12d5e7678d731cc52c4e0458df095ef173cb0d4af581c6476a575c5c709063c32570d215264a4dbc04784792a4d2a467d48fad0d7518c631881308dcb196432e82ae859f0b44167807e8a670cc4372832a890b1bfc3ab84850a65263e8a78f0c822b045460a41db83b649aa4c3c68d16ae1da658986bc8bef4c0c93845eb874e0e94135832c8a2303740748ca2897b17a492b44ab81c2038c73843cf931e0e9218fc66927b6575218bcc071ce107460a7814919a5027e83e91e88127397419f4039812600e40b48103013e48bc09085110e1244f460d409f813e024c01c921d0b7237b4255409f812600e490e810302d20744384809f245e0484989943b0af6261c47b8b631d0a12f4833409f8072024c0b4922f0b86024c01c809f012e074408190df213e060204fc093062e1c9c30f809f0072144428b85790e1248740b4925903a218bc31e86f311ee0ba418f865d0bee49ec2e183cf1efa382460385eb1ac238f419b8e8e879f382c124824315ea2bcc5488aeb15ee0f3c570469dab9e375a18fc63d0c0a0c7c88943178072144428b870903a20c5a04fc03903a21a743b580930072040c340809e8d3b1c243b686591d8517d65fe818917d5148669f818b1cbd103e3b48d30807316e401c43a99b8e331c8fd86b719d5096e15390de8073024c12d80391e664efc12d80930e120ea435a803924823ccc8c981d1081e1daca328c1a881f162404887090eda163c2c886590cc21abc3798f931c4609cc2fc8e82807300e4049825b075211bc384858f0b864a0c9208c1b0b120244a1d82ff0162018c20740398e120ea4049924103a2096c35a8039214e0dcc60d40398afa11bc384876d0b1e16243578039250614849208e230bf24faa1d1c3ed1cbd096e38483a9012611bc2fa92410e4e49649558f33232607442c7858925061a741b983a304b606021d1c0930bea3ccc2e190bb0b120ea423792ab24b207441d18e16954b35bc1248a4b136e293a1d1c09307521ad423785f50b06163c94181d124b21c9c8c98f3325561a741b9876b0b8642ec2c4870921ee18bc5528eef0746350c19f8c07194e47ec1fb82c71b4e2d92552c6811cf51a762e190bb0b121c248158cd724f643dc55245f58d3a1dac1d487090126163c2c48521248217d404f469d8e12024c0e8876d19ae162432c86af0e9a074404992590b8606c434e4d6d85fe00b2552cc1d15492b1e5638ad50b3a2ae234ed0df0b1237a21e7c3cf0d390ea670383a908fa024c70f80910e1207442c791931ada1cac9208e0302de00b485785829c4702441b881809c3f024c1d485891acd381e82483a98362024c92c81d107523ccc70385c30b1242ec70bc7510a27144c704ce5d19d5381e04983a90b1e464c38481d105210ea670381b10e12024c92c81d10752163c2e185890a421d4492292410a2639741b98181012e33ae6758dfa87530744384872b1c0e1dac049836d0b12163c2c886f31cf60c5433e86810751381e0d88709012649640e8876d0b86162432c86af0e9a437c6f44e038e561bcc0b792749bd330742894d6f9cba3b9a66bc76d0b12497a552cc0715491f663ec939719ae35ba6d3cdc91a520cdc6d34d738d6e3b2a049c5b9012531e6a3b89e1072a2912049c09325ca024c6f48c791e66464c357847d0d6a35cc92e82e69ae731e46b9872703a2459479990b11a06170c70b4d7398f2464c35a80931e6637a470192e51ae5380ea6b82e69ae707446f4916518f2427c79990b10126170ca6b83a71ae6385a6f4c09325ca31e40e885c31e66034485891650136385a6b3c67f248531e67ff809298cf359c69f86b71ac121fe43f8e6c8d5b1ab463381852195319e63c818318cd37960fc8e329b8b1cac7ba935e8a1b0c34708403981e63e4c0338038812716e4286809303a2371479e85b29b8b170c72e81d101261d442898dc50a1a17948ae4dd5997e364c0c78d609b03295469ec4cf14c532866508d3d031e360226bc4d71b2937168b292b69b5f0a7c7a44d7fa05a3bd46dd83f31c9914360e885790a1a187c39381b122ca170c72e92b716b2272c4e489d3139e19044e84d73a05a09ba5b1d0db0632258a4c3c0f30071144e4eb89c9130e2742286c1d116c614342898709062f1cac18b86f29a07371c6cb8183256e09bc35b8d66862f330c3018317191b084c8894b6383a21c24786865b0e562d8c8604c87955635dc69481911bc531366148c4d0d6e311a594c5cf272d2aae5558d8f03163452555c1872209110e2218cee898b13149e244439a061adc680426d84da444a191c3230e55024e04981690e12387a049c5b901250aa673b8cef0a06398a12bc26528a5026e6468aab18f6062468a40938b86024c79991930d6a095c2c3809b0b660b9c17286af23510a46379872b062a42a213cc2c50521026e04982571e6616cc3a5916504f2034404d80cc84f3024c8ae8e5d03a209e43568aab221109e64e688dd1392273c46c89cb13a2)))) (q (q (ReplayFast.packedGroup 6 0x26ec37a920311763bdc4e595b9221a2a824ddcabd1586165c78188771dee403ca048ad88bd72aec277890f0ade1c342aa847d0cf22abc4dd83c1034e2a942f595a703622cb43ae88d30f1a175c2ca8f1b14c614ec1b69513214917ae0d383c107062a7c2f54aa5834e0f0458f45eb88fa0e0c2aa882110ee0fec2eb83490b2a3c6c2578d27154a17aa54fcef7122e44b45b649bb89de0e0c4dd913d0756509c34f89d7240622ec77b900f13a526ee1c189d7240622ec77b8f2f137656e43718a9e957727640d3856f07061554afe95a1151d09fe32d865f1575034e13f80d3067e185a5abc78b111d2c7e2cc85d70f1a46fa560c7350dfa43d48074abb9c5a1b42559c97b16a12abe84187210cf2538a4d9c3b12a9526c61ac807e921f1c34487877f0e9226c4946944305fe0c042448487003a00b24d8c56f121e1dfc386874901260e0c2aa928d151a29b453f86b3a5fe16fc52183b513aa0bf453086b3143a44b4a9b88cd25023172487c70d01261204946890f06d206c451883bb14fe25c697f8de2921f1c349468481012615540d88a7f25fe36ec473831507ba125a473d2ff07060f3c2ca86b393aa481c52145d58dfa482a289c34b1c29136e2b78093070615545368a7f25fe2a2c2cc95a08903024c546430f96ea0c3c0d38ab2864719cc90742579e16175210dc67504ae086c5fe430f96e256845ba42a39576133456042918b3a16645c44257802e41b46dc912a83a32dec1e68ada812716fc2e0856f05220744049825704ce097c3a687211f45095e0e8853d17860a4429f80930d6a148c77782df0ae609f47b882570e423e8c150c2111b71095e50282652192095c72e8ceb09b50a460e8853d11ee1d243a580932c0e14fc29185ab0b12161c12b82a3047a0e746e0829101ae0a8430b8c071a02311c90b8d9285430a841ef42a38d6a0b7c97a827d052e185c60384da8533422414c42658092239a0e8c5bf0ade074212ed0f90749074635a8cc7012613bc12e8265140a148c29f853d0a762f0c0e885b30902431428941d184ca099c11e848b08fa490c6e0858903a20a461518f4884bb0eac1d3870d2279074604d80d706460744187825d0f3e06ac1488c590156114c26a8bf317fe030c5f64297852e0a84332467f9dde549c8ea463d8cd24f6cb3244db9a0226c478f8d6088a30bfc17d83a0812706c404943a3874611440c8819318d9114663d81951a290e8e65a8d59031e363a187c1d120a61ef47398137114603fc66a42ab8806114421e42919b224ddc622427b861e09ea12ec7d50fae1ef4826825d275e136c636425d97e6228c5ff4093812616242ba957b04b909ee1d18e4c84bb09ec14887270e4215bc04985b30e9616fc12e92b704de026c58f8587092e0aac9f746058c0a321468f818f1ae118163028c770312343a302c18503063192221c58901350c8e6718c191aee3314694427b8e1a0a4413d863d0cfe024c253860504d614dc94694a5222509ee69c8093052211bc31785bf121e19fc31e848b0e4e1c842ba870d0d6a110c13d83231556026c04c847d0b82199415586b2921f1c344b84443867e025c557433fa48206041b8928c864727444e584d5067d09ee665890f1bf636ec6718dc9183235dc6948e450406010c3d1827b0f6a37ac9a18d9e85230c8c3868ca50aea13bc0db80750521030e45180c30f850c8e29f83230b12024a191cca51b8e024c3868ca5064615d42b9844289b71f543eb87bd209a4d8409b44438886136c0728ed689b7319c2918c5311461f0c3d781490086365c0498beb20a2313426d936f199a129c0f98b571d8a4eac22e8ee889b7136c7388ca309aa47e226dc14905920b1476289b309b632fa191c323192d2fae6e3852318a6365c5f58c67029203fc09b87bf209a3f1498f4beb98ce052460d80ff026e13645f54cc59146411c9bb483d81fe20f21b1c2e907924d2c1b14ca581261d2466b4c5d89de3c6a629c53f1a05251e1e089468007038c00144c388a6130a287c0e32c45102e287840a984b082c7dc4c1b81be41425b1c67721411236335848c968f025c7e74955820a255241ec14910792cc6334955296470efc80144b3828e12ca2fbc0f10bed2a960878e229347053c66849a18efa408a483c6ed120d22163868884933b18f40ed495f8cd64aca43fc69122fd193e0189532849f193c127401381c6004a2fac0df12bd130e071904e88131bdc59143a9998a38140c28d94862f2d1c4ce8c5d031631f20bac3cd19c103de51d8a3f0b322912049c5bf01261c9c39280f70e1a15d42b7857309de4a3469c8dc5088606c46e38409029e48540ba887f07523c6c60383170a7635841648c251d8910263928d67062a12048d183ce81ef024c392870d0e9a196c9469443062a0f3a049c70d11ee024cb19870d0a6e14fc07b85bf242a05d478d809b04bb301c19f40f78d6a331c3908537012658cc386876f01ee05d637992411c4503de2df9215003a14fc29d85370e1a15d42b785730a463c6c2c99389090e05d412e8b6310fe397460d409381ee16fc20485c103621ad43bf80928903164c9c48aa481ef43dc2ba856f0e4226840d8876f0b7e13bc204870d0ae614ec29f8e5d090203dc04b924123460602240d47d23464f0207bc01d01ee01fc0f98ccb01b215542618481139227644e689d1194a) (ReplayFast.packedGroup 6 0x3fd41b2c8cd061f3c243c5933284b3035c08a825715020964b0683dd2cb50966a7b817115d627ac5398a6920223e748f642578cf6045406b85c71376120c351830f28363a1c10e817104ae28fc33d84830d463a1c0b894f715ae2c74b068dca84af2e945bb8ba915aa2ccc37f825706c90456a7a80d784b20f9c2548e57140a05f40bf86b51eca16442e384b50d4657b445f86c725d64f8c7af94df0cca132c06b89710ff251ac04e93b71bfa305464581151a4a020c42a81950f5122feaf68e57153a22fc6db87191a6251ba4d8c35b136112a61f3825918f22812008c0110e510f9e24082591536395c2e386a30b223d941f386792b4e51b42549243264a577c04e43e789b61a8c0be943b084644f438c870b07ce1b1c9f191572292132ca3581310a36048a1f3c3e70fb630142e58493152e0e544f14a9d87ea314254dc48104b231e254bcdf518262bec6da425984b2137e7f085c684b3096426f8a059d56374c2e88ea69377171ca8683de89bf096433d89bb0cc6197c23e84892656137c1698b4504c526ee12c941b09bf552426f83db12e31fe46ef462b840218aa487c6a52a99239e58e8c2c8ff30fa475e85d11d7117ae115802c84b30964240c4810b9a173c75243e78b9a173c1f98e8a84b309644db83e709d219ec28e85c715d61a8c2eac1032a110f9e07b838914dd0f962ea83e707ca36a22eace4307e236b212cc25909b5137e1da83bf13f1136e7728e010b9637ea12cc6eb0b8e0f7c9f386610cf6490c12c93f50e4634dc2e785cb1c9237720eac1d52b95125e8ea90e8822b12d46fb845f01ae132c2208131022a137a240cdd10b96373a19fc389147d0c3e33d8fd085b3196c32f86d0854346e452942659a1231cc0c48d6a83a307440c58189196507466ab818d18d5034e23786d280d715d42b7870d0ae6034c0e882d917864a3413287770cee256c18782a1090201ac19f44818baa0b660e880d30aea15cc13282d9061f248410d42d985b2034c24b826583a2024c53f41d181a615d438681d104ca0c3c3bb839b0cee256c946833fa1d20dbc39586c322d10c3e06982650e1a0744277913d09020eaa15bcedd1dda38fa132c1d101a615d42b7870d0ae6024c26d8bc307360e7416f8a0505b613bc94682b7234643a41b483010b7e3ddc97f8a311f7e1d24132861715ba2a741dd8d9a85b71dbc84f42d98e1a13bc89e83aa83a3170406985750e1a15cc0e8830f0eee256c13296070bd60b6416982db04360f7c9b5804b067e1ace30b88de8bd70c3c2eac70d01264a3417e83a0892f0e9c240c25f002d0c3e24b81d085230b5416b807e84370b6416d807e83a3034c15c856f01260e0c10d80d3140a1c340498555251a2a3497f81d111ce34e418a8d2907ba28c46e4833512e10746049870d03a24a34546855507061d2435941d181a60ae42b780930706074410dcba116e22b241e0821a83a30e0c04980d3057207442b785550b321bd4240830f2b5e28c20e8cbab16f62b6c0e8821b834e245c7f640d38b8215bc0698a69121e17543bb870d205e15bc2b9821b0baa034c2b783dd052229c22eac0d3121e15bc2aa85d514d21c34277913d07060eac7f08a71139a0f040d385eb0ff229640d3827f14951fe623e94270d121d74469878d1542175a2f5c1a707822e342f5912d0dd6234c597878d0fa202fcad945eb834e2e345c0912d099a4f2a2eac90f092f0e9449b83a684ff19bc2cd84cd1179034e277890f0aea1c3406986770eee4a340d885bf0bd609fc8d1957b06d21fe454189d10782185c7c486d30e4e125a13fc5eb0e1a243c0698677251a0ba43bb8f8707061fe413f85d5078228fc53e8a032026552a2eac383121e034c33b87771f0e1c3494682e90bd609fc3fc8ab115a2175454b45eb8e1a243c0698777205e15bc2b9821b0bd6034c1ee829193760f040d3829093771c3448786770eee4a343fc82e91f0e0e0c4e389d30baa27023fcc6a50da117ae386890f01a61ddc817856f0ae609fc10dc39d043512861de8b1a84ff243c06983dd0eee09fcb0682910766291a148c90f03621ddc6f1427fac1a06c413f86a50d9909fe55a8a9b07620f7c6f140d389de243c38685eb01a616fc13f913d13762a0414883c1153e230445d880b1dee44b47e58b3f172241d40f095e116a10a464dd85eb01a62a0437a829107762aa2148cab90cde16fc55f86990706445c3808aa884ff15bc06985bf0bd613bc4878383052212841e0827f0dea1fe489688cd0f162a7ea7c8a4e8ff32acc5b4427f8e1a2e1c5bb8b930d321fe45998a9f174e17bc7e588d12a162c2c13f941a953f14ec4cb47f988e61a6411180bf0ff22e9c7e588cd1e122a7caa547f9a0ea265c0f0842f05261fe426044a195622b54563909915510a4606985bf0bd6243c1c18ba915ae2e545c48b790dea0a4433783b309421d1445d950f166a09fca0d8b0d2a422d72069c5eb09de243c386838308fa2abc4dd80d313a22a0452e912d119a1e2c8d78aa18b2a510c37940d39376243c55785eb09de1c3429f853b132e2a840d883a5074e529437583dd01a52a865588ad515a2503437a85ef15822a7e17486f293772a0c2f5c90f0aaa148c55d85eb0b7e26ec0d38aa5153e21dc77b91b5225a403c5a98b98953f15544db85d6937715bc2f585bf1576243c38683830aaa)) (q (ReplayFast.packedGroup 6 0x16dc9b78cc9155b187c3178c5095332b0c5678a99155a32f456c4cdf99aa295266cc17314e1335e96288cd0f16334c66a94f920b21bdc50a4cd594de33445454cd3949229347da8a5099a319ac46888cd10c21e2c35c94f91a79332e466878b2392275a664c09b028252540a14c51939e274c4e58fb513b12ac62308ab083471a1c0d1444d8d3611320aed52302b931366288c4c998f0e24a7b4c49870e3122628c77918a12d7e37f8b5e953f16ac54f4cc58082384a65fc4591b1932ce3838ff086f34b9c1bc40c581ba0312315c0330c5512de1c484b6979303745e44ca588aa37ba64ec2b91cfd2636338898c83a711740e94c9993ae0e244e3406b8ae201aa64bc9eb091a29fa648c54d0281322e2e08140801b11640064c89847227524abc7930f92255a63fc5c30efd31eea31872c84c309849654c778b7e4bc2639d189065908c611882dc95a73aec2e88ebe85470a8c5694c6d81a2185a578caf11b4131a662e85c698af334c0c48c5698bf3fdc2e34bb79a0e2edc68b426584ca317c63f818f1a31317e0c2818318bd31965a286c70cc9318e6318c651a5e346a633ceaf1d5a172c7544c658316061c6854c639b9635240c18d8683bf008c0ef4aaf88c2117c76c49bb8aea2abc4dd8dc2980f008c013956d01652e3e2418b8e95a7301c5694c5980ea01e49804093812600e259ec0f526310a0e1418b3c98a70db41d04c518e1a15c43964c4d8e1a1d3c035872c961f039c9d54333866635046a483371c612bb632e907e95cf2b9c57681e5161d0cd61038de48667350419a83331a59311e30995fa988b080497b4c2d8a7a394a60dc3f71c9d2c862e88dca850f139c2a9428385060a1a57dce311c9e0a1465449a393462c8457d814d1991305607d966a95631adc270457582ae2ac22b9c5750ae601fa602c3bb0e02415c7ed430798c633941838cf0850f0a1c6484215842a077a5ffc20d1f05185622f86149677117c2b44b3996722cea59ece2119312ce62e48b3916792ff603a90b297e705bc2c14bf19dee3cbcae94b918e0a2e425f6c0632c5d2e4634b8b9097d7005c12f86cc877f3be41df4bab8b520f3a5d4d16f2b212d8e3bb8b62974f3b4c2948d5e974b4c2409384f71e3511361e593d32a95112e225844c97331cd434d821f1df910a631d842919852e5611581d7232d2e4e7c58fb096bf1c0c3838b5e972307941db82eb069650d2226d03108992e2633882bd043e09322d6c679095d0efe1df9000834715e42d68f110856068a5c3c6ab27312e0e0b98b828c9b0ed43264635a16a028423884ae887f1aa421f8635273109e611183b104f12e064d8872c8a631bfc34c88ca8673139421b870311862304443886328fe4ba47ca83390c3e41ac2984b7b8df6232a5bcc1dd2bd52dde16990392a6a506c9b78f411c552286450945096eb0d2c84744098696102225bc3b1096d2dce1cd892a96e31aa430c4b6f94ba2d9c83d4b6d8dde1cb25b4c25920da10940164b5d89d645625adc5a922312d4e06e8eff23f11876169941b0eee0b622c5d3470e164b8c30e858b21f92d4638586ab120319ac48044a989ca12a244dc61f1f690f3e1e787508823109c2089503085e187c44d4b498dee45c25a2c2332a5512a637c84a8967f0e748e74b35876a47943ae44b189623a6a599c6850e992cb611b82ff03912c7e0159370818f3e0c0634b1b8cb6197c3654b0da3de19dc7a64afb93462c8466f4af183f2080c7134adb9ed2164a0edc1db22492aee10981de956f2aec64e42a3956e0a8a55acab51aea37740c88d2295af0e1c98e4ad5810a022c5f64ad18cb6197c3674acb8e8e1b1c3bf4a05940a3222563ccd927e92b0632e86610d9d0fae0a9811687cb0f946e583eb1b792afe38c8abd82c249f255dcabb030e060c6a94abb9b16062c6884ab9866a2fc255ad1751a252ace5598cf883a3074467494cc900b201439f4ab399ee13f427f8cf4956305340ac8d18955f05540a48d4495533bac6b285291db90a8672e82a0954304744c744db8786136a54fc6832485136e26d89f8953b1bfc54dc70114552a5e334866d13e125c638a86f290ab25c442a85cb0b9a376a549c4571da1021e04480870cad28160c5818d18d126ee0a58d22917f2e3445f8b2e92e3215475b85cf1bb922fe5ce8b55197a2e7a42acebd1d7217446ef47f98b1e44f23d4d41f14291756a1089c489b70efc1de89d889530bb41c294928903120450240d7a7aa035c3bf84a909b6395c0b885d50f52375cb0687f914e61a343348eaf1cae1bfc42a89d107823a6c88b86f51eca34c46d88a6890ab1a340b889d1149e0f048088e9b11a20dd4430885513d650f45a48fa490ab1bfc346866913a20f04808911711a21bdc43092990f211fe68d28ad28f5353545a08b088bab2e945d490a315aa4f1c5ad44df8dea575226dc4a901ae1dfca7a8dd713a258341e083dd1d35132e334868d210d12a606b877f02290f9e274851c822b136caf640d781ae045472b83e715022c240bf8f6513d62a0c53989d1202223343c591ed1e1e29a450c851d223230ac0ec801687cf137c08a425983ae005a12bc671210d078e46681e3126e286208ac257022a035c2e386a304b22bc45b98b7916ee2ac480888cd0f1647b45b784e915d6147433a85d484b3095c06b8a8104b22a4c56b8acb076a) (q (ReplayFast.packedGroup 6 0x34f61e59254998b0ef4ac64c8dac0a4bcc3974c338d5e1db23d0c4930f412fc627f856497333d040df8f8327312b5e56b905a9417020c02080df005e33149cb4a098d621aac7bf447f9a9a11fc6a74a0780d63cf23fac69703ca1fd2500cdd7285a36247ef869c935715c401c452b8712575446188bb118e1fdc797878f1355149629585251ac5149e76d85271ab9180e37986031986529c9b48c8c813f0ec404f89b293ff12fc42895b48beb12342fa45378a6e00e24fec15d1aa127ee0358cf693f34d241a595d70596301446a90cf0f1e521a4bfc9eb268e2862271c4e30de5137e1c484de8bd719b416387f110c217aa457c2c713c51ee61768385076a1a341a58979219e301441095c88c8b1c3417c928c8c870f841be45f58d1a19b41c3822118920b1c8a5897f07f21af41fe81ff08c205542fa41b987364a7a097c3d30e021ccc37b82eb07260d2c4fc9413224e1cfc3a086430c8a3e9c60288cf11aa04bc401880b115e1e3c90283132bc23c940fe81b9039a13ec3dc940093f30d2c1c986f726920fe432192d5104527de1c3843493eb56c477c843493b73c243c58c33136527063b791cc886b069ca3c41bd9732280c4fc8435037a28241c489c11176480caea90690e8227fc50389fb0cea16542748db121ae3b0c94949c193f206f4504838907862fc450541bd93ee27040de8a0113f20f0c5058b99140640a44668f09210a276c4678863101645ac8e089ff04ee27d20dec9f90786282c1da8b99140634f43bb8a07037a0f6c4e081b1034e16fc4fe84d51bb534f64fc83c314162e6450195b9119a3c2484289db2376502c1c189f52582144a69cc4e70e1a15bc26886f30aa60c7441943c38b8227e44fb89c1078628045cc8a0302661c240de83d90362069ca8c8d1c97334b6c4fc92c3086a25ec4fb424f849e2e622f5c97f03964582117c22f0bd534c657682b09a5f0834a244d2dac22291a694c5dd1a2934961c489529a3307ac3964d158b4a0032689c3830e9d34460b891349a1f2884685d1c1146934268a483e087c7506c1f1475f87aa1d7a683c473108e4aba67bc70d0e5a0c5494646478c8e28d2674cef719c31b54ac88a2a98db19a4a9d4b938e1a2e02006c5a300192b662c7840e958b100c21e400d8b7216d40064531953a1d5a278c757079b403c37f8a74801b165400685a1079a2b149bf84130b6e2b3c56c899709e229e453789d714c631b454344f18a622a742788ce08a63299c52c853114752b6654b875d11a22334423878b15b22e4c52a8a6312da2a2a5c9cb5722012b665258a6d12da2962562d48113b229c45478a472a9233b45628a34879b1684006937f0b2a16d41e6877d0b6e265c2c48b9315b229e45378a63150e275c1e08c6daaca233c431918b14652b663be937f132e56fc54e8ad9121e31b40de89cf13a6271465e89ca95b333dc56c4b938b122764aca8c6d19d10f3600685a107992d5e334866f14a52b668cc875b0dea23345ab89e6879b16d420985950b1216dc6448d07079a295453c8a63172625b21e6d5bf079a0e0c8f58ad89a0f32242ca8a71151e295c532896d108e230ca7c4d0388be15ac82f923e9a03197433086ca99fb50fc60e4ce799ce50fa67cc6a52a8d31b6487946118d90cb62fc832c8dab0f4c36a400da0da0032278c6f50cde53e42788a5b13961bfca774cf78ce219bc4f14cf5a3223f2c52f4cf18cea1b3a675c3dd18c531b61f0841516da07ac5fe8c6c95332a6456f4ce98cc2324ca584ce5a1364702006c5a10019338651b90991449337e0b390ff271d335689e90da99a73f1c0de4aa7a906272a14ccf4901de0a620cbc3b9032d0f36b3283cd11763bdc44c95910e022a9a668c6ad1b5e2ada063c0b728a601d40634c519dee56e45184a9b9f52555c54d4ad995b222ec77b8fe70726284a19cc9c30726275a006c00d0bbe0ce261ec2f92036455a1e6d66511763bdc66543398b2a16e42da85b7067232244ea8a8d14a62a2c5368a4314ee1bd433783cd23050ce62c487310b2a07ac19c89cd13ae27644e286f52b7e544219cc339013636bc6434339a5b2340a006c00d0bbe2b0c98d85b50c3e16e42db8b6d187a1cb437d870b0b120ce462883dd190d33267da89d28673162489a8383067130f62c4931b0c3e04a409380730042033404d89cb139e27244e689d513b21a646688fb095871c749fd420f841e350a156cfaf2905031e9b780b5016e0ab401180c6801b2b0c0064acf99da2ab61da89c68d171bd4a70400d8b1217242ef85b90b6a16dc345861f155a2b3c664954907ba0f0461e8ebf1d763acc0068cfc999316242ca91eb19124a7454b8cc919970f04ad84cc9919a1e2c66f8ad9aa3e25cc37a8a14959f33ec7568d89261e3a8254bc68d0d322982345cad90706187c567872d0dde1bec385832d067207741d343398b1216546449461152e1a2c19c875719a633241e08cca86732a3c5328a7b151228d419c8a70999356c466988cd2b0a3352567c383074a0eac3408589045a161c30f85951eda1a246648381159e1bbc66bd0ad24f93326344861f075a18bc66b8a57151e299453d8a89146a29c4337833986721d0a56cc5850e3a4e3c0f5831504ba0eac340831507560e942c3861f1eda1a24567c589190e32244e489cf139a27646689590958716e42ef85890b6a) (ReplayFast.packedGroup 6 0x3452000c5e11ce2000428884ab054900062e480011cee179473a807919de03340058e631ce2360c08b8e6903b613e42da81df149a07d46148085014e1e8c4358e7c83eb13e425293c283bf122c24985f71851076e22f814d1b0603fc095930b26ea076c24982a483b7117c2b28869209a410425a921529fa30a404080a6822f17240008e770bca39d403c8cef019a002c7318e7108be360c07f812b022e076c9859375098e4e7ca7e8c2901024de20edc465080e39d422f8d830b9213e42da937f266e11142458ca326ea12d45a941178b92000473b85e51cea01e467780cd0016398c7388d830f3e414c2da81da801739c422f814d1b0603fc09584fd0aa24c2c2b2800b08064dd44348e69273e413461484ab26cd03367388d830a4614a473480cd185212ac0428493014e1e7c82981db1cc613f465f40cd8a5239a429181651b0604ac078939f194614449ba80cd0916123c05b81171cc503362948e690a46117c0a6816500862d4c25a8f911cc613f40668e0d1cf2311470881df040e07ec7268e27064a34120efc043029a00d422f9042819b01f40f98445080238ba03cce77019a00046c18e77028e03fc73885c902321ec43db90530f4a179473a845f2676148c2948e6903b6398c2478e45185203c49cf851100f235020edd32f1f22328c28884b526ad045e892863103b5000673881df03ea328c2f08e770002045c67740018b6e178473b81f51946077c0008e631ce2172491b8e752c6a30a42498bc91cd216d47c84117828e03ec08b41f583be39c42e480ed24f24f2461484b5271a12ac677814701f63f34734845303ea124c26e8f370231077e27c931119de178473b80cd89fe02ae2f28e748003104c06680012aee17a41544001819a33bc07d81471ce217240ef80ab24f230a400081f58bc239da055ce71019a33bc0a380fb03be02ac22c85c90a22137420f885883bf12d49e48ca30bc239dc08bc117185201e47a24117a45a4ec2066c413262217842f291188157122c2489383185102566dd80891b7600240b88dbb029239dc7388af70faa1f1c2e48d830f4230a45898ca30b6e4852044cd83010f39dc9668087015600244e8808919de15e4a314089810e02248778d3f001205b473b8095000902ae73b8e750b9a00240cf85ed13a1022618280ab011234fc92c8087011234fc7ad8cef1cee002473a84ff1d3e13444e640899cbe021c7ad8cef1cee002407d808911464ca4291833b17fa580c7138e3902de39d44ae85cd20c239a473192ef02610226677814f1cee002404440ab810e0c147ad8cef029e39dc00480ab01131ef43ea808881570024182808721de34fc1d68f5b19de0d2473b8bcd1796228c9948707015613ec27f88ad1cea208c0b783f912821432055c08700123d6c67790ef1a7e053c73b923f012b1ecc3eb808995ee39c2043c08704f6067c1828d7f18a62cccb05408784f600240cf8d7f1386450c2e08e4d138a3f7c69f83370e1216e449c8e270e56024c47b820f0c662752004c19f019a09bc2c481a710fe30a412d819f019a09bc8fd84b31a7e39c40ef8ed7008614840b68e770926025467780091ffa20bc3db84b5000a42ec1828bfc8013033469f816d033e09bc29091fb00863b5c12d81a710fe39dc04a8cef01f630a41a48e7103be062c5e68bcb12de39e4004838307f2209404384ff0e4e39d2004c0cd0a42067c8fd825b12de34fc0b6826f00863b5c0d3887f012a33bc07d8c291ce2124c0ef8bcd1796395400480890f6e500204acc291ce2124c25981df012e040c04a94631102060472a84e91c22103c05581f523ea389a055c7971e2a21cc12183950b3d00264b78e791caa33bc07d8c29179a2f2c28781170f6e02245788e1104860022044c7a510b602ac26e84e1014e090434780890dcd2bc624885f91cc525be10081fb12de3842287ce5519de0c34708850f1cf207ec4b7cf611c4d143e72a8cef061a384439385f92aed021e2498bc72802215c3db84dd09c21e94347850f014e19b4043487f819a067c93c91fa84b7067c06691fb054a033469f819f23f609bc259887f1afe14841b68b4719de162473b8e4d1ce2077c76b804302da124c12d8ffd1e2a1edc11e800521ee25ba12dcaf106a6096c9b1937290ff067c066826f259a162473b44b3805e0a9693c8c2883bf117c22984591cea39a4731810d898e14ec7c840cdac3a04342a7872d019a43b2086c143019b5874014802101f204040848d83030a061c6518e5f1dae033426484c71ce239a4023957925b205046778e7500f601cc06582a7054a2bc49aa84f91ece55da066c1091b060614651810d0216008406680730282153c379416d8292053c69f811ba31233ba061d279194501e6738807b00f217240af8d3f02da39d40b28cef02d605140788ca30a22117c08d8e69048a14a406193750bc24e0c73b848b10fd046e73a8cef023613e427f95771cee129c90f411b88be14447268d3f1a8638446a284b302360c1472a8f4f04d6077a6a2c7bb108248326a1c0fb248e0c2cab74d41828e03ec4c2811903e61eec892884120ba398a43fc4ff17910afe10f82bf10fd33fe33b94de997b19d43be8b10963733fc5fe45ad8c7216b2365ca33151e29e45318cbd150d003600685ec8b5b00f43be8b1b0b4616b433c86cb0d4a17fc130c0f304c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29fc34683c1054a29ccaab88cf1016093c50c91c11459093e3bb8a7f04b63c64527866b13a21dbc541868d07820a94539955711a2218450194510c3e3fcc52e82a7147e09ec7f58921049e1c2c35486192732429c89e90bd057e094cae584f7181227aa127c77714fe096c78c8a4f0cd627443b78a830d1a0f041528a732aae234443094510c3e1fc437f8a7d0bde19f48c385ff13d6072c12742a793a21dbc541877714fe1a341e082a514e6555c4688861119a1bfc12d8f19149e19ac24689eb0d0a4aa453484a914320a9c50194510553187c8c342a78ede2a0c1528a730dfe27443bb8a7f0d1a0f04aab88cd04b63c64527848d13d61a149548a6909520aa450c42a584b63c64527876f15061ddc53f894b04f612344f5868525520a9451682a714060aa611489a4854f3f7446888611fe616fc52e42a584f61ddc53f876f1506274450c87b9145909ee3bb8a7f04b63c64527866b13a21dbc54183c1124228fc1e4830105fe286451694210e023f744f588d1119e1a144c5885110c2202c840827b2a4e4b8c52e8a7d2906182c47e427b950628b47ee88cf10162344430942113d608b450183e11fe6262452e837914f909be40e8a2c84b71d2448f89d10eee1dbc53f8a83078256c446888cd11aa1fc442888611e121e3c12d8a730dfe09bc13d8f0d14d20a9451f816d095225fa152c7490ede1ddc53f8a8313a20f0412d95b111a221444308a7304de171c346874707060a9213dc7490ede1ddc53f8a8313a20f0412d95b111a221444308a7304de171c4668f090d1a1d1c1c1817104f628fc152c39d229227ac0de821f0bd509ee8ec914b2a6109be53f865f090611f452e8a4f16ce19aca4188fd20f6187c217939914f9096ead888cd1e12233c40588d110c221443468383124213bc2df870d129629741208a1904b6197c23e8a4f145a19aca4188fd12021c04840860b14f9096e17483830b26510c0b88b35147d090687e879906c507d614f8b0c83bf0e6c8f541db8ade00e20bbc76f02ed074e6a3873e82f3170401c41778d0a46a42c3874c82db1a341da85f51f6d04d623385dd133102260808089027d045e62d811881a7114c59440c381f6558204ac2e50001021e0358f3280fb0c941044079880600d4023820100c2207cab384d90c55002615381bf2205000600080791b75000604380c309f2045c0ef8d3f01fe010c0fa8e7502de01f476b816d001200043938e79012a034c5f98523026e1f0c0388e1104263334aa18ca281a701f408b81f51cea1c9c73c800908d6034c2338e711cc639a400089d124f2275465184d9274a074c3d6411783ea39d408b8d3f04f601ac8b241179c9a01f476b81f51cea05b40218117089e11ac23784671ce2398c73c8e69006a081c625840300c21eb440f963b04b6328a08bced71c9a010c03e82a903ea39d40b6800900022644677803113a249e46518e71022e076c8b982b50f860d4c2698ffc822f00c403e82a9018613e40b6834b069e526c08b87b680fb030c27c81f51cea0004614813502d2462469f807d1c9a05dc137858282ef07d473a844f08de39c48ca8e7880fb07d473a8135231234fc614831d00fa113c23784671ce239e49c9820103f638445cc8e26826b05e4614808502e207d473a816d001233bc07e81df1a7e090418e844f08ce39c473488ab27261e8c3cf87c120a61f1c09a935b02ee0a94651431d83ea39d406184f9000209bc5f9424183be34fc67780fd02f2398c6148085005e3b5c061816d0012393418e9377082e090402180fd0f6a1f043cb9617069a04d218ec7a3063a1f040ed41df83ea587473a41799852030c27c81f51cea0004235817925da34fa0bcc0ff03ea39d42358ed7018613e40b68009000209bc8c98bf31bda39346778179026a077c713831d26ee122c2168b5924790c763d187b50696585a0bcc0ff010a1efc3e2817884df03fc0fa8e7502da0024291806b026e09bc72a42a9818600240008e7713a2165c2cc89c92192275a061c0090002274406192cd1ced030e0fa8e7501860024154426f84de1efa154c5151399030e67780fd26ba1ec43e382a9010a022c0618c28855300240bc42a5869e0ebc7268e5f12de1c9c73c427b833e35fa043c0871b0509be82687c501be2b5a0fac001001207d44e8425ba6de122cab340878b12021a08bc041127e045c4de8e6926fe398a122c31d0de509063e58178841f05bcb01858283eb174473841df866e076e0a491fc823706fc23d4117894e39c45878e62819b03fc0bc40ab88a6282a04ace7908c239c203cc1b10003000469f8079028a025473a815319de04042da813e812b01e40008d3f0bca36ec0aa814f1c9a33bc080809500f217946dd80011a7e053c6778101028a04fa04ac56d0113150c29c935e80f301e40558dbb011201e40558dbb0012025473a8e77000234fc2e48e710f4214fc61480cd096a058c09f921500524dc412240cd80f202ac6dd80091cee39c457b87d520a617243d08c2901ce47e406140ab815602560008d3f023601e473b809523e2360c0668001001634fa066c0790aaa17b204ac5c90f661f5c0668dbb1dae0252066c0011a7e057c03c8e770b921eec4208e7108be4e045f84095801206aa03cc0790aaa178468a400b82124552000c001012a002c03cc5dd1ce9002e00080950aaa) (ReplayFast.packedGroup 6 0x1da2026c1c515d5012e796875680931494293403f8d360a3c1f8919c803f38d419b8e80803b3aec25c8eb480371a946984019803e007449a804b003246ec025801d126a24ac49688fb003a24d40328063009e019c034876f0ef224f44908fdd119e2354405878f003623bc1a59111124e2624475803f057252fc46f403f924200fc00c804b009a0124a9786b11d921f6a00dc04b007e006400e893500ca006c2998277024500fe00c801d126a0194033835d28161c8c8c340198096007449a8f3d0096007449a892b11f6025449e870100c6006405888e3009600fc1d6801d126a013c026804900ce24b41738fdd058e19b4346942111a2235454888f310c21e3c30f86bd01660d24392871907fe1de430d82a71242249c0d485d10c46399c64f80ab184d02ce00e893500ca006c299812327aa19f428c85fc812b012c00e893512561c243b786311259012e01f801b00323d1c46f809500c601a4032806711de012402588fb06ba0d2c132409591be00fc00e893507360f7400e8935009601243b7809a807f00fc03280630b124d04024804b0d6500fe00e8935016623fc0328063007e0124025806700d2256c496819517da02543b7893d076a56c446888cd11aa1fc44308f090f1e05b4471934711de47640b886b2812b007449a80950e99065600e873b1269025604a91a711d502ce46f801d126a0124025801f0c2e02cc496858912b502ce00e893501660e742c492488167018c03281ad0d6a01240258067036d0076032806300360064024804b00ce065449e801d125a237c0d683c12b6223343c5924d11e602cc30b8181226206de47182e7058e0c5a059c19507ba00744968195127a237c1e095b1119a1e2c92688f311a221840318065035a1a343348049009606dc1b6837501661a741ca929911c506de00e892d032a24f446f83c12b6223343c5924d11e6018c03281ad0092012c033946111c60b9c1638aa2816700740ca87390efe1724496893d11be0f04ad888cd0f16493447982f911a61f4434688d700ca00fc00d817106da163c2db85b50de630f4485891b11f61c2c09181970266249c27c81a5034210dc7da86210c46410c242401d803a007e03280630359007646f804f036e065449e801f12420124025900f119a1e2c0598617075a0074af389030b363e148e488f307060e248f588fe803b0eb44908195127a403c466878b1e1200742c3829311fe4ccc1f188e28527065449e85950cea242c80788d110a21fdc34994df037a02fc8b689031ffe244c37a873d0c6a0a4a059c01f032a162400e401f832a24f430285b70b6a1624485891b0d4e249c8088437032a24f434c8063009e006400f88d110a216b43be80b3120611cc25d863f0bda15e4a3e46a7809e265a302c04f036e181435385b512351a9e21b85b7121518160278049009618120dbc997124d06562dc85c11236019403181b712421a9c493804f0092012c46f81a70b86242c21b8d1f190a37cc0ca87671bb118d60f288fa8c63006c00c80490096025466981810136237a04ac6b500c6019c13e82c5012917d634c82568bd719c44a981bc8bd33f243a145cd8cde5564943459f9662259447e45519dc20f9c88c92f11f222e9a2a1c68f2a7d14e63b7852f140e00e2297c7090ede1cb2290c7090ede1ca2288c10f1ada0602207c0bf081d143e15e89ee8a1b0b140de44e38712288a254c2c5095252b4a1b44b39f7a1bca255c4d91f4912a638282c511921fd47cc864b114112961e488e4846f0f2485341c9846e072223dc5571dc1107e927841e885b1a6caab441f948a105e1c98389141d103e7f989650d1e11cc26784be880f1a6405f89fe851719bc34c87330b3641a446188bb118a211c4288ef70f1a3ca485c8fe7227e1d5c910828b0dbe22521bcc5e11a510d8e40d88d10dc50d4e3368221070e18d462441b59cd632bc0da42a7834e0a9a1a7d52710c2530c0de431d956e07ac69b42e5938e50444e142bf87ba372a15acad31bc509ee26c8946849f36b464d81851af901b61d9806c806f00dc3a641c589ce16a42c9865f0b7e139c38681af0ade26b4268910723123dd42a9898f1efe333c0e28618843f093c13d89d114e6087c51f83b3054e28645168707238220242548bab14d10a9e10f824f2816532c4f5827b13a228fc1d98a73145a04cc1778707210a2064810880b10c623541a0834913fa0a9c5418fdd1f9629fc5b18a7c854f1c2449c8555012614bc17e84e2843f087c1538a18843f09ec4e88a73049e087c84f8a83046628b41dc91cd13d64704a10880b14fe233c33b8b63290a33d2153c24f10ca0e6c2c48750843f093c501821f10ca23a456c83e0843f093c8e689eb057a087c5168a19172229f4385862f0cfa4302152c2df000109ee13d824f09de1c342e08a83239a44f451689eb1432508453f8677162109ee127902f149e17045418a3f04f624ac8dd8c9684f728fc4a582e90e1a274454183c103620e0c035872d19ee28641d0827b23b226cc0b88a030b7e243c5b381eb256d09ee81088d52b6242fc53f425b86925042127c76f1506096c49089d10eee29fc1e0868d054a29ccaab88cf10160a9c51f8a2d238228641278a7d0e16094e7b2913c849f0a9c51f824f04661ddc3b78a83054a29cc12d8f19149e2dbc33e9484849f27443b78a830eee)) (q (ReplayFast.packedGroup 6 0x3c644ea89c905c64062088c2e513b202ac0de869b0372270c1c882bd26922712055c111137e02ac4e381b913860b944ec83b507160e8481088d5125656c44ea4111822218744ea411185ca27643468111045202ac0dc89c303ae2ab43ae88cf101627141ee908d2bc1075e13b89d105ca276434680ab138e06e44e182b9155a0e141b1875d10c22334a9e8f091392442c93b864b0a86272a088c0ab0d121aac4e986b113961a944ea82e513b209dc4e886fd0eae233478488cf10162344430885109aa06e44e189c705da27141e3838522165784a0186552aa6182c25d40ab84ee274417289d9096e26fc342839d138a06c4ab98f3d0b2a075c4ea8fdd11a2211c055865f0d62272c26a8111235a1f6c3918cc30826129c4b689c8822355cc34282970b122cfa055c4b7137e0e744e281b913860bac1a582e513b256fc0eb89d51fba233c405919d03c22344430868d04ee3cf4ab989d10d0a08cc97d8521057254f44e484a30c3643cc1bf897102222e5405545218d0a46b457082b083af0e743528cff05a6503c3648ae103ae2b44a5796052a5d12de17289d90372270c4e2942113aa1a9429042778b4a09dc4df81b913860b944ec895b0baa275213bc68520c506e60dc89bf28164d1c2ef81b9137e502c3bb89d1037226fc1cf82e513b227543468277037a0b144e28fdd11a22184a9e8f19139109de0dc89bf04524d1c1cf82770b5626920dcc5e90ef608f42f484b713920b944ec89d5091a271c3bc81b88bd3274411e82e513b212dc4e485e913aa1a34163953d113a3bdc7ee89c48bd30b944ec89c50bd22dcc4e38221103a2d8c34989d28bd30e0c49544b7937e1a0c2d584b70cb114863bb9594896f0b944ec914d138e0d4c24689c886730b944ec84b7139219bca7c89cd067214844df888f0b2a166c4e885790b6e44641f389cb10f616d44ea8f91058e133c8888986867312dc4e4866f0e72270c19c96088a430b944ec84b7139219bc39c8b41138e2ab464c928f0e7e166c36b86dd13a2461c31c92bf0b6e187c4ea889d154d12de25b89d105ca276429089bf072a47b44e68fef2092434489789cb0c3e33244e745218bd212dc4e88b410a4117a625b89d1138e18f44df85e90a43270c92685208c7b12dc4e882e513b253fc2fa89cd1fde272a2f4c9c7096e274478989cd09be14862d689d4896f1ce425b888f137e14847898b41139a326490145218e72270c19c917a896f12dc4ea8599255a273225bc2e513b256ac92689cd13863ffc2748171198e271c6d8913c87b33ffc0bf929700310b9618982e513ae0e5419c8c99168226fa1a1c2ef06c10c4e2e189cb0686274417289d707b20c4c4e685c1139e3c84320431393960d0c4e88313137e0b944eb84b713aa0b1c34784d50c7a166c1e289c8896f1dcc1ec43438eea0f62189c4b716820b944eb89c307b21dcc4ea924d118a1e34460880b1006230c43086690eea06c44e886f7096e08f446c88dd138a2dd4175834b240a06f418983d70a4227340ed85c3139613542a183430bb6563c1f7859510a90d0e0a995530a86080423182cb0fbe26148e88707068514861ec877305ca1dd44e189d713aa2dd40de86f7249a23143c689d10b3217a42ab85208bd3274417289d72b1e174c4e5927705c512de4e383d905ca275c25b81bd0d5e17a44e183a50dee1dd43b989d113aa19a4aea88c3118222ec463884710063cbc3c789c5075e0d2c902901707f2072c32a82b904e2492c050925d13920b8c2cd849e815702ac92e45e984521abc1ec82e513ae535c4e4866f0eea1c243b989d113aa166cb3284d9118622ec4288f2f0b82273ca2a90a72a320ba49a583610ece170c32885e91396354c29492c6896f271c1ec85b913a219041d882e513ae236446e8669096e46c42cd85991386272478989cc8c831dcc4ea43d98b860f6229bc2c500010f661ec83c5139214844e585370c3e16e44e886410c5e274a29bc7090b821ca401c853687b31afc99089d50b82273c4e682e513ae3c841ec46bf8b72274232cc95b13a90b961728537a6422752172c5b905ca2742290c5c1139d0f662e189ca85cb1ad43b783d90a6e14849eb81bd06920b1400082df138230bc17243d98ede1c242e486b50de60ba41ec86590d5e1d3c0de838301260b14297800106920b7c41889c1138d0f6629c867d0e121bcc3b7876d0e9e0da418a83d902ee0e82290c9c505b6271c29b85210c3e1b9c2e486850d0626fc17182c7210a55ac35f46e78ede16143a645119eea523a00cc0190a2112ce00c84b284830064120422f803208ba371c01917251b7e00c8b808d6700645504573803215ca354c01916d1068e00c81a28d4f006456d40118032004231fc0191361035e00c80d685230064148421b8032086a167c019059d18d600c898e8c6300647d54623803230aa04ec0190139186e00c88da8c0b00644a24527803243f2292c01922bd121600c8fc287e300644c543e380323f021bac0191ed50dae00c935086bb00647b4429380323d4a147c0191e69099600c8f2284a7006478b41b780323b1a0d9c0191d1906b600c8890832b00640d940b38032395a058c0191ca102ae00c8e3a805b0064016407f803201fa04ac0670cf21a8483b836b1ead01a600c8f6480cf0064384825280cb157c0d485d680c7258c195404f8d1a) (ReplayFast.packedGroup 6 0xffc4688383069221849ea85332a7a165428c9147183e2a7c52542958e720f040b682c7047a1a34804825b2b62069c09c843511a20e0c1c8886127aa54f42ca8a11228e16c43d4425787c2162a0b6c7550d6a0b1c13b861f02da02ac1e082571f9623543c7829506821bf43868385034e10d41ff838306921cbc2aa91450b2a4f521a0ca63054a0d241ff85bb21450a5605583c104ae3f2c46a878f04ee187c16386b50eaa1ce41ca83f906920a9212bc0ab02da09dc30f8257203a0d0414a8395071e16ec53e438f878227d21a0c2770c3e095c80e80ab07820b1c34683852b62234446a88610f1e54f421a8e9d14a1095e12b816d068228e212bc2770c3e05b405583c10d1a095c1c3822124260a5421a8384868305b451394210c8a284a14aca63203a2a1a0b6c0ab225a23443f88861119a3c2446a878f02da0b1c33685430f1609dc30f823d0d6a0a541c28341069240f42da8b08870b221410f43418eaa0a9638695f4852b28b44428a33072a3c3c8f68a0d14520be40d7416d852a23e40b68a22852b1c3413b861f0cda0b1c11e868d1fb6234446688611e12150c8428a3f0ae222143978c79130509de33682c70d76227477b8fdd04ee0f044e242778cda0b1c35d89691139096e10f8a80849b039c36041b984a6345413241778b920ecc0d381b11b961d9c6eb408d811a29dc0dc932114f502360bb81b9147a29e41c4824d011a28aa0bbc1b914f628f4384876f0b7229cc13b80390e5a0d2412d86af015628aca5e817713d1096e35a81bd058a096c1524277947a06e453d8a7704ee0d040de427794ee256c0dc8a7b12561c2430e83a105fa161437941b9947a09dc4f48221064629dc0dc8b63125629d41c18693103a28aa13bc32314ee28f40dc82770d4624ac3bb8bea837328f453c832314ee06e414a8389076a16b453986eb037a1a6c11187591176480c9568a66852b0c8c53b81b90cf229e451e89e9071e17ac35282570d2629d431990750d9e0a54a3641b994f229341918a77147a0e141da825713d20ebc53a86fd037224dc50b43af8c5a28ac8c3838d142d0e161918a77147a1a6452d8a2b13424364539435393d2461c50b43238d1a28f41918353099629e44f492bd14550c8e3468a3d142e04e417683b5070a27e4515427784ee0ed433b893b0eee2d8c4ad89e91a2629d42f7848d04420c8c52d427786be1d5450b8277037a1ddc495890f074109de13b8a7a86830d0450b838514560d2c4ca8b6314e90d063b88677101a27a468982bd145626048508a74867b02fc162868f09aa150c44e87f310963e34a4e425b985e285c01c89c10a5e096c51e424d8cd2227445d924d251e137c50b8a67049a27a48c38f130c3e29342cd94830679093645d84df14ce19a4947889d0fda0b1c110824d03963c44526859b2b260cf653982418b6e296a046c3af05de29e453d88071e5e42548b39017210a0f0c0468709096e0904463833d0f1e29d41fd87050682060c18942418cd2493494784df142e165453384e90482429a25bc9e914f219a401c83490696285c49c877514e616bc94784df0b3612da2d7c349007224e43ba8a730e121cbc30f89e9075e0bbc53c866911860cf44308a752aa641e452d927714990cf601c833d069245f219ec8c70f1e0fec19e81e1254d0cf69d4833c8b1702ac0d8876289972d0426544f182fe00b2265c35314f219a451e84cb071227a42788a730b1629345158979113a461c2db861f2906296a2c5c4f114e60d4c53c8a3d14560ed41c484cb13d24f7437a81a314cd13c651e835314f2132c4f4868d14562a7486c95a3096f29347898a6686a728f41a9813914e512362d58a4c86a7516c4f4848d149a1a0c2d78352895711e496f88cc88f33f7451541398eaa13c429888d110c212ac526866b09b2530c0de813908f112ae278853111aa1e3c4668f0911a221843f880ab123212ac51e816d13d228ac3dc9405142d12ae27884ab096e27a2255c4f109562934341853111aa1e3c0558a2b07a6162c96844ab8a622344430868d0955162e1c1843489e329e43208a4d0cd202ac3aa85c9078256c446685c70f164a1c53385a7123911e653d868d015613c446a878f11a61e344688861034e11e44f486850b1616549a38753142e0e0c2898a2a8b1709ec8128a4d09aa49dc52d4479a02a0b8c26c84d5147a293452d867d08f104e62c5823314f614c446888610b921a342e38139171e293434284d91f4a27a22c5ca7b145614c44668f09015628f417787b90c02285c2c589e88a631a3429846418156245448c8ce90c7b166c26c866b0d1a21dc44e88bb0ba6176435e86b921f6118c0ab80e5040a4742276c4ed216d11e623c91488c37135437e92888bd318e467844a5941e28f42528a3a80f71b7c03d80108137026c05544cd899a22c479585d283eb19dc0fa86d08bab4bc48b28c230a39148635a82c7054912de1ce8f18894f0f7c58e8de281432184423866b093e1af405082b92359128e1eb835c889b1dbc6f38dfa871734a42f643638ede1d4219cc38913b50b8e1d989f683731bdc337897c8223117c2318ed4815702ac4eb82e513b20ce445d8ef72b722712055c0ab037a06e44e182e513b204444e3827785da0e1422641d787c22cfa088c2e513b202ac0de869b04ee56f43ae88d110c204444df839d280e))) (q (q (ReplayFast.packedGroup 6 0x177c85383e702ce43fa113c18104ee0284239868f052a0a041a085550ade089c1238a7313a23ec483d840711a229f41cfcb510379091e2cd804b0dae4432113c73308e61a3c3358a8311c229ec2668247221a174c6188a89085e1b6443e861f0e16445432b885110c2089a1a0c281030209dc0508295073e2384541868f0cd6091c21783af14f61c342738287078644f41a088c32a921d0a1a0c70d0cd621841a086b8878723843358a21106625cc96b8d071185091e239868f0cd612ec2cf884d1096187c422878b113a25b424f87430d7a104c1238cc313e50ebe2178b6a873f0a0427c80a108e61a3c14a839f1f6241ec468885110c212ec636842f0c3e0ebc4e88a7d080e1c2c88a81bc875f19ac37f804f1f6223444308c6d040a11cc3478851097e036c25d8431008e211c819859b009625b42af8956873f0a041cf8919122a29cc23c8ef70c790e7e14080a108e60a5416785950e1a1a3c1cf885110c212ec636842f0683187c1a0439f918623444b542cf835e1c341cf83e685030a54050827703020a0416783e7071e29e438681af073f4624165895522f90e3e29185c6859f06042b785c685032a3c35a877f0b2a096c39a84730d1e2f942c48d9314663f7446888d310a20a043c69007097d08967ba90e483b73fcc0de41818b720b3c0ed8709014211cc34782950cd617040c087290c3e520c44e884b097e02e438487290e5a13a466f80ab19ae0f9c2c48dd483030a5405082cf0b82076c384868f0cd61d9c27490a7015606c404b83e70a3e16542c4841312da2adc4248abf114e089204bc105231206d455b90bb012e01cc66a8180859f09dc24582cf06f216ca156c66b055a53e2167c277052a122c1c78a6f0b72096c4db82ce871f16e40508295071e29a42cd82ce871f1ccc239868f0cd61674a7c8be31186211c430865712da127c35c86bd047e104c30f82cf070b330c4f5435582da279a1a3c5c101190b2e8838f7f050d09de05082770cfa1d4cb28873904b61a3c14a866b059605b40d288d1119e2144430880b21724b1c7f992bb0a8602e421781bd0c3e0ae41a381390dfe308483d8b872c7a27b49a395731436290483781711e1a197ca9781e12bc228ba1a3c70d00d60d06acb833d89de07ac2a942cb814209dc33e87532ca21d343b7873904b60a5433580ab036257c419e8df7037a165c2e38a7100d6252c2688d39038a2d6c082837114125422140c4730d1e19ac423885110c2195c24f90b90502150a13bc5a501420a542ca84730e72096c347849910fa409405542279e0a06f2050c27714c60284532876f1bce089c3a885b914ba024c08a422784ee298c0508a651bce1dbc14a80ab0a7207ac2c492b6814309dc53182950cd61a340b681a513ca2344467868510c2202ca6186b9037a187c1138a5f0d564b8c30c8a2708e20784af08a13268e0e7c2ca80a0844f0a54335868d04ee298c0d288d110c21ae430f86bd0572530c0de884702da279434285fd08260d041ce8a39076a09dc531816d13ca0a540d288d1108e19ac43094c3037a1a3435e82b90d72187c34285fd08260d041ce8a390706461c509862105960b2446a878f119a3c24484890522161954113849912be02942ca87a32ca21e5c52e81a986aa06a41fd43418d0a1d4c8d6859509350b3e05581b1259d09de39c829509160b3c29182770b7200e452e859b068216cc23d8a58868309dc2dc8a5d0b3602ac167852300721c2414a85510b120d0449c8cd7256e05ac9938dd4868309dc2dc8a5d0b360a541678523007215442c480ab0e121d9c0d89519156d09de167866b14ca56444668f090f1653e452c82770cd6299414a86ff009e29742cd8ba907ea264a167c909120a296c2da85c114ba2994055863d1dee46d45134295891639742678295054f16e4532424b8496493214ac295099e122c72e85b914ca122c2678a631cba1de40b6904b13c90a56267848b1cba19ac12594f914b206944668f0904ef4934509816d13ca13a42d08755144e0eec2bc851d023e2d0451c8d25237a06f40b884290d0259bc35982cf0cbe0f744d4424b91763bdc0d24241a25a289a0d2cfdd0d1a02ac1e0912d2aae28ac2df8a2682db02ac0b6868d078206944108ef7153506961e0816d052a069453c813914e609dc30f868d153a33841d788d114ce21848249015149a133c12041a587821bfc0d2942104960e541d7838f054d092e1e0868d2aae233478481a5210a04cca1088d30fa2233c431880b0cda0b1c37f804f052a09dc30f8755143e29141e4824b070644d40b8819707e60d1460281e10dd214d4806834716e2298a125c1a528420e3c1a0825a834b0a5413b8a3307821a34aab88cd0f16234444387f10cda0b1c37f804f08c20e5492683fd07f2092c0d081a5040e0d5c4088871124a3ff21a0c3c10d1a555c46788630dfe0a541a084e5075e28cc0998535085e44441c243af872a1a2a1c2c3c10d1a555c4678863150e462c2db8a62868f0fe41a283950c162a1a1a0c2770cda0b1c37f804f0b920a5430f82a714de41242db8d80854f0f04346955711a21fc413b866d058e1bfc0278461072a53841fe83f904961b6c36e81a1034a081c15388f91f010a9eaab88cf10161bfc54a834720850a56804829504ee187c8798739078205b4163868d04b60a9cad88139086a) (ReplayFast.packedGroup 6 0x20cc2918319087a15245ea4247829a2f643928bde843f017402d85f10fc21f2410f883325f22ed427c823f829a10745ec851717a5087e2f98305064a087a113c5f32ae22204182821f839e2efa0f1cc4f19b5076e0a38031008611549ce41d980524cda050c7491a31027e04f85c101b5027e06d80a103b229fc10f809f074e076c11381bc83b7036c0508a3f145a1c244e883b3013e087c1d381d914fe00e40e984a916f229f204fc21f0142027c8ff89eb13a229cc06d8a3f03b229fc0d882c70766076c74d8e4f0ec23bbc93e92c91459076e16387670a42000414f8a00813f027c2e180da813f076453f89d1012e297452781d914fe1a3c06d80a1147e096c19f94d7037a14ac05f82c50dba027a06dca2d01b606f40ec8a7f15061a340e980a1147e096c33495d7257a234446689eb10c21e2c1148681230e187c26f86b914d23c4ca428e5c81b7028406d8a3e83a7028451f81db037a2864176825b0dee087c59b81d914fe19a41d881d283b7078c4f581d914fe076c113d4d7149e170c04b41db84b6286437b80a1043e2cdc51f81db1505078e0508a3f1432096c37b821f166e076453f8669044202ac80f8a2c83b756bc51640a184b628b405089eb03c6089c53989d103b62864672839683b728b411389d103c602844f5825b03b229fc334821f03b62a0c3848039227a2c2444782c70772230c46388610f1e0fe41a4872f0c3e514425181bc844f096c1138a690dea078c51681d914fe02ac4a794f0844f076453f823f266210ac52785bf044d08fe12d80a103c61c34273913d1432087c57481af05d228b40ec8a7f0cd2044c20441e383b229fc2ca81e3012e293c11f82470ade10ac8834247847e1c340ec8a7f014228b410f825b14d21bd427785c1015644f45418ae90e020f4ca70423f83b229fc0f18097149e165411f8fdf18463c6a11fc1d914fe078c52e868f04b6091c53486f503b62a0c0ec8a7f00721c2451689d114e604cc05089eb043e096c58482c707724b7411f87850c3e0eac1a4929b2279091e0ec8a7f03c6025c52783d903b6429c3848a82847f35247f48d3483c7076c2e18a8283b702844f581d902da29fa050c1db1506076453f825b168202820edca2d03b229fc12d870903b60eb41eb81bd2b0628643fc946083b728b48988a190696096c8988a190dee08b451681d914fe2dd41c9924d037a230446386af1006202c3c7920505ca072c8e083b914e60fe42e282b9012e46ac1578a4f24f238ac93741d993a2096c0ed8a3f076608fc54181d913d617d452e85bf14e60d9480841d993a208fc54181db147e0ecc12d81d9037a08a47fc8a5d03c63f9a11fc1d9037a08fc3b9890e847f27440ed8a3f04b60cfc10f89eb074e1dcc2e08a73145a04cc8bc8819101647044fe8a1883b707640de81db090619d48a441db94ba07640de81db07ae41da0edc1d9037a08ccad68a4f13a2096c54183c11fce23343c594f914d2076c4f58f0f14320be40d7867518bd076e0ec81bd046656b435289d104b619ec29281da83b327449908a8304b607640edca19025e28b20ecc25b13a24c8454181d9147e0be44a58a73202223443f8821f126e005c4f58b0903962e220ecc0db06be09f401d40db8446096c1c48a830d3609ba052c1d90c4502861258a18812f025c13b80ab01b602940508a6f121a24440ed86d51451076e2918ef70c7a16d453440a181b616d4245809704ee16cc052873501560284239868f052a19ac0ed859d29f20ab45f188c31176231430f884710a2218432b8ef70f1a4f7c24f86bd047e44fc209838483b7122c13b81db0142029406d870d0d1e0a54335825b150e26dc30d86fd201e187c02588d10aaa211c27793df0826180a0edc0a501b61c34055827701420a54239868f080e06f4355890111862344a7c8f3b1465029613b8181012e0a5405280a081b7036c05541a1817e06f206dc0a10302025c13b8473052a029420381bd0342036c53c41a1852a028413b8181012e0294239868f0a622344466885110c21e2c25d8c6d29f210bc30f8b872c790296347866b151e29c437a94f9055a16749ec88c30c3e27cc42395251985025e11385a10302029411385790142025c05584e907ce44642da91891f2229ec20781bd03422a243858b8719be56720d0c4371aba04cc51a4097814a060405082270b6a29ec2f38579052a02ac1f3911923123e4404b870b146a2a2409984371ab5025e27480ab014a060413b8a8f01421a3c14a90a71eea025c0ad8a2121ca097437b8393193a0c7a0add13d07b9029605282270af2168416740a584ee028414a80a514f23ec483d88d1150e218438589010d56076a06dc4731f6241ec20388d1073e2a1a052c0a1044e15e42e484f908e61a3c14a866b048e1bec3858899009e23d446888cf108e2144430880b097612fc636804701b6115c10285a1223202942099043194a12740ac808305020284347829520f610cc51782c5077630141a282f305e21e22052c66b052a028411382470df6013c239868f1132234442884bf10c231b425d884711aa1c2c47a85790b420f9c88c811308261274041820501b6028414a828120f628bc0b682c5014a48843d1813324a60d440d0815a8503187c125816d06a5091e123832309d244f42558a16848f15e47d888d110c231b430f87290e5e)) (q (ReplayFast.packedGroup 6 0x2eb401a805b176a010c02885ef0c3e4ecc0f981fb040a08045e08bc5177e03cc7cd8b98802b001c2f88169002a2f7422e841d09f201545e793a10245015600a8bdd040e01545dd85f1000e117420e84f90836122c0b4803500b62ed402185f31a4e048c5dc80f917ae12444a68bad0f064dbc0458bae80ab17c4003801517ba117420e84f90836122c2fb8bad09222f5a00ac72117bd001e08480551776017401a881f000e2f6402d8bb500860144030801500fa2f1200ac05b176a010c028881f006a01840f9800717b200545d981690f922f5c02c8baf047611bc5ee961904022f045df829d247101660038bd9002a2ecc0b488290f4620b441c803501122f5402c80f3175a020c9bd40898be217bc06f4015806a207c02a8bbb0012001c5ec87c90fae20b43de883900b62ed402180510be617c42f780fb0f020304030808900fa2ebc5e28083175a03cc00a8bcf06ea2f5c2338bd501bf12e421d401580b62ed40ff81f9002a2efc5e08c7517a1030602a805d1775022602d8bb50012228c29193290f76010c028806100fa2f140448bd12c4e2ee4b0b935d25a60c141a684f90b92083c5e7408981de016c5da932901f62ae419d8bcf17820a7470e923917ba08045df407d840608145e780578e4e2f72004c05b176a010c02881830312062c5dc8baf17a2589c5e280e500c207dc10281fd17822f740048bbe800f01545dd881f0f76016c5da8007176603ec2809400800f17bc02d8bb5105a20e406f8bd5006a207c02a8bbb00fa2ee43de9053106a1ff43f2804300a202240398167179e082c5ee805700c207fc0fc8203177e2f045e281bf0c26311c449827d053a2f445d7818b1572001c06040df8a520aaa02bc5f300ae039406f8bc5175a4efc4a1823d039a2efa044c035105a01545dd807d011204045ed8055006a2eec416807d0b122ee2080c5550826165488c4089a45e2ee203ec7bd00b62ed402185f30be220f407f85290f022f540458085175e4e7c5d64055806a042404484f900aa2f642808bb302ca48bc0808bb880ab042441487a3103e20b401a805b176a010c02885f30be22f5cb1880d501ea03b40788061178a2ebc5d68055040607f4054808317822f3c5df823d0f0201f407d8bb280b3207c41a805b176a010c02885ef08ce3e6c0f9806101ba03a45d78bc5111a01645ee410988b22f5a044c81f0f76016c5da8089247e2eca044c82d006a016c5da80430be617c404480f902061e0412d8bb8820320b402d8bb5008617cc2f880ff04b9022601a8165103e048404485e717bd022602d8bb50086014498c8b3d01aa2f14030820303fa2f3c1928bbe80b702240af805b17a617bc6489189238a58745ea8bb30a462f6422a8ac5269e054a044cbbb23122ecc02d8bd30bde02245ec845b0a02054c416881f10721eec9ae9401177203e47ef8ecd0a462b145ea408982123dda02dcbd70112016c5dd85d12c3a2f6202dc101177246245d9805b178a47148aa810b02362f7409f81cf179e1f8c2fc87b702a1046e8e2852302be016c5e28bd70be217bc10284610d6e18944458839087a32445ea4089a3122f5c02d8bc50bde046c8e291550216022443887e3039e2f7410284610d6e18920e7cbb3027e2f3c10181cf0bf22efa044c11b22aa042c8e28101177246245d987b701122f7409f8bcf0bf205469a18bbe827f13cc9c7408990da046c8e2852323122ecc018805b178a2f5c0748051040a1184044856917b1046e02d8bc517760fdc5e78bdf12ce43b2080d189176600c402d8bc517ae03a4028800b21de49647ef8bbb179e2f6429185d10406117c080886f10da1f943fe893f1ffa073c1058bd5008a2efc5ee811b178104269ca8bde820301442b4405b97ae016c5dd813f17b2117c2e881510a4604045dd8bd717b2174422f8bd900a217c42f7856910ce20e421e8ecd17a904062918bd9021204045dc8bb3267a2f6c68a809e82a3016c5dd8151175e050c7ef8021177226d4113415182862eec0848bb9030a02aa09fc05b177607ac5e78bd702c611ac0a88bdd0a7e4a1409f415182c6039c02885f30be2081c2308151177e084403f823b01e62ebc5d68041005e49a404180892c7e1e020a8c2070066022460892f117722eccb2781ce80b707ac5e781e717b211ac30281b302a22f7419a8211177e459401985ef00b6022402c883e83cf03d40af81eb179e2f5c02885f30bde117c11f937d00fe2f040f98219042201145ee8bbf041600cc445885d0ffa01843ce895101ba079c5d68baf04fa4c8a11fc45f02be17c42f7846d08ca2f745ea820b111620e49c0843c844f2f440c380aa843f116c0a941cf8be60c2c0e7420b8bde081c231862682a717c4280841c82a3082c0d940898a822f54023805100b6115c9cd405d81ce2f5a02dc5f10bde148c2a08bd508ae10f202ac1f703f62f143028bdc80a301445dd8149176a053c5d9810102aa2f3c0ab8bd900ba05142f885ef25e2022491a852309f2145c5ea938b17a5014602e805b0be201440058bb5028e052c5d98bcf2622089c27c87e7103e08fa028c051179e05640a8814b17b22eccb148bb480a32ee402a80510be617c410f8bb302a603f45ec8247111609763c0825b811602145d792791759091e3938bdd00ba016c2f78626843f01742f885ef043e20ec1238bb525e2) (q (ReplayFast.packedGroup 6 0x1454863805a810308140fb8eb10c2638d203cceaf1bae01e402dc09f006a13e40018d511bae052402185c900a234a4757805b187617b428b8ea104923aa422c849526da1f5c42b81ab09ba13840c1869d096a0b240418d8880b73aa475780350bda145c750848f0ada15dc0b48dd700a2172427c80031aa20524021805b0802100c75185b70889016e22c84191c5e1f240f9885700fe138407982c9000100d601a838b006a431c04f40359bae016c2ee8ea91d5e00d47508d27178636240018d5103060524021871b0e161c7c75888f500b2093201ac0c100b63aa42ee8eaf091e116401a84131bae01442e48169000635440a480430246349c5e18029004e362438d808903063ac43ec8ea30fba08140fd84b90101020e8628e5480b7027c6eb805b1d5e01e62e78ea880b7375c0288169000635440a4921d026a362475180c10b0637b4227846f1d423aa4758803500f2386c0418e81040e0fdc1f6805b2726395474d83371876098414d8e34818314f45e1408b92ea2f0a044c70b2b31020e9d09044803f000c6a887271ede007a040ccad1caa310471a40539f2204c491292ef16e1000eb0e800300a6015e61d80e31d51014e0019279002b32b406e8ea880073ab400a8c3b2312000c0408eaf19f613fc0418d8919f603f40f58e8102b2014c751804708aa499c02c81171d41014e0418d8901fa000c07881eb1d0205640af939f00e2152c93381f3040e3834758401583d63a04756815901063624001815f00a63a8c2a68071276e4bc407c8cfb1d52022400a84911d42015c02c9266811300bc7408ead02b213e4a6e8057265e01649bf8cad0f26122c9f840538106362401781eb1d023ab40ac804708aa014c5d88ffd0f2a1e8c3db87fd263a08f4044918919f653749a1949b1c360c142fc82091d6238d43058626811307ac7408ead02b21154017804700a63ff43db80831b1248ac8c48cfa80a7020c6c4808503d6462402c80531d51020e0058002810303c44dc40539d425374712400380065874863400381024b640448ea30102375c0288e8102aa022c75680710182131c997921525e23a84a6e8ea91876020c02980028183022c75680711bae0204028854b25e2020a045cdd71d0205540448ea30102014492c8d89011606ac3ea9053018232b48fc84b52bc50306233933700523dda045d2591b12119c0408dd7030a3ddc0ec8cac8113587404092f11d5a11546eb80470102014496c808280fb01f475740599d0207fc02c40839d5a33ec04184ff1d5e548c195807c8107375c0188e8107ee39540ab90431d0207e40ff8e351c3606fc7bd84b080b3016470d408183d614fc2a7872c80fb34540e9407188be3aa202dc0ff0086060c07390d280b33a0410385f91d61015e023854b265e3a8a02ac05900ae015202ccea908c21c9c75840559aa233ec02c80550a763a8c2918033039611ac2ee87271d620804919802b0802016c06a80510ae657fc6eb405b828e010c3c38839087a181c30592f31c6901666a88cfb08d63abc02c8dd700a2015429d8ea30a46051c07d8043069200cc0e5846b17c2001c7b8872705d23ac4919820100e210040618787182a1f0c27d8505107204dc21e818b0c12182c9fe40599d5e051c07d804302de072c2f281ad00024c543a881fd187609c412180e11e2a499c2ce85971615015e235816324b214fc6c480611bae01448c48cfb029e49fc67d803303963a0484e833103fe4d0c478915280ab00cc0e5846b00c2375c028812b0086052402a8ea91bda05a42e485dd1d5e015c6c481031292049474092a303fe1cac9cb8d7f111a1a7202bc149008600cc0c187a1272e30ec0f981fd00fe03cc72a405599f63aa423580611bae052402180330396014402a8bf30e4e1774758840b0e3e3abc1008071049a48cc37987b70316060c0028e9b1b120c141b9908a80ab33ec0e58e81213a491c621405181ce3aa200acaf52455003e5178a3513be1a4c4c64009842206ca003c00717a617bc0048bd9001e00c44918bb30a2e1c2c5e1400f801e015402c8bbb17ae173c0048bd9013e178c5ef400f80b22eec5eb805b176a2ee407f8183001e2ebc0458056801f01645dd805b176a2ee40c18bd701ce001c5e9800f010202145d680eb0106173c828933f0a4600545eb80591776014457b87d51072039c0038bd300122f64235805b176a010c2f885ef08a6034c21d81f300fa12d46668bc5221e05bc14f829d0665020e003808917a5003e02d8bb501fe010c2f985f1001e1f340414089a70a2f6a041c0591776016c5da8183019901862f292aa80bb178404f400980122eec02cd41717bd015e06e800717a6016c5da804300a217cc2f8878300ae1efc25a84b9026e2f542918f9080af17cc2f890d480132f5c02d8bb5015606245d79279175a00240038bd300b62ed42918529002b4cbc5ea40098ba2117c028802f0012210459d400780b62ed42f88007002a2f6422d821f083610745d9848b09f213f45ed8bd709222eb49b785f7175e2eec68a81892c5901562c48bda802b2f5c00a8bb3000e00d402d8bb5008601442f885ef08b23b7c20d850309222f6c5d68055179e12f45dd80e717be1c845ee8207276501562f8800708b2106c2488bad002a2ecc76f850317b6015425e8bba80ab015c073816f0be2001c22c841b0922) (ReplayFast.packedGroup 6 0x5450980bb142102f62da809e817719bc01a8a210d3216d4038870d20da18e404f856f0e5e104c2cd833d2aaa10bc421884b258d012601a838f002a16b45098a110cde00540698a15006a28845098fb111a2221c42884730b4213a429186990e6a23b43be85792ce6146c1f38a1b0896104c41980ab1f6a41ec21b948b1f2a012420280bb0c3e2f9c2608d5d03f606ec05e812c81a700d451087390dea16b4508955f2a2d005650e80971422034ca0c80351442287450980971422034c2da8a170dfe19a434c8a150dea22d420b8035144216d450b86990cd21bfc50a86f5116a0e0c7d885a3119e218c05980ab02e2005450d918b1419005601a8a210156005433488ed0c0e28342728fb111a61f4446788631016234443086ff0d322a54099900d0fa6156c2ac819d009e54ec1fb80e5017e081465d40d3943a025c50880d3013d03761ec90a681a7030c50a84e90b4e3ffc86b911d2525030e01a8a210dea16645b2897681531ce43bf83a5082e000a01ac5c10152030c50a87090ee61dd43b78a1d143e00e485385c3006a0a3c05581b10f221d9c50783a5082e0ecc6e540cd8b72027a061c0a90eaa05cc04f85c1142e1dcc3b78a1d143e1664ad588c50f1a1e448ee40c1a49e000a054c5b92642287405485c10072027c0d8811481534c8450e85c3012e28442e08a170072168c04f81b10f2238042ab85a71429022e04f8a1500e2285c3c8887880e3022450a85c100e216fc5094071813e287c0458a1100e2029e209906c8117287c23e809f144216640458a0f2b4e02ac3c881bd225a0f048e591c3017e23343e889dd03321e2c1f0822d02e243748d7408b8dea25ec50640898eee0224386892b00d642fa044cb631436256c2ca8a15013e285c2ab8703264228848a280aa8107377468e85291bb1020652a8097151501f616f800100f306f4286850e80e316742e6406f878246da030c755159d014e264805280bf0c6c136405d832a3bca02dc4550221015e33d94fa80ab13ac208405381de1312028c617015500c62bd857d00fd002e0058030806b025c508403186f60c048aa401f860e386200ac3d314190016386806b0e59000e001801524f2015c001c0030b9200140d890c680070014756801319f6007c01884ff1d5e000c6a880fb006a0fac182805d002600140188ead19f613fc03e4035800a3ab4009801f19f63aa422f80031aa2051c3dd88410ad100c60028ead000635440098cfb01f601c499d401f800a3ab40018d51002633ec07d8043003e00c49aa8ea88063000c6a8801319f603ec0a3801f02321eec42080051d5a017c2b5401f800a3ab40018d510a523a8c291801300a65372002c0031aa2004c67d80fb028e2f8400380350b92016c6eb805100aa007c7bc81ab0faa1f5c3de87b311464ca400284e50df20bac1a6879b1d021ffc393831104023ac200fc055006a016c6eb80510b92000c6a8801319f6051c0188043272e3aa402a803500b6375c02885c9000635440098cfb028e114c2308ea31d6206ac3ea87bd11464ca4291801e80ab00d402d8dd700a217240018d51002633ec0a3803100861a740c1818b1b123a6cb1385dd1d520004757806100de0fdc3cb80c31d02216427c850302de3a8423580550e4e386c7588213156233342498c3a80df016c0018ea90d3a114c22c8ea3021a3a82030c1f703fa38d47b08e1a80b7179401a4059834e027a01ac0031aa202ac0d88dd703063624754809f0b9e162475740139d52004c01a80031aa201646c4805b01aa03d407680f1000232b461d818f005e0184756814d08be020425a84b91d463e44750806f0f7e1f0c82687af260e02a415d932c80df004c02c8d8900b6035401a80f5000203b465680f1187600bc0308ead08be020425a807709723a8c222802b000635440c7807501fe01bc03c932d26b209f40f48e3480f300d402d80f11876004c02c8d8901aa03d400080ed195a00bc0308ead08be020425a84b91d463e44750849100ee111420080031aa2063c3d687ab1052413417080790aae2742040c0031aa2063c07f93570f5a1f048329345040a07dc7518eb11ede38d2030c0591b1200d402d80ed01e22b5461d8cad00ee004c0018d510bca01846f684f90a2a3a841249223096a12e43d38ea308024dc202cc05900b74e3401a4059806a16247579311002601dc06a80f501da03c40008cad187600bc249939109f2000c6a880431d5a319c0a6845f17923a8c8188449088a12d4040882e802700d402c801300b64c4488385e1036200d202dcd8900b23a840098ead08b6000c6a8814d0a4600d404185c90bc23abc27e856500b621a461d904d00f1020e6c4803502ca020c27c870d2475020e02c8ea10006354407f80131d5a116c0a685230106159a009c0591d4214ec751840301823dc429e856d09f2000c6a88c2d1d0a0c6470d8e81029607fc01a80031aa2010c98b8ea9002630ea02cc03500b2179401a80590a2e11ac0b2808a80b3000c6a88ead029a148c01a804300b630ec01780a701121724754845f01c618542b2805910d2587c826800100f207f46c488811c35022604f8c670a320222053c4f9011300d493880290042041c986870d0965020e01a80031aa2063c98c80ed195901e604285e11d523abc24980e3014d016e01a80f10b6a4c6201ac03500f2))))) (q (q (q (ReplayFast.packedGroup 6 0x30e2df85c30906051ca9380c3030655ca061c0ab037a0ef4348900900b222940d8808d07be291c51d8bbd09ca030c5114147a012027c02c81b10b860c140c791e707423c640a384d91b9d063e804809f0b861ad40c7819d837a01e416f8256831f120c0c6c67d2291062617781e50d2e3e5a0c3c60120e60b8a0c2d00905be00c403c8db2830708b434290090b12171ca4281d682e7005c3668beb03824ffa0b7c383237630fa0b4d1c11461059e804805882cb402404f416394da025c525415f915e2be20abc391002905560b485ec82a716dc0a8c097028d053e1aa8a6c829716d404641498b6e025a0a3ca5702da278a079c6390bba03ca09fc383249230fa02cc059015502b6056802c826f437c641836d190102b623e85a30d0e02b4257411198f2044209ac28315f504b61a4838307e60f92092c6af1f41048e1f28e4307d20fbc7204121831a061c638411b85f231ca08cc079062d045e18a86f280c71c5c3928062811727bc93b8a6080f70f144f340318542027a008c0971519003600682f90da6004438d872700c50046322800d15da3dcc17c837f07162b6408d400d801a046403d8123023e4ad404582f9022e048401880110e12046a090c6391a023dcc16b812502421ca2092c2d70c7234047b9807b05f2258c090c70907c1046617c8120801b0be4090807b02460be408b92b51a4e0034917946300e626bc08c8b450d86035ca148f7282470be438681af0de60a4c4838c7a80f74bf417c807b024304841bf407b80f63dcc090c6612b2901ee09081230e1a0f8416b807a8247048417c832b09de048a090c2f90656048403481238e3e1bca090c38b023716240d880d682331dcc49c4117842e367208ac3bb146104461d38002821b0f1452b40c1874a0302084c0611a59041ea2e82332891040e386884f035e15bc6678cdf21cd04061e289f10b36278a07ec56f0e1a13448c48286809b16a402640fb9182233c89140f990be20dc77b88c1224503ce3be801b0e6103c69328e371f6501d603a8d2e81d705ac4a040e7815a1212072c5df0efd00a605590ef005202ac8778a0481bf2a3c52283671465035618480148113179c00d86390e61006e2db837901c2037c01e877d0b6a1724072807501ea03b436981eb0c66006c93d938f0b1e022200dc0f50da618cc23480ed003607ac07680f501aa02ac0de828d163632840738d33192a063c6bc40e783ee0a146608cb918aa076c63540e59eaa03863be838a81bf1df41c581670efa037c56194450da5037eb0f80df2ce213a466f40df8efa1c74369403d8efa16544ad80df01160384b0f803c81c72fe461b8529187100f631c803c81c3037c3be86392155037e00485950efa16b452580e120ea265c319937f01be1cc42c0857f007a038c9be40df8b2a038483a877d0b6a03942db80e701ea0b5c06f85ec81cf1df483a820d0e16094c132807b2c490396070877d0c661b4a070c0090b2a256c07080e50b722e8a072c5b70b2a256c00480e1173e16d45ce8b8d113616544ad85b5001203845ce85ad149611cc39a80e5173e1c0c2f7877d0da61cc42c0857f0522086c5978b051f7619cc79c88d081cb0384004859512b616e45d185b7171a2e7c34985b5173a10dc2d68a4b08e61df45aa88bf077640ec64788d103c2214426080b900360b5c10b8f5504c9038e079824881c300242db85b514d658f452c80e10c3e16b40048a4b08e616e453885b514ce1a4c38185ef0cde1ccc2ca877d0da618443ab88d110a2195c2608289037a0b5416b825304ca587c39840e1801216d453385b914e229ac7da8a5881bf3cfc58b8b1f132d034e74a84ff19e5030e39a8701196e3cea004c77d0c72005c004873101861a941c5959b02d657bc8c3894081871df4aca402999623552004c5ad09f241b49bf89972642268400b859512b61df42da85810afe51f400480292b2a566c34486a504360844130823b2452324c061859d1532136c0da849317d22fec0c48c0a818729345af80c316fa2dfc57986f507a2536a061c4db003b007465a4009802e1df4004959a81770d7489e408b8af20032044c4d7015501c616f8f5080930f1c1778701212d00d60d28f9d251d005600a8483006a28840248071143e256c50e81a502da23344ee8f092ae64924a938a0f070606f484a8a0c80e302ac0458a1d0186027c0388a110b360222038c0490e72022c50e80c3013e01c488d8a14811700542db80351442022c95680351442027c00a808b0b7e285c508859b01a5012600a8035144216540248a1f0176030c04585bf142e034e0698a1b0e1641d485381e105d202ac01a8a21141a56fcadc90552015034e01a8a210dfe0054349900f11962334507878b1fc2223c4ee40c38b6e005205dc0150b6e012450e8595013e01c450a85a7142202ac044c03504f62882038c0c3143d012600a8483006a28842d485ab0b4a284404f8089143a06940b6866b09b223441a789dc802b005450f80491422025c50e895b0b5216940444049802a287c0249353013d012600a8a1f0b5611f434180351442284c34c875312b60e0c50e81a509aa05b446888cd13ba21447849573141e283484a9133202e06f40b8865525c6317425d8a1b086e285a00ac0150092285c05d85b500e21c342d38fff035e15bc06e8b5d2412006205dc049142e) (ReplayFast.packedGroup 6 0x372c11e82690ba24c1461a40c78cc6197414b80b598c627440848e9316423a52051c21717fa0c0c80d84f5045e00b411a82dc81430c0c1ee810f0216021663180aa80ef001463c4065800a0eaa026ca49012e2982022c005022100be17c81af28c216547ff90a70e1600bc022808f016a02dc012848900ee11249fc85c6808b0be42ca802f046606bc02294850b8d011600280450cea1dfa022c0050b2a518417c81af214e1bec385802f23d60e0c04f806500b208cca5883ad036201140264065800a29e44f48a7b1e0229d2022c66705f247ac1c190a70df60c141af804500ca467a026d1eb009a55ec02c896080cb010c04280ff018e02843ad809911a623543c6878f0bb2175c03280a307f5031e07f808500861d0c45e88c5118e1e343c785d700ca0fec1fe80a38aba080c93489510f8e204c0bd813306ad02860028adf02662d82022c2f9035e13a48f590a709f201146008c19000a010c095870b060a1dfc80d89710e2e2b2c35a8c171bf237fc4dd8c1301b214a43278c0f17de04c41938c0d0c56300a022c23305f213a40d78bf50b8e31dcb0e81eb023652142fd851e805f0be4853870b09d23ffca3080a123d60f841c19295070207c432e8661160206c435a870b0df60164064901b12e21c5c055802f0782026415c8ac0805f34341f084a11816377490d8da31b7e37840ac8ae7008a00bc06380a30c5206f40f28a3481930f8426d8de2818f00145c58b4f164e0edc7f240a1800a51843bf807c809b0d6c2be811f009a1cc419692108133209c3ad4083822a2a3203dc07b13c5011e02380430a6901b611482b11e8209d462c8c0703d901ae1f28123025a0fb460d405f85f60752026c31516d9001602f876f009a05948048059036202ac00280830b8e01ac4a5806d0062376c1b483730166165411c8097128e295a036c5ab08fa510c78c406b8eee017e026900900b206c40558083205e017c2e3894b00d619dc4ad892b189a16241b481eb190d01ae0188dfa80bf40bc02691cd201201640d8808326420b6c0c2404d809a017c1e7805f009a020c80487770ede171c277870d00d6071426880fd0ade146c7ad8ccf0e5d01ae80480830b8e1c3402687e90132058c01890090106171c02f816500b206c4036953719ba054427f924900d637d204cc04d2012020c2e3894b09de017c8708f1a80db402402f8059036200148f0405fa01201640d8800500be1d243b7892b07ba031a02fc5ab02ca402402c81b1000a020c02f85c100da00c4495806b07ba0ad2036c3dd1bb5017e80480830b8e16142c385890b5216ac02c81b1009a02ac002816f26421c2401880c700da1bcc66b86ad1b9e33443b5919315c202643a583a100be09d2026d009010602842e384ef0e1a149c0ad894b05d2013405580050362016406393470b2605c404f82fd0792061c0a889f31e320e0c0ba40c7810640242d580311bb502860268083201217043b7870925ca43dc2d485890b0a016437980a100720bf2050c76f10ca379c036d009013e023401881630aae37d2026c08320121ddc49589fb0b8e40243bb81b1125627ec4ad80ab0d421c2483b8cd703ea110a01bc221070e1cdc34784d5058e4054336889f11523c243f788970f1e452c1b0825108e611d423b83fd05ee0bd4a5a8930800b001408485c1000a0eb4041876f0e12379c83b92e519ae00dc2c4804d075a01b455b404da01201641d6907705461132002c0c702ce40240d883ad073a020c00282db20ee4b940c24005875a0d7480480c7073a0e6c04185c700d61c344a591a308a2013406485ab0e920284002855315764dfca6240c9818e0eb41ae90090106171c38691a31f7e136a036d00900d9031e04180c71e32402449583ad036202ac018831c818f162405583b907820d8c51a40c381560ef40de4083827e1624241813f0b86020c3a580c701861d2480481b10156587464340c3a012030c04f40c79a120f72061c13f01061d2480481b10b86030c00a839b07ba042415a4083827e16a406390090362170c06184831256020c3c893090252049c97c867f020a44d41ee83e4810704fc2c4813f0b52031c98d90090362170c0ef83dd00a2402409f85c3013e03242df81b101050326063813f0b522fdc79e40c7818600542999009015605740d8892b0e4a0d6438f961d2816032403e8cfd018d03262e1813f0b0a056a063c15d027e030c00a853306b21c94a05874f201206c42d580c70dca0324197843f028d05762df8169201204fc0d885c30186005404f808382ba02ac2c484c723d60f74084808d156a2adc2e8808282d3402409f81b10b86030c2c4816907ba47ac00a4169802a02ac0ae8616828f030c00a863f0a6504fe061813f268e005209fc48302d2164c37880c30b86256c87b9009036216fc00a8147027e1ac43a383e282d3030c2e1895b201201640d881690b7e0054055808d19da4d1c1ee8fdf1a3a04cc51889df02da28d209fd0f7201204fa0b4c5c30b7e030c80481b1002a43dc804839b05f204fe03180d68187120c06186770d461994182892b0eee05ca061c5c3018604fc2df8a76827f2a3405583c10dfe1d6c467880b02d1030e80485c300b20c1424180c30b52060c09f818d2a4e06f445292b1148d06362d483a127a9060e06185a90b861ad42419573031a051e804819d013d)) (q (ReplayFast.packedGroup 6 0xb4c3528a890e0a299434a80a302a254bc90a940f07060e6400a82eb0dd60d2c52b866f01e905460f0860f022f187c67c40f58dee269c0e58805062103ce0518a710dea13943234011802213a466c401199b215e42ef851b19b210ac2db8a570efa0042072c109057d034e01e877d20da005c07986391efe3d0415b40bb81ea498a048c72f00561ca2042c5b7267242ecb37405d84be0192015c0230e46461c02e87250e32008c0ac84e9227a01dc08b941700561c64011872500ba05642749369002e039202ec05d0b0a1c640118117227a031ca0b835b0e4a1c8c0488077010a039405d95ad046a2b0425992eb08420a4205dc3db11ce3a4c6e58e950ba2027a042c02306b6505c02e85890b0a1c6408b913d00ee1d9cabd808480bb1c64011805d017644f40348321002d02ee39287190046505c063805d0ee6044403b80d709de056c08480591b950176063941700461c6439281150ece02ec03b811100b9031e0118723230e1c9438c8023282e34540ac835b247616dc3be85b90e46034c89e835d00d20eb419080c72462054452940d39a2a16e41ee8109022201dc74b8cd901a6053a0aec16d02150566853831907cd037e0348c3c800b001406f4101800a04020a6c0050845039600280e4818300140604147800a0a92040c00501010516002924e827f00143654135800a2c2207bc00501ed04b60028414825700144704129800a596a093c0052bf9048e00289b6823f0014890411b800a428a08cc005125d0456002877e822300141d3410f800a2c52085c00513e1041e0028a32820b001453c40fd800a2912078c00514dd03ae0028a86819f001453140c9800a295205bc005151502d60028932814700145474091800a16ca028c00516f9010e0028b24804f00145a64025800a2b92011c0230e3202d405181eb016a02ac01187230086009c2dc87730b821d9c3b2835d00ea406c2c38bfd2c060dbc0488f430c2e59640688025055e4cdc10694c924f5009e00280b500461c6439180b706d2406c85384f50b0a163402880c9075609ac01395ba8193001407840518192010c38c80b5004602dc1b4928d0b8e1df48538383149a2e0c37f8051142103260218719016a008c05b8369251a171c3be90a7075a031e002848b009a336404081632b163f9a05bc005008607ac05a80ab004601d42c385df01ca2ff47a1861701a2506c1d54043800a02d401185b7008502d600283a5004502c600283a48147163c8d140919b8243aa03ac195252a1a9c1c0848709120c04016404380863f841d54043800a31fa013d6032465008e0028043004616e4013841f0e4a06c402ec481013d010e01185b92c0200140118027083e01740b08589008501762c28005004e107c01187192036422c904957b0032010e3b38084805716243b381eb010900a6786865b0bfd008e00280230e321c940728029044a0f9a014c0050e3200a40b8802301ca009c9e085110056107c00280e50efe1c943918cd92c0648cc5598a3b14da44cc5144029800a008c3bf8027083e16d40218abf005101460028a9701022d5c9e74043800a179c3bf402b8e3200ac92080270386163c80d402b800a009c20f8023005616e43b381eb0362318c189402b800a1dfc0f585e7083e00a667580aa804f001401180270052039401592730ece473c55d402b8b1200a60028725004e02cc44083e70e324904109802300861c8c5fe80eb21de024497380b1005a2aec9c38f9f084a028c03a87650efe02ac00a8cd90102058c0e895bf0726034a013c0230e4a2ff402880b31eb60f9c02e802900563094013901a805302ac24b807500862ff405980a3042e0b9c7aa90ef005216e4a6b8031036900a600290ef17fa3d540e8877f036a17245fe8f5521de3d6c4d1801500523364adf95d103c60c3427f8d031a5501d600285c300e9028e00290bb2cb201d62db877e80bb0144059802317fa1c6492080430e46028c119805d25ce438c0838075005a3bec1598b87088242ea051d1f3016643c47aa90ef0e32490402192e7005a13d480d8377117209c408c80aa80a300140118bfd0086177c0728f430b121d9c0f5965900a10246011805d805601a480d402b800a0c0417f8043005a121c1b9802a80870014244918102fe00ae02e876701c9009e37884f709ea3fac0e4802c80471c643918bfd004600ac0138043248202449df86a9244d010e5608bfd06fa324c02140a188c2118c5494043958251b49fa80b680572ff4362821718ca16442c380b2804f2ff43be87730e4a1c8c56380271e86001406d84230b121202013c723158e008c9398abb002d008e00280230ee61df427b901b004e107c5fe8f430141008e002963700461a94051841f0efa1dcc39280430d8e3d7401540438d4a17a2015d60321d206b40b080b48047001420f96030ee61c64392872307b6239c7498e991d2a117c0638e4f01d20814011830320364a3455e8d49008605342f486b50d461a7c5ff90351c623a4430589230c51008e74c8e932c062ff401580230bd21a8c34f80cf03de111c6548e31026a3a4425c8b2a818f028c5fe86c50d8e519c332825907e1028e5fe87231582085c06380a3045608c2063c0050e462b048748161028a580c0d686630cc2107c3be87730e321c9492084f72036031c1ed88e7038e318c7498e951b0e) (q (ReplayFast.packedGroup 6 0x27c2db80a6815303cc04640a780c20a9c04f40a180c2023a03bc061013e1df401d4063819a018603b800f00c2018c2e48007007e06f4487871519f101de03080630e12001a030c01b00c206f403b80aa80c3018400d83890156028405881768143006c03085c901560e240509665118a1e3400794d7204a170c72e40a180c21c24055800f29ae006c1c485950b3616642e08a4b007213a40bb824507cd018635a85c9022a02ac2e4806080c702ac00d8389034e018c2cc92031176231448b878d151a47741a3406394da018c00d85c9001e028408a806187ba0182050d4d716ae294c2cd928f118a1e3479385c314c1018e00d83890b9206c40d383b3037a018c1118709214e0ba41b09021118e0f145ab8b9b14a501de0d383890672208c6624063822a129a030cced009706c402c8de2801f01842dc809f001e012a030c01b015633b4031806113e616d40469011119a1e2c2db807713de137c04b807a80ef02ac67680630efa0112030c0ab19da018c022877d00c1018e088801b0712027c0d88059001e372a030c01b015633b418788cd008a045400890110295003e2e4804500c20454003870b001d01863b380448097044400d80ab0362016409440498dee056a003c03b0efa1dcc0258007001e00fc0de86a51eb20f745bb400f8212027c00d8077001e01242cc859b00f608841a1902111aa40a402fc10d024d0126024920113e5001e01d877d0ee600fc0de863319f2265c217803b0efa1dcc01f81bd0c66012c3528109003601dc00389f3146a0884338908510361fc478e400780ee0444003801b00be277ca0685f50ce2289c80e808d153a01845a4801480c30244031855505d23d2c329405f813e56bc02486f50b36505403d404b80761df43b9803f037a006c05181070096017c0a894150215017e01d87730efa00fc0de804b020e006c05180eb0d265474085810900be078408b95da80bf00ec3be8773007e06f408380a30036012c349951d02160f74a9a404b80761dcc3be803f037a0e0c03b867b05a608a413981511e821bac131403f8212006c111804b0146041c34d87011fa60bbc40e88d1119e1fdc4058189007e59d4075404b813e006c0258389013e425481088c711aa480c7e98a71255a295c09591c88097006c2718a351a4a028433788bb144a480c9568a288077011402f804b0075017e02581bd003634f433d805f0712000c49b80b080bf088c05181070d361c047e9881d11a2233c3fb880b21220624075404f8d320ed4ab288d12a16243c085404b921e011200ec5ad20da005c31c90bf08d659c43958cbd22524da200dc01b009e291a00dc01b0152023400e870b148201840538a39086e288c025809f01fa017c52195911f6a1844467861f196642ac51d405f803a012c04f870b1482029c069401d8096027c00d801d14861df431c872a803b006c0538a390152023407e86ff0d32012c04f801d1a5219a404b824b02da28dc00a89e1079203b451d86f5116a0e0c9e0832b00be3dd405640ed814e025c51b804b0346027a00dc0a7147202a404680fd1f6223343c5804b013e007400d8a43012e092c0b68a37002a27841ac86870056528c05781b88037012c04f80fd0b5a006c51b857929f228ea00ec04b013e052c025809f003a16e4523877d148603f4125801502da27840308b7914810186025809f0b72291c3be8a4302da278407e824b002a029c51c82a91f690076025809f06f2512c9d680a70096027c2f280891486025c0228a370d0e00745238709127206dc0b5836b095e38a443a8e2a803b029c025809f0bca0224521944b015628e407e875500c2092c00a83c914460f7407b808d0dc61514076801c81ef148c09991388153012c05e40a78096023e2db809e809f0334025c04b148e170c0258a4701fa1c24047804f0dee1bd400a82371475023e07e8669011d013e0258a47009e023e9908a42809f28e40258a470e1203f40c08a37009e0f1451d404f8b3256acac788c30aaa2184aae80908097012c45d8ef7009e1d54084875a809703f40538a370b36012c82c91c90dee005449b8076809f012c04786fb0dfe1bf40468a410ade18cc048404b811e290c0258097078a28da025c04b14821bf434680fd0cd2023c27c83c5146e013c046856f0e1a0244252861f0dee0582027c0fd0b3613643348ba913260fd4027404b8d1a023c07e912f0e1618bc51b901d09b2166c04686ff0096155404840a7878a023e07e85c9147603dc37a9649015202344ac84e50aae03e407d8a430a0e218c2098f31085e059451b867908fa029c25689e1011e463caa088bb277228e20b2ca3b01520234b2480fd0dea172407b80fb10c63f6443c866f2332062c05540a9ac92252c1e480a911763bdc2df9501147102a6b248a3b01fa53e49018a37187e029e07e8a3b0dea172407b80a9011a2564272855701f2290c0538506815328ec07e894b0792005405486eb037a562431b40a981fa252c1e485c90eaa02a20b0c70f20d1028611183cb0d361d6202dcaaf0142016c7714121849e04846b4824f0242064c63e415ba0d23c3c901807a81eb28d407a81518c6633e207ac67b045a0544a4280f482a31bac444880f110620041698a890e0a028c5bb83ad02a207847a09081284605661cc801482a3098c4d383830732072c7eb801481eb) (ReplayFast.packedGroup 6 0x18c1e0800d104620843c58ef71e0d00661a48019003a008c0148555007d00a604880290e5900fe00c80ab00c60034004804f078a15bc0308a4d0dfe00fa004c00913cd00a631c81148033002400c84e913cd006605580630b6a00741e08009001a011400185df005216dc0b888170de600640358b02803315e495c83e71f22109c8c485e71b9a006468d8dd102fe14a4577401d8dde008c006801d00e206c438680691a220392014c5df005101c6006801d0006177c2da806902e200a60598004803b1bec055806307820024006801d00e202644f3870b0156018c1e086fb0dda16dc3ad88d1110e569403281110b4215e493083270d6621ec0148b2d02be187c0f08853012e2a12038c01d0b6a05c4034406ba78e277a034c0ab00d2018a00ec0ab00c600740b8870d00d3277c9e389e8803b019408880ab00460074033c70d005e2baa030c66f0b3644da01bc5a10b6e15e401b400980ce003403091af0dea575400489ee80cf00340309203013d018e01189f280c3008c4f988bb1dee02ac1e08fe72022010403085b50b6e2bf2030c063160d01061e088c70f1e23143c688bb0f9e3bdc46088370dea00340d38599154a332c8d9806107f60ff42b185610eb603a410186e1059a142c3fd80410fd5018e2df8afe80c3069c2cc85d880bf0b04161805f0981010683280410335017e229903e808b0114088404f8046036a01dc00d00750136a2f83d7024a4f2485d8bfd00d500ee01d917a808b44f403240238046001201dcfe31055008e06685c9001a06c402c803b060a019400189df0696008c6de403b802a03342e480590e12003489e84e9007644ec4f3403b85f21c444f4403580ca000a007c1b100b23812006c005072600545a08393000a00541ca80350076003405581b100b2011400789e8808b04d41ca89f30706148c37f887901ae279c2aa803f82024512006c03b072a00141c98015006a27cc00689e7001e27a401789df02e202ac02c93c6801f0e4c00a83890792252a006c395072600541c483c9001a252c4f4400d807604d41ca80050726005401a89f307061bfc2ab899f09ca21e400789ef033e044c06f800c80770de41ca8393000a00542da89e9006a27cc1c180ab2022233c43180690b6e44f44f2803b0036053c38589df231627b201dc383072a00141c98015006a27cc05585b513d24044466878b007e00eca7c85ad13c500fe2f185e5001900ee1ca89e70b6a27a42db803787ce44648c48f91007a1df455440358706019a00ec2f928c20e0c04f8037006a00ec0de801d0b32016459189e6807708ccadf803b13ce277c7789202807756fc338894b153a1d6c466878b24062e6c0a795ad149500d604f811b021603c41e0816d016e00d40de82332b5a048c8a3894b020900de04f81b105f2518401b80a30236042c07887090b82474c08281bd0aae0af408395190266348c68b808723260b7201bc09f05f20e0c01b91d3146a29c490188c110c645ac3228a7a806f027c0d89461037a00dc2ca80070b32166c03a805913ce292c15e809500e100de04f9461238627cc4f380590b8244ec4f4401d813e007408d810b006b0efc802401da36623343c591c92406466c03d401b89f227bc0a4807a801f166437a80f90a11001e095805e800b003c00d8005003a00d408a80a3000e1c54083803f205206f44668f09210a33e40854035868e003c00d801d000a02ac08d81b10766027c3b980b70a4600e438480b502321d943b385c31bba02040678557006e03c40858fff0d0e39ea00ec005001e0074384803b016e170404680391272041c55e80ab023606c4952401d801e0014051801b076a0f7408f40058296003c00e85ad016e16e405181a5119a3c24467880b11a21fdc01a801b076a148c37f8107008a06f41ed82c5000a425413c800102e2062405c91d501d61c2c93e83a301550116007801b006a00742dc80c1014601148c38b790c3e03ac7da9277019d007601a800f003a028c2de803b0101007600780c9006a006c3aa85b5011a16dc04080cf003a1c2c09f80eb037a17bc02740358efa003c01a85b7010100d600785b901461df405b81a5119e200c0b6810b0036068c07880350c3e461c9358015028a072c176864d0df20c440468349028d00d600785b901461df405b816d0216006c1da81a5119a3c240268035037901369a6801516f2461c07587150e4212a40834035801e16e4051877d016e05b40858687045216d4a689485011a03ac7da80ce801f01dc01a800f00c6013449b8a8c809b018c01a804d096a018404f800f0036025c52b81a30b6a02a203bc0b100360e24030809f006a000c008c5b9002100d600d8077006a0054125838d146101de026869900c2027c00d877d003a00f45bd4035809a018404f800f006a2de48c38a850c3e3ed40a54035809a1a6400d83b5096a003c1c48669006a069440a859511a2233410e888710c21e2c26f95d50dae01dc0b18687133a2de48a8918703ba18ec5358f7f0c3e576c306949703c258f415c942504ea02bc073813b00fd01de00d8669006a165402684b5012e018404f800f0af201dc5bc918714a2187c7da808d0e1a456c8c482ca80ef006c1c481a5119a1e2c1da8f092a7222da026c01b001e01dc05380a1076a0e245308a27009a092c9ee80150dea3c4c52c40a780c2)))) (q (q (ReplayFast.packedGroup 6 0x92c1629349020d01de03b807d802a092c0028003002200c203bc00500060574051403780ee01c4008800d020a0694467880b002a00dc055407780ee0012038c005000616d401840098012008a02bc015006f4704083402d805a0de405585b50b6e178c2f2803d0b0201f401b854700e236bc02b407d8e26471c1d4407b80ba02ac51a901114550026002816d049600541cc800880cb0194004405d80e6013a01bc65b006e017203cc009021501de001803080eb08b4012805e80e7000c00240719c0a35940c58ec080cb0b1c032800080db136445e40038d6a000a007c0f5001d00f601e800e805b00b400740698d6a01f2033c6b50101019635a944680c716b400740618d6a339a02fcc5f001d015602a800e80bb0b64007405b9ff2003a02bd59b001d005e00b800e80a7265c0074051a7c2003a027d321001d013602b800e808f537c00740459336003a021cfe1001d00fe836800e807341d400740338c72003a018c6b5022900ae319800e804f1df400740258cf6003a010c679001d007e33a800e80171ad4777400380421c24001800b06ba007c022400380060f5c0de4021800606f438483d729ae128c022800a803f002c2dc81b10b8202ac1ae809f0b72170c02c9131001e025c2dc800f0126000c3848a4d003e010c013805100c604cc26a8d20803f003c8d19519156a2adc2e58b3909aa00ec5a5400b8006002c35781bc8017002c2dc81b10e12170c3b6801f005600c469b400b80164b9c2dc80030e12003c01086af213e50bc119802b02fe170c0bc85c1012206c40a68059288201348628dd1191a3f7c10a8f6f1b3236f46e78c810aea181c6e6803303fe0312005c0ab0b72000ca2f9185239e00e48e782df230a069c03c800b001a00941c8810e80170df4330865d1af6393c6d581910326002ca5d8c6080730b7c58c94e915c60ee47274021800606f200fd2e722820c04318400384fa008416f801f28c2125c00185b922c649448ea800f01561d9ca3091cf025a00e4049888d294d00e60968617060204f200fc0030ece008413e800305be007c11682670eca3d7200fc02104fa4754001870905be44c486d84970eca164412a80ab077a007a010c00f058a000c13e80ab00421d9c6f38317176e170c86f402180061d9c0558de704fa008409085c11fbd008601085c501a201cc64540218282050c0398020800709f4007800313560b1400080bb0715000e007827d00060b1400091d51efa17048ea800f00720504027809a80071c243fc827d001e14dc01f836d000602ac38491d51efa125cb138f8f194e436c06a8052806b10e401a402d81120382009c5b919b1003e0388005008e1684016807500c20da4853870b1e1a197c32d80130b720f847ff857907ce0194007838b2c1e4e34168806c801f011c002802d00c2004c03285a100ea0da4853870b11ea02ac2dc8a3107c209f4786865b00be16dc2bc91191f2217542e484e9001e031c2f3897100ee04cc02d89bb047a17fc945805d1e8203646378da520861fac69d402d80be011c2db85a10af244647c883e7146202ac2ea80130b92001405b817d02fe3d8cab8807321760f140aa922700ee04cc0338715084e00b493680650872038c6308d4b1a9a11fc261406789d202dc85391a306e600341dc95d0808f13a405580051462011c38484ed214e06c403391a306e602dc00683b9234a372a033c2ff047218d2023c4e90156001402f804702e208e499a4047815606c408a8005008e28c2009c4e901560014518913d0e12004c0d8811500ce05c4023c0b7001a0ee48d291a08027001405584e9227a1c24518870b0df602dc2d085790b6e0f9c88c811d00260e0c193839900d219c4213807700f62cb40f08a8d016e0f4c02395d9222e203c36e900a80f713c431a407780be29da009c5a10af20f9c05b8077018e00340094077800a0be47f585a10af244641f380a50651017e02f8a3080e3003c536405f8b82017a035c4ef0e1a15bc396833d0b7e040a02fc0050b6a045405b800d0006017c038806b06d206ba038c5b5022a02dc00680032286020c025406b991201d202fc00f1592170405b800f0b6a00345d08115025e000c4fd8b42808f1a643498b96801f02dc006806b001e02dc02f804680d702dc02385990dea1d0445d800f18a22b7202fc5c1159a4bfc89d400f816e011c2cc85c900be01ac08a800f04720f72035c04700be069c05b85990dea00343a088c50f1a175c463878f075a0fec1a487670aaa24e202fc0b7008e166437a800d0e8223143c681a70bae15542e491d70362215411c8004808f02f453b8047019a02ac54680b70dea404446788cd10c61e2c89394f900d2294ca68808b150a462c5184047837a02f453b808f0156298405f80cd151a02ac1ea842d119a1e2c05b94f909ca1bd453086ff07aa10b44678863008e23543c788d110a21fdc34d80b71252003481b88b50c9619248bb805f0ebd01a600480b680c7548c7ef91d280c30de4059405398ae338a00fc01f06620052027c0ef24c500fe055803f0b720ef4025403f8e1230cc0de40218042032a01bc053053100a6006964680470034001401d801a575200dc70b01b900660a0809a801302ac00c81a7009e16d44f48009015600640d3804f0b6a00dc00d40198156018c1e0800d003a00641fd401d8156) (ReplayFast.packedGroup 5 0x3c3402a801f013a017a005c009000e00140018755000201d403c4007801a001400180ab0e1a16d404f84ef227a00540978007009222ec2df8ef70481001e00180ab0e1a0014277913d002a04bc37b80010b6a027c11e8043000e002c06e8a2705162892005c00301561c3400284ef227a00540978a28800f0034020920280070014006800305f2002404f80ab0362016402e800b000e252c53d8a3500520ee45388cab15d5002e001800505f2252c2ca80030012017402c80ab013e001453d800b005201e4538888f11761f3c0178a3502e2065a004c0010059000e0018001009e02ac00a86f7001a0004004800f0b6a018c01e8a7b14ae19bc0188744801f0014000800f018606f411680ab001a027c0d8805900b6299405f827f026e31a452b40098012002e0028001045a016c1bc85c68013165405580150b6a027c01d8a34800700040278015000600d4000802680071bdc0068001013e01244608803002e072ca2c400180260014001800101460694467880b0156041402b80050006000401b80a28003004c0028011004600741b68009073201a403c8065058e0004005829f0031002600280030012012c0558015249a00c6460880b1a1500760088013000a000c00480230156007417c952306e2005451a8aab17090076009800501560044018801d226201a403c806504660b1c1c08001001648bc8e380611839007600280030012012c0188a710dea0074460880b1a1e02aa018c013009602ac0188015249a230445d880b1dee470403d4031802600140558031002244c4034807900ca08cc16383810002002c8e38c1d01de0212025c013000a000c0048a7a8063004c0028003013e00c409c8a7a806300c4004c011001100c6018809f015619a40098005000600440d3800d0052008c538836d15d63ffc2ca806d14ad00c605580050006004401894b3009500c60029591119a1e2c0189131249a0052018c16d00f1004e0098073014616d404f84ef00221c34002913d00d6069407888d30f1a16fc03380cf09aa02ac0d88059128e176c2ca84ff174a338a009c013002201aa009c6690b6a027c0088073002629c49438023118e1e3c4fd8015146a16d404f882b0155004e00286690b6a027c00881a5119a1e2c943835504960564011401180e600440188071002600140b68b4100f101c60088005078a2d040a98030806f2d040ae4011800a0054001807d00e20414008803701d617bc00180a30dfe1cd403380cf1f623ed4466861f209203c427288ad020d004603e8011037a01dc002800329a2019c01bc5b70061004600280030022172401840118d2200dc00a809f0022)) (q (ReplayFast.packedGroup 3 0x1f443c7800b001a06f432180bf22da0e0c0cc819b0192144c0d483fb07fa03fc6348203058659ac2ca84d300dd00360018009000e046c38684ef227a0054000804f0146013408383830a25002e00081710b22066402381a0800f0024000804f00e9000e00680070012000c3aa85c70006002404f800b0ce2001c000800f0022570446788cd10c61e2c943873f2bee1b6c009805300561c2c217852d0121004e0028a6700362932008c003000e2a72007c003000e003c1e695c0801f120c004809f001619c411e80070002234446688870f164a1cafb919b0b2a003c010840d0089003e003800500061d540008a4b14a2) (q (ReplayFast.packedGroup 2 0x33c00a918d0ade233c07888030df2055c9024009800601740518001007e00cc00f8005000e042c08286ff0012120c8a481bd1166078401c813100a1002602e80090b8d001e00280030002013c0518043019e002404f8699045a009408c80070a461c34277913d002a02ac08d83c1225a234446988d510a2) (ReplayFast.packedGroup 1 0x50156000c02e80a3000e042c00080170066072c004894b0e1a16fc17c81070122)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32877 : (runProg 6 (evenMask 217) (s32877,get4 s32877 0) p32877).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h64 h78 h79 h91 h96 h104 h109 h111 h114 h122 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s32877 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3564,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z986 4),(R (R Z4775 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1659,Z6764,Z1659,Z1659⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z7482 u64 64),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨Z175,Z3763,Z175,Z175⟩,⟨Z1132,(R (R Z4887 u14 14) u78 78),Z1132,Z1132⟩,⟨(R u117 Z1909 117),Z6936,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7696 u64 64),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4002 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z5147,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,(R (R Z7162 u64 64) u104 104),Z2151,Z2151⟩,(R u57 Z3012 57)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4322 u91 91),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1499 u125 125),Z5670,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u124 Z2287 124),Z7339,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),(R (R Z4798 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1739,(R Z6805 u64 64),Z1739,Z1739⟩,⟨Z2672,Z7568,Z2672,Z2672⟩⟩,⟨⟨Z228,Z3828,Z228,Z228⟩,⟨Z1164,(R (R Z4954 u79 79) u91 91),Z1164,Z1164⟩,⟨Z1950,Z6978,Z1950,Z1950⟩,⟨(R u117 Z2834 117),(R Z7747 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4024 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1325,Z5251,Z1325,Z1325⟩,⟨(R Z2187 u122 122),(R Z7196 u104 104),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u32 Z764 32),Z4510,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5785,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u109 Z2375 109),Z7412,(R u109 Z2375 109),(R u109 Z2375 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3651,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1084,(R (R Z4821 u14 14) u78 78),Z1084,Z1084⟩,⟨Z1803,(R Z6862 u64 64),Z1803,Z1803⟩,⟨(R u124 Z2710 124),Z7633,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z302,Z3876,Z302,Z302⟩,⟨(R u32 Z1187 32),(R Z5008 u79 79),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2003 u47 47),Z7027,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2885 u64 64),(R Z7793 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4061 u79 79) u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1364,Z5369,Z1364,Z1364⟩,⟨Z2224,Z7238,Z2224,Z2224⟩,(R Z3181 u64 64)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4734 u14 14) u78 78) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1563 32),Z6409,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u111 (R u109 Z2439 109) 111),(R Z7438 u104 104),(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3710,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1114,(R (R Z4855 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u4 Z1837 4),Z6907,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),(R Z7661 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3978 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1231,Z5061,Z1231,Z1231⟩,⟨Z2056,Z7080,Z2056,Z2056⟩,⟨(R u57 Z2921 57),(R Z7833 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4192,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1469,(R Z5508 u91 91),Z1469,Z1469⟩,⟨Z2253,(R (R Z7282 u64 64) u104 104),Z2253,Z2253⟩,(R u111 Z3243 111)⟩,⟨⟨Z917,(R (R Z4754 u14 14) u78 78),Z917,Z917⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z6567 u64 64),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u111 Z2484 111),Z7459,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3574,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),(R (R Z4782 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1692 65),Z6783,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2621,Z7501,Z2621,Z2621⟩⟩,⟨⟨(R u1 Z182 1),Z3792,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1141,(R (R Z4897 u14 14) u78 78),Z1141,Z1141⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6941,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2806,(R Z7706 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4007 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1300,Z5174,Z1300,Z1300⟩,⟨Z2159,Z7177,Z2159,Z2159⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z710,(R Z4342 u91 91),Z710,Z710⟩,⟨(R u32 Z1504 32),Z5692,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u111 (R u109 Z2325 109) 111),(R Z7361 u64 64),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4803 u14 14) u78 78) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u114 Z1752 114),(R Z6828 u64 64),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R Z2691 u60 60),Z7578,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z251,Z3832,Z251,Z251⟩,⟨Z1174,(R (R Z4959 u79 79) u91 91),Z1174,Z1174⟩,⟨(R Z1971 u104 104),Z6992,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2844 117),(R (R Z7758 u64 64) u104 104),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4033 u14 14) u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1336 u122 122),Z5261,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2198,(R Z7201 u64 64),Z2198,Z2198⟩,(R u124 (R Z3099 u122 122) 124)⟩,⟨⟨(R u32 Z777 32),Z4574,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1551 u78 78),Z5852,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u109 Z2380 109),Z7423,(R u109 Z2380 109),(R u109 Z2380 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3677,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,(R (R Z4838 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1815,(R Z6877 u64 64),Z1815,Z1815⟩,⟨(R u53 Z2724 53),Z7638,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z317,Z3880,Z317,Z317⟩,⟨(R u32 Z1200 32),(R Z5017 u79 79),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u111 Z2023 111),Z7038,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2903,(R Z7806 u104 104),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z551 4),(R Z4114 u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1394,(R Z5429 u91 91),Z1394,Z1394⟩,⟨Z2230,Z7248,Z2230,Z2230⟩,Z3200⟩,⟨⟨(R Z859 u113 113),(R (R (R Z4739 u14 14) u78 78) u79 79),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1567,(R Z6471 u104 104),Z1567,Z1567⟩,⟨Z2454,(R Z7443 u64 64),Z2454,Z2454⟩,Z3443⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3726,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1118,(R (R Z4861 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u68 Z1854 68),Z6912,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2755 53),(R Z7672 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z3983 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1235,Z5081,Z1235,Z1235⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7108,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z2928 57),(R (R Z7842 u64 64) u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4214,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1474,Z5535,Z1474,Z1474⟩,⟨(R Z2267 u60 60),Z7295,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u111 Z3256 111)⟩,⟨⟨(R Z964 u91 91),(R (R Z4759 u14 14) u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u32 Z1609 32),Z6722,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2493,Z7466,Z2493,Z2493⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),(R (R Z4787 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1706 u113 113),(R Z6787 u104 104),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2639,(R Z7511 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z206 65),Z3799,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1153,(R Z4909 u79 79),Z1153,Z1153⟩,⟨Z1937,Z6961,Z1937,Z1937⟩,⟨(R u53 Z2810 53),Z7734,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4011 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1310,Z5196,Z1310,Z1310⟩,⟨Z2166,(R Z7182 u104 104),Z2166,Z2166⟩,(R u121 Z3037 121)⟩,⟨⟨Z717,(R Z4362 u91 91),Z717,Z717⟩,⟨(R u32 Z1511 32),Z5733,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u111 (R u109 Z2336 109) 111),(R Z7382 u64 64),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,Z3341⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3635,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4809 u14 14) u78 78) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1770,(R Z6833 u104 104),Z1770,Z1770⟩,⟨(R u114 Z2696 114),Z7588,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R Z275 u78 78),Z3841,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1178,(R Z4972 u79 79),Z1178,Z1178⟩,⟨Z1975,Z7004,Z1975,Z1975⟩,⟨(R u117 Z2848 117),(R Z7768 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z506,(R (R Z4042 u14 14) u78 78),Z506,Z506⟩,⟨(R Z1340 u122 122),Z5294,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2213,(R Z7221 u104 104),Z2213,Z2213⟩,(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4670,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1555 32),(R Z6077 u104 104),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2391,Z7427,Z2391,Z2391⟩,Z3412⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3684,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1100,(R (R Z4844 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u4 Z1822 4),Z6892,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),Z7645,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3884,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1211,(R Z5037 u79 79),Z1211,Z1211⟩,⟨Z2034,Z7048,Z2034,Z2034⟩,⟨(R Z2909 u104 104),(R Z7818 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4130 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1400 32),(R Z5457 u91 91),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2235,(R Z7256 u64 64),Z2235,Z2235⟩,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z889 u50 50),(R (R (R Z4744 u14 14) u78 78) u79 79),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨Z1571,Z6533,Z1571,Z1571⟩,⟨Z2472,Z7448,Z2472,Z2472⟩,Z3465⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3732,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1123,(R (R Z4867 u14 14) u78 78),Z1123,Z1123⟩,⟨Z1871,Z6920,Z1871,Z1871⟩,⟨(R u53 Z2762 53),(R (R Z7677 u64 64) u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z3987 u14 14) u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1250 57),Z5108,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2123 121),Z7119,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2944 121)⟩,⟨⟨Z599,Z4246,Z599,Z599⟩,⟨Z1479,Z5547,Z1479,Z1479⟩,⟨(R u124 Z2274 124),Z7300,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3292⟩,⟨⟨(R Z969 u91 91),(R (R Z4766 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u32 Z1617 32),(R Z6742 u104 104),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7472,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),(R (R Z4792 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1734,(R Z6792 u64 64),Z1734,Z1734⟩,⟨(R Z2661 u113 113),Z7522,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u65 Z213 65),Z3806,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1158,(R Z4935 u79 79),Z1158,Z1158⟩,⟨Z1945,Z6972,Z1945,Z1945⟩,⟨(R u53 Z2820 53),Z7739,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4015 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1317,(R Z5215 u91 91),Z1317,Z1317⟩,⟨Z2180,Z7191,Z2180,Z2180⟩,(R u124 Z3085 124)⟩,⟨⟨(R Z729 u47 47),Z4406,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1531,Z5745,Z1531,Z1531⟩,⟨Z2360,Z7401,Z2360,Z2360⟩,Z3355⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3642,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4815 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1787,Z6843,Z1787,Z1787⟩,⟨(R u124 (R u114 Z2703 114) 124),Z7601,(R u124 (R u114 Z2703 114) 124),(R u124 (R u114 Z2703 114) 124)⟩⟩,⟨⟨Z281,Z3868,Z281,Z281⟩,⟨Z1182,(R Z4995 u79 79),Z1182,Z1182⟩,⟨Z1984,Z7018,Z1984,Z1984⟩,⟨(R Z2880 u64 64),(R Z7783 u104 104),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z517,(R (R Z4046 u14 14) u78 78),Z517,Z517⟩,⟨Z1355,Z5352,Z1355,Z1355⟩,⟨Z2219,(R Z7232 u104 104),Z2219,Z2219⟩,Z3158⟩,⟨⟨(R u1 Z814 1),Z4716,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1559 32),Z6253,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u111 (R u109 Z2430 109) 111),Z7432,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,Z3418⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3691,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1105,(R (R Z4849 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u4 Z1831 4),Z6901,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2737 117),(R Z7654 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z3973 u14 14) u78 78) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1221,(R Z5049 u79 79),Z1221,Z1221⟩,⟨Z2044,Z7071,Z2044,Z2044⟩,⟨(R u57 Z2916 57),Z7825,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4162,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u124 Z1435 124),(R Z5479 u91 91),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2244,(R Z7264 u64 64),Z2244,Z2244⟩,(R Z3233 u64 64)⟩,⟨⟨(R u114 Z899 114),(R (R (R Z4750 u14 14) u78 78) u79 79),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z6549,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R (R Z2478 u47 47) u64 64),Z7454,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3759,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1127,(R (R Z4874 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u117 Z1900 117),(R Z6926 u104 104),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2782 117),(R Z7687 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z387,(R (R (R Z3991 u14 14) u78 78) u91 91),Z387,Z387⟩,⟨(R u121 Z1268 121),Z5134,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2136,Z7133,Z2136,Z2136⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z4300,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R Z1495 u125 125),Z5571,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u124 Z2280 124),Z7328,(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u4 Z978 4),(R (R Z4770 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6754,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u114 Z2602 114),(R Z7477 u104 104),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3566,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),(R (R Z4777 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u1 Z1663 1),Z6779,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7484,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u1 Z176 1),Z3786,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1134,(R (R Z4888 u14 14) u78 78),Z1134,Z1134⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6937,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2787 117),(R Z7699 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4004 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1282 u91 91),Z5148,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2154,(R Z7172 u64 64),Z2154,Z2154⟩,(R u57 Z3013 57)⟩,⟨⟨Z706,(R Z4326 u91 91),Z706,Z706⟩,⟨Z1500,Z5671,Z1500,Z1500⟩,⟨Z2290,(R Z7342 u64 64),Z2290,Z2290⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1743,(R Z6812 u104 104),Z1743,Z1743⟩,⟨Z2673,Z7574,Z2673,Z2673⟩⟩,⟨⟨Z244,Z3829,Z244,Z244⟩,⟨Z1165,(R (R Z4955 u79 79) u91 91),Z1165,Z1165⟩,⟨Z1955,(R Z6981 u64 64),Z1955,Z1955⟩,⟨(R u117 Z2835 117),(R Z7753 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4029 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1326,Z5254,Z1326,Z1326⟩,⟨Z2189,Z7197,Z2189,Z2189⟩,(R u124 Z3096 124)⟩,⟨⟨Z765,Z4526,Z765,Z765⟩,⟨(R Z1548 u96 96),Z5788,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u109 Z2376 109),Z7414,(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3671,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,(R (R Z4822 u14 14) u78 78),Z1087,Z1087⟩,⟨Z1808,Z6865,Z1808,Z1808⟩,⟨(R u53 Z2721 53),Z7634,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z303,Z3877,Z303,Z303⟩,⟨(R u32 Z1190 32),(R Z5010 u79 79),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u111 Z2014 111),(R Z7030 u64 64),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2892,(R Z7797 u104 104),Z2892,Z2892⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4064 u79 79) u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1365,Z5378,Z1365,Z1365⟩,⟨Z2225,(R Z7242 u104 104),Z2225,Z2225⟩,(R Z3182 u64 64)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4735 u14 14) u78 78) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1564,(R Z6425 u104 104),Z1564,Z1564⟩,⟨(R u111 (R u109 Z2441 109) 111),Z7439,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3719,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1115,(R (R Z4857 u14 14) u78 78),Z1115,Z1115⟩,⟨(R u4 Z1838 4),Z6908,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),(R Z7666 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3980 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1232 u96 96),Z5066,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2083,(R Z7081 u64 64),Z2083,Z2083⟩,⟨(R u57 Z2922 57),(R Z7835 u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4194 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1470,Z5521,Z1470,Z1470⟩,⟨Z2255,(R Z7286 u64 64),Z2255,Z2255⟩,Z3244⟩,⟨⟨Z924,(R (R Z4756 u14 14) u78 78),Z924,Z924⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z6657 u104 104),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u111 Z2486 111),(R Z7460 u64 64),(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3575,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),(R (R Z4783 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u65 Z1694 65),Z6784,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z7502,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z186 1),Z3793,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1143,(R (R Z4899 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1924,Z6942,Z1924,Z1924⟩,⟨(R u53 Z2807 53),(R Z7718 u104 104),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4008 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1302,Z5176,Z1302,Z1302⟩,⟨Z2161,Z7178,Z2161,Z2161⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z711,(R Z4344 u91 91),Z711,Z711⟩,⟨Z1505,Z5707,Z1505,Z1505⟩,⟨(R u109 Z2326 109),(R Z7364 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3627,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u114 Z1755 114),Z6829,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R (R Z2692 u50 50) u60 60),(R Z7582 u104 104),(R (R Z2692 u50 50) u60 60),(R (R Z2692 u50 50) u60 60)⟩⟩,⟨⟨(R Z254 u14 14),Z3833,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1175,(R (R Z4961 u79 79) u91 91),Z1175,Z1175⟩,⟨(R Z1972 u104 104),Z6997,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2845 117),Z7759,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z493,(R (R Z4034 u14 14) u78 78),Z493,Z493⟩,⟨(R Z1337 u122 122),Z5263,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2204,Z7206,Z2204,Z2204⟩,(R u124 (R Z3100 u122 122) 124)⟩,⟨⟨(R Z780 u14 14),Z4596,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5871,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u109 Z2382 109),Z7424,(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3680,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1097,(R (R Z4839 u14 14) u78 78),Z1097,Z1097⟩,⟨Z1816,(R Z6880 u64 64),Z1816,Z1816⟩,⟨(R u53 Z2725 53),Z7641,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3881,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u32 Z1202 32),(R Z5022 u79 79),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2026 u104 104),Z7042,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R Z2906 u104 104),(R (R Z7807 u64 64) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4116 u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1395 32),(R Z5443 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u111 Z2232 111),Z7250,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3204⟩,⟨⟨Z864,(R (R (R Z4740 u14 14) u78 78) u79 79),Z864,Z864⟩,⟨Z1568,(R Z6489 u64 64),Z1568,Z1568⟩,⟨Z2465,Z7444,Z2465,Z2465⟩,Z3445⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3727,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1119,(R (R Z4863 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u68 Z1859 68),Z6913,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2756 53),(R Z7673 u104 104),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z3984 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1239 57),(R Z5090 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),Z7109,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2929 57),(R Z7845 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4218,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1475,Z5538,Z1475,Z1475⟩,⟨(R Z2268 u60 60),Z7296,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u111 Z3257 111)⟩,⟨⟨Z966,(R (R Z4761 u14 14) u78 78),Z966,Z966⟩,⟨(R u32 Z1611 32),(R Z6725 u104 104),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2499,(R Z7467 u64 64),Z2499,Z2499⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3586,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),(R (R Z4788 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1712,Z6788,Z1712,Z1712⟩,⟨Z2649,Z7513,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z207 65),Z3800,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1155,(R Z4914 u79 79),Z1155,Z1155⟩,⟨Z1939,(R Z6965 u104 104),Z1939,Z1939⟩,⟨(R u53 Z2817 53),(R Z7735 u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z440,(R (R Z4012 u14 14) u78 78),Z440,Z440⟩,⟨Z1311,Z5197,Z1311,Z1311⟩,⟨Z2173,Z7183,Z2173,Z2173⟩,(R u121 Z3039 121)⟩,⟨⟨Z719,(R Z4365 u91 91),Z719,Z719⟩,⟨(R u32 Z1513 32),Z5736,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z7387 u64 64) u104 104),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3351⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3637,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1776,(R Z6838 u64 64),Z1776,Z1776⟩,⟨(R u124 Z2697 124),Z7595,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R Z276 u78 78),Z3854,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1179,(R Z4975 u79 79),Z1179,Z1179⟩,⟨(R Z1976 u104 104),Z7005,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2857,(R Z7775 u64 64),Z2857,Z2857⟩⟩,⟨⟨Z512,(R (R Z4043 u14 14) u78 78),Z512,Z512⟩,⟨Z1346,Z5296,Z1346,Z1346⟩,⟨(R Z2214 u47 47),Z7223,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4694,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1556 32),Z6129,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R Z2400 u78 78),(R Z7428 u104 104),(R Z2400 u78 78),(R Z2400 u78 78)⟩,Z3413⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3686,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1102,(R (R Z4845 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u4 Z1825 4),(R Z6895 u104 104),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),(R Z7646 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3885,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1212,(R Z5038 u79 79),Z1212,Z1212⟩,⟨Z2035,(R Z7052 u64 64),Z2035,Z2035⟩,⟨(R Z2910 u104 104),(R Z7819 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u4 Z561 4),Z4142,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1405 32),(R Z5462 u91 91),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2239,(R Z7259 u104 104),Z2239,Z2239⟩,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z890 u50 50),(R (R (R Z4746 u14 14) u78 78) u79 79),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨Z1572,Z6537,Z1572,Z1572⟩,⟨(R (R Z2475 u47 47) u64 64),Z7449,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3467⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3745,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1124,(R (R Z4869 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u53 Z1874 53),Z6921,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),Z7678,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z3988 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1251 57),Z5127,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2125 121),Z7128,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125)⟩,⟨⟨Z611,Z4250,Z611,Z611⟩,⟨Z1485,Z5552,Z1485,Z1485⟩,⟨(R u124 Z2276 124),(R Z7301 u104 104),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3295 124)⟩,⟨⟨Z970,(R (R Z4767 u14 14) u78 78),Z970,Z970⟩,⟨(R u32 Z1618 32),(R Z6747 u64 64),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7473 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),(R (R Z4794 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1735 u50 50),Z6799,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2663 u113 113),(R Z7530 u64 64),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u65 Z214 65),Z3823,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1160,(R Z4936 u79 79),Z1160,Z1160⟩,⟨Z1946,Z6973,Z1946,Z1946⟩,⟨(R u53 Z2821 53),(R Z7740 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z464,(R (R Z4016 u14 14) u78 78),Z464,Z464⟩,⟨Z1319,(R Z5221 u91 91),Z1319,Z1319⟩,⟨(R Z2183 u122 122),Z7192,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u124 Z3086 124)⟩,⟨⟨(R Z730 u47 47),Z4414,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1533,Z5746,Z1533,Z1533⟩,⟨Z2362,Z7402,Z2362,Z2362⟩,Z3357⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3644,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1070,(R (R Z4816 u14 14) u78 78),Z1070,Z1070⟩,⟨Z1788,(R Z6847 u64 64),Z1788,Z1788⟩,⟨(R u124 (R u114 Z2706 114) 124),(R Z7619 u104 104),(R u124 (R u114 Z2706 114) 124),(R u124 (R u114 Z2706 114) 124)⟩⟩,⟨⟨Z290,Z3873,Z290,Z290⟩,⟨Z1183,(R Z4998 u79 79),Z1183,Z1183⟩,⟨(R Z1998 u47 47),(R Z7021 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2881 u64 64),(R (R Z7786 u64 64) u104 104),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z523,(R (R Z4047 u14 14) u78 78),Z523,Z523⟩,⟨Z1358,Z5356,Z1358,Z1358⟩,⟨(R u111 Z2220 111),Z7233,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3177⟩,⟨⟨(R u1 Z823 1),Z4718,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 Z1560 32),Z6309,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 Z2432 111),(R Z7433 u64 64),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3692,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1107,(R (R Z4850 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u4 Z1833 4),Z6902,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),Z7656,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z3974 u14 14) u78 78) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1224,(R Z5052 u79 79),Z1224,Z1224⟩,⟨Z2047,Z7073,Z2047,Z2047⟩,⟨(R u57 Z2917 57),(R Z7826 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z569,Z4170,Z569,Z569⟩,⟨(R u124 Z1436 124),(R Z5492 u91 91),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2246,(R Z7272 u104 104),Z2246,Z2246⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u114 Z903 114),(R (R Z4751 u14 14) u78 78),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6553,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7455 u104 104),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3760,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1128,(R (R Z4875 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u117 Z1903 117),(R Z6931 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2783 117),Z7688,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),Z5136,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2143,(R Z7136 u64 64),Z2143,Z2143⟩,Z2999⟩,⟨⟨(R Z625 u45 45),Z4306,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1496 u125 125),Z5582,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u124 Z2282 124),Z7333,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3304⟩,⟨⟨(R u4 Z980 4),(R (R Z4772 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R u32 Z1629 32) u64 64),Z6755,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u114 Z2605 114),(R (R Z7478 u64 64) u104 104),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3570,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z989 4),(R (R Z4779 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1680,Z6781,Z1680,Z1680⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),(R Z7485 u64 64),(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u1 Z180 1),Z3787,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1135,(R (R Z4894 u14 14) u78 78),Z1135,Z1135⟩,⟨(R u117 Z1913 117),Z6939,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2788 117),Z7703,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4005 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,Z5155,Z1288,Z1288⟩,⟨Z2155,Z7173,Z2155,Z2155⟩,(R u57 Z3014 57)⟩,⟨⟨Z707,(R Z4330 u91 91),Z707,Z707⟩,⟨(R u32 Z1501 32),Z5676,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u111 (R u109 Z2322 109) 111),(R Z7347 u104 104),(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1041 53),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u114 Z1744 114),(R Z6823 u104 104),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2689 u50 50),Z7576,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R Z249 u14 14),Z3830,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1169,(R (R Z4956 u79 79) u91 91),Z1169,Z1169⟩,⟨Z1957,(R Z6986 u104 104),Z1957,Z1957⟩,⟨(R u117 Z2836 117),(R Z7754 u104 104),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z490,(R (R Z4030 u14 14) u78 78),Z490,Z490⟩,⟨Z1328,Z5256,Z1328,Z1328⟩,⟨Z2191,Z7198,Z2191,Z2191⟩,(R u124 Z3097 124)⟩,⟨⟨(R u32 Z766 32),Z4538,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5800,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u109 Z2377 109),Z7421,(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3672,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,(R (R Z4824 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1813,(R Z6868 u64 64),Z1813,Z1813⟩,⟨(R u53 Z2722 53),Z7636,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z304,Z3878,Z304,Z304⟩,⟨(R u32 Z1191 32),(R Z5011 u79 79),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u111 Z2018 111),(R Z7033 u64 64),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2894,Z7799,Z2894,Z2894⟩⟩,⟨⟨Z546,(R Z4080 u79 79),Z546,Z546⟩,⟨Z1366,Z5399,Z1366,Z1366⟩,⟨(R u111 Z2226 111),Z7243,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3183⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z4736 u14 14) u78 78) u79 79) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1565,Z6453,Z1565,Z1565⟩,⟨(R u111 Z2444 111),Z7440,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3439⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3724,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1116,(R (R Z4858 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u68 Z1848 68),Z6910,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z7667 u104 104),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z3981 u14 14) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1233 u96 96),Z5071,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u57 Z2086 57),Z7086,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2926 57),(R (R Z7836 u64 64) u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4206,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1471,Z5525,Z1471,Z1471⟩,⟨Z2264,(R Z7289 u64 64),Z2264,Z2264⟩,(R u111 Z3245 111)⟩,⟨⟨Z935,(R (R Z4757 u14 14) u78 78),Z935,Z935⟩,⟨(R u32 Z1607 32),(R (R Z6669 u64 64) u104 104),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u111 Z2487 111),(R Z7462 u104 104),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3577,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u65 Z1698 65),Z6785,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,(R Z7506 u104 104),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z192 1),Z3795,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1146,(R (R Z4900 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1928,(R Z6945 u64 64),Z1928,Z1928⟩,⟨(R u53 Z2808 53),(R Z7719 u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4009 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1305,Z5177,Z1305,Z1305⟩,⟨Z2163,Z7179,Z2163,Z2163⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z713,(R Z4350 u91 91),Z713,Z713⟩,⟨Z1507,Z5715,Z1507,Z1507⟩,⟨(R u111 (R u109 Z2332 109) 111),Z7365,(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z4806 u14 14) u78 78) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1760,Z6830,Z1760,Z1760⟩,⟨(R u114 Z2693 114),Z7586,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z264,Z3835,Z264,Z264⟩,⟨Z1176,(R (R Z4964 u79 79) u91 91),Z1176,Z1176⟩,⟨(R Z1973 u104 104),(R Z7000 u64 64),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2846 117),(R Z7762 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z500,(R (R Z4036 u14 14) u78 78),Z500,Z500⟩,⟨(R Z1338 u122 122),Z5266,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2210 u47 47),Z7217,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u124 (R Z3101 u122 122) 124)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4614,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1553,Z5989,Z1553,Z1553⟩,⟨Z2385,Z7425,Z2385,Z2385⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3682,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,(R (R Z4840 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1817,(R Z6883 u64 64),Z1817,Z1817⟩,⟨(R u53 Z2726 53),(R Z7642 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3882,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1205,(R Z5025 u79 79),Z1205,Z1205⟩,⟨Z2032,Z7044,Z2032,Z2032⟩,⟨Z2907,(R Z7814 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z555 4),Z4122,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1396,(R Z5452 u91 91),Z1396,Z1396⟩,⟨(R u111 Z2233 111),(R Z7251 u104 104),(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z887 u50 50),(R (R (R Z4741 u14 14) u78 78) u79 79),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1569,(R Z6491 u64 64),Z1569,Z1569⟩,⟨Z2467,Z7446,Z2467,Z2467⟩,Z3446⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3729,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1120,(R (R Z4864 u14 14) u78 78),Z1120,Z1120⟩,⟨(R u68 Z1860 68),(R Z6916 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2757 53),(R Z7674 u104 104),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z3985 u14 14) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1242 57),(R Z5101 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),(R Z7112 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2937 121),(R Z7851 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4228,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1476,Z5540,Z1476,Z1476⟩,⟨Z2269,Z7297,Z2269,Z2269⟩,(R Z3259 u125 125)⟩,⟨⟨(R Z967 u91 91),(R (R Z4763 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u32 Z1612 32),(R Z6730 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2506 u104 104),(R Z7468 u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),(R (R Z4789 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1717,Z6789,Z1717,Z1717⟩,⟨Z2659,Z7515,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z208 65),Z3801,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1156,(R Z4925 u79 79),Z1156,Z1156⟩,⟨Z1942,Z6967,Z1942,Z1942⟩,⟨(R u53 Z2818 53),Z7736,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z450,(R (R Z4013 u14 14) u78 78),Z450,Z450⟩,⟨Z1315,Z5206,Z1315,Z1315⟩,⟨Z2175,(R Z7187 u64 64),Z2175,Z2175⟩,(R u124 Z3083 124)⟩,⟨⟨Z722,Z4374,Z722,Z722⟩,⟨(R u32 Z1515 32),Z5737,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2348,(R Z7394 u64 64),Z2348,Z2348⟩,Z3352⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3639,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1777,Z6839,Z1777,Z1777⟩,⟨(R u124 Z2700 124),(R Z7596 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R Z279 u78 78),Z3861,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1180,(R Z4978 u79 79),Z1180,Z1180⟩,⟨Z1977,(R Z7008 u64 64),Z1977,Z1977⟩,⟨Z2859,(R Z7781 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z514,(R (R Z4044 u14 14) u78 78),Z514,Z514⟩,⟨Z1347,Z5297,Z1347,Z1347⟩,⟨(R Z2215 u47 47),Z7228,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4702,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 Z1557 32),Z6193,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z7429,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,Z3415⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3689,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1103,(R (R Z4847 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u4 Z1827 4),Z6897,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),(R Z7651 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,⟨Z1215,(R Z5040 u79 79),Z1215,Z1215⟩,⟨Z2038,(R Z7067 u64 64),Z2038,Z2038⟩,⟨(R Z2911 u104 104),(R Z7821 u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u4 Z563 4),Z4146,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1406 32),(R Z5471 u91 91),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2242,Z7260,Z2242,Z2242⟩,Z3211⟩,⟨⟨Z895,(R (R (R Z4747 u14 14) u78 78) u79 79),Z895,Z895⟩,⟨Z1573,Z6541,Z1573,Z1573⟩,⟨(R Z2476 u47 47),Z7451,(R Z2476 u47 47),(R Z2476 u47 47)⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3756,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1125,(R (R Z4871 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u53 Z1883 53),Z6923,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7681 u64 64),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z3989 u14 14) u78 78) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1253 57),Z5129,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7129,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u57 Z2952 57)⟩,⟨⟨Z613,Z4266,Z613,Z613⟩,⟨Z1487,Z5568,Z1487,Z1487⟩,⟨(R u124 Z2278 124),Z7302,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u4 Z973 4),(R (R Z4768 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u32 Z1620 32),Z6749,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u114 Z2598 114),(R Z7474 u104 104),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R (R Z4795 u14 14) u78 78),Z1023,Z1023⟩,⟨(R Z1736 u50 50),(R Z6800 u104 104),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R Z2665 u113 113),(R Z7540 u104 104),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u65 Z218 65),Z3826,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1161,(R Z4948 u79 79),Z1161,Z1161⟩,⟨Z1947,(R Z6976 u104 104),Z1947,Z1947⟩,⟨(R u53 Z2822 53),Z7743,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z476,(R (R Z4022 u14 14) u78 78),Z476,Z476⟩,⟨Z1320,Z5234,Z1320,Z1320⟩,⟨(R Z2185 u122 122),Z7193,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u124 Z3087 124)⟩,⟨⟨(R Z731 u47 47),Z4498,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1535,Z5759,Z1535,Z1535⟩,⟨Z2365,Z7404,Z2365,Z2365⟩,Z3359⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3647,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,(R (R Z4817 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1789,(R Z6855 u64 64),Z1789,Z1789⟩,⟨(R u124 (R u114 Z2707 114) 124),(R (R Z7622 u64 64) u104 104),(R u124 (R u114 Z2707 114) 124),(R u124 (R u114 Z2707 114) 124)⟩⟩,⟨⟨Z296,Z3874,Z296,Z296⟩,⟨(R u32 Z1184 32),(R Z5000 u79 79),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2000,(R Z7023 u104 104),Z2000,Z2000⟩,⟨(R Z2883 u64 64),Z7787,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4048 u14 14) u78 78),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1362,Z5359,Z1362,Z1362⟩,⟨(R u111 Z2221 111),Z7234,(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u1 Z825 1),Z4730,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u32 Z1561 32),Z6313,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u111 Z2435 111),Z7434,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3696,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1108,(R (R Z4852 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u4 Z1834 4),Z6905,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),Z7658,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z3975 u14 14) u78 78) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1229 u96 96),(R Z5053 u79 79),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2052,(R Z7076 u104 104),Z2052,Z2052⟩,⟨(R u57 Z2918 57),(R Z7829 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4174,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5493 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2247,(R Z7277 u64 64),Z2247,Z2247⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u114 Z908 114),(R (R Z4752 u14 14) u78 78),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z6561,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u111 Z2481 111),Z7456,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3475⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3761,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1129,(R (R Z4884 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6934,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7690,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3994 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),Z5139,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2147,(R Z7144 u64 64),Z2147,Z2147⟩,(R u57 Z3010 57)⟩,⟨⟨(R u109 Z644 109),(R Z4314 u91 91),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1497 u125 125),Z5661,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u124 Z2284 124),Z7334,(R u124 Z2284 124),(R u124 Z2284 124)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u4 Z982 4),(R (R Z4773 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z6758 u104 104),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z7479,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),(R (R Z4780 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1689 65),Z6782,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z7488 u64 64),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z181 1),Z3789,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1137,(R (R Z4896 u14 14) u78 78),Z1137,Z1137⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z6940 u104 104),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2789 117),(R Z7704 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4006 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1299,Z5158,Z1299,Z1299⟩,⟨Z2157,Z7176,Z2157,Z2157⟩,(R u57 Z3015 57)⟩,⟨⟨Z708,(R Z4334 u91 91),Z708,Z708⟩,⟨(R u32 Z1502 32),Z5691,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z7353,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1043 53),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u114 Z1746 114),Z6824,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R Z2690 u50 50) u60 60),(R Z7577 u64 64),(R (R Z2690 u50 50) u60 60),(R (R Z2690 u50 50) u60 60)⟩⟩,⟨⟨(R Z250 u14 14),Z3831,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1172,(R (R Z4957 u79 79) u91 91),Z1172,Z1172⟩,⟨Z1968,(R Z6991 u64 64),Z1968,Z1968⟩,⟨(R u117 Z2843 117),(R Z7755 u104 104),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4032 u14 14) u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1331,Z5257,Z1331,Z1331⟩,⟨Z2193,Z7200,Z2193,Z2193⟩,(R u124 Z3098 124)⟩,⟨⟨(R u32 Z768 32),Z4546,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5845,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u109 Z2379 109),(R Z7422 u64 64),(R u109 Z2379 109),(R u109 Z2379 109)⟩,Z3380⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3675,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,(R (R Z4825 u14 14) u78 78),Z1090,Z1090⟩,⟨Z1814,(R (R Z6873 u64 64) u104 104),Z1814,Z1814⟩,⟨(R u53 Z2723 53),(R Z7637 u104 104),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z310,Z3879,Z310,Z310⟩,⟨(R u32 Z1197 32),(R Z5014 u79 79),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u111 Z2021 111),(R Z7036 u64 64),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2900,Z7801,Z2900,Z2900⟩⟩,⟨⟨(R u4 Z548 4),(R Z4102 u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1367,Z5401,Z1367,Z1367⟩,⟨(R u111 Z2228 111),(R Z7247 u64 64),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3199⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4737 u14 14) u78 78) u79 79),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1566,(R Z6469 u104 104),Z1566,Z1566⟩,⟨(R u111 (R Z2452 u79 79) 111),Z7442,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3441⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3725,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1117,(R (R Z4859 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u68 Z1853 68),(R Z6911 u104 104),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,Z7668,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z3982 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1234 u96 96),Z5072,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2112 121),Z7107,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2927 57),(R (R Z7839 u64 64) u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4210,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1473,Z5528,Z1473,Z1473⟩,⟨(R Z2266 u60 60),(R Z7292 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u111 Z3247 111)⟩,⟨⟨Z940,(R (R Z4758 u14 14) u78 78),Z940,Z940⟩,⟨(R u32 Z1608 32),Z6716,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u111 Z2490 111),Z7464,(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),(R (R Z4785 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u65 Z1700 65),Z6786,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z7510,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z202 65),Z3797,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1151,(R (R Z4903 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1935,(R Z6953 u104 104),Z1935,Z1935⟩,⟨(R u53 Z2809 53),(R (R Z7722 u64 64) u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4010 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1308,Z5186,Z1308,Z1308⟩,⟨Z2164,Z7181,Z2164,Z2164⟩,(R u121 Z3036 121)⟩,⟨⟨Z716,(R Z4354 u91 91),Z716,Z716⟩,⟨Z1509,Z5721,Z1509,Z1509⟩,⟨(R u111 (R u109 Z2334 109) 111),(R Z7369 u64 64),(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,Z3339⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3633,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1765,Z6832,Z1765,Z1765⟩,⟨(R u124 (R u114 Z2694 114) 124),(R Z7587 u64 64),(R u124 (R u114 Z2694 114) 124),(R u124 (R u114 Z2694 114) 124)⟩⟩,⟨⟨Z270,Z3837,Z270,Z270⟩,⟨Z1177,(R (R Z4965 u79 79) u91 91),Z1177,Z1177⟩,⟨(R Z1974 u104 104),(R Z7003 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2847 117),(R Z7765 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z505,(R (R Z4041 u14 14) u78 78),Z505,Z505⟩,⟨(R Z1339 u122 122),Z5275,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2212 u47 47),Z7220,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u124 (R Z3102 u122 122) 124)⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4658,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u32 Z1554 32),Z6061,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2388,Z7426,Z2388,Z2388⟩,Z3386⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3683,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1099,(R (R Z4842 u14 14) u78 78),Z1099,Z1099⟩,⟨Z1818,Z6884,Z1818,Z1818⟩,⟨(R u53 Z2728 53),Z7643,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z330,Z3883,Z330,Z330⟩,⟨Z1209,(R Z5027 u79 79),Z1209,Z1209⟩,⟨Z2033,(R Z7047 u104 104),Z2033,Z2033⟩,⟨(R Z2908 u104 104),(R Z7817 u64 64),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u4 Z557 4),Z4126,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1399 32),(R Z5453 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u111 Z2234 111),Z7253,(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z888 u50 50),(R (R (R Z4742 u14 14) u78 78) u79 79),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1570,Z6493,Z1570,Z1570⟩,⟨Z2469,(R Z7447 u104 104),Z2469,Z2469⟩,Z3460⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3730,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1122,(R (R Z4866 u14 14) u78 78),Z1122,Z1122⟩,⟨(R u68 Z1864 68),Z6917,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),(R Z7676 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z3986 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1248 57),Z5106,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z7117 u64 64),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z592 68),Z4238,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1478,Z5544,Z1478,Z1478⟩,⟨(R u124 Z2271 124),Z7298,(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u124 Z3291 124)⟩,⟨⟨(R Z968 u91 91),(R (R Z4764 u14 14) u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u32 Z1614 32),Z6733,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7470,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),(R (R Z4790 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1723,Z6791,Z1723,Z1723⟩,⟨(R Z2660 u113 113),Z7520,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u65 Z212 65),Z3803,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1157,(R Z4930 u79 79),Z1157,Z1157⟩,⟨Z1943,(R Z6970 u64 64),Z1943,Z1943⟩,⟨(R u53 Z2819 53),Z7737,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4014 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1316,(R Z5210 u91 91),Z1316,Z1316⟩,⟨Z2177,Z7190,Z2177,Z2177⟩,(R u124 Z3084 124)⟩,⟨⟨(R Z728 u47 47),Z4402,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1518,Z5743,Z1518,Z1518⟩,⟨Z2359,(R Z7397 u64 64),Z2359,Z2359⟩,Z3353⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3641,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4814 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1782,Z6841,Z1782,Z1782⟩,⟨(R u124 Z2701 124),(R Z7599 u104 104),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R Z280 u78 78),Z3866,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1181,(R Z4991 u79 79),Z1181,Z1181⟩,⟨Z1981,(R Z7010 u104 104),Z1981,Z1981⟩,⟨Z2878,(R Z7782 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z515,(R (R Z4045 u14 14) u78 78),Z515,Z515⟩,⟨Z1349,Z5333,Z1349,Z1349⟩,⟨(R u111 Z2216 111),Z7229,(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4714,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1558 32),(R Z6209 u104 104),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z7430,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3690,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1104,(R (R Z4848 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u4 Z1828 4),(R Z6900 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2736 53),Z7653,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z3894 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1218,(R Z5041 u79 79),Z1218,Z1218⟩,⟨Z2039,Z7070,Z2039,Z2039⟩,⟨(R u57 Z2914 57),(R (R Z7822 u64 64) u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4150,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1418 u60 60),(R Z5476 u91 91),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2243,Z7261,Z2243,Z2243⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u114 Z897 114),(R (R (R Z4749 u14 14) u78 78) u79 79),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1594,(R Z6545 u104 104),Z1594,Z1594⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z7452 u64 64),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3758,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1126,(R (R Z4872 u14 14) u78 78),Z1126,Z1126⟩,⟨(R u53 Z1887 53),Z6925,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2781 117),(R Z7684 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z384 u104 104),(R (R (R Z3990 u14 14) u78 78) u91 91),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u57 Z1254 57),Z5133,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7132,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z620 u14 14),Z4298,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1490,Z5570,Z1490,Z1490⟩,⟨Z2279,(R Z7306 u64 64),Z2279,Z2279⟩,(R u124 Z3301 124)⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4769 u14 14) u78 78) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u32 Z1623 32),Z6750,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u114 Z2599 114),(R Z7475 u104 104),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1027 53),(R (R Z4797 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1738 u50 50),Z6801,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2666,Z7567,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z219 65),Z3827,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1163,(R (R Z4952 u79 79) u91 91),Z1163,Z1163⟩,⟨Z1948,Z6977,Z1948,Z1948⟩,⟨(R u117 Z2833 117),Z7744,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z482,(R (R Z4023 u14 14) u78 78),Z482,Z482⟩,⟨Z1322,Z5247,Z1322,Z1322⟩,⟨(R Z2186 u122 122),Z7195,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u124 Z3088 124)⟩,⟨⟨Z758,Z4506,Z758,Z758⟩,⟨Z1544,Z5781,Z1544,Z1544⟩,⟨(R Z2374 u14 14),(R Z7410 u64 64),(R Z2374 u14 14),(R Z2374 u14 14)⟩,Z3372⟩⟩,⟨⟨⟨Z88,Z3649,Z88,Z88⟩,⟨Z1079,(R (R Z4819 u14 14) u78 78),Z1079,Z1079⟩,⟨Z1797,Z6856,Z1797,Z1797⟩,⟨(R u124 Z2709 124),(R Z7629 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z301,Z3875,Z301,Z301⟩,⟨Z1186,(R Z5005 u79 79),Z1186,Z1186⟩,⟨(R Z2001 u47 47),(R (R Z7026 u64 64) u104 104),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2884 u64 64),(R Z7790 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4060 u79 79),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1363,Z5366,Z1363,Z1363⟩,⟨(R u111 Z2222 111),(R Z7237 u64 64),(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4733 u14 14) u78 78) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1562 32),Z6361,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 (R u109 Z2438 109) 111),Z7435,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3707,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1113,(R (R Z4854 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u4 Z1836 4),Z6906,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),(R Z7659 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z3976 u14 14) u78 78) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1230 u96 96),(R Z5056 u79 79),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2053,Z7077,Z2053,Z2053⟩,⟨(R u57 Z2920 57),(R Z7832 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4182,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1447,(R Z5502 u91 91),Z1447,Z1447⟩,⟨Z2249,(R Z7279 u104 104),Z2249,Z2249⟩,(R Z3237 u47 47)⟩,⟨⟨Z911,(R (R (R Z4753 u14 14) u78 78) u91 91),Z911,Z911⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6565 u64 64),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u111 Z2483 111),Z7457,(R u111 Z2483 111),(R u111 Z2483 111)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3762,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1130,(R (R Z4885 u14 14) u78 78),Z1130,Z1130⟩,⟨(R u117 Z1907 117),Z6935,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7691 u104 104),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3996 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5141,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2149,(R Z7146 u104 104),Z2149,Z2149⟩,(R u57 Z3011 57)⟩,⟨⟨(R u109 Z645 109),(R Z4316 u91 91),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1498 u125 125),Z5662,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u124 Z2285 124),(R Z7337 u104 104),(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R Z3314 u96 96)⟩,⟨⟨(R u4 Z984 4),(R (R Z4774 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z6763 u64 64),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z7481,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,Z3563⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32877 ok32877)
