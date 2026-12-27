import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s19647 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 954873077803057180) (lf 90119) (lf 90119)) (node (lf 7852154901) (lf 107761669537806) (lf 7852154901) (lf 7852154901)) (lf 15638241445) (lf 3457357)) (node (node (lf 368653) (lf 9372080983420424912926) (lf 368653) (lf 368653)) (node (lf 125908377215173) (lf 127555160834096) (lf 125908377215173) (lf 125908377215173)) (lf 69826572574799) (lf 878301993096364056)) (node (node (lf 10268893333) (lf 139654620758136) (lf 10268893333) (lf 10268893333)) (lf 113813078204559) (lf 9298276040563618513108) (lf 1135007172595253302)) (node (node (lf 26940786647049) (lf 93467615510536) (lf 26940786647049) (lf 26940786647049)) (lf 8120901717) (lf 140204511772910) (lf 7822284261949826400280))) (node (node (node (lf 2483134469) (lf 1135030259721961500) (lf 2483134469) (lf 2483134469)) (node (lf 1564843) (lf 134150351650836) (lf 1564843) (lf 1564843)) (lf 16040911015) (lf 3424599)) (node (node (lf 113260302033030) (lf 9298113868637915480104) (lf 113260302033030) (lf 113260302033030)) (node (lf 57729259987013) (lf 130857453863016) (lf 57729259987013) (lf 57729259987013)) (lf 1974385) (lf 107215269134364)) (node (node (lf 10478164980977407000588) (lf 8265042170506912530496) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 62128917192783) (lf 16577880247) (lf 1135023667417153620)) (node (node (lf 1342130966025822242) (lf 78074720927756) (lf 1342130966025822242) (lf 1342130966025822242)) (lf 2056413) (lf 3408153) (lf 900806791724777500))) (node (node (node (lf 13355786375) (lf 123155906297886) (lf 13355786375) (lf 13355786375)) (node (lf 1564735) (lf 114360215797796) (lf 1564735) (lf 1564735)) (lf 136905372803241) (lf 3244399)) (node (node (lf 10403094675) (lf 139650191573046) (lf 10403094675) (lf 10403094675)) (node (lf 1044949476249747592) (lf 129756331606096) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 132507192107217) (lf 1080971123556745246)) (node (node (lf 12886196376) (lf 9372062987713613070400) (lf 12886196376) (lf 12886196376)) (lf 132506252353737) (lf 16712106216) (lf 927825091356753944)) (node (node (lf 11611234469) (lf 93467883945996) (lf 11611234469) (lf 11611234469)) (lf 138553499295956) (lf 3522847) (lf 11543085084))) (node (node (node (lf 900812293645844612) (lf 9298023791147809767454) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 175926223028272) (lf 114360618450986) (lf 175926223028272) (lf 175926223028272)) (lf 9224444023324234301610) (lf 3416479)) (node (node (lf 2080579607) (lf 136353267253326) (lf 2080579607) (lf 2080579607)) (lf 12249052440094292082700) (lf 16443662515) (lf 13826023502)) (node (node (lf 8412490009117514285188) (lf 9372063014101892137072) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 120960574849172) (lf 2072701) (lf 9371702677753190219800)) (node (node (lf 7583703085) (lf 1146892) (lf 7583703085) (lf 7583703085)) (lf 1990887) (lf 3350935) (lf 864791188308672540)))) (node (node (node (node (lf 1335429) (lf 1135017065582231580) (lf 1335429) (lf 1335429)) (node (lf 1499191) (lf 130851414065166) (lf 1499191) (lf 1499191)) (lf 16443547845) (lf 3408207)) (node (node (lf 94567463469188) (lf 123156577386536) (lf 94567463469188) (lf 94567463469188)) (node (lf 8412670170696942895236) (lf 114361155321906) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 140203907735787) (lf 1008913529116033048)) (node (node (lf 84122707067016) (lf 8265042165009354391606) (lf 84122707067016) (lf 84122707067016)) (lf 936862535504150670) (lf 1135041812513980628) (lf 954870336271843392)) (node (node (lf 128104984289447) (lf 97865662087176) (lf 128104984289447) (lf 128104984289447)) (lf 6510288921) (lf 1148555360443678910) (lf 9371846792941266337816))) (node (node (node (lf 10000343173) (lf 1144046255204073500) (lf 10000343173) (lf 10000343173)) (node (lf 1466523) (lf 7674611236765148987428) (lf 1466523) (lf 1466523)) (lf 66528037642313) (lf 3408225)) (node (node (lf 3288457225) (lf 105564659515436) (lf 3288457225) (lf 3288457225)) (node (lf 99135164195684672269221896) (lf 1949806) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 62129856913489) (lf 116561319460892)) (node (node (lf 1288063580369010710) (lf 7822347334334842257472) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 7583965257) (lf 9372063017957968363702) (lf 1144037463741677664)) (node (node (lf 1417261) (lf 78074720927756) (lf 1417261) (lf 1417261)) (lf 794717) (lf 3522841) (lf 1116979577059786780))) (node (node (node (lf 11208417415) (lf 139648580960286) (lf 11208417415) (lf 11208417415)) (node (lf 69823216672799) (lf 127554489745446) (lf 69823216672799) (lf 69823216672799)) (lf 9150666052579048063144) (lf 3252619)) (node (node (lf 1946361877) (lf 123158187999296) (lf 1946361877) (lf 1946361877)) (node (lf 15772278987) (lf 134155988795496) (lf 15772278987) (lf 15772278987)) (lf 132507057856721) (lf 13087604776)) (node (node (lf 15033958552) (lf 8855365006862502707272) (lf 15033958552) (lf 15033958552)) (lf 131956429430990) (lf 8389615723) (lf 1134990677302804504)) (node (node (lf 11879686309) (lf 96766418878476) (lf 11879686309) (lf 11879686309)) (lf 193520556802136) (lf 3162407) (lf 1116987273641295900))) (node (node (node (lf 9597722763) (lf 9298059819944828796958) (lf 9597722763) (lf 9597722763)) (node (lf 21475369008) (lf 114361021104176) (lf 21475369008) (lf 21475369008)) (lf 8389500973) (lf 3539325)) (node (node (lf 10671562903) (lf 131955623329876) (lf 10671562903) (lf 10671562903)) (lf 1695823) (lf 68727597867093) (lf 16644595832)) (node (node (lf 10847144904496058220550) (lf 6493884492663606050824) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 974937) (lf 1711436585663037532) (lf 109961363914776)) (node (node (lf 7583834161) (lf 8781587004781436207116) (lf 7583834161) (lf 7583834161)) (lf 1925283) (lf 3473729) (lf 1008906378532012060)))) (node (node (node (node (lf 1335431) (lf 1117005965339246620) (lf 1335431) (lf 1335431)) (node (lf 135801968418983) (lf 96766955749396) (lf 135801968418983) (lf 135801968418983)) (lf 7449944167) (lf 3539279)) (node (node (lf 1171471) (lf 139649252048936) (lf 1171471) (lf 1171471)) (node (lf 13893181639) (lf 1458226) (lf 13893181639) (lf 13893181639)) (lf 140203773485263) (lf 89620801110044)) (node (node (lf 10671579275) (lf 9298086854736732602422) (lf 10671579275) (lf 10671579275)) (lf 1712209) (lf 8121147495) (lf 1144019869408149568)) (node (node (lf 128104447385737) (lf 7674728314962298044424) (lf 128104447385737) (lf 128104447385737)) (lf 761931) (lf 3547567) (lf 9298113859841822457880))) (node (node (node (lf 11074117765) (lf 92369580261406) (lf 11074117765) (lf 11074117765)) (node (lf 12819194011) (lf 96768029491236) (lf 12819194011) (lf 12819194011)) (lf 136905372803303) (lf 3514795)) (node (node (lf 5435924489) (lf 139649520484396) (lf 5435924489) (lf 5435924489)) (node (lf 128107132035271) (lf 127556503011396) (lf 128107132035271) (lf 128107132035271)) (lf 62129722695729) (lf 131954482479132)) (node (node (lf 10671546511) (lf 9298086860234290741312) (lf 10671546511) (lf 10671546511)) (lf 925777) (lf 1693419988264583256) (lf 1144052856904466556)) (node (node (lf 24741897609229) (lf 81373255860236) (lf 24741897609229) (lf 24741897609229)) (lf 8389369941) (lf 3473693) (lf 819747494782369820))) (node (node (node (lf 4899151881) (lf 9150404802561591132190) (lf 4899151881) (lf 4899151881)) (node (lf 140200686117047) (lf 96768432144426) (lf 140200686117047) (lf 140200686117047)) (lf 7449960491) (lf 3449251)) (node (node (lf 117108257235091) (lf 139650862661696) (lf 117108257235091) (lf 117108257235091)) (lf 5033730061) (lf 1085498367919587536) (lf 878301994438541356)) (node (node (lf 1351843) (lf 8855446071655795523656) (lf 1351843) (lf 1351843)) (lf 12544308438262711230532) (lf 16980599027) (lf 7379409281792660979736)) (node (node (lf 15906218149) (lf 96766418878476) (lf 15906218149) (lf 15906218149)) (lf 15101296848) (lf 3195179) (lf 13422362652))) (node (node (node (lf 11476787339) (lf 9150539910550412492830) (lf 11476787339) (lf 11476787339)) (node (lf 1597507) (lf 1441840) (lf 1597507) (lf 1597507)) (lf 132507057823917) (lf 3441023)) (node (node (lf 10671546503) (lf 131956428636256) (lf 10671546503) (lf 10671546503)) (lf 12322920481182758518798) (lf 8389566549) (lf 17046683715)) (node (node (lf 1035920284480454790) (lf 76974940848136) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 974871) (lf 1139548161054703836) (lf 136349643374616)) (node (node (lf 131954281685164) (lf 129751768203276) (lf 131954281685164) (lf 131954281685164)) (lf 7315726437) (lf 3342661) (lf 900825483422728220)))) (node (node (node (node (lf 1597579) (lf 1117009263874179100) (lf 1597579) (lf 1597579)) (node (lf 1107986125593821334) (lf 129752305074196) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 16577798375) (lf 3473749)) (node (node (lf 86871016292486) (lf 9298023796645367906344) (lf 86871016292486) (lf 86871016292486)) (node (lf 13893165191) (lf 1605700) (lf 13893165191) (lf 13893165191)) (lf 1080995317913796814) (lf 1597468)) (node (node (lf 1279038238836817932) (lf 9371954895824997842998) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 663631) (lf 17114800375) (lf 1135017070347386952)) (node (node (lf 1044928033423917192) (lf 129751499767816) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 614427) (lf 3457297) (lf 774706000279355420))) (node (node (node (lf 13221798021) (lf 100066161770526) (lf 13221798021) (lf 13221798021)) (node (lf 2072769) (lf 129753378816036) (lf 2072769) (lf 2072769)) (lf 132506789388489) (lf 3228003)) (node (node (lf 1225023080049508360) (lf 123157516910646) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 128107132035209) (lf 8707908152260916215888) (lf 128107132035209) (lf 128107132035209)) (lf 13577312605488510795824) (lf 13087522846)) (node (node (lf 12953313433) (lf 8855446067257749012544) (lf 12953313433) (lf 12953313433)) (lf 7584096337) (lf 136905708437736) (lf 10200776728)) (node (node (lf 59926672416805) (lf 7674584201973245181964) (lf 59926672416805) (lf 59926672416805)) (lf 8389369885) (lf 3408159) (lf 1008898681950502940))) (node (node (node (lf 92919001325701) (lf 7600923336363444011038) (lf 92919001325701) (lf 92919001325701)) (node (lf 140200551833759) (lf 129753781469226) (lf 140200551833759) (lf 140200551833759)) (lf 16846282987) (lf 3187075)) (node (node (lf 116558434312338) (lf 136352864600136) (lf 116558434312338) (lf 116558434312338)) (lf 6241787917) (lf 1085497268139327664) (lf 13087719478)) (node (node (lf 88255274378863047984037892) (lf 8855446074954330406990) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 134705007206597) (lf 17114816747) (lf 9297870665461944008728)) (node (node (lf 1450033) (lf 114358605185036) (lf 1450033) (lf 1450033)) (lf 1990885) (lf 3522869) (lf 16107044892))) (node (node (node (lf 1155085) (lf 9298239963929923944478) (lf 1155085) (lf 1155085)) (node (lf 1663171) (lf 8781587024572645507120) (lf 1663171) (lf 1663171)) (lf 1135039063399415980) (lf 1597475)) (node (node (lf 10330573011789929414664) (lf 136355548954736) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 131405666967751) (lf 139104933028069) (lf 900827140072210486)) (node (node (lf 26940786663461) (lf 81372987424776) (lf 26940786663461) (lf 26940786663461)) (lf 2023575) (lf 1720444884832075838) (lf 7822239225953552613400)) (node (node (lf 16308953267) (lf 7674638246268285353998) (lf 16308953267) (lf 16308953267)) (lf 6778560549) (lf 3457353) (lf 1116998268757737500))))) (node (node (node (node (node (lf 1106053) (lf 1008916274136809500) (lf 1106053) (lf 1106053)) (node (lf 7852040213) (lf 8707800029585975410702) (lf 7852040213) (lf 7852040213)) (lf 16443613413) (lf 3490125)) (node (node (lf 3020136461) (lf 94569274638376) (lf 3020136461) (lf 3020136461)) (node (lf 1026937276696404162) (lf 8781713125362212110384) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 69826438324303) (lf 878307490654584856)) (node (node (lf 84122774184073) (lf 139654889193596) (lf 84122774184073) (lf 84122774184073)) (lf 131405532717199) (lf 1135043461982863588) (lf 1135014320695902262)) (node (node (lf 57727649128485) (lf 96766150443016) (lf 57727649128485) (lf 57727649128485)) (lf 5973385241) (lf 140204511772862) (lf 9150449835259330035736))) (node (node (node (lf 2483200005) (lf 1144037459110920220) (lf 2483200005) (lf 2483200005)) (node (lf 1564827) (lf 91270471270436) (lf 1564827) (lf 1564827)) (lf 16577781927) (lf 3359067)) (node (node (lf 1006739465) (lf 9371900844932887904296) (lf 1006739465) (lf 1006739465)) (node (lf 57729796874309) (lf 134155988795496) (lf 57729796874309) (lf 57729796874309)) (lf 62129856946281) (lf 109962102112284)) (node (node (lf 1279072873654419468) (lf 8855337980866691924032) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 6510223439) (lf 17114783975) (lf 1144030866671910996)) (node (node (lf 10994736873683535806474) (lf 7674485122781442850828) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 137453719077018) (lf 3424537) (lf 927828389891653660))) (node (node (node (lf 10134610055) (lf 131951999451166) (lf 10134610055) (lf 10134610055)) (node (lf 35738356211743) (lf 129753378816036) (lf 35738356211743) (lf 35738356211743)) (lf 132506789159081) (lf 3457393)) (node (node (lf 12013707411) (lf 109964048269376) (lf 12013707411) (lf 12013707411)) (node (lf 1044949476249731208) (lf 130855843250256) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 132507192074449) (lf 1134996726899245086)) (node (node (lf 15033680024) (lf 9372081002112122585152) (lf 15033680024) (lf 15033680024)) (lf 1080987069898670280) (lf 2056315) (lf 954846689523630104)) (node (node (lf 95119232770189) (lf 7674611223571009454092) (lf 95119232770189) (lf 95119232770189)) (lf 1843297) (lf 3178789) (lf 900814488306286620))) (node (node (node (lf 900812294652502150) (lf 9371810767442782191646) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 21475369022) (lf 129753781469226) (lf 21475369022) (lf 21475369022)) (lf 1941613) (lf 3441021)) (node (node (lf 3691192343) (lf 138552290541646) (lf 3691192343) (lf 3691192343)) (lf 12249124497688330010636) (lf 1126035163149394098) (lf 14228676692)) (node (node (lf 1026913085091496068) (lf 9372081028500401651824) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 134155184283796) (lf 1711436586065756268) (lf 94568200896536)) (node (node (lf 4362477609) (lf 7674728317161321299980) (lf 4362477609) (lf 4362477609)) (lf 1892547) (lf 3375425) (lf 900819985864507420)))) (node (node (node (node (lf 1597573) (lf 1144024264971190300) (lf 1597573) (lf 1597573)) (node (lf 11437512784544503578646) (lf 90169885884436) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 16443547813) (lf 3440975)) (node (node (lf 11543879818) (lf 131952670539816) (lf 11543879818) (lf 11543879818)) (node (lf 1026937276495052932) (lf 127555295051826) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 132507192090831) (lf 1080971123154092056)) (node (node (lf 1269787) (lf 9298059833138968330294) (lf 1269787) (lf 1269787)) (lf 1071971074416656526) (lf 1135043461982748884) (lf 1008913531800387648)) (node (node (lf 128104447402121) (lf 127552476479496) (lf 128104447402121) (lf 128104447402121)) (lf 8120901705) (lf 3252619) (lf 9150512885654113337368))) (node (node (node (lf 11074084997) (lf 1135043453861691420) (lf 11074084997) (lf 11074084997)) (node (lf 2056371) (lf 8707628904894762926116) (lf 2056371) (lf 2056371)) (lf 66527500509225) (lf 3440993)) (node (node (lf 5435940873) (lf 116559775957036) (lf 5435940873) (lf 5435940873)) (node (lf 99135754527527676485877768) (lf 1998964) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 62129856913457) (lf 123158389325852)) (node (node (lf 1288063580369010702) (lf 8265069192104676802624) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 663625) (lf 2039929) (lf 1135039060579942512)) (node (node (lf 26941055131685) (lf 81373255860236) (lf 26941055131685) (lf 26941055131685)) (lf 8389402717) (lf 3375389) (lf 1134993975837704220))) (node (node (node (lf 13356032135) (lf 7084369466302363254814) (lf 13356032135) (lf 13356032135)) (node (lf 1432213954964668446) (lf 1359910) (lf 1432213954964668446) (lf 1432213954964668446)) (lf 8855486620552901755048) (lf 3375481)) (node (node (lf 46731190542357) (lf 131954281152576) (lf 46731190542357) (lf 46731190542357)) (node (lf 13893197963) (lf 130857722298476) (lf 13893197963) (lf 13893197963)) (lf 132507057856689) (lf 900827139132686376)) (node (node (lf 303139) (lf 9371873840927309676616) (lf 303139) (lf 303139)) (lf 1080987069898670280) (lf 8523833459) (lf 1143997876691763224)) (node (node (lf 11879686285) (lf 7231916387398939181068) (lf 11879686285) (lf 11879686285)) (lf 193520556802128) (lf 3211559) (lf 1144008871808172060))) (node (node (node (lf 10403029131) (lf 9371846796239801221150) (lf 10403029131) (lf 10403029131)) (node (lf 1581247) (lf 127555160834096) (lf 1581247) (lf 1581247)) (lf 139104396091627) (lf 3359103)) (node (node (lf 10268893319) (lf 136353669906516) (lf 10268893319) (lf 10268893319)) (lf 12322920481182758551622) (lf 8389599349) (lf 16912769148)) (node (node (lf 127005875314855) (lf 76974940848136) (lf 127005875314855) (lf 127005875314855)) (lf 729111) (lf 16980599029) (lf 116558433779736)) (node (node (lf 132503030833321) (lf 114358605185036) (lf 132503030833321) (lf 132503030833321)) (lf 1990851) (lf 3506497) (lf 1116992771199516700)))) (node (node (node (node (lf 1597575) (lf 1135020364117164060) (lf 1597575) (lf 1597575)) (node (lf 855784546461073558) (lf 97866467393556) (lf 855784546461073558) (lf 855784546461073558)) (lf 7047274535) (lf 3375445)) (node (node (lf 5301854223) (lf 7379517376979811090472) (lf 5301854223) (lf 5301854223)) (node (lf 15503794375) (lf 114361155321906) (lf 15503794375) (lf 15503794375)) (lf 140203773452495) (lf 107212987154460)) (node (node (lf 1302683) (lf 9371873831031705026614) (lf 1302683) (lf 1302683)) (lf 5436465225) (lf 8121147447) (lf 1144021520621748288)) (node (node (lf 128104984289417) (lf 107761266884616) (lf 128104984289417) (lf 128104984289417)) (lf 1007709) (lf 3375377) (lf 9371900836136794882072))) (node (node (node (lf 13221601413) (lf 6715371534432717832222) (lf 13221601413) (lf 13221601413)) (node (lf 16845889707) (lf 97867541135396) (lf 16845889707) (lf 16845889707)) (lf 132506789404841) (lf 3539297)) (node (node (lf 5436219405) (lf 105565330604086) (lf 5436219405) (lf 5436219405)) (node (lf 128106595147913) (lf 129755526299716) (lf 128106595147913) (lf 128106595147913)) (lf 62129722499121) (lf 138551552344092)) (node (node (lf 12819095703) (lf 9150539929242110165056) (lf 12819095703) (lf 12819095703)) (lf 62128917192777) (lf 1693419988264484952) (lf 711652306021744664)) (node (node (lf 59926403964965) (lf 6272631652368769122316) (lf 59926403964965) (lf 59926403964965)) (lf 6241820701) (lf 3490077) (lf 864783491727163420))) (node (node (node (lf 4899282953) (lf 9297978755151535980574) (lf 4899282953) (lf 4899282953)) (node (lf 12819292319) (lf 8707655929791062081578) (lf 12819292319) (lf 12819292319)) (lf 16040960235) (lf 3473785)) (node (node (lf 117108257235077) (lf 116561655005256) (lf 117108257235077) (lf 117108257235077)) (lf 7315480589) (lf 1085498367919587504) (lf 1008913530458210348)) (node (node (lf 1368227) (lf 9372026963314640552008) (lf 1368227) (lf 1368227)) (lf 12544200349672429617172) (lf 16980599019) (lf 7600770210677578252312)) (node (node (lf 130303739076749) (lf 7674647252368028483596) (lf 130303739076749) (lf 130303739076749)) (lf 106994141370981130044981282) (lf 3244331) (lf 13825064988))) (node (node (node (lf 13624270987) (lf 9298113863140357341214) (lf 13624270987) (lf 13624270987)) (node (lf 565315) (lf 107763951239216) (lf 565315) (lf 565315)) (lf 139104396091565) (lf 3473791)) (node (node (lf 12282224791) (lf 136354475212896) (lf 12282224791) (lf 12282224791)) (lf 12322920480632667160590) (lf 139104933028083) (lf 17047249022)) (node (node (lf 8486322021408760414342) (lf 6493893499862860808200) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1540295949652901910) (lf 2089087) (lf 138548666662936)) (node (node (lf 131954281685160) (lf 130851279847436) (lf 131954281685160) (lf 131954281685160)) (lf 7047258181) (lf 3375433) (lf 927847081589604380)))) (node (node (node (node (lf 1335443) (lf 1135023662652096540) (lf 1335443) (lf 1335443)) (node (lf 1107989974220062870) (lf 134150351650836) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15638257863) (lf 3490133)) (node (node (lf 927828394254614662) (lf 7822320299542938452008) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 15503777927) (lf 127557308317776) (lf 15503777927) (lf 15503777927)) (lf 1144046262788374734) (lf 100066497314844)) (node (node (lf 10478164980977407000588) (lf 9372080996614564446262) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 53331750412361) (lf 16712130791) (lf 1144024269602144328)) (node (node (lf 1044931881915957384) (lf 6051171644292049518604) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1007643) (lf 3490065) (lf 10603446300))) (node (node (node (lf 7231862348606289805445) (lf 105563719991326) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2072749) (lf 134151425392676) (lf 2072749) (lf 2072749)) (lf 132506789388457) (lf 3342691)) (node (node (lf 1225023082331226124) (lf 131953610063926) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1044949476249747652) (lf 8781695128555888640080) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 13577312605488242360368) (lf 878307491057238046)) (node (node (lf 15100797081) (lf 9150666030031676768320) (lf 15100797081) (lf 15100797081)) (lf 123709085573321) (lf 16712122612) (lf 819738698689249304)) (node (node (lf 59926672416781) (lf 8707601870102859120652) (lf 59926672416781) (lf 59926672416781)) (lf 15101305045) (lf 3440927) (lf 1080956277062172700))) (node (node (node (lf 110512261243017) (lf 7822284265248361283614) (lf 110512261243017) (lf 110512261243017)) (node (lf 1144019871287656606) (lf 1392682) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 16040943819) (lf 3219847)) (node (node (lf 116558232961156) (lf 138551887888456) (lf 116558232961156) (lf 116558232961156)) (lf 7315529741) (lf 1990771) (lf 12886237248)) (node (node (lf 125905692598437) (lf 9372026966613175435342) (lf 125905692598437) (lf 125905692598437)) (lf 134705007206549) (lf 2089211) (lf 9371657641756916432920)) (node (node (lf 3288703017) (lf 127552744914956) (lf 3288703017) (lf 3288703017)) (lf 1876163) (lf 3359031) (lf 16643981340))) (node (node (node (lf 106507) (lf 9372026940224896368670) (lf 106507) (lf 106507)) (node (lf 1613893) (lf 114361021104176) (lf 1613893) (lf 1613893)) (lf 1135037413930598572) (lf 107212584484888)) (node (node (lf 1261056275853262868) (lf 138554572243056) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 114912858267791) (lf 139104933028053) (lf 954870335600754742)) (node (node (lf 22542605918217) (lf 8707601867903835865096) (lf 22542605918217) (lf 22542605918217)) (lf 16510402710) (lf 1720444884563640382) (lf 8264961083723387158552)) (node (node (lf 1089971177395601554) (lf 96766553096206) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 15906709733) (lf 3539273) (lf 1135012667535654940))))) (node (node (node (node (node (lf 1138821) (lf 1080973869248479260) (lf 1138821) (lf 1138821)) (node (lf 169332575715348) (lf 8781587005880947834894) (lf 169332575715348) (lf 169332575715348)) (lf 15906676933) (lf 3539277)) (node (node (lf 94567463469188) (lf 100066832859176) (lf 94567463469188) (lf 94567463469188)) (node (lf 954873085387358340) (lf 129754184122416) (lf 954873085387358340) (lf 954873085387358340)) (lf 69826438291535) (lf 900827138058944536)) (node (node (lf 10268893321) (lf 7379562420672666271798) (lf 10268893321) (lf 10268893321)) (lf 131405532684431) (lf 1135043461982863572) (lf 1144021519950659638)) (node (node (lf 57727112224777) (lf 8707655911099364409352) (lf 57727112224777) (lf 57727112224777)) (lf 6510288969) (lf 140204511707326) (lf 7822320290746845429784))) (node (node (node (lf 4630814725) (lf 1117024657037197340) (lf 4630814725) (lf 4630814725)) (node (lf 2056383) (lf 6494019616045590200356) (lf 2056383) (lf 2056383)) (lf 15503777959) (lf 3391835)) (node (node (lf 3288457229) (lf 9372026945722454507560) (lf 3288457229) (lf 3288457229)) (node (lf 57729259970569) (lf 1900648) (lf 57729259970569) (lf 57729259970569)) (lf 62129856946257) (lf 109964249595932)) (node (node (lf 1302559) (lf 9150485886046581620800) (lf 1302559) (lf 1302559)) (lf 7583965263) (lf 17114783927) (lf 1080987068958376032)) (node (node (lf 15772000427) (lf 8707502790911056789516) (lf 15772000427) (lf 15772000427)) (lf 1810525) (lf 3473689) (lf 954849988058529820))) (node (node (node (lf 11208351879) (lf 136350046027806) (lf 11208351879) (lf 11208351879)) (node (lf 69823350956087) (lf 96768163708966) (lf 69823350956087) (lf 69823350956087)) (lf 136904835670185) (lf 3482023)) (node (node (lf 801725406134829203) (lf 113262583201856) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1663051) (lf 134154378182736) (lf 1663051) (lf 1663051)) (lf 132507192074417) (lf 1135014319085289502)) (node (node (lf 123158188507288) (lf 7822347338732888768584) (lf 123158188507288) (lf 123158188507288)) (lf 123159329751240) (lf 8523849851) (lf 1080947480969052184)) (node (node (lf 11611234445) (lf 8707628891700623392780) (lf 11611234445) (lf 11611234445)) (lf 1585320401323098192) (lf 3227941) (lf 927836086473162780))) (node (node (node (lf 900812294652502148) (lf 7822320294045380313118) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 175926223028272) (lf 97868346441776) (lf 175926223028272) (lf 175926223028272)) (lf 8389533805) (lf 3473789)) (node (node (lf 3691241495) (lf 139651802185806) (lf 3691241495) (lf 3691241495)) (lf 12249124504285802479628) (lf 2007157) (lf 15033983072)) (node (node (lf 1026915284114751620) (lf 5239505895649074839560) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 134154714382484) (lf 1711436586065756252) (lf 100065759117336)) (node (node (lf 62126769446953) (lf 107761535320076) (lf 62126769446953) (lf 62126769446953)) (lf 1990891) (lf 3408193) (lf 927841584031383580)))) (node (node (node (node (lf 1138823) (lf 954876376337989660) (lf 1138823) (lf 1138823)) (node (lf 105015642841239) (lf 96766955749396) (lf 105015642841239) (lf 105015642841239)) (lf 15369543845) (lf 3457359)) (node (node (lf 94567463469188) (lf 136350717116456) (lf 94567463469188) (lf 94567463469188)) (node (lf 1630279) (lf 129754318340146) (lf 1630279) (lf 1630279)) (lf 140203907735783) (lf 1135014318682636312)) (node (node (lf 2080612379) (lf 9371846809433940754486) (lf 2080612379) (lf 2080612379)) (lf 1071971074416623758) (lf 2023543) (lf 1080971125838446656)) (node (node (lf 97318121808009) (lf 134149546344456) (lf 97318121808009) (lf 97318121808009)) (lf 5973286937) (lf 3350935) (lf 9371873814539030609944))) (node (node (node (lf 13221568645) (lf 1144050653250650140) (lf 13221568645) (lf 13221568645)) (node (lf 1400987) (lf 96768029491236) (lf 1400987) (lf 1400987)) (lf 108807751488355205487820840) (lf 3473761)) (node (node (lf 5436219407) (lf 136350985551916) (lf 5436219407) (lf 5436219407)) (node (lf 128106595147973) (lf 114361960628286) (lf 128106595147973) (lf 128106595147973)) (lf 62129856716849) (lf 131948911812636)) (node (node (lf 1288063580368977934) (lf 8855365002464456196160) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 7584096337) (lf 13872496543863466164312) (lf 1144046257687216240)) (node (node (lf 26941055131661) (lf 7231790286609372577804) (lf 26941055131661) (lf 26941055131661)) (lf 6510321693) (lf 3391773) (lf 1144001175226662940))) (node (node (node (lf 1122313) (lf 7379517371482252951582) (lf 1122313) (lf 1122313)) (node (lf 12953575583) (lf 114360350015526) (lf 12953575583) (lf 12953575583)) (lf 9150634525732254580904) (lf 3408249)) (node (node (lf 5704458261) (lf 136352327729216) (lf 5704458261) (lf 5704458261)) (lf 1053955576127045770) (lf 132507057660081) (lf 954870334661230632)) (node (node (lf 319523) (lf 9298113886230101524552) (lf 319523) (lf 319523)) (lf 131956429430984) (lf 8523833451) (lf 86871619387416)) (node (node (lf 15906250925) (lf 7674638245168773726220) (lf 15906250925) (lf 15906250925)) (lf 193520556769360) (lf 3326247) (lf 12214255644))) (node (node (node (lf 11476770955) (lf 9150512888952648220702) (lf 11476770955) (lf 11476770955)) (node (lf 12953575601) (lf 129754184122416) (lf 12953575601) (lf 12953575601)) (lf 132507057873069) (lf 3383707)) (node (node (lf 12282175639) (lf 138552693194836) (lf 12282175639) (lf 12282175639)) (lf 12322785372643846045710) (lf 8121131109) (lf 16913031292)) (node (node (lf 819747502366670982) (lf 7674476113383164837896) (lf 819747502366670982) (lf 819747502366670982)) (lf 974919) (lf 16980549869) (lf 123155503644696)) (node (node (lf 132504104607913) (lf 8707908114877520871436) (lf 132504104607913) (lf 132504104607913)) (lf 1990819) (lf 3522881) (lf 1135007169977434140)))) (node (node (node (node (lf 1204363) (lf 1144027563506122780) (lf 1204363) (lf 1204363)) (node (lf 1107989974220161190) (lf 107762072190996) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7449927719) (lf 3391829)) (node (node (lf 113810124955787) (lf 9371765736944066543656) (lf 113810124955787) (lf 113810124955787)) (node (lf 13490512007) (lf 127555295051826) (lf 13490512007) (lf 13490512007)) (lf 9372026984762366017742) (lf 107213926793244)) (node (node (lf 1269907) (lf 9371900852629469298742) (lf 1269907) (lf 1269907)) (lf 6510223439) (lf 8523800631) (lf 954873085252239432)) (node (node (lf 792726454291169416) (lf 114358336749576) (lf 792726454291169416) (lf 792726454291169416)) (lf 761883) (lf 3408145) (lf 9298275989428408090648))) (node (node (node (lf 11074183301) (lf 7822176178857304195102) (lf 11074183301) (lf 11074183301)) (node (lf 1126004372394033306) (lf 114360215797796) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 136904835915945) (lf 3162467)) (node (node (lf 5436219401) (lf 113261912113206) (lf 5436219401) (lf 5436219401)) (node (lf 128107132035269) (lf 130855037943876) (lf 128107132035269) (lf 128107132035269)) (lf 62129454063665) (lf 139651063988252)) (node (node (lf 12819095695) (lf 9298113881832055013440) (lf 12819095695) (lf 12819095695)) (lf 6510223433) (lf 1693419988130267224) (lf 756688302966538264)) (node (node (lf 59926403964941) (lf 6493992581253686394892) (lf 59926403964941) (lf 59926403964941)) (lf 1024093) (lf 3522845) (lf 900812289282998300))) (node (node (node (lf 40134926082057) (lf 9371765731446508404766) (lf 40134926082057) (lf 40134926082057)) (node (lf 17114325175) (lf 96768432144426) (lf 17114325175) (lf 17114325175)) (lf 16846266603) (lf 3506553)) (node (node (lf 83572884127876) (lf 123158724870216) (lf 83572884127876) (lf 83572884127876)) (lf 7315529797) (lf 8892402629997261095088) (lf 12214255651)) (node (node (lf 1400995) (lf 9372081006510169096264) (lf 1400995) (lf 1400995)) (lf 12544308438262711230484) (lf 2072827) (lf 8855148807692109463576)) (node (node (lf 15906218125) (lf 97865930522636) (lf 15906218125) (lf 15906218125)) (lf 1892581) (lf 3326251) (lf 14227767324))) (node (node (node (lf 11476885643) (lf 9371900839435329765406) (lf 11476885643) (lf 11476885643)) (node (lf 1614019) (lf 8560226095687728234544) (lf 1614019) (lf 1614019)) (lf 1135039063399416036) (lf 3506559)) (node (node (lf 1253401) (lf 138553498501216) (lf 1253401) (lf 1253401)) (lf 131405666967755) (lf 136905641320661) (lf 878307492667850806)) (node (node (lf 1035927981061849222) (lf 78074452492296) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 2023623) (lf 1720444884832141422) (lf 139648178307096)) (node (node (lf 1466419) (lf 134149814779916) (lf 1466419) (lf 1466419)) (lf 7047258149) (lf 3408201) (lf 954868679756480540)))) (node (node (node (node (lf 1597587) (lf 1144030862041055260) (lf 1597587) (lf 1597587)) (node (lf 9076653868811560468630) (lf 1212436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15638257831) (lf 3539285)) (node (node (lf 113259295359110) (lf 9371846801737359360040) (lf 113259295359110) (lf 113259295359110)) (node (lf 8486430125394151096454) (lf 134154378182736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1144046262788341966) (lf 107214597963804)) (node (node (lf 1279072873654468628) (lf 7600959383852160712768) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 62127843434569) (lf 16712130743) (lf 1008922877850550356)) (node (node (lf 1044931881915941000) (lf 6272532573176966791180) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1558312547454107674) (lf 3522833) (lf 819741997224149020))) (node (node (node (lf 9597689991) (lf 109961766567966) (lf 9597689991) (lf 9597689991)) (node (lf 16980123821) (lf 1343524) (lf 16980123821) (lf 16980123821)) (lf 136904835899561) (lf 3211625)) (node (node (lf 1225023082331226120) (lf 136351656640566) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 936859236700815496) (lf 127557308317776) (lf 936859236700815496) (lf 936859236700815496)) (lf 13577312604388730732592) (lf 900827138461597726)) (node (node (lf 15101075615) (lf 9298239982621621616704) (lf 15101075615) (lf 15101075615)) (lf 132505178595529) (lf 136905708437736) (lf 864774695634042904)) (node (node (lf 59926403915789) (lf 90169349013516) (lf 59926403915789) (lf 59926403915789)) (lf 16980386013) (lf 3473695) (lf 1134999473395925020))) (node (node (node (lf 756688309476966532) (lf 8855301933377975222302) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1581121) (lf 107763548586026) (lf 1581121) (lf 1581121)) (lf 16040943787) (lf 3375485)) (node (node (lf 116558434312324) (lf 139651399532616) (lf 116558434312324) (lf 116558434312324)) (lf 7315431437) (lf 16577896691) (lf 13087801408)) (node (node (lf 774711505958748292) (lf 9372062995410194464846) (lf 774711505958748292) (lf 774711505958748292)) (lf 134704470204565) (lf 2056435) (lf 7822176175558769311768)) (node (node (lf 4362477613) (lf 129751768203276) (lf 4362477613) (lf 4362477613)) (lf 1876131) (lf 3424567) (lf 16912449564))) (node (node (node (lf 3020136461) (lf 9298275992726942973982) (lf 3020136461) (lf 3020136461)) (node (lf 5704851525) (lf 8707908134668730171440) (lf 5704851525) (lf 5704851525)) (lf 1135039063399366828) (lf 734173610880778264)) (node (node (lf 1261056275853262856) (lf 139654083887216) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 131405666967695) (lf 136905641205973) (lf 1008906383028650038)) (node (node (lf 57727112241189) (lf 90169080578056) (lf 57727112241189) (lf 57727112241189)) (lf 6510288981) (lf 14093884496544902529086) (lf 9371765728147973521432)) (node (node (lf 3422855189) (lf 1163278) (lf 3422855189) (lf 3422855189)) (lf 16443580645) (lf 3375437) (lf 1144019866924613660))))) (node (node (node (node (node (lf 1204357) (lf 1117002666804314140) (lf 1204357) (lf 1204357)) (node (lf 169332575600660) (lf 114358739402766) (lf 169332575600660) (lf 169332575600660)) (lf 15906676901) (lf 3359055)) (node (node (lf 9463480452) (lf 105564391079976) (lf 9463480452) (lf 9463480452)) (node (lf 1026930679425286276) (lf 130853695766576) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 13503521126143666995278) (lf 954870333587488792)) (node (node (lf 10268876937) (lf 9298023804341949300790) (lf 10268876937) (lf 10268876937)) (lf 1071971074416656582) (lf 1117027414004498644) (lf 900827140743299136)) (node (node (lf 92919941079177) (lf 96766150443016) (lf 92919941079177) (lf 92919941079177)) (lf 8120967257) (lf 140204243271870) (lf 9298059816646293913624))) (node (node (node (lf 9463472261) (lf 1135039055815114780) (lf 9463472261) (lf 9463472261)) (node (lf 1466539) (lf 93469494558756) (lf 1466539) (lf 1466539)) (lf 1908841) (lf 3375457)) (node (node (lf 5435940877) (lf 100067101294636) (lf 5435940877) (lf 5435940877)) (node (lf 99135754527527676485877828) (lf 1933420) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129856946225) (lf 116559171977244)) (node (node (lf 1288046537603203086) (lf 9298059838636526469184) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 6510223433) (lf 16577781943) (lf 1135030264486920288)) (node (node (lf 1053936882281627786) (lf 8781289767206029213708) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 6510321749) (lf 3490073) (lf 1080950779503951900))) (node (node (node (lf 13355835527) (lf 138549069316126) (lf 13355835527) (lf 13355835527)) (node (lf 69823350956063) (lf 96768163708966) (lf 69823350956063) (lf 69823350956063)) (lf 9150666052579048063176) (lf 3506545)) (node (node (lf 1220629) (lf 116561118134336) (lf 1220629) (lf 1220629)) (node (lf 647243) (lf 8781713156148537688168) (lf 647243) (lf 647243)) (lf 132507191877809) (lf 1144021518340046878)) (node (node (lf 15033958558) (lf 8265069196502723313736) (lf 15033958558) (lf 15033958558)) (lf 131955422773448) (lf 8389615731) (lf 1116976278524887064)) (node (node (lf 15906218155) (lf 93467883945996) (lf 15906218155) (lf 15906218155)) (lf 1585320401323098192) (lf 3326245) (lf 1080958476085461020))) (node (node (node (lf 2885787659) (lf 9150485867354883948574) (lf 2885787659) (lf 2885787659)) (node (lf 175926223028272) (lf 107763951239216) (lf 175926223028272) (lf 175926223028272)) (lf 7584194605) (lf 3506557)) (node (node (lf 10268893331) (lf 123159530176596) (lf 10268893331) (lf 10268893331)) (lf 12249124504285802430476) (lf 8121131123) (lf 16107724912)) (node (node (lf 10847144912192706764834) (lf 6051162634893771505672) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 729159) (lf 1711436586065690716) (lf 105563317338136)) (node (node (lf 7583703081) (lf 8707800028486463782924) (lf 7583703081) (lf 7583703081)) (lf 1925315) (lf 3440961) (lf 954863182198259740)))) (node (node (node (node (lf 1204359) (lf 1008919572671741980) (lf 1204359) (lf 1204359)) (node (lf 135802505322675) (lf 7231916391796985692180) (lf 135802505322675) (lf 135802505322675)) (lf 1892455) (lf 3490127)) (node (node (lf 11543879812) (lf 138549740404776) (lf 11543879812) (lf 11543879812)) (node (lf 5302198343) (lf 134152364916786) (lf 5302198343) (lf 5302198343)) (lf 140203907735759) (lf 1144021517937393688)) (node (node (lf 10671579283) (lf 7822347328837284118582) (lf 10671579283) (lf 10671579283)) (lf 1071970524325265550) (lf 8523817079) (lf 1135014321366990912)) (node (node (lf 128104984289445) (lf 1114120) (lf 128104984289445) (lf 128104984289445)) (lf 8120901657) (lf 3514795) (lf 8855392002071987912728))) (node (node (node (lf 10000375941) (lf 1144052852273938460) (lf 10000375941) (lf 10000375941)) (node (lf 2056363) (lf 8707655926492527198244) (lf 2056363) (lf 2056363)) (lf 108807456308923179341512744) (lf 3490145)) (node (node (lf 3288440841) (lf 138550008840236) (lf 3288440841) (lf 3288440841)) (node (lf 110514274869385) (lf 114362363281476) (lf 110514274869385) (lf 110514274869385)) (lf 62129722695761) (lf 131948912074780)) (node (node (lf 10551816850382935736334) (lf 9150512907644345892928) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 794705) (lf 1693419988264583272) (lf 1144046259834699888)) (node (node (lf 59926672416811) (lf 9002677717688710758412) (lf 59926672416811) (lf 59926672416811)) (lf 761941) (lf 3440925) (lf 11274616860))) (node (node (node (lf 2751668233) (lf 7600878300367170224158) (lf 2751668233) (lf 2751668233)) (node (lf 17114341567) (lf 127554489745446) (lf 17114341567) (lf 17114341567)) (lf 7315742763) (lf 3424633)) (node (node (lf 5704491029) (lf 138551351017536) (lf 5704491029) (lf 5704491029)) (lf 7315480645) (lf 132506789224625) (lf 1144021519011135528)) (node (node (lf 352291) (lf 9371900862525073948744) (lf 352291) (lf 352291)) (lf 1744981) (lf 17114833147) (lf 7084261376612771282968)) (node (node (lf 11611185293) (lf 8707655913298387664908) (lf 11611185293) (lf 11611185293)) (lf 15101305041) (lf 3162411) (lf 12885426204))) (node (node (node (lf 13624254603) (lf 8855392005370522796062) (lf 13624254603) (lf 13624254603)) (node (lf 1581233) (lf 134152230699056) (lf 1581233) (lf 1581233)) (lf 139104396091621) (lf 3408255)) (node (node (lf 10671546515) (lf 139652204838996) (lf 10671546515) (lf 10671546515)) (lf 12322920481182758551566) (lf 8121131093) (lf 17046683683)) (node (node (lf 1035927981128999074) (lf 8707493781512778776584) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 581655) (lf 16980549853) (lf 131951596797976)) (node (node (lf 105564995944616) (lf 127552744914956) (lf 105564995944616) (lf 105564995944616)) (lf 8929278100447367282850) (lf 3547567) (lf 1144014369366392860)))) (node (node (node (node (lf 1335435) (lf 1080980466318344220) (lf 1335435) (lf 1335435)) (node (lf 1107989974220161174) (lf 114359142055956) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16040927463) (lf 3424597)) (node (node (lf 113810124955783) (lf 8265006128515753967656) (lf 113810124955783) (lf 113810124955783)) (node (lf 15503843527) (lf 127556503011396) (lf 15503843527) (lf 15503843527)) (lf 1144046262788374758) (lf 1335324)) (node (node (lf 1269899) (lf 9298167919530025418806) (lf 1269899) (lf 1269899)) (lf 7583965263) (lf 16712130803) (lf 1008916280780783688)) (node (node (lf 1044931881915957412) (lf 127552476479496) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1007691) (lf 3440913) (lf 9372080980121890029592))) (node (node (node (lf 13221666949) (lf 9297915704756752678942) (lf 13221666949) (lf 13221666949)) (node (lf 1581229) (lf 127554355527716) (lf 1581229) (lf 1581229)) (lf 136905372803301) (lf 3195235)) (node (node (lf 1225005487863463944) (lf 116560447045686) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 128106595131529) (lf 134153572876356) (lf 128106595131529) (lf 128106595131529)) (lf 13577312605488510992464) (lf 10940039198)) (node (node (lf 855771350710796430) (lf 9371900858127027437632) (lf 855771350710796430) (lf 855771350710796430)) (lf 7583965257) (lf 136905775554793) (lf 774702701744455704)) (node (node (lf 26941055082509) (lf 90169349013516) (lf 26941055082509) (lf 26941055082509)) (lf 761885) (lf 3359007) (lf 954855485616750620))) (node (node (node (lf 92919001325703) (lf 7379562407478526738462) (lf 92919001325703) (lf 92919001325703)) (node (lf 17114325151) (lf 127554758180906) (lf 17114325151) (lf 17114325151)) (lf 15906726091) (lf 3539321)) (node (node (lf 954846693886673028) (lf 131954818023496) (lf 954846693886673028) (lf 954846693886673028)) (lf 5436383245) (lf 1085498367650955440) (lf 12214362166)) (node (node (lf 1466531) (lf 9371900865823608832078) (lf 1466531) (lf 1466531)) (lf 12544308438262509764628) (lf 17114816755) (lf 9150296712871999160344)) (node (node (lf 8707655931444491223180) (lf 107761535320076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1925349) (lf 3424565) (lf 15033171996))) (node (node (node (lf 13624500363) (lf 9371954882630858309662) (lf 13624500363) (lf 13624500363)) (node (lf 1630403) (lf 8707800048277673082928) (lf 1630403) (lf 1630403)) (lf 1080994218402152620) (lf 3539327)) (node (node (lf 1261021641035644936) (lf 139653010145376) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 114912858300559) (lf 139104664576213) (lf 900819991971561526)) (node (node (lf 1384489) (lf 81372987424776) (lf 1384489) (lf 1384489)) (lf 1630359) (lf 1720444884832141374) (lf 7379517368183718068248)) (node (node (lf 12282388627) (lf 81373390077966) (lf 12282388627) (lf 12282388627)) (lf 7315693605) (lf 3424585) (lf 1080969471201902620)))) (node (node (node (node (lf 7158066364012550996100) (lf 1117015860944044060) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564851) (lf 130851816718356) (lf 1564851) (lf 1564851)) (lf 16040911047) (lf 3359063)) (node (node (lf 113260302033034) (lf 7822347321140702724136) (lf 113260302033034) (lf 113260302033034)) (node (lf 1646665) (lf 1704016) (lf 1646665) (lf 1646665)) (lf 1144045712696983758) (lf 105564055535644)) (node (node (lf 1279072873654468620) (lf 7822320312737077985344) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 5436465225) (lf 17114783987) (lf 1080980471888609364)) (node (node (lf 1342096881098178570) (lf 6493893502061884063756) (lf 1342096881098178570) (lf 1342096881098178570)) (lf 1810635) (lf 3375385) (lf 864777994168942620))) (node (node (node (lf 11208302727) (lf 116558836432926) (lf 11208302727) (lf 11208302727)) (node (lf 16913006764) (lf 8707800041680603316260) (lf 16913006764) (lf 16913006764)) (lf 136905372803273) (lf 3342697)) (node (node (lf 1225023082331209736) (lf 138550679928886) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1044945627757707400) (lf 8781713142954398154832) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 132507192107241) (lf 954870333990141982)) (node (node (lf 15101075609) (lf 9298276011418640646208) (lf 15101075609) (lf 15101075609)) (lf 132506252353743) (lf 16712122600) (lf 900803493189877784)) (node (node (lf 11879686315) (lf 6494019602851450667020) (lf 11879686315) (lf 11879686315)) (lf 16980353237) (lf 3490079) (lf 1144006672784883740))) (node (node (node (lf 900803497552822404) (lf 9150449838557864919070) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 175926223028272) (lf 8707800044979138199594) (lf 175926223028272) (lf 175926223028272)) (lf 15772246187) (lf 3391869)) (node (node (lf 1237015) (lf 116562057658446) (lf 1237015) (lf 1237015)) (lf 12249124504285802479684) (lf 16846332147) (lf 13423370312)) (node (node (lf 1026915284316102818) (lf 9372026969911710318676) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 134155184283844) (lf 2056427) (lf 9297915701458217795608)) (node (node (lf 62126769446957) (lf 134149814779916) (lf 62126769446957) (lf 62126769446957)) (lf 1925351) (lf 3244351) (lf 17046683676))) (node (node (node (lf 237581) (lf 9372062969021915398174) (lf 237581) (lf 237581)) (node (lf 97926681115941660810297348) (lf 8781695110963702595632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1957999) (lf 13087473688)) (node (node (lf 1261056275853246472) (lf 138555109113976) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 131405532717255) (lf 139104664461525) (lf 1008913531129298998)) (node (node (lf 57727649128487) (lf 91268592222216) (lf 57727649128487) (lf 57727649128487)) (lf 5973385289) (lf 140204310388927) (lf 7379562404179991855128)) (node (node (lf 7852154917) (lf 7674728318260832927758) (lf 7852154917) (lf 7852154917)) (lf 15638241477) (lf 3391821) (lf 927851479636181020))))))
set_option maxRecDepth 524288 in
private def p19647 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19442fb446b88de11aa2d1c5a30ca2179c13145b58bde16d2235c46b07dd30f61de8bd08cd719b43358576987716bc5d780f6987301fc4b84b5787660dfc5ab4c378a3a14fa12cc259166d17ce30385f2986b01fc08f4c3380fe0cbc4f5428186be0a0423b4c31981e09a2617c0c9076630b62778b629857032c5b14c2980fe014c05f4c278b5a1792612c08b00fe07bc4e44c2380fe02fa610c3b316ad307e0678b56983b146429d4c1b819e047222ec15508b92b5e1248ad6983316b42ca4c178bf216925ffc3b717fd186e318861a8b3b17bc2ce4c1581ee2ebc2cb46078cda181a609c8831152078c0f78a7081ff009c04240f781fe0dac07b4b878a722e1c5a94c1187360e4c08e4c0f81f630365d785e698170e0406784ef07660d52604c07f063202ea603c5ed04d13016122826298072e2c5df4c0183c609a2321c6450c852ffe03f812297fb0de429d4bfb8a3610c429c4bf986f614e421f829c97ef0a041af4bf58a32160a5f9c4fb17652f0e1c18bc28c5f18bc31885eb04d12bc619e8af08cbf14c410ac2150cbd2fa61c78be897bf2f7c2984bf18a8a2bea5f7c0f317db044c09b4afb89d62bea5f5c42905552fa607d8b330a612f9e06783b309de2d5a10ac6610c99084e109837904292f962d986310ccd2f8e2758564978f14945e34b3984aa2ce25f0c5bf02512d065a0826497bf2c0c3264bdd89de14c25edc50f16c92bee1c383ab15f52f6613e83508bb719b42ed4bd78c9a14c230fc66d0c3e0dca5eac51f0a460fba5e9c39b16fd2f461a083d08bdb17bc2f64bcf8ce61836322860c979b032c2748b6297972b545e4c399023d2f1e2a78582978b014407e496b80fe01444b54bc3819603ea575c24915d52f062758530977f0e1c1d683c8977b0e2c21485329777147429d4bb7886e2edc1f74bb980a203e25dbc46b0aa615c25dac40102bd2bae2a28aeb15ad0cd61c28335078d2ece1df8362973319b43358b80878b0eb41e245b78bc617ac33686310b6e18bc5cc81288b8317bc2e045dd8ca217725d8c62b175f19442d14bad89e22d8a5d5c51b0a2e0fba575caeb16fd2d0e5a181289753198432f8566974f15145bd4ba5871a014414780fd17470dcc2cf866d0c3d2e862f185eb0cda18c42db862f02520e541e44b7b848a2dec5c04b41968219aa130c5e304c12e7e2ac855707dd2e1e2ab84e28b7f16fc5c38264973b18c43174b9b823a2cee2d685a095db04340708b3b02510a5657680fa80cb0a541bd406380c6000c0324b53886e2d4a5ccc36b07912e5e213853e972b146427984f90a9e2e4e2c08b91891212341f74b5f87722d7a5c7c6310b6604725b1c38316c52e3656c8b8b84c62e263178b878c6217aa5c2c43f0a7d2e0e336866a97031454122857696d7033c5b54b7f8a2a09242bb4b5f848e2d7a5bec57716f719ac3368b798bc6098a5bbc3ab167e2d9432f83690cc218a41e44b758a2a09145b24b7385220b025b8c6610cbd2dbe331861706a92db630d86310cce159230ac6150beb19842fa46178ca2185a5b5c3b316d30df45b3c355160a2b625b2c545167e15dc32f86610cdd2d8e1aa80fb16c3185433085a096bf151459f865f0cc216e43378b5d95e604a25adc55b0a322d66127858296af0d5430b86510b5e04725aac4170b012bee2b283c915f6197a5a9c51908620fbc2ac84890b012d4627e845907dd2d3e1cd8564969b13942b24b4b89e613e41f74b498c6216fa2d6c6610b592d1e31786310ca92d161218ae11687098c2db8b418cda178a59fc5450ac92cf60868ae116770474212c5b70cda16aa0acc02502b1108e212842306f52ce62ad8b378a4a160a590c153084a2c8259ac02f01192cce32a85a78c62169a58ec40906ba142a224c3fd0891023e20e8b1c8117022c002808e966310242814b2f883a062458c4b2d87760d8a595c51d088a14f2594c5c50b852c9e2b6823e964b030c01780d4964700dc1ae80da9643012c0b94b09806e2c2258fc117022a007a58ec04502e92b4e20884ab085916a60a88ad28b2316442d4428b84ea0a2a58dc04b06f52c6602281708b9319642e4463b82a200e420681628b1b0f4c2c6863a8c9309dc0238305083e0a720d0c44f034118e623a845588aa115c1d145d189c2140a2e5c5cb0cb617422e7c2750072103414345c58cb2173a2c5c6490b8911f62c5863907a5117622e81a688f311e41eb847c962f164c58ac66d0b6d02862028570813f027c00680a0854b263c1528ab6962701dc1d14b118a1e14cc587c267161b193c32885e68bf319142fc4b0b8abe15741f74111821e04dc088801e961309d41ae84090515116622d845907452c1e16483a308b20c3a582c6291607198430a4b0182362bfe30b86510b5d2bf62d68afb8cc218a2307c2c705c1163e2c7860e8f3f04fc3cf4af986762bbc57bc39f07a12bd612988b895e70dc42bb4af185220c32577c29106760c2224ec55b0b09126e24e83df09352bb62db866d0b3d2bae2df86310ce92ba622f83a2821f03bc087813695cf0ff42234ae583d20cc4571c07f01752b860868ada95bf0dd402d82be95bb0e3c2984adb84862b5a56cc37d074e0f2256bc0e502512b561d4832f05c10f16197806f87120f12035c06b00de0e8a1f4c3e907ae2b4e01a816495a3030c0fd4acf82960562566c02f010d) (ReplayFast.packedGroup 6 0x7a6a7c02f00660d820e9c03103a52d6653d80af13d52d1e2ad8b5886ef0ddc15f43c595ba2d1c1e24d4d87ca141a6a5c4f10c612d9e1d38b669a93009c0434d47858e0bba5e4cbc905c9351603f827d13592fa62728be898f70e0463d4be787022f9a5b1c0cd16c534de0718d3698cb03c463245d98bb20812615c3b301c630aa6a1c10d187d343e1c7805118dd2eb60668bac825f343c0974ce5875e09f46724b6387622d8a5b6cb6d06a92a4e5628a9303fe29026a0c4690acd34fe01a8d3d8816059214ac0e1052a30fa20dc39307910ac6158837a8833106c20c837a829f053c0d5815883a7101c0e981649a77038c07d4bdf89de0ebc5ef4d3984fa0d4a626cc4d167d085610a8b3e8efb143c289877c9a6f03844284bad87622eb269ac1a507dd17662ec86569a6713bc27587909a630a4419e82c09a5f0ce41e54d2d848603945d082629a57343415d4d29819203ea693c07f1a4b09f44f24d238a3a2e123e0cd230f81037602780f681b3037400380d89a47022c03f89e09763013c1978bb09a4310fc15d4bad81c62eb268fcad90c5234765818c0a9a3710740ba4ccb87662b6431485ad199534660fc85089a2f12044f94d1596e2159208dc38301960ecc08680e100fe046c2d78baf01f5344e018808496d3032c5b443d388220f4a688c54516dd343e64382f09a1b00b41454d0b84f20e8a684c0530179341e1d383c69a0b109c25d4d0386f204da2acc5830b0e307429f85590aae105c1fe83ee9a032e7c2c04cff88be01dc0d34cfd8062059267dc50f0a6133e6201845307dd32960498ca505dd33de222853e99eb024c05c4cf38126049a2f8c18114e1124e2f885c68923124c24883ee99e30d8c1af857101a633be202828695af043456b4ced821a04a2675c29d06f533a613e8ab299cf024c31e4ce586a231a41734ce3875e183c634835099c316ac58a8607195b32b40934cdf9812129c1724cdd87fa2b9c66dc3e10a05335602d8341088633541618b091965336613e89e519af10241414cd588860d041604cd3973a0f2226fc4df0a0533462ce8668976f0efc27d8bb6999f0a441834c1f8b5a2dc460f4ccd872e0b92665c10d0239332602b80eb0211331e0198284998b0a3c32d4cc3888214fa660c3a706fa0c9c13e8c66997f11042a04cbd808a05d265dc5190a7d32e62a78cb78a32160265ac1f909c5278e03f89e299670ddc0844cb1881a0a2a657c60d0c5932b61b782ec99570c5432d4ca984f60afa653c2f105de0dbc652c399024d328e21384bc88ef114c23b4ca1809a02da64fc0e317852f7e5ef83548b772ebc2dd4c9d851e024c2dd85f7055503e606680f9076203342788354993709ec063836099330dbc07e4c97812204da64ac2e5192718042d84c9184ae322a647c05f191b003c06a4c8b8ab6160a644c5830b02090423f812d05de321e30685bc8087010c0324c85819a2d8a641c0fb19030dc42984c7f86ea14fa63ec39905c12d865b080f698f7302c2778bde98f30e5c2ba4c77873615da5e9cb1517062f4c56b4c75871e3112639c5450a1e15d2635c01501a9317613d82ba8c2b18541a8445d80e211721b9c3730b7716ec3058c5c966731bc5998adc8b1f163c3334b7f849231ac5bf4089804e0224006805e98e3143c2bb430388b20c0c1664c6f81c603f231ec28f05d9188e21686230c7931b6016828498d719d45a4812c960b2c141a84c698c021862633c353160618a41e34beb851e2faa632c0ef003d318e2878c618a8a15da60fcc110ac92f5e23284b88a17102414345058a160f642824b69870613a41d8835516c62c0c1b88bd696a30f1c58283548b170fd42c58ace8f3f0ffc14340f996c203e2330c6610a5919b601c840d02c919861b682a68cb70b1c1754659806e0a1a328c3ff0505193e14882ba8c8b00a40168360808301041bd463f87760f4231bc4f516a118d61d98c1e8c630e9c5b4415987f205622f7c3b9167d06860a781a082d304ec3cf414d829a05a20b3c14d02cd067e0a7819e8347053c0d1427f84e609fa2ecc5ef0bb1166e318859a8b6718c42d946238cb6188a300c6450c011666322859886e719441b946258ca2193a2ebc6510bad188633086208bff19842ff439d8cda0e722f0c5e10c7d17c62f085f087a7196431a83d28c4718dc1e9439d8c460e72310c62507390dce310837295bb144c56e4bf7877e2fda047c153011d2c660a98b1882cb05440b2416382a2058a141c27505050a2613a828882bf05440af416182a205820aec15102b905ce0a9817282eb054c0ba417182a605c20b7c15302dd05b60a9816c859b09e4166428584ea0a12143c275050d0a7613b829c834f05540d341fb82ae07ea568c15715a12fbe1298bee97eb153c5fa4b2f82a62cba5dbc53b0a822fec28b8bb685270a4c1bd4c5f865a11945604c5d824e316e1cc82ec9763038c1c480fd176201ba62cc43f0a712fde27f8bf696ab148c5aa4c2d819a30b262bc29106f53156159837a98a7094c079821696df13c45b74c518a3a2e5a623c4f1188d313e33386038c62180a5b7c3b916dd313630d8666989713942a045f5851e183c15485f50bfd3126076810896df15940678b6e988f0ee460f4c458a1e15141dc8c4389d6197c2b24c418c9a14b261fc0e102512ed60a88bb48aa3154c2a883ee8bef)) (q (ReplayFast.packedGroup 6 0xb1c7114e4387020ebc1a8406581d601926e4c2c71c2527ee4e88987014627ea587c50f1b920dac58742938a4e0a4a720c1e911e138c604982c71c6122260f188889c7f19140844e3d8a4a09542c34e3b880a0a0a330c38b0cc138e612180e51bb138de076805b021135061da8d409c6b0cfc31f41df83be36ea302c331010218147094e3386760f42718c12d190e388a330c3510c322c0c2fc864d0cc12c3e58785309c5f091c3ba4e2d88be0b32715c1e904d138a618c860e9c4f18946404e2588fe161a711c31905d9339e19582c719cd388627588fa9c3f0a4419d82bc916307744584605817616743024e1d818e367270dcd4f0f3d386604089f09a570cec1488d2b1ba9385e2ff8e129c2b07a447d464b871e143c123864a9c270cc4040846705c92c5e58b80ba9c230cfc1e84e0f858e024c09386210b71383613d8e0b89ca36e25b6c0cd16d938261fd84469c0f23c40f288889753098c5a185e507362ea26ecc3b51bb103ee289838f0bc6179c2ed8625175e082c56e820101f538161ee83ed0a0500c60188de899b70f5466d4e0387b60fac2814e0182ea0a5c210830e9bef0f546fb452987c60fac2948dbc811f0654047819c9b6b0f8c13b83e704f236d26ffc03d013132c6029875c807300e4658402d850a0a0c2e7802d07fe06726fec4c10b0137ee01a81628c9714c43258b15170631dc61f4df98b9e36e23cfcb2d0a163672173c46703c202044e742e385c60e44173445788ae10141d1855f08e90ad615a879e88af101422b84749bef0f7c23a4df587ae0f942814df381260bb26edcdef1ab52cde3c9827d0f1109461288b368a03065c6ed819c841f37bc280420d841e08341bd4df194e22aa42558aa49bdf0f641f284749bdb0c541e64deb880e0592644c319191137a620581628a03100c2804de7849e1272193c387075213bc1934de58a0a286a6f1c46d07dd3786234808105c9377e2898530960b09f45574327864e09f458283c69bbb102c2814ddb807e05d26a6c3d71a9937661318b430bca0e6c5b88be2985b2f7c1b88c2c9baf000c00280989bab0cec5b94b11848e37241b58b109ba70b1c0498127190e0bb26e1c24716f22c545c18dc29ba307741344dcf848e2d0c1cd8b7c9b9b159c666c393199930b61d78c2c9b97149c14b837a9b93143c123826717c2178c1cd866a9b8f13ac6e2c4650ac5370e1238c71073630fa6e0cb15170604ac1cd8c708c8f180c3234dbf89d613bc49a4dbd84ee0dea6ddc46709712a0654084c9150935de54c8aa705ba2782062c0e70189057e6bb815f081615c25eec15702a60862145c2c1057a0ffc14546a787022f7234dc6a70d52007a30ac69d0d36007a29ac615054d14be29783690a691b0e36186c5003d357e292851f03f52f7e1c780cd17bd34e61d78d3896c713c45b14c35876e30d207cc38301f134a60718d2896670e3c5994b7f81ca2dfa4a4c32d12912d461d38b5096bf04345af428988120a22665c5451701070e03681c282bb00ac0ae415982960562633c37d074e319a5e6c3bd07a12e7e1dc8bcc972312046af85788b7f033c665430d8b7e04aa165c30d06160a6416545238a46147c5cf8b910b090bfe17f849886070e8c0398302988f143c32f8b3e96df311c1cd8b6e8e4313bc275872096db13c45b64db987760d7a6dbc27507d60f6c281835e8207040c1bd4abb80b636c255ccab914ea129c55d4db5892e0c3a6d9c6e709021bca6d8c27504ee0afa6d7c371025136b60f68441033508c611883a2935b01fc4d64dab84ee368e2928da29b5315541d14da7939227740d789c09a4309d413b8d209b4b09dc28e8da381da0dea59ec0cf07662cf26d0c27d0e11367e38d827d0e452f5e1988bd68c9f0cf43274d9d87760d82144c35d051115a600180d48ab314642ac45638ac60e4c2b446eb8dd61bb41f74d9b82ea0662046c009011936663178ad882c310040c8802b02c1365e0c5841d007e05ca6cac44f0345364e24088e29b2312043e94d8f9076024c4624d8d848e09244594d8b807e05c26b6c41d02e1341e22881a2959f10fc1a24aa386fa341a546ca3b1546060c5374983830606144c1402180422b3a544c4e103f528d650b8a3503fa2a22013c0271ad928e651c81fd1519252618a83271291362622984749b0f0efc27d835e9b0b11fc1874cf5863233d2672c37f19c9360e1fd84030a7136061c2831b078d35fe1c283cc9a2701146b142eb9a2615d41b4836d078e32bc1754d138ce619d43068b9d05d60d9c1e341c38386344a5a8c37d16a135f62ce863289ff102c0af40a1877e13fc050835e9af716842d681189af328c44de81bb148505760c6815c951f005406d4a3380d6353c0424a13951e284c1018a329aef101c0af4cbd805e036a091c4211979046608c8395024535d61df846f09fe15c26b9c2ef07220f1a698c4431a6135c604b8d6f812a007a019c0331adb01a40434bcb8c5217fc2d683ad179535ae26c82fd09a535a601a803906c1359e1f183e7093135961ee800907da035428183629ac705d429184210b1135861c780fa9abf0e5c1754d598776355c2708ad11ab135762708d5b8806140a6aac35f1aaa0d8a6acc50308120d826abc36306be030c6aac03701a9354e21181749aa301fc19580b89a1f038c289838f051e2e8c68742cb8596) (q (ReplayFast.packedGroup 6 0x3b9660c81188c7b0c7c31e4e29876e01fc7144ee38a323242770c3bf07452f965f285ee9dbf0ef41e884fb1b0e2fcc06982b50a81190658a8cec890f19042434edd821a091c08f85ab162a2e0c676837118c13a3618c8e8c9db701640844b4d969a0f2a76cce9501793386086807f0632338276bc0af04d1116e22d82cc9bf7166c2f543c986d60f2220ac3ff0a71084e2058dfa82af055c0a982128003105422880009dab095c5fa4ed387f611d2768c3b109d22f6a5a0c545168231c202ac0cb00aa2d82767c0c716593b360ab815504690a9e16f84a3054d3b2e039809c9b7f36fc43e84f110e136fe27584ef10e501060758040944b06d451249339b7e24fc27889329d9313ac27788ec8d4f143c3534ec7848e04342a28b7d06e22d0a762c07f13513b0e06381188aaf13142ab412f851e0c7c049812e98370ecc60d4ec1826a027a0aec1c902b90fde1fb81bd00412f265d78bc48b6f0ef42db465b877201fc4fc86670b66180c5e4436d8c0e2e0c32d836d0ae93afe28e82169a0303b410b4cb181da085c63bcbbb186e0ff468c4b958a1214f2590c0db0211226e27285ee8b6f16dc5e6479f8a2a09147044785809605c22dbc54f0a3237f45ca85708aaf2d4c2ab8cb68837178c20d85b717060da463b45d5848e15e413045cd877619143cf45878a32161a15bc2b7009e226a15bccb10f0905ce590817300920dea0d1c2b71d7d0536006800500c100ce2e685d50003053400081a2804f00cc01382bc97ab123c5ea8d009d7f0ffc2264bc5871a2f125b0cb611a713af63038b15021a3a3272ac3b7165a36e4063827b1caa046275dca1d03fa2a42753c3fd0a6e140a6bec00f002a02726b1c4811ce52d366be80ba8b972d34596445d84ae044c645849d06f2117409b4167833e172c0b344018056058e20081629a270c8c6434d039816033c30e85b502310dbe1818d0285570dac1b782aa81e3358c68980f1026d19ae2a28247021a2f8413283710cd53a8e1c383cc9ce7181c5c182ee9ae7146c28b83ef16963a8a185c30706160a6404c4cad945a28dc0bf8a229417282c1008a3a98f3108c6754aed81922bb25e7c607162a32b22bec3a9065e0f2a2acc05b1ba90bc612a855885df0bc4177836d18f10e461918ca70c4e39cc1c842f3825a04ac1b7837107320e6c1798bcf0af935961918ea71aca189c6b94cdf858e0c6404983b700fe04340938ca50b7216f42ff859919bd3ae62ad85809d6f09145a08cca9d6b090c0728eb3821a2f82756c519198518be0f4862f1a5d3a3e1b48b6497bb03b428e8bdc9ae704b4095836b1d1d329e3038b15194d34260f18d089acb16f46b9860d06ce0bc21c8c3cb079a0e447564c8787560f2a08acc5b0c4e321a062c115018932d62908cb49a730dfc69c4bf997f62fe200dc01b1ac9320e1c78c8299e30efc67845f5862617d2758c4e10a113abe04f8a069a2b024c4704c8781260c8c68a83cd072a0e441b3812b190e37ca756c36b194939ce1ca83ca994b024c73982ee8b13024c1918d15079609043138589162a181c23f8ca49ccb39943194eab831207ca754c4370a793a9e1918c5a9a2b0c8c1e58c5b0c4d2e865a18263073634542f2466b8cd6178a2bccb15170615e42bd839b1b5d2bce20585088837091c2f185eb17422e0c5ce841b15e53a9631383ca9137014444d4e8b880614224fcc5450acd268e4d180af13f12e462bd836d1721248e1248c5a86373a2c18d89229d170ccc74543098026006413b809906113a8e21b854098b7181c58a8093025a04ac1b78c5a9d430e241e4437780b60ddc0844e9f83ba02ea74ec10703353a6e21484b6854b0a9456440c583ee031274cc0e11ac13a5e0ee81e311053a5602681089d27110c15d4be9818e2fa2652ce9306463292653c093194d36ee0f08dba9d270dbc1784e9196160e8a747c395078d3a361638cad812632b26b9c5bd162a18343138d7286370ccc18d4e8b86422472744c4810fe53a1e0658354985f03846174e858012006c06a4d758a9e35d42914e7b89ca33ea291c5230b050c6e18d892c9c132df45aace7b04c52b9e5aa8e0915ce15c2144c037051135fe123826299570a3c6bf86270c0e32aa669ccd30bd53a0e12182470fdd3a0612387de9cff0394121812c9cfb055c0a9821c9cf717942d68c1089ef13dc65a4e79819a207273bc28f06260aa2202c40508060d7a73ac4eb1bbd39ce30885c1024d39c65f285669cdf13941b24e6d8caa2e747294e6b88c6369c0da81bb14a12db61d88b6c9c8b13a47224c2784ca309c08f4e698722047a733c24301ca2f820f2c1e5111d397e1db8e5e962f2c5c0954e658bda0992731c1dd04c9398660682689cbf01f408f4e5d84861f3272dcd4f010d3966708848f067e0e7c1d0830706ea160272bc465077201fc198811f1b9b16c42da86010cd23732662c313198939561638c9305c1394e1c383c89ca307a4049830c961b2c3413143c987560f22603cc070cad32061b58c8096630d8459883629c9f0ed42b3839705bd387613d8e1c99c3024c1638ce1023d32a61468ca89c4f078c3d74dd989d6376413185e706d6389a726c1e504d139161948e449c930e042778e48992b01fc64a8c349c9715145be4e49821a18d2723c3871a59390e13e8e42961f091c5874e45875e09f421486609c47) (ReplayFast.packedGroup 6 0x7a41538aa30d8e1af431684810576190c682427187860d240098019013609c4370411587860d24009801901361b8419183e707b611d41f985190ab63a4c50181150d820ea42c441158646120c08a839104823892241c4650d890fce1ed83e708ea0f0c1a480130032026c37083230d9e317c50380930d810b7e1e183490026006404d86e106462d6c13880930d82282c36342718646281a037c6e900de09c411c896c84e31b743748ee30dc20f0c00583e700320f8c043827106921254191869900fe36cc4f442718dd23b8c37986e907863cb41d486e106460f2c3138b8304e21b6428a82450af509c637483f307521b8419183cb0c6617b431485ff0c4e2e0c25083c31e5a121424186230db209145c08af7072e152c138867905bd188e374800b0032021c37083230786007400986230c2a01fc4f58acf13dd188e37083a906460f2c31985ed048a2bdc374800b0032021c13a8d870dc20c8c1e18623087e11041a286cb160a1b32311c9ef00fe1a621f9c6e900de25b216fc62307e60fc416f46cf8e62282c395406f8ac20f6c1f3806f08ea0f0c1a486e1064609d40058019155e2b0404380fd85ba27aa037c06f0dba158437083ab06463b8c1e58627195618ac5d78b8304ea09dc7978d8107123cc438280e317622f1407e86cf0e36013422082be9e630c8c1d583cb0c4e2e0c66586d89e5f3b8c08980e91b7a143407480190026027409b824118c21bca037c1390dc201bc33f4ef9846e1a52368c07f01960462037c3ab064601bc3158baf0c5217fc78c8eef046e1a5477c86d09e5b36940a44e9381261ae26d8c0c71d29312e2208c4a9b031a346c086810d1e189c5c18cca995700640098f1a94c7031c57e496d87ce0fac1f183db0dd51a26344800b0026017c1a2871700a225b2509c47309a5099e0f482668aef031c6d842bd84ea002c13b801314260d0415e43a786d215da153c321154618ac2fb86290bfe0e9c1c2828f058e09f41538caa9487290c4f881b114c536c61df8360857b017415e4d679b3a34fc6dc4c418aca2dc46204a1384ea09dc1a08e9294171b841f383e30942120424a834915851bfe78c86fe83fb07f450981ff14151c766b38cb88d87016c2228db08d7f09d4005801d0032004c35f8d870d851a6e34d86ab07720ecc38e469b87561a6a707c0e11c1d3c8e2788b749b0336041e5868506220c84690868a8d370eb41d38f288bf314647918dbc8b4b002c00e80190026185434d86a501c60e0c5e2805104fa16942fc8e769e570d04690471d84ea1c72393cf190e091c763938d870e393ca613a800b003a0064009869b1b0e1aca793c05105d93c962728c1c9e4704cc5fa4f2184ea002c00e80d51b393c7e2aa8db696db0e0c5b64f1d8a3a36f278dc09d17dd36de0898d0a94770eec6db41fd9426286c0fe8a3a880306442004f198a3a03cc6de4c979632086a4e0c87b0126256a4dbc9b7138227760d989dc92bb047c05c810b192d21fe43f8ef712b93c5e0de8a2c9e2b0efc1af4c9d81c23272789c239046e11e26f1c4711bc528e63e8827d0fa917ce4e489b703562702176c28f04fa0b1c73b85f305d9286651c8a189a37065468d819c97232e0c2d68c1117010db6240836c84c307a41228b9104c13b5e0f889d0977b091407d826695cf153c573465581923b5a329c0d914390aae0288429066e2ef432986550bf2169c1554f1181222b925b0c05116c138262878e089e1f14746614f0d9e1a15f257ec07f0afa2bf408c42ef864a0bba5c8cb830c0e12041928b909d7b04345a14e9981222fba634c3191d790bbe12382ee85e70c5c232854513f212041b6865c85df1204177809305e5196e23283310cb50d4e1a98c691c510b065e88341087e2e141dd854106ea0b025dcc38d177116ee049831f051e03842dd8bc49a1b35a469e4c9d871a014464e4c79823a2cec74c42c185760b042048d0c96372c6c63c453586fe09f4189828f0a690ad631f8b2d1b7200dc15a4f0d95fa30d2785c10d15af2b5c784ceff0b710ae615c834c9e0f2ba411a4f0589c22b42781c51b086214fa67cc51b0a2e135a56fc37915be016c584810889af136467c84d6991f00a46474f0180d22b32524c3790a9e1174089825717da161411a848f1afa357a522ca490306291277fc5ad186917d613e85f49dfb308c6fd825e96c303345b04efb88aa0a0277cc3891a5111361f0844c825f04340974ef7876e33826bdc07f1af62f1277ac3410c7d3846708848f1de70e8465b4e6987ca1422667c56d1bea11ea5e7c1a901152bde0f182668b27024c086807d03ba02ec2c98595179e16b473442ab85562f1207dc0e301f515e6123857885df170433b85bd0c1a024c24082ee89270cec57b8cce87f3147467b427f87f209fc24981588c27184c69c4ef18292051c0748bec98cb31941bd42e3810211a41714eef858e37825c3c519170d3bb62ce80ba9dd7004c00c809c97c304345f0826506e2178c2f28b830b5a30442bb4cc5877e2fcc27d8d870ae200dc67746138c26181c6624e5f8a32322a627cc4f0acd350672f839b1a813ba61d98e869dcf032477381190b5e16b45d785e501ee02d41344ee7816602c476bc269181b303407b46578c9a195432b85ad0b4e17b406481191dae03da61dcc3b02313af603f8ebd0b2633d2006c00d010d)))) (q (q (ReplayFast.packedGroup 6 0x8e4376867701222b8a33bc06f04f209dc187847f17ad158637386e50dba1a641d6862e897317b471544b78de615145f143c18dce01bc13b8279060e0f6c6c4869900160064043833100fe279a0a1c06f08fe1b9419c83ab0cf218b43218561091e156c25c84b70cee079c21386c916b61ba474d86df15762d6c0a184950781050e6db81428cf30f2c37246778dba07a4373441b848e106a15ec3b5057914d61dc89f884ff0ebc29a4025804a09fa32fc5190a71188e1c18ee88c3f1374753430984f20c2227bc55d09ed18566da806e8c0b01dc71645a580de2fe22cfc1e10c0916261988dba8af70e3c5e04309861201ba27bc52109ed159e1dd8e1a883b146c20e853e8a97146c21a853e8a530edc2948399072e39c461a4529876e01fc1728c950c020e6c3328566893301fc1da85ad16e230d408c839b018e172a242c55d19690f1624283c5195912165228a22878b05e40be8a6a82f7263c0bd8a3c86470f5c73442eb86e22f2215ec3191ddd04de0e08d3e8137218442d84e910bd01be370806f0d32049404d413384860e440858adb162a178c133409b8016006400980870136024c762411580fa02ea037c1150d7200640098f1b0dc201bc35c8323078a0de406f8113072204cc2428c8b026e1a34340868f0efa0914725413784ea0af417581370e0a36746dc851317d10bae1c782750016007400c8013174e18545b480d71c161bea15ec7030e620bac39582bd1a1e1c62242c13d02260e4413a86830e1e1bd43508513173e1c246ce8be91b710f1635c801900260f1412b809d17d90f16037852b0a510c8e35c813b022b1b9435c8115027201bc00c80130a9602745f784990a9601bc24283230789152e126806f0a56125224cc2390e41125613a800b003a03547018364864701bc1c3832315b218ac655862515ba1a721e2c6fb078a1aa2242c06f070e1b846f686290cf63474343432381962d9a08ac6b9022a01bc295801900260c8c1e18148864703a478d8528849b0efc78f41378e461cc435a8b690d1d04be2748562822b095c0898c9106f23bac09b40d78a1e197c2f7406f80de1ae437481150dc2093406b84850e26146472f8eb9064636f4120847f1e56037c350812f0e0d121606b81150dd21b845ad86b5021a12542428f2b06321c6c1478dd2890b035c3748b5b090a125606f80e51e3a1c12242c6e916b6035c35a86e119be1cba06bc1150dd2121406b83bb077a0fac1ed85091775035e2428495022a04fc1dd83bd0016007406b83eb07b608dc0b2850903f607f224ac115090a0eec24a4485890a04541e8831109321256370824d0126004c0378019013604543748275092a3cac3838da11401126612686e9022a1b8424c86a0892b15cc37083e707c61c3424a84811411126613a8d9d018e361c387810d07723c8408e8da50b56248c37a4485822a01bc3708019002604fc04d8f210932024c354800b0032121224cc6e9022a0f44188813f0dc2126433d83830126152c24086b11e563c9c352454b875e1b8416380e1022a3294653810b0bfa0e443598de11df11266005801300de006404d86e1012612160438ec489070e0c1d985b916063c94743424d8dd209340378da507e709740a0439184f20ef46d4424d849a1b62191c6e907ce0f8c28c84991d710a9e086812a849b1ba412686f3054e1a62179c3b11e450a9e13a83e707d60f8c1ed8ae10b8219dc66586eb1b0e2cf4371424d8dc20934376869907723382126c55504f204541de83a30dd2088c72f406f80de1b9412686e90dc2002c00e813b1e42035c19182a705e60e44771872e87233c64370800b00323cac04385a51dc609d46cf80c913590bce771868e854f04ec790827500160064153867b0d161a1c79580871a4e1a12153cf211e320bcc15386b085e73c64005801d1e42035c13a801905e622ec37d8f2b0196021c6a286f885e73c8407183910e3e2f0c2cf8b8319960bcc395439181c614547908f2b07222e9438a439181c614541c18bc30b3e2e0c30f8ccb051e0bcc38c43238dd204ec7908f19049a1b841f383e309423b8c24a83230902002c09d801d01ae287c33f82610d3a032c37d43239e421c9c35a87230d1e07a406483831cc234ea179c3bd1e3d0bae1308702854f3cac2d2424d849a04f4005801d003204ec3418f2101ae1a8438480cb010e01fc4d8424d80de1c2c11b806f0d561ba45ad8729049a04e4370800b07ce00641f186d3010a01f47758bed054e1c9424a8d16854f0de403786e90dc22e1438b831f0d1109c61da82f2822b01bc37240b99ce63a92037c6e90dc201bc08a80b91d260a9c23f86e1064609c428c8c8b048235943628d47195e344a138c47f0dc20c8c1c886c50d8e151413842a787ce0fac1f183db0dd60a9c37982df8a323ae2153ce930646151435c8c8716fe189c3038ce70db2348c36f427187520b1c17540b9822a004c00c809b07861b8413a827704e20d1421f82bf009a3a4c2b08323054e1afc1d4837d0d260f1c03f86330b3a02e2153c561054e31a479442a798d20c8c55186270c66329c2ce847f19ea02f404081d914261a52138c27506463484138809313fe09d46c386e304fa1b7a138c56104ea002c00c86bf0d7a09f404389e30d2504563708323078609d413b834905be04542b0827101261b0435d86bf0e3a) (ReplayFast.packedGroup 6 0xc646430b97ba1bf2184c16b04350c1606780c90f010c060028c6a85ef37746fc42d78846087216ac05118750aee14284fd0a710a961c384eb1cda377a148c0cd0fe90a2e06684ef14350a161ff83fd06bd0a0e5ee870084db13ac5f186670cc6169c3128c82846701146a94231806a058a112cef71221083e0f1888e841b2c6c10d41ab848e36bc630418d832e0f14441414d8b8617146ca41339cd6369c0d68a58825f39ac536412b825606dc0dd81ad145504ae09489bb03562712094c1af037226ca082c5cf04260d7a04dc3d507ae125a01ec225026a09b401e8ec1028e0f3c17b8223074501ce1bf8bd8807b09b409a8141007a01cc09a826d1d8207641208091020a096c61b80ed119a051c5e6863f07a20e9404d8129126e250c3fe807f070213a40868c210256031c2de81090b323282094c8cf18c619bc33a8b03169204ac096810d06d61fd408584e90fe20d441488c5c8137218c430809b17b5041601e8073026a375c760826d028e2f3472c863f03e60f440948133050a0e7c1d0812f0b020c141bd81051266141415288c28267016c5b9412f86ea15fc183403d807a01cc09a8dd704da3b040ec8241012205040a38bcd1cb218fc0f98559050a04bc094c1290a7d04be099812f029a0cdc5578abd085209f4438414d829a0cdc5578abd085209f440c412f831a1e84433886510d22b942328cd1025d063646d814d10020cc42328ac1041e201c2748ac4826704cc46b414d821a0c32099c13310de0cac58241338fb20cac03f810d162d00f609a826d028204d4136825b00e63b0461b80ed028e2f3431f8133021200f41488d2b041a0aec204840d03f900f601e8dd700c20634282821f03f9050e19884ba813302644f28aaf05b62aca099c26d026a051c31f81431bae036a07ec3010745026604c8ac105ae27c204cc2d501f901ce1368ec1026a04cc26584cf098a02640a081470c7e124c1e8839f060e0c2c0a18dd700e6036c0a68cb281332f340a34073888210cc21d8505061201cc04c830b00220b241184073802e01c40398b0b08c208c65ea83ef090a096a099c1350286375c13681f103e6064c0c781cd0396087c11282230282051c09983cf0776036c659828b050a28d450c82db05aa275a0a1c00f002a0262099c26d026a051c76083a305ee0f42098c005151d04a628e851904b5017e1198230803b17cc00e8a2d035a289a00ec1b70362294200cc28319ae1052009c4911971002e09486e500161ba400986ed070e04c418883ab078e18a45b884b704ee01bc13c801d091e0c3c0488131067a1b7c00986ed00161ba409486e5070e0c441d583c70c66167400c8d510d31006600e806f02620cf436f80130dda002c37481290dca0e1c18883ab078e18ac31280510cfe36ac73a86d8802701bc00e8131067a1b7c09486e500161ba4009824d064e1b8a009c00b0dd204a4372806f003a04c41d4833d0dbe09e41f383eb04ee00641f183db00261ae404c830f066a11fc24786270de62e0c2bc8c730dba08e4375400b82521b94037801d02620cf436f831104ea002c6c386e304fa319c067869880170074037800b0de6123c16f400b8dda04a4372806f003a04c419e86df070a0c4413c82770032004c1e6862702661b7400586b901322f4c18786d9098630da005c01d00de04c419e86df0016006400981390cfe017c0288614826704a4372801d00de04c419e86df070a0c441e686271706332c36c81331e321ae2099c06f04f209dc00c8013024a15e404c8d8482631a6409486e5001600640438c3282530074094806f067e0f441dd86e31a4204c2094c06f003a04a471a86e3067e30f4098c6df04fa09d41958aae825301bc00e8e590de61ba4287827704f20cfc183847f07b61bb4639866f0ce22c0c31281290dc613a41c0852d084e042c69586de825301bc71a801c821713a4721401d803a0f04373801d0dda11941ed83e708ea15840a182750016004c28c8dbd02521b7c08586e31b3a040433f805f00a22662094c06f04ea09e400c8aef1c3e04c46ff410b8dce0074376846507b60f9c23a827519d100762b0814300de09d41de854f1a16042c00e8519179a17e46c38bf51b7a0cec35c86e30482037c36f83af06fe04a413e85b916063c941a8401d82862f34374801d0dc6050c373806f07c60f6c19d86df088e10a413e862c803b050c2b086e704ea002c00e8d9d01aa08e409d8dab0dba1ae409986d88c5b09d455843c18dd21b9c376846507b60f9c23a814300de002c00c83e30d320f0419d80870dbe111c03f842913d91586037814304ee09e41f383e3092e0c1c19d86df0026002c2b0867f00be014400580190c2b1a640438c388ac3050c00980190c2a04ec04c41438dce01bc13c83e704ee0f8c2b0862d069a0c1c0a18496822b078408a462d8ac21b9c037827904ee0064009862d013219e2316c6e70dca0ce431686768cf30c3c30a814384721bb423281428cef0f2c1d686988c5b1b9c31681e70d921b9413a82770c562ebc33b86e9088a1b0c78c82bf0cfe1b64026838918dd19de37286290bfe1b9c2b083390d3201fc11c86e70dda11946668afa8c5b1b9437383390cf21ba431680910d321a6c03f8b4c8c5b1b942b086e70afa18b432182390cee1bb233cc5610dca1b9c19c8ea30c6618b42ce86430d32)) (q (ReplayFast.packedGroup 6 0x19d637486eb1176332c75b8675173a2b6472046eb83d23adc37388b88dd323f40f486e88ab3156445d46e5876613c47478d108b4731341aa416b82d6065a2abc0cf0f3d127628e8cb087bb032c1c185a2806300c459c83dd167a22f21eec03107ba155c0678afd09391b4e03f8ee515c9197e11d81f08c2713c41f345f1891e2bc22abc13b1089142675a8844898b07a447c449d806223ca21dc3d508761402241c1e311190fb60ee88ac87bb033c1a78652828707ac37240e7821e07ea046c2570939015612b8113046900c612e834f02863ab4375855b196e00c41ee83ed00aa197c2848bcd098e023202ac009002e05540a880110ab632dc21f86f9090500c60a180550dd6146429f8e1100de146412e834f0276156c65b848d087e2d4c07380190aae1be42db8e5f1d5a08fc60e84e1044213140188213013e17c406789ab014a27da2f8c9c914ce0b7453644c5869e075c65e857889071314241408d8ada08ec0aa8151011a304a2c8c25d028d039e00780e719d50236046812a8907021c030812b03ae17c202ac1430da6015472f8241183a1394193405580aa156c65b847f1c220b0477187510c261d4a02ace5f0482120c06583830a320b046618c1d09ca188c30e85911a7614646488b391066015442644838906350a37cc4c9097e3bcc1e846d39dc609740a241438da61bac0a186f911762eec27286f51cbe090419346f9967a1bd609d88428c27033c30946f385622c6a193c10d064d1bb66c186ec828707a472f82410a32156c2c082650bd2190c23f85190a7e109c0a1432798360c9c31a46ed877a13e42b846eb84ba3b8c0a346e9819e13c413483e70bc91b9e0678d4a8da7097477181408d9707a475a46b584ba05222d1c5a31a75009e475876b0d6a009c36986ca8dcb11c421d84d88dc308ec3e046d38da62ce445b402791d61dac13386b5004e1a040a440278dc2156c12b8e591672160c1bc837517da19fc1e7807f11be22dc18c8d0f13d6009c46946e18dc208ec3e081dd00fa09a42f285ad0d9d1b864778c7511d90dbe02782691bf602da136c3b9019209b2133c8e911d61ad41b782670dc21b7c371c1e91d6a22da370c36f04ce1ad436e86df827620fa36ecb3903d223bc36cc247021a0994366ceff0bc9099e35a88e70d022efc319859d0bda099c35ccae504820244778464784ae3bc21b7c8e90ed623ac36686b50c8e1ae4369836f11de07a45de436f8aaa0ef41b746d3968a20fa366c76b11d61ad436688b717de02440f482690bd2166457246cd916e1b3435a46cf81920462366cb390d9723bc6e1883e8c8f23a435a83b70c5e239a2c4c5890c8e384a364c0fd06f51b1e09281408d7b0e3c0288bea8d6b1a04463446185921182340c7d50d6a1af434046c591de3c2c45b46bd8d7a043478646bd8d7a1ad2361c83f0d833bdc46f46bf9b9a048235ec13f11cd1ad63ea86b50ed51aee19f8bcc8d6b08dc35a443988e210e426c46b581b201fc04586b4801b000c00646b991da1acc47446b5819226c2359c465066214a2358c0c915f91aae5b885ad1a811aa608c8c19017d1a765c48e528d1b0864346800f02e11a6e03e81dd184d1a6602d84968cf719ec697469583c22d32347ccc317de094c64b468d9e06330c342468b94923242344c245116d1a1e5a288ba8d0b05c46c5800316411a0609c883e871309141c482630d022dea341c07d02311a061c98cd28cff156c1b743eb88820faa1b7c11304ae32441b7849c8cf707a4732460f9c4632a4307405f8c0a017a33cc3bb19ba0a141f146779b26240a338c22f0cb308b4320c605074504166b481051bd20d8a316c3dd1c0a0f8a310cddb080a0f8a182c051182a02fa07ec047074603f47654291860a0a4439e4615843e15e2203c4071485180e2a78cbc8bef17dc54845f982560632226c3d9089917de51e81ff155511be2378d87175600dc62c8cee84f328f413c8d9714e205e452545f191060c1e51e82798be2263a13bc27704f20c1c03745f3875e01ca18ac3151021023600b808c8b7b3c0c5a58d730a75169e007800301b5111e06783b31602302a095c12b088d058601581611a7a15022bfc3bf0cda343478a4133819e03243c9412f9bd604cc097435f9a1a0d7a29ac5351461111e22383f787ee06f451243f7936a06cc4df414d80ce05341fb45799d7628f22b0c0af023115662728bba8a9f005400380848a6b29540d889d081ab041c01480d484072aac50e8203147914b62058cfc83732d644ca41b7836e06e40dd8966836f25ec0db896e8a47076405a80a9134513ce0ec8d79037206dc4f842d387fa0afa0c0ca6b030228da0d5c545077204340d58edd0b722dc431082d30a6906ae08681aa89c7156c29144cb8662119417244bb865e2a8c0678629096f16b45ff4497821203a40a344938c5215f2248c10d186911d61dc8b9b1ac1111e0958a2f14a606c44e7443380fe16cc3018c7d186910560d38cff022e0e8a203c9b7036a06f451343ff88b22eaa1f5ccbf03da33e429f43e78772307a1f1cdb90cb22cb21edc0cf18360f3657f8d3885530e342fb8baf19320aa21e0c07101390ea646e824710790e9627984e2873f232442088e711722cf43eb433d88a63b4a19bca5f13ce06c451f4335880e07442d442e587320e6c62782e4864f16ac1b58640861b) (q (ReplayFast.packedGroup 6 0x1ce0088073083a2112039c39f00e600443b882f311f208ec61e83ed11b2014432a439f80620f6c008839e87b70f6c20ec13b00e50f6e00888ff006200442a28b6d0ee10ea66d880b6873f21f408a86e4864f08ec47f42f3819e38ac08fc4b70bc901ce25d8072822b091c4224073802223ca018c01100622402008c11500e60e7c08f855905e6043412380cf167a0c9c60d86e509ca16ac5dd8bfb162a33b415380df01220f6c5e683bd067e01bc0088517077a30f42aa823b0ae21f04235807d07521bda1edc10d183616ac3038b15167a3a341ed891115f2242a179c34f05e610741e6cbcd186e13241de8bdd067e01bc2de8553099e3c3c11d83cd044e1f04045815f0255107661e823b019e15d403f83a910990bce1a785a5083a033c179807f07520b04434441d819e1074429455980e616421e6cf0301da14743464397998632fc28684e516c9047e1cf8073022a00c42ac83b30b2230f45e6823b01161f0403e83cd021a047c2d58b1515c20e5c28e80ed186e3c3c26484cf176a04ac318c221044e085a1e6c3cd10d515661a785590b4b14740768f0f18ee1c022acc849021a15641608b450e1915662ac86e70ce9156659e891a87af043444a890d07ae30d224ec51b0a2e378a1cfc3f300e700c408a8073093a0e7a2abc07f0751127e2208ade893b097424e849f0aae156456c86330bda1694731861d8476304a2d2c245180222122acc13b111208ec2ac4593848a22e22abccbf09ca2dac6618cbf0882127409d8557019e2b7c03f83a91211127678180e90939156612e8c24893f04ec38a449d8a3a1a3a1cfc07302760e7a21bc1e304390f5e0f18c1904390e7e03983d7073d0f7602c8d6e87af0d3c129849c873f00c41cf83d70dce1a6a1ebc6eb174e22e21cfc8f70dce240a1aac245184e1bf413243538016007a06ec1e3112101ce08a80310d6a01cc06e8bcd067e0c4461e823b0f8202041a98bef0122077405d85950b5a033c37c43538f8202041a983cd06aa1dda1a9c3b3069e1e2459b878d019e0dfc1a94355819e15d2008c06f17f614e421b84c90ae2154400885a4843b0cac6144073822a1ad4018834f01ba01cc28e80f304a62fbc787809106aa0e7c1a0843f0a720a4c62b8b19043a34641eb8403093e13421cfc55900fe033c27883dc86ab0ecc3cb80cf0ec201fc08c84f103c616bc2d886170b3234e41ab8c090f1209ec3c6843f0c9d01ce06e81150d6a0d541cf82c100e615663c3875f00fe0cac0f18053019e1aa2039c4f100e50e7e160839e883b13c403f83dd97ca04621cfc39f0f0e01fc1e6c0cf07530f3408c439f989601ce1d98b750bde1ddc333861b00e50d5606e80310ee9037606e8bbb09ca0c3e311861d0b6a1b4206ec0cb01ba1394311861d0b6a2ffa06ec1150d6a00c4160830f022a0b0465f80cb07ba01fc08c85af175e185c69c80dd11250c3e065807f023216bc5d78617193e34e4486411580620ea41cf8bcd022a0c3c2c9855910850c3e08a83a9073e04ec1de8555031622ec1aa876e8317044c364411587520e7c01886310c6a0fcc1d9834f04ba033c0f48115177613941878c3701da147410b821b03ee107475586851422062c32f46358c6a2f3232fc217043607dc7558cbd01b6375c4fd4635876621240868b3d019e230408e8bbb0b56139458a863506d60dfc67988dd06762392318c3a9073e00c4318855702760ef42aa81130cbe1b2628e80f30cf71b245f7465f869e036412e876503d2032c32f8a108c63033c09d877506aa23042dfc6d317dd0d5611d8354873f0e7c25d88f0873f19ec0188717073e1c1c56c86330bda033c72686310b7e20c42728b2b198220f2383c5570b7e20e21cfc34f04ba21041cf810d048e1c1c1938e0709ca2cac1ed88d48e2f23dc2df88488cf700c438a867b019e155c12e8af51de21b4e04886d28e2b12ec47b46b984ba09146c688388cf72b64319859d076619ec12e86b88e1f0cc461147018e1608622bac7c10df207742d685e50ae9164e43d810d167a306c45d85ab17762c54272863506d60dfc0938953067627022acc247167a15641934575848a097a1d3c44515be33da1cbc31110aa04342c9891306761c321aac0cb193e2cec37c430f848209942f185e5170616b45818c11074e0d5208acbcd027608ec18881e907661f043808613019e1be42d585b10b5a2e0c2cc86010bca045472680911066384c1cc8397058a1c3c1ba850d0aea11fc240830f109d1c3e29d8cf709ca2d5c4264613821a091c309470d87b6243233ac877167a2462329c24717c10ea61d488fb0752194c33a803103d2240c09d88470e0f091c0678be08d37155c45f46138d361f021d4c6530cea00c41d488fd02763b1c42143a98cb6194c33a80310e0e07a430983a90bca393444843a9827614743098b6f0bca0dfc1328cf707511c2e1bd84230f091c262f28e2a8e0f00c433a865303d204ec42487039d6a2302329c0310e061dcc1a780cb0ca51c0e381865b0ede1c162a28b6c8e071dd41c18b6e8e0309143e082650d361bf62f1839b17311bee6068e2a87bb09141ee46f98d061f02309c0cf0c2519d61a7825d0cea147461b8bbb07fa3464374cc53028d19d601886750dd223ea375c557122d1ba637480310cea23d437583b30cf51bae12288be8dd300c433a80311205) (ReplayFast.packedGroup 6 0x23821cbcb3912010d9e1d685bd11fd0936089855b04ae3b341268d7485e70b1c31e42f180a6004447542af90da0a3c43342ad9922147c2ad8b3915a2015422e81bf14e10a0e0298844843b014c45e420580a623ca0fbc51903ee13d415641e59c1a371208fc4e50409014e008811f05e607941f9821d0c7e0cfc029851d01da30dc37980dd8432087c10d4053856a13ec272863f067e03740298b5f021a2b5c112405381ba0ad427d84e50c7e0c441dd8bd1055e0bc4122828310d220dc02981e31df90bc61db884d10a620cc0298b3f03c6334461142af856a13ec06e83b70d720e5c42340dd86ce0bc431f83bb17a2043415780dd1cce0f5a1b3c2f10c7e0cfc7568b451dee244a178c63f10920abe2ad8cb7098632ea156c5190ab62e4a10ec2ad1e1e2eec16084e5055e08745af810d186a3bdc2d8859905e22f3419f889f086e2512178c8a1086e253210ec2af07e60ab45dd84e505823c3c41a886503c608742ca8b710bde0f3443942af855a0b0478782af021a30d42d8859905e20be672c86c285e3228c21b894e855f2ce443a42ad855a15cc362883e855b20fc5a28ef7122a396448742879d8e23b20f2c2f3023e0d9c17c858108d60a1c27284fb055e2d7c47d84e516be13ec28e80ed06f60bc40f286530baa031c6c9829905590bc62728b5f0776385432980c71b3a312471b86450a150abe17888fd09f60bc43598902855b0eec6ce81090c8a0abc030428785f214741b382f308d603b41bd83bb165a36e429e80d3050a0ab414341ab970606aa2c0c8430d6616045dd42f19b4a2f74178458189f6211a2bac2bb07c514a65858f0707dd12de064875a85f30bcc1b3811f08d612dc34386cb05f214a40f486d91dbe246a294c2ed117d0be636582f903d219ac38142f9821a146472f855b0b0218fc12081e91ca23acc06f837b05f222d225bc8430d663b7c423446f99ee0d1a235c11f07e50d9e08f801106ce23a436e883e86cf047c008883f0dc61a1a13acd8704ea2eda179c11f0b2107de27e8ea882670904576411f802207dc08f8133056f2fcc09d8f2108d504ce2aa8133077a062a099cbcd062204ec1de8ee3056e08ec5e887c100fe0774099876b019215d445b42b7856e1dac3448326856f0ef411d82b682671e4c4a7813306090ade3e0807d03ba0c444af879301920c1437c894f0b6238cc3008957076e372208fc011023e07da106c4e51ca9047e09d82b7023e083479083bb05e61dcc064879f117d083615b83bb023e0d9c1e88bd1067e11bc28e80f304a60832237c3bb17a211bc25b84e505061d9225bc3bb096d11be1dd846f0bde139425bc3e3050a1502237c6670b6601fc36744319afa043a20ec3bb07a20cfc5e88537086233aa15ac2b50a810f765d388ba86cf0adc79083bb06ce0bce28e80f304a639f41794367823e2e9c32d88ba85e7107475f8d5709fa2c2c211821a856f04ec08f82f311da01fc1b38ba70ef23c3c160875d00c60adc0f18971130e072c045436786ce3c3c06c82c100c60adc064897886cf2e9c45b42f3823e0d9c32d82f30f1d0d9e3c882f381b2032450e411f82763b8c08f8774840f16b45b88b4f1869047e17983bb1dc6047c5e8820712aa032416a420781920eec1e8833f06222f441038367051a03da1b3c04f00a22274787890c840f0d9c4a5807f0a52395408c846909ca16bc2d885ad0bae18042f282071c523004012436781c635ea146c4b70b41047e771828d12c607a4064811f04d10a36771836701920f7435988bb00fe14740798bef02320dec62b80910b560a344ad86071c450f76359895305ab01fc16a436781920f74359807f023216ac2d785ad0c0e2ebc2f280f71a7609a4600804d01520d9c4528e23088a37544ad43dd81c61acc6bd8952864f03241f6428387722dd20fbc327002207dc2aa86b501d20a0c1ee83bf1b0e09ec20e855911711076089846e87bb0a0c35a88e70afa18cc2ce86290b5a0cbc03f83ad01d20f72141c28317e6031c3cf430b848a10741324283848a154c47341f782260c9c008825d0c260c2c35a80e90b36189c14188bf0a3a094c5f78f1d042e0dec02381f68c4f15f42ac8afd0c5209ec0638b7111360d922cdc2450aa50c2e30986b50c4e1bfc47a8627061603a408988b90a3a094c5f7837b043602442118b191776139427e85ef1616199c07e859b06b632cc71b804d1aa22352313cba711e9184e35a80e911ce0eb403f832f0afa18a431985ad0b3a184c1eecafd018e0f7445b46138afa189c5c18ccb11d916f62be8afd1e1a156431480c7073609ec5b88e6f0ac9156603f8bcb0af9154e5c5857c864f004417983270aa62fcc2aa8113077e0e8c1628d8704f6031c03f8ad5192604622a9ced511ed11be28e867a88d73a1414043dd84a611aa0fbc21b03ee108c3858bbb09fa2c2c07e835b0d3204241ee8b1a864f00441798327065e01fc1db8ee30afa2bf431480c70b5a17fc5b88c3507320e6c170827b06ca13942b2890288d73a544ae445580fe132c72b441d8bc62e442f243ed96aa2df4131837106d2303a1edc0c90f3d0e7e202863885e73b8c477428197e613ec1df81130aaa0bcc2b8823b08aa11bc14043279dc623da179c55519890bb627d8c1c80e70dec025819480630dfc18982ec802300c4039824700220ecc37283270c25))))) (q (q (q (ReplayFast.packedGroup 6 0x301c298401b8036014c06f812304ce047c1de83d1067e1b0208fc01b01be048c143801b00a6037c0918267024a0be400d80df024623ba08ac0d91bc9037e06f80110176006c36f40df8022006c0298027017701fc681401b877602ec08a801b01be30f408f88bb16720bfc47e411f968a045600d80df187a047a06fc0df05fe095206fc01b01be09dc45d8b39022a21ec0868c350b5a17946e886e084ef2d1412ac0df023f045442140df8036155406f83bb1c6a08ec67887c10afe28cc03e8555137a15b44f881b30cb2271a08ac13b01bd03ee12280fb1809037e12e8141061609540648011071e0eec13b801b17ee045479081130aaa19fc06f832707b6090445d8ecd01e60a4c27b852903ea355c27285d919f5037e08980c900220e3c5fb872d00fe04642d785d7175e34a46b088bb01be0a4c12984f70a5207d408f8d5684ef0c2c13b80c9022a0b5446b42778616095608a876e844b387415441158036097408a4205991e1732043c3bb1a9e021c1808566822b0eec1e88e350282044c2aa823b0746022c3e0857f0c0a04520d5c277059505360d9814c82530fdc0dd812880ab156c02a41278a2e0e92091ce49002103be601801081af1a043fa40b7977e0042029c52b00a502762468489091e01bc1f7405d8806333a025c31f1939006e04e82ff0096006c09d8846809702740088545016e006c09d852b1476012c02e80110a1e15145be83b90d721adc3e080ed09d6311459f838b0cba198c334883d170618942f68341052631cc297826908fe109c0ec81e309aa20c46f18cd509090276102890300220ee400d813b009608141dd809d09d609a4424810d093201fc77b8c350b72193447285b519020cfc334812717c602b42a189d9018b01ac72d409d8932179202ecdd100fa031200dc20500ba006c06b809d108e00441c7810d0c96091c2728ecf0529027600882f11101006e008805d077614ac00d8495040a012c04e84e51b722cb46ab8d55018e0c0472d80d7120603bc272811307da1e7c12088bf0862121419f8ee700fe08944e9840d03fe26e206bc05d0ee5027602e820500221dcc1c789030cae33ea02ec01109d606ac102805d04aa38bc3a6405d802213ac1dd805d05560c0472d80c700960f9c2f2826901ae0d044ef80b31539017600882050556031c27283e708ba0904326835d0a5637d466d83bb00361254025852f084e01745f7809d01af004415580c707ce19342d08c83040a00443b487750716035a02ec011018e13941f3864d0a5e109c2f2826903b2117412085a119060d74180811307761df4298838b05ae193c1668e91080a102c269805d06820b0a02ec30d0776191402e80d5021e048c0cb42d78eee2e9c3c442ab82260eec008852b003612540258d9d165a2cc42728cdb081215742708e910556090411a8e350c090aae13183b9040e179204ec64f0139095600882630bc617942f38b1517060f9c3128c63190233b425b409d860210c42b4809c844b14a429382d6840b09540258e59040a04ec59c8847168a0894429426d814a25d2102c01100963964295825d040a050212ac04b04da04ec72c809f00963bd4008826d0a5613ac12a80c7020e0f9c4c789fd0bca02a41344255877636745968b310b9e13842bc404b855604ec185804b04aa258c43c82ff848e004470482631d7a031c2f3836b165a189473d425580960c2c155813b108602dc47e404b8616012c45d8b450dea0aaa025c011055614ac2ad8a3b077638f412a85251b4603b420f8e7d1a0207e459880d30436012c58f83a308b20bfa178c0c9076e043463c42ab84da0c0c47d83030ee60044481850f055618fc178833b11b50c2e1dd80ba86071acc0d5876e85e3126c33b8aa8840b0eec10281130ab60e8c3028d5900a90a0e3368d6684db0eec12e821d8cfe0502102c1130ab62fbc1818e3c83570044099c4eb04da03241cd83e708ea1934640401180220bc208ac01d099a101a008c133040a04540088e3506ce04ec1f94011802208140d5813b0022014c262821d086e0c2a10ec115040a0eec02980bb12c106ae02984c50a1104ce02988ff022a014c0088ba71201045608a8205077619fa05fc051063e02fa08ac011168a0a0a008c011043903161eb85e4817701fc19883b71c5617942f585ad0866326c08c404d81a20312008c053002223ac0298397022a0814029804d11fe211405bc3b9021a2d7c2728b2d018e04740d585aa809b045402988ff009a196c47c404d80a6045447f854502661dc4079820500fe0f5c2d086090b2a11ac1208bed012202dc241843700fe014c08a88ff0772046407b85b1009a014405a860111b234c4221860f079902de03f8053181202ec1b780b711c20cac446804d1a622362235c20500a6045447f854507ae11762f2826287af0ee42d68b711d86172a099c13b04090456029801111d60f5c22e811500a61dc44228901178e0edc099411587ae014c22e81150ee221140868c3f076e16e42d68437023911761eb83f300a623e421b85be87e7014c1f9843781921dc21f9c205187a014c3b882d511b10f5e029839700a6081409d83d7098a014c08a82650bca16b4248884487af081409d85731c6a0d9e029887f022a0a0c0868d151e120a9a0d2c48b034a1182102c2f1040a014c2ac8afd06ce09ec2bb43cd80a6) (ReplayFast.packedGroup 6 0x4440e84ef019a320a10ac50f016e085439e41b7836e26121fbc3af0be90fce2a2850f18850856275857b076a08521f6c2471bb10f9e00887de87bf00444178dc30f550f6e05680b312c902c6058899e87af00443ed43d180221f721e6c2470f350ee61238dc0876f009c06b43b180221ce21d4c0110f5d0e961d884e90702311a1cec39d134e02c4502439d8156028c4f4439b87aa0f7c23d439792760044412431392922544189895886d7033c0668738859b0cb416643678b4e33220d3c1a9034d083e10787d886cb00ac6f440618a6e31540304363868a13421abc8c906ab00443eb43298e96014440542d585aa1f62193ce270f9d076e74b81db110d0186030804100c500062e280008573132415c4317898211da019c413085e1784019430b96721f32184c50f01bd0c0e39a80510f690bfe40280510e890be628a8dce85e31f4c18987d085af3a243fe42d583d21f3a168cd910fbd0b3618b8329128d0b2e18c8c5b16f10b0e04987d2855b1e8413e87a4855709f440542a981261fca14cc3b513f10a3614687c708d2209a146c4670f81066e1dc846500fe066a05bc28d016d0a5623389f0851b06a4143c08b047b02044f04207819e28842788d330f29079e0f08ed682af004477b8928824b030c65e4121835208fa08ec46913e102de3e08237024a02dc07a86c6816f1f0411b80b702ad02e6100820a816f1b84092813303ce03c405c80b7042e03b428e810d077204845c28bbb09ca17bc33385b3023a031c08485cd0b490486090810d002208f446341218a3a03b41bd83bb07722f746d2810d1dee048462b8dcb0532081c27284fd09ea17bc58583ef0cce0b242d983a3023a2c7c0638e3e840f0eec2ba41218772004422a892c8173079c07880b7042e15141dc810d002202e4103893304ce17bc067865d0cce0e742d9861b02420b441ab4207821a00441038e57127502e600880b9126617bc33385b3092102e60868011077618fc19f80b904ef3bdc4974207877602e61dc80b909d609042f782070cce031c5c741e781e200440f388ce847b13c45f28c1a83cf04340088aeb1165049609281e7041b08f43e041e7824a004411d88a8824b0494099c2370f810496092813302ae08340088277126a0e0c0648287120e01fc2ab8119124e16bc2d886170b32188c2728b2b0582226449e81e7009e1c3a143c0c9051a34a213bc0f10a8a2db412ac011118d083610682178022233a106c0f10772083422a820e841b15141dc83bb019203d400883d117a20c4419f8205010e01fc08c89710b6a0144334891d041a1592099c125042e04ca125c52103f2314a099c011128604cc4a042178022233463a88ce841f00444654125824a1f02103c0ed16620d8c29084e1042d066e19884cb0d7d056e00888cc824b056c092876d027221020adc12502af00444644125846e004441d813b016d03c600888d081df004441d40b9876e13ac2a28c71040e19ba05bc0110ecd014e29383088037056c21d40118022006c2c8401184aa014c07880b70c6617b4008826903b20e1c622850f18f603bc1298bef024a055c315862519f613942428533084e0eb412e81dd0c5e02e411d88ab077e15fc15483628173002c048823f1c42066c26c8d6b09a60c44471847f0171066e0e8816b1bc5049600880b7070e18cc2f68c4504d2083c11d8e9681df02dc31985ed1ba200441c380ef048a229c622823b117d03c6029825501e2066c0748bef0122077413485e50bd216b42cc81248337006c2c980110a1e077445c807d04ee2df2078c05304aa03c412586e10022006c47a819b188a199c334838b0b6617b446a826900b638dc4c780c70ac1092e12e861d0036222413485e516e2066e00d801111ea13ac2f740f18036164c008850f16fa0e6c366826280a7014c07880b70c6617b46e8412580fa0ea408c40f1850e014c0ee825d01e206a40f88a7081e306a412e868b047d014e0cd8053167202dc31985ed01e222c413440f18476082405b862b0c4a18a45b88011075a0e1c09280ef0de21bbc481824b17c62f0427585df0a92151c288852f0586158a029c19b04aa0a5416582ab0ab6095c08980f100a6097400d8647012202dc319859d15ca22ea029c0b70c6617b431586250c522c0c008838700a6144c6ef8c011c5614cc13484e51116109c0ec8c0b1d3a2ecc13342ab8036097432380910ab6095c08980f1016e18cc2ce80e9055622ec0f48339055a3b62165c2cb04761a2a165c1130ab6095c07880b70c5618943148b7100220eb41c3812505561b5c45f86d517c603bc5e084eb0a92151c12585110a5e158c2ef82c387e211f2155c0b70c6617b4315862500220e1c2898ddf0a6609a42728ec9084e07641558e9d06ca09ec2ac42ab854a083a14ac29503350aa6083819c852b02dc31985ed04d20a5411d88b0852b02dc315862500220e1c4608e751205066e0cd8b39050f006c47b419b8336006c72082690bd2166412e88f111ee3c44323419b84aa0a1c00d88b904c6090413481d90022006c14a81130a2623dc2ad80f10036004463d88e7049a23d41dc84eb0336081c326419b802213ac00d8bc10a5e0e2c21388d500b6066a14ac88904d10a1e3e0823b0bca006c00888f509d60ee4103427787260d5212ac01b0d69048e1c084e90b45047e71b8b1a81bf)) (q (ReplayFast.packedGroup 6 0x1f943f183b5058e0e34028898712e203dc05284e50c7a163c59f407b80f62dec2a2881b16c2202203dc7ed0e0a1f9a021c0f500c602644c74019822606a407a82090a3a3c640798bef04a63c3c021806301320dec02380190c7e0eec043810505760cfc219897112fa0f8c58d829d130201ec20e897f081e265c0be81668033147400c8a391325026607a804f0605010e28e8e7d17a20d0421f83a1077614e4149804318ae0f0411a81f91a323a2c26b84090396026208cc2c10059042e1a78011052103ee13e837f09e231341a8402d896e00b411b802d01f6022c0858239027a0eec31f813f02320d0419f812308d202044f8840500ba0f8a091c7370f321f142dd87c282330a3423c8aa6821708e413783bb0c7e08dc04582830f82020400e89c9045a10cc0f0833f104d03ee25b87db005a04fc0168239096e00b434080fb0a0a20bc27480d90e9639e451040fb805a1a0428783af01f60dac09140fb97be1d2205fc479051a27c2016c02d119a00b41eb40a1851e339c718860d06e219cc630402d805a02841e18270814300b405f80fb0142098206fc07f0b5617f408c8e1d1c5102861e180b7179a0ef42aa823b14660284454808101be1fdc23389f10ada11dc678810b13e5037e11d88a9010215fc1de8555146605a45e68311187a38d43f88cf10fe60aa42b68ce709e6037a130c0fb005a098216bcd03091909861e180b701ae13bc11d80d71152022c04089f50ada27c423387f7187a33643f840fb805a02fc07d863f0a1e0f0c05b87fb02d215141da84eb167e19743038b8318e6042c3f8838b19ce31043f98429067e1fda085c34106760b5a07dc02d078602dc3fd83a501ad037e7768610805b0f9c01680df0776155411d8a3301f5037e05f802d01be04ec1e883b507da004417587a081bf04ec31f83410676037c008810b048e14240f48b408217004422e87a681bf004427b84c4805b004413080df103a202c155802d06560e0411d87cb010213bc6728ce308ce205435d8828805b0044405832b103a0ebc155882f1c8a13a408588290cc2186421586010f7e0b8c3e581eb0a0a00b455b40df85d2004411d808b0f821f540ee850f0102037c27789f481bf0e0427280de85d302fc13082e90022206c289880085d70e2c1f942e987a20f347684261802209843ef428781263aba130c011017e09841de813b187a38cc14382ef09190a1e1d7801104761f04143849109da1e8a143c01107721e9a130c01104c21f52112c28d0449098628284ef1555022613e8051115202041308089198e264a130c05104fa25c463689e4842b1fdc24887f281ef36e4596827b018e03dc73b41e583ca1c2205fc0bf042a0f0c05b87f8842b02fc1e18261042a09c605b87fc84c302fc1e180b70ff608ec14388a8817f0f5c05f847b04c20f42112c4791c3102fe05f8011044a0e5c40880110e8e0cfc31f84e7090e004461e8b61100d089605f8011044a0ec41c7850b102a20a419f8c2d0c7e2072112c0bf00220894130c23b03bd0896409874909960cfc616863f1035077e04580fb847a1f0205fc3d701f608ec04587c1077a02fc19281e909420ba400882690bce17a432181df092a1d2c2068467010205044f881130ada3bea0efc3250902077a07dc0bf002203ec416827109a903ee0f482690bc611ec19280110e9220bc07d849907bd03ee0088261105d02fe0088511063e03ec11d87c103ba0bac3a3808100a22d8405f8305103208942cb42eb871607742aa83bd063e0a7c17482690bd21664175830909ca15c454f8a71099a0d1a175c1dd00221d2c04080be81f7004428887db00220a7c17580fb08ea1d2c194842f0fdd0bae00883d10d8e144c3a587ad17de0244179860b0c4a0bac2bd45138716142a07dc0110e9220bc07d87ec8a23004428887d1077a2f4410745118022144c2888bd107760c64282848706822b145e883bb1d91144600888070e7e202c28888088a27004441287451052209c288c38f0a170ed41f942198a3a03b410c450990520fb441342ef901a0bbc40b44f790260bbc26544ed848e2c3435343b38766004408d884b09de038c64244e7804e206226ac82b002224fa268c813002224c2265c93d0022209a262c86100221eaa025cb970095130e4828c2b123d03de60b80f684c309843f643dd8fee0f7441444b98a0a34cc0678a1a855f34dc43382af071a2e8c5dc44b7878602da24cce991ac50b5e16b87f6892b0044405874b105a205441486bd097217ea243c4871031124616384810b11123e5368f17139104be097801c879b04ec00883cc88d70f44250846a85cf07c4173445d802203d43ef845d002209c43d1443b866210ea21bc1e9086e0992246c85b00221e92245c85700221e82145c0d90515121e41587470e0a20b2241c933022911f600887a90fd60ed4232824301ca2ea223dce2b0bca2dc46e344758a8a00445bd87cc88d7004412e82d500223adc3e6443b96e2079421d441f802219743348b830bda332c20f879c88bb004422ac13b0e7110ee00882991b8a13c440e443780223a020f2c46516e207942ff8b711c9d10ce1178640885f13ac599441f848e099214cc46505310ee612380110d5e1ab4412850f03ba37445878b1116fa17542f184e709da153420883b908fa024c243441380221f62206cbaf0c4a) (q (ReplayFast.packedGroup 6 0x33c42bf856d133626940d986711339009e59c80f500620ecc0134051877a19fc61e8e590022216442f88571b1e0bcc16b860701bd012e00882768087055c24640398f0200c61dd821c805b00640168031007208dc5ad87c8807300e401686e08073006401880391672156c021804b1cbe32dc120847f05aa1f3c12f85e90c861f745eb87d880971fe4415847d1049010e01880430032156c72c8051058603943ed87d30a32012a028c01900721e6a025c2c71911010e185801880732ce409d8ee30cfe1d1c41587eb0776038c5b184e6806300c40168132806300b437080310f9e104c23d87dc806308fc00c8b391cb200c43cd87cf1cba0b2c6ec84d08063006472c855b1922095c089867f011a147c2188ecd079e02746af814300aa0c9c0df8a6908720bc2016c031005a06a404581a904720892018c1a9005a022c040803103ce1fda018c081035200b4045807a805b00640168e59010204f404f81a901161e6c16189a0805b1f3c00c8e590352097411f83bd167219fc5e683110f36077472e82c304be37ec0c24019896e1f7c25b8043003204fc11c826f017200b439f80310e8a119407d804b0d0100c600c802d027e02e4021873f01421ccc01c87411c6a00c201ccce70c1217fc15e82370e6d00c600c813f005a010c39f80b901f61a02016c0b9003209bc11c813f008600b401884650072012e1028087046e11e405f8a85015e266201cc7050d0100c601680b9003209bc11c813f008602843d382ff01c203e43408205010e08dc23c828d0f8e0a0c0db402d8172006409f8043005a00c40708039009618fc1028087067e1ffc0288167046e1f12025c6810096014407c404b8d4a1a8c3ff833f01f20fac04c403981c20c64049803900c60e34025828f0a1a0dca031c2370f8500e60408469076a151418c82e51c1d00c600c826f027e010c050802d0d261a443d08051065600c43d1833f0c7e00e41f582ad00c62642018c02d0032028402187a100a209bc09f8031040a021c11b81670f3100c63d0838d00a21a04156808901b2033401883f7014a283a05cc01904721f72021c4b7017215140218119003204fc3a283310532119432e836d0e820cec7898ac08173010c00c813f04721d22021c4b70172006411c8119046e022c23c80430f8102e600c823901ea046405087ab104e038419880b9102638cc19d83bb0d0203640668a1681730cc411c82c70126120465283950b3e08dc45740a1827a0062044ccd70ca21502027cbef01cd006625b80188073194471d84d8803300b400c803901121ff4414804f02763b7c3d6881d075e02843f78e8303d208ec3e08e6704be0e6470b85e48143022400c802d009e3b7c40e803910522f3461b8bbb0a3a03b4272823b06221f04040846719ca0ac4405404f81121ff43a5802d003200e44148141009e1fbc07181e9014230c41c182b71039013e3a580a10df61d2c194804f07f21efa050c0c717e639e2044c0a1007200b400c8bcd01123b7c11d80d7075e1fdc04587c10102119c10a89f1067638ec69287f0811300e4050802d00321cf40a0869f0d422f3411d808905021f0419d80d7075e0852050c019007208ec04587c1010201ee0ee8ed6807300b400c8bcd067e00e43fe881502461d2c09d80a10f5900e6091802d00322f3419f8c3d00721cf40b487f10fe6078467380d70c12182c07b8b030bba1f842f98d390a2a092407280b8807300b400c8123007201ec0c541e189f60ad203dc13b179a0cfc61e8311077a155411d808b0f8202040ee89d1099a133c2b889f1186e27bc27d8cd70d72279413282ad04fa0b3c15085e3101a181c6f940398282062c5e6833f077a08ec15b811301161f043a1808104fa2794219803900f5062e61e87d0830b020474f4123805a006407a8141187a048c044c7f101ea08ec15b808901ad048e00c80f5024605020b3c08112e1048e5e6833f187a0ef411d811301161f0404081dd13a210cc266807b023b173c6bb40a18632024c16081228033028400c811d0ffa20bc3a5882902761eb421d85e5086d04760508019005a1f7408e87cf0fb20cc40f4829908ca199420f8643194630da08ec02d02761cf43a2833103d20a64232865d0cca2e0c3218ccb097a314439d40f7986e2eec21384e504fd02863e7802d01420cfc31f80f7103a0b0440582ab06562abc66b80390ca231b465f8a41157a26540c287be81ef00b4050833f0c7e1f7400c845502820b0408e82470fa20cac556821f04b614740768f0f0e01028600c802d01421d2c40a831902761eb404980f70682048e4058ce70c2217042ce8e7f1a121fbc78787be81ef205414387ac81431f741da802d01ee0b04178879b048e028415a84e5167e197462d87d28143091c3e880a1101a03ee1da80fa823b1e8424682ad065613c45578cd7158903de00c8454817b09b44b8407b8102077429a89bd138e13344ee40438102047200cc01907ce1ff200cc7cf01ea05040168019008611ac1ee882680872fbc04880bd00f6010a05ec51d18a614fc29d822b087a34641dd818a80871eec3de80430662079203dc1e3009e0dbc13485e50bd22dc42cc80bd06620b6416d89f9104d010e3de87050f6d006611f80f5005a006408c804303d601ec31f8205010e0cfc07b80e3048a2dec13185450bce2f2440440f78fda) (ReplayFast.packedGroup 6 0x1ce6f88aab099613ac1cb4041867a0102032ca3d14b6278454c8067033e2ca40a740419bde002c06b8ad107f6022c11f81d1038e07340048df71616036411a81130bee356c745853700e6034c0208b1f00ca112a039c08b00260512020c00b01a62c7c075804100e5036606b8ad1011608fc0e882230bee3a2c1ad839e81af022c0098e3d047e0734538814700fe0b52067c17702de0f12066c17b1495032e0058f031bc5022e7898aa7046e09bc3e0808b13c206ec5384085846e022a00bc4730f81002600480110d2d002636d826f046e002400b8085046e1f040aa8009025d03262f185eb162a2e741e4812c817f29c452d81af154d02f61218ba0807300e46bf40a983b202a405b40bb82aa34d205cc3a9110d021e0438a7514fa129453f4087810e12bc2548a82810f021c53b40b7957212b42598ac6815312ac25a8abe814b089c2fb40a18cda0d7a04fc34d153d027616e8a98812f1cec013877a812b0cbc198832b12a1024e4fd80bd015202bc4d4408d87c210d428d8b94811307ec041c5170a7501fe01380b680fb05bc0b683e1001e07ea037c32d1049013628e806e804f009c0418011013e024c12688cf012a027a013c02700fe020c04983c30c8e02442ad8113002201341d6808d077e08ec454807d011224ec1c38bbf0c5218ac2d686250d06031c5d984e51bbe22ec07e8da281130ce434a407f809a020c008826700fe347c49d407f8022020c19c804d04ce0df41d683c70c522c0c04e404d809a020c008807f1dc61c4c3888097176e12ec49b407f8112044c03f808c8113024c0418ed50111024e049804d813e044c026807f8aaa3b8416283bf075a15f4197807f0c5217fc170827b14c60d8204fc083002212ec463409d9816233204cccf7093e32fa04bc083002201344684095875a16f2026c0830022013404a8627119d02560418254809b020c1a78088803f03a45f7851d04a6013404b80950436007c38580d31db5024e04180f0811b020c107808300221acc46740898022231c37388ce810f128c53c40838272009e1e181490d62009a03dccbf088207b4280840b02ca058400181751b59009e11c8773046e009c3b1406f8e16086a031c2cd0625017e0d481da80a3157c0d24039848e00e2025c4f3091d010e00983568073178c20d8b1517060e541c98b5c8063004c1aa402d8d3a09a2013c6ab092500664f08a7103762a9a009c01300322d6c0098239004e04fc00940278032004c013802d0c7e0eec137826b0ab6094406285830b0a0dd428f8b31061a00c419d82fd05ea3804310867905ee0e8c11b822d0bf100c6180834708b60e8c0608d5501aa2c8c1698502805b0064009813d004e00b4340855b0a0a036412880310236081a018c0310eb21d54067819a806300e443e8bad10a1004e00c80270062010c2ad85190dda2f3465b8e5f077a1b8411d82230442087c04581f1062e0e44093812b02a2057c009846e808700c4021802d0032156c013813b077a012c0288cf10ada0314370820f00fa0a52028c031077a38cc016807b008600b401883bd0032156c013813b179a012c062801110be217403f805110b20cec573848b085227ba028c02d008604ec0138031179a012c03f83111caa15b4021813b005a004401883bd004e217400c855b00960314370823b05cd012e133804b021a2f9c0ad404b8022217c03f82d6808700c41de821d003100c6013802d042e1acc1074027806204fc02880190ab600c41288027041a39640378043005a00c4340804b00a2006409e8e59108a046c77b878a80a300c45ad801880970064016855b00620944013820d1cb201bc2958043027a1a0429580d9009630bc25c404b8e9a00e6295803880870eec77a82050c5a09bc13584e307aa0f6414282f7033a05bc11b818c806300b400c855b004e396400888a9006204ec0288083008618fc1dd8ef5018a018c02585191cbe0b7c7568dfd098e041402f81d68107396400880ef0096397c1208d8f021a306c21282a680a300c409d8019005a3964028804300c6396403dc0111dee2312031cef51cb2004442c848b01be181c6c782f280a302ec0164031828200c40168011004e22a400c855b00c61e0c02884e707763bd40628925040a25aa031cee3003100c60168011003214ac0318031076d018e0168e49003200b40088027115214ac028874f09de0c3a028c34f01b2042c2ad801104b2120c1de8c3d08e615c42728cd7142a09f4261877e804f00640138b5b004e0064016805100f604fc031868102361dc203dc13f021a020c03184470d01018e6f384890ab606a40314051804e04fc00c8027027a00b403d805110fa156c1288b470a1a39643ab80c9010e1a0477a82ae810f0d3c278811480f708e40134051805a0064013824f1bce01ec09f84890106156c09e81a91cb201bc33e84e31a061a0431f83bb05063bd40438405098e014203dc4890ab606a407a807b01ea020c09e81a9069e032c2828dbf01b2022c4d7407b8d02018e31f83bb05063bd404384c70982014620a812a807303d41a785050515009e01680190ab606a472c806f047e020c01385191cbe2f3465c85b7198637f4110808b098e05440ed8129139d009e0168011119a00b400c81a9047e0ef433f808300a2043461e855b1cb2004401384470072022c0ab8d8f013e)))) (q (q (ReplayFast.packedGroup 6 0x1ff2033cb390266233415288b280a7084c1b281088017038c00582348093004c0998146806300c425684b3159500c656084a71585005e1b380168043002413a8f030179005e04681748003004c09981470192005c000803109c200240108d5d01ee0124067815702aa0024270804f00a62a2400a8007021e0a5c6be405382d603cc0264031801203240108031019e00040ab815500ce080c03e81f901da014a03ecad107c21402033c1330026051401080c9022a002403380f900fd019e0188021019e00040648115002e055c0aa8463001204cc07c806700fa07e4079805380a603da03ec01300fa065c07482331de101f604b81b7075601f4750862916e227e43ef4097802620844118ba70fd101f60098097174e1d2a018c1330192002408a802101f200c403f8155064e29c2033c07f0f9d00c600480c9022a008407c80cf0002005c0ab8155026602e41e2807d042200c4468801306ae233c5f8853d119900c600880308043087c000c0ad000202ac0ab8143002604cc010803f820e0522010c9bd015e25f2000c1570bee02dc05480c901562c2400083f50296005c09d814302aa008405985c30b8e178401f8d5b09b6019c52a8a73150e114413983d280cf032400b83f502aa050c58480b30b8e178401f8505069e1304033802514e5019e53982a314f500fe06484a10a5610b4207803e8043032406580a901562c2400083f50276050c01080b51569008652e89e500ce00845948d06819702a4064800107ea052c00b813b04e605642e385e101961044569852b1ab6136c2c6845114b5032e0648143155202d626080b4807f0324024842702ae0554661803f02e102de0ab8001084e05540cb80a9016d02ce0ac8021139502a6064800102aa060c0be8a4702ee032c4c140018192055c0aa8001019e02a40bb80b3019606044c540cb802e00246c583e10196336a059ca8d03fe2a2a054c0cf015202cc0ff8ac88167033c54a40a9819e02ac064813b028605545848a6b152e276c52b815900ce02cc2e18a9b0b8a13046838aa08093005c004810b015100fe0048049007e0674211870b09ba03da067c15514e203242648143016b02d454f40018286000405680b581662782056c15514e1000605680c902aa132453d8a4d019212fc26480ab0276055c0bc8a93158629845848001155e170c0a740ad8192055423180ad150229d2056ca4f02ae05540998179019d02ae0ab8578814f02b40538968814702ac05140b1934602d405840e58026051a018c0310f3503263708040815313746ad403b81a600ea039c339064a24aa01cc073002202a2018c039006101be2d38d6c807300e40378011061502f61b3817480df02f4037803980720f9a05ec06f01ca004400982f910450246068835280df06fc0088013017a01bc40f8e390dc22082037c1bf0dc2391c05e82430022097426a83ab04c634b42f580c9070a2e740488807079601bc2f88314817b00c412180e504c617ac5ce85e30bb62d0c1ca83cb017a0024696824301ca0da410581f5021a00440e040bd8486039413185e30bb634b41b4820b03ea17ac5ce8b43072a0f2c5c681bf0dc20044004881b017a139407881c1865a1f620dfc2430022097401881bf038204841768b8d0fa907060188039037e0394121801104ba00240908b4304c62e341ca85eb103a2e7413a83cb065a06a20dfc0311c8e0f5a086c10d01e102de09980b88147148c4d180a3139902a6054880f063a200a054c33306421ffa043c087015212c405b41bb820a0dea0dbc82f0fda0e243a441af93aa26c410089f4835302ec10740cb81961f02005c00b0f8102860d480a08037006c3e041a583520e6a03dc1a900f503fe0d480fe833f06a42d4405180a21f02085c10b0f81066e0d48602831b06a4296418b835215fa0c2c1a90a9d03de07b87c082f706a45da416d83522c9a02ec1a900b905a60d484fe82cf06a467f4165835234f20b0c1a91a7d057e0d48b3482b706a41f4415783a21f020aac1cd0f8105460e487c0828707543e04141839e1f0209fc1c50f8104f60e587c08277071c3e0412f83821f02096c1bf0f8104a60d481ee824f11b43e0412383d61f0208dc1a908f104660eb87c0822b11c43e040bb846e077a000c5c90001002e00580ba803f002c00f4111801635c2087c00b18c9043600581f68217002c24e410580162eaa07dc00b07fd03e600584e281ef002c6f140f58016135a078c00b170d03be005855081d7002c5a540e7801618da071c00b16150386005811081af002c1f7409b95a2080a039c31b124224ac18e8938808301046ed809a8083002c04d840300e6022c11f81d1039a002427a804108a60fbc20b8421078a033e0cb80b880830104045823f03a218542c380130116026c020823f1bee035c06f81470026038c03f80e90212033c71b804c819f004c0e880e30af20734544800701c2033c1bb87ae81c70d3404a8a9e81c30ae40308a9f088a025206fc013029103660878bef1511035e0458041047e07442bc8229013601cc1ac845681370104045823f03a2080a039c041011608fc0e882030af2100c758406595a217da020c0730082022c11f81d1038e07340ea81a90a7e147428b8ad10bee29c45848aa5147a060c03240738082022c11f81d1039a37bc6ed85f715a22ce4039809b1b11) (q (ReplayFast.packedGroup 6 0x4a40c2807c803302ec00d8f03001600ac090801902de2c645f78048803300ac007800b0026006424b821300520864010807f01c9008600983270042051a015c00f0016004c00c8497042613ec2b686e1026204a402f815f091d00a6009851916b600a200dc08b003500a664881468037003c00580130032125c10981f30035008606680a88037004c0d4830714e207a40534019801e002c1b281070af1003e0078133001615040bd853b0a2e2eec04d81330a8205ec2fb400f8032003c2fb40199776006400782028033020c568400f801e2eec005854102c6001c044401780fe010c02687ce801f003c090800b0a8208c4046400f80162eec29d854117fa145c007823100c9003e11c8109080207f411381fb0dc2005405581290039002e005800f0a822ff408481910405003e00b800b0026125c00b800f0026016c0d480430672027a00bc08b001f3c3c03d8cc30a2e3c3c04c84410a9600240098147001e03d400b80190036041200cc01300a20d1200bc54b0132004c0a3800f1e1e110409080030042065a007c4410012048c09081130ade03ac2b6856b0746116416480168017002c0148019001e07b40908122801f00a400c800b0a9600240158c3718fe14fc1bc8519011604840a8813d009201fc0898107033205d4119800f06ce02b4591835b01ce0afc58380388057022c01480190012152c21e80e30a6e002c0c484e5018e0484024812d022603a401b80dd035201fc7828043046a0ce45a882410056206c5bb881c8057002c0c9802900320484024812d0012152c21e80e30226062429b80e901ba3c1411a803d006e004c03f813d088a0a240c7803b01a20d6c073834d035600e2014c00b177614ec2a08517031e019200cc4fb0b4e006406080db006a00a40158cc30116044c072402b8a96147429b8d9a8033002c2b784fb0ad601cc2d384f90ada152c00480eb00260e9c01584410a6e00c414e834300c600641d1403185920e8a00cc45f06f60064074804880570e9c005856f09f615ac03984f90ada152c00480eb002614fc07d83a308be0b2400b834300c61b8400cc19f00e1005e00983628017152c00b800b003200c429b819d006a2b7c01540318a821114004854b001610f40778cf1026232fc00c8013159a0d3404a81b88033002c00b85170a3a2b442a5805b00b20064015c009002614dc27d856f01d615b406d80c108b2134c1a680868017041c00540198a8206442fb400b802e145c28e8ad10a96004c0158cbf0a82006421e81330bee05040a380090226002c09a80928057005c28e851706ea0de42a58009002614dc74e819d066a04dc579816108160d741ad81410092041407182bf022611642308233068a00aa00bc54b0026330c67b853f00a6010400b810702020dec0d480930c92011c018809514f5005e083853f087a00242a580530a76330c02b80d709ea00640a08049032a092c00b40578a7e10f4004854b00a6038c29d80a30645014e67b853b0512361c0988acd0a7615ac2b6854b001203ac2b78cf70512361c0298059012e036c03e80c115d1014e67b853b0512361c2d381010dc215b4001807d0c62346a026c3271b321f5200fcbef04a6147408980e906f6013407e801f06b6047a027c1a7031604c2022c0e900a500de370861f1921009608b806b074601dc20340118dc202cc01285f70186004409280db006e00046bb4011802604cc05e80250bee087c11380b30002004456883e1028e01fc7788a3d154e296c022813d165e27840a68177019a0b740d18a98808b17dc000800904f204640348b2500ea1ebc02b808e802302f401285f70166011410884850bee087c06181330012004c0a3804f00fe03540a480cd01a6044404880b9024606a424d834900ba0044561409194e206541934045890a17dc10f82270166030c00081330026051c02780f30292086c0698b2f008a0462012c013026602cc1fe8b1d09be141466d861f0ba2140c1ad80c50dd2009203ac0d3012100961a780b300020094226812300ea00045668d76804b02cc009829f088605cc01280cd0566040c05a40c5816614141a78cdb163a3374224829f02ee009651e8025153102f609980bd0c3e324407240bd8166156c2fb80b78186087c6af8582816702cc10140b582660522059c3fd0af21b842e84047808e0ac417d829c80eb01ac03a811881470d6c06240398352004c01c834b00ba0e744ca408d82a2050420081af011a25dc0578a0c811b05040d78151080202344c680af14dd02360a8840104022994057898880e7066c09e4011811a00440394071866e01c40de80a280e326e44f381b3138501a6038806900f9021e04381a880eb01d458940b1912e00443dc40ad801213d427e81bb0536035a055c37901fe057c08440a9804e00443de87b11d6e1efa053c147004f009c44b40a3945206d44dc4097880214fa03dcf0300f604ca046c339064a203a00dc123003501160a9804480a3049c028407d82560462019c17f0065017616881a8805701744ca802b014e25ca02ec0a30161009e01387b2808b01a40228352805700ac29189948033022c0904003831a000c00c402b8a460f6a001c07d02ca00ac001805d02d101f62b6811a80bb15b402e816d034a36b47878174807f004c01f4067802604cc033807d004e051a03ec7f917e2) (ReplayFast.packedGroup 4 0x60c2c54015979e0012007c005000605040ae81d3017d00164f0800f0266001400a803f0af1005600786e1001e04cc00980150292001c27085030812000404e8aa6802b003c09980050029003e002800f036228f200ac03f0405003e0018a5a800b01e40ae800314e2296c0d6800102322a9c2008aa5000a18ec04e4005954e0fc4258844f030e292c019829f0239000e00186e1000604bc1138579000604cc005800f0a0a0d74000813f1aed000e00180bb02da003a001c227000600542fb40038006005c0b2840b000a069c1f2800b0a06141c2b780a0802f000c00b800b0ade059c117822d1dc2353401281a6802f0484001c26f002e02ec0b680170006012c05d800f0006089c036815f0af1005e0528015801e04cc0e1823c801f0294097800f02b6013c090400f814a04bc04080a5044e070c0d7400b81be001e0058007009202ec090400b800e004c11c8146800f04e40058ee3002e03a4005800f00320074544800700263c1409c821f092e018463f801b0242000400a8227008a002427e81bb1a9201f40f980510861007600d80e90032003c004851d186e31dc1fe841901c6007c06e401b801608e4007856d09f6006402280e90026006c28e8c3701ba094c37080d900de089c0948069092e03fc00e401b847215b454486e1044e))) (q (ReplayFast.packedGroup 2 0x40018055016e0422002c005179e0502002c001000a0214009814701d204240068bcf027a00140428013028e03a40038001001200bc7808011060e03840ce80b1004e09042a94005810a037a000c0bb007e003c51e8a1d004600540008aa7000a04f4538800f147a000c52d80bb001600440d08aa50ba6) (q (ReplayFast.packedGroup 1 0xd5c00280010012004c0a3800300fe052400387db03b2004c0a3800300fe052400387dd005a019a004c9e1131e02bc53840038026051c2ad814901d2) (ReplayFast.packedGroup 0 0x176001411e86e10026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19647 : (runProg 6 (evenMask 217) (s19647,get4 s19647 0) p19647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h26 h28 h30 h38 h64 h72 h78 h87 h90 h92 h93 h102 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6565 u28 28) u64 64) u92 92) u128 128)
  have u105 := (R (R (R (R Z6566 u28 28) u64 64) u92 92) u128 128)
  have u47 := (R (R (R (R Z6567 u28 28) u64 64) u92 92) u128 128)
  have u111 := (R (R (R (R Z6568 u28 28) u64 64) u92 92) u128 128)
  have u80 := (R (R (R (R (R Z7361 u16 16) u28 28) u64 64) u92 92) u128 128)
  have u94 := (R (R (R (R (R Z7740 u28 28) u30 30) u64 64) u92 92) u128 128)
  have good : Claims4 f s19647 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5159 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u26 Z1317 26),(R (R Z7157 u64 64) u128 128),(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u113 Z2552 113),Z3675⟩,⟨⟨(R u38 (R u8 Z263 8) 38),Z5312,(R u38 (R u8 Z263 8) 38),(R u38 (R u8 Z263 8) 38)⟩,⟨Z1771,(R (R Z7681 u64 64) u128 128),Z1771,Z1771⟩,Z2795,Z4076⟩,⟨⟨(R u80 Z592 80),(R (R Z5585 u23 23) u87 87),(R u80 Z592 80),(R u80 Z592 80)⟩,Z2035,Z2993,Z4506⟩,⟨⟨Z1001,(R (R Z6817 u64 64) u128 128),Z1001,Z1001⟩,(R u43 Z2245 43),(R (R Z3258 u111 111) u128 128),Z5015⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5185 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u94 (R u93 Z1494 93) 94),(R (R Z7292 u64 64) u128 128),(R u94 (R u93 Z1494 93) 94),(R u94 (R u93 Z1494 93) 94)⟩,(R u113 Z2614 113),Z3719⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z5406,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1840,(R (R Z7760 u28 28) u92 92),Z1840,Z1840⟩,Z2840,(R Z4152 u78 78)⟩,⟨⟨(R Z696 u30 30),Z5756,(R Z696 u30 30),(R Z696 u30 30)⟩,Z2057,(R u107 Z3041 107),Z4688⟩,⟨⟨(R (R Z1064 u23 23) u29 29),(R (R Z6891 u28 28) u92 92),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,(R u109 Z2316 109),Z3433,(R Z5064 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5230 u23 23) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1572,(R (R Z7478 u64 64) u128 128),Z1572,Z1572⟩,Z2672,Z3821⟩,⟨⟨(R u65 Z437 65),(R (R Z5531 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1888 u108 108),(R (R Z7839 u64 64) u128 128),(R Z1888 u108 108),(R Z1888 u108 108)⟩,Z2869,Z4240⟩,⟨⟨(R u80 (R (R Z824 u72 72) u78 78) 80),Z5787,(R u80 (R (R Z824 u72 72) u78 78) 80),(R u80 (R (R Z824 u72 72) u78 78) 80)⟩,Z2092,(R (R (R Z3104 u92 92) u108 108) u128 128),(R Z4914 u78 78)⟩,⟨⟨(R u94 Z1126 94),(R (R Z6961 u28 28) u92 92),(R u94 Z1126 94),(R u94 Z1126 94)⟩,(R (R Z2381 u78 78) u102 102),Z3467,(R (R (R Z5088 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5275,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z7622 u64 64) u128 128),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,Z2731,Z3875⟩,⟨⟨(R u43 Z519 43),(R (R Z5569 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u38 Z1965 38),(R u113 Z2928 113),(R (R Z4396 u23 23) u87 87)⟩,⟨⟨Z932,Z5870,Z932,Z932⟩,(R (R Z2203 u105 105) u108 108),Z3158,Z4951⟩,⟨⟨(R u8 Z1217 8),(R (R (R (R Z7000 u28 28) u64 64) u92 92) u128 128),(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R u113 Z2512 113),Z3613,(R Z5128 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5163 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1360,(R (R Z7171 u64 64) u128 128),Z1360,Z1360⟩,(R u113 Z2556 113),Z3682⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z5335 u23 23) u87 87),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1781,(R (R Z7691 u28 28) u92 92),Z1781,Z1781⟩,Z2815,Z4104⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z5675,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R Z2044 u111 111),(R Z2997 u90 90),Z4568⟩,⟨⟨Z1022,(R (R Z6829 u28 28) u92 92),Z1022,Z1022⟩,(R u43 Z2249 43),(R Z3263 u111 111),Z5028⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5189 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 (R u93 Z1498 93) 94),Z7417,(R u94 (R u93 Z1498 93) 94),(R u94 (R u93 Z1498 93) 94)⟩,Z2645,Z3759⟩,⟨⟨(R u8 Z359 8),(R (R Z5421 u23 23) u87 87),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1859,(R (R (R (R Z7767 u28 28) u64 64) u92 92) u128 128),Z1859,Z1859⟩,Z2846,(R Z4168 u78 78)⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5768,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,(R u38 Z2061 38),Z3047,Z4708⟩,⟨⟨Z1095,(R (R Z6900 u64 64) u128 128),Z1095,Z1095⟩,(R u45 (R u38 Z2331 38) 45),Z3439,(R Z5070 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5234 u23 23) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1591,(R (R Z7526 u28 28) u92 92),Z1591,Z1591⟩,Z2676,Z3854⟩,⟨⟨(R u26 Z471 26),(R (R Z5546 u23 23) u87 87),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u109 Z1930 109),(R (R Z7848 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2878,(R (R Z4260 u23 23) u87 87)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u78 78) 80),Z5798,(R u80 (R (R Z829 u72 72) u78 78) 80),(R u80 (R (R Z829 u72 72) u78 78) 80)⟩,(R (R Z2099 u72 72) u102 102),(R u45 Z3113 45),(R Z4919 u78 78)⟩,⟨⟨(R u94 Z1132 94),(R (R Z6972 u28 28) u92 92),(R u94 Z1132 94),(R u94 Z1132 94)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3498,(R Z5099 u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5283,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z7646 u28 28) u92 92),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R u38 Z2754 38),Z3879⟩,⟨⟨(R u107 Z545 107),(R (R Z5573 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1996,Z2958,(R (R Z4412 u23 23) u87 87)⟩,⟨⟨(R Z959 u23 23),Z6719,(R Z959 u23 23),(R Z959 u23 23)⟩,(R u43 Z2213 43),(R (R Z3184 u30 30) u64 64),(R (R Z4970 u23 23) u87 87)⟩,⟨⟨(R u8 Z1221 8),Z7024,(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u113 Z2517 113),Z3617,(R Z5133 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5175 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1401,(R (R Z7237 u64 64) u128 128),Z1401,Z1401⟩,(R u49 Z2576 49),Z3688⟩,⟨⟨Z300,(R (R Z5339 u23 23) u87 87),Z300,Z300⟩,⟨(R u107 Z1815 107),(R (R (R (R Z7696 u28 28) u64 64) u92 92) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2827,(R Z4122 u78 78)⟩,⟨⟨(R u109 Z659 109),Z5691,(R u109 Z659 109),(R u109 Z659 109)⟩,Z2049,(R u43 Z3007 43),Z4586⟩,⟨⟨Z1031,Z6863,Z1031,Z1031⟩,(R u45 Z2299 45),Z3339,Z5045⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5194 u23 23) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1506 93),(R (R Z7433 u64 64) u128 128),(R u93 Z1506 93),(R u93 Z1506 93)⟩,Z2659,Z3763⟩,⟨⟨(R u8 Z366 8),(R (R Z5430 u23 23) u87 87),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1869,(R (R Z7826 u64 64) u128 128),Z1869,Z1869⟩,Z2853,(R Z4176 u78 78)⟩,⟨⟨(R u80 Z755 80),Z5772,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u38 (R u8 Z2065 8) 38),(R (R Z3075 u28 28) u64 64),Z4732⟩,⟨⟨Z1101,(R (R Z6916 u64 64) u128 128),Z1101,Z1101⟩,(R u45 Z2335 45),Z3455,(R Z5076 u78 78)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5255,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1605,(R (R Z7568 u28 28) u92 92),Z1605,Z1605⟩,(R u49 Z2694 49),Z3861⟩,⟨⟨Z489,(R (R Z5550 u23 23) u87 87),Z489,Z489⟩,(R u38 Z1950 38),(R Z2887 u128 128),Z4324⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5807,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z2176 u41 41),(R u109 Z3137 109),Z4928⟩,⟨⟨(R u94 Z1139 94),(R (R Z6981 u64 64) u128 128),(R u94 Z1139 94),(R u94 Z1139 94)⟩,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3519,(R (R (R Z5106 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5300,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1678,(R (R (R (R Z7651 u28 28) u64 64) u92 92) u128 128),Z1678,Z1678⟩,Z2773,Z3883⟩,⟨⟨(R u107 Z556 107),(R (R Z5577 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,(R Z2021 u47 47),(R u26 Z2965 26),(R (R Z4419 u23 23) u87 87)⟩,⟨⟨(R Z985 u87 87),(R (R Z6730 u64 64) u128 128),(R Z985 u87 87),(R Z985 u87 87)⟩,(R u43 Z2224 43),(R Z3205 u128 128),(R (R Z4976 u23 23) u87 87)⟩,⟨⟨(R (R Z1251 u72 72) u87 87),(R (R Z7033 u64 64) u128 128),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,(R u49 Z2523 49),Z3641,(R Z5148 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5180 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1410 u92 92),(R (R Z7253 u28 28) u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u113 Z2603 113),Z3712⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z5380,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u107 Z1828 107),(R (R (R (R Z7753 u28 28) u64 64) u92 92) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2836 u87 87),(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5701,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u38 (R u8 Z2053 8) 38),(R u107 Z3031 107),Z4616⟩,⟨⟨(R Z1039 u92 92),(R (R Z6880 u64 64) u128 128),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u45 Z2310 45),Z3395,(R Z5058 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5223 u23 23) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 (R u93 Z1549 93) 94),(R (R Z7449 u28 28) u92 92),(R u94 (R u93 Z1549 93) 94),(R u94 (R u93 Z1549 93) 94)⟩,Z2666,Z3769⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5527 u23 23) u87 87),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1882,Z7833,Z1882,Z1882⟩,(R Z2864 u64 64),(R (R Z4200 u23 23) u87 87)⟩,⟨⟨(R u80 Z809 80),Z5779,(R u80 Z809 80),(R u80 Z809 80)⟩,(R u8 Z2069 8),(R (R Z3099 u108 108) u128 128),(R (R (R Z4907 u23 23) u78 78) u87 87)⟩,⟨⟨Z1108,Z6940,Z1108,Z1108⟩,(R u45 Z2339 45),Z3462,(R Z5083 u78 78)⟩⟩,⟨⟨⟨Z181,Z5270,Z181,Z181⟩,⟨Z1617,(R (R Z7593 u28 28) u92 92),Z1617,Z1617⟩,(R u113 Z2718 113),Z3866⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z5556 u23 23) u87 87),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,(R u38 Z1958 38),(R Z2892 u128 128),(R (R Z4376 u23 23) u87 87)⟩,⟨⟨Z906,Z5843,Z906,Z906⟩,Z2198,(R u109 Z3145 109),Z4935⟩,⟨⟨Z1201,(R (R Z6995 u28 28) u92 92),Z1201,Z1201⟩,(R u113 Z2508 113),Z3570,(R (R (R Z5111 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Z247,Z5308,Z247,Z247⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7675,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2784 u102 102),(R (R Z3918 u23 23) u87 87)⟩,⟨⟨(R Z587 u16 16),(R (R Z5581 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,Z2028,Z2983,Z4480⟩,⟨⟨Z990,(R (R Z6763 u64 64) u128 128),Z990,Z990⟩,(R u107 Z2240 107),(R (R Z3235 u47 47) u64 64),Z4996⟩,⟨⟨(R u93 Z1293 93),Z7112,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2532 49),Z3656,(R Z5154 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5160 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z1327 26),Z7159,(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u113 Z2553 113),Z3677⟩,⟨⟨(R u38 Z267 38),(R (R Z5313 u23 23) u87 87),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1778 u102 102),Z7682,(R Z1778 u102 102),(R Z1778 u102 102)⟩,Z2801,Z4084⟩,⟨⟨Z593,(R (R Z5586 u23 23) u87 87),Z593,Z593⟩,Z2038,(R Z2994 u90 90),Z4508⟩,⟨⟨Z1002,(R (R Z6819 u28 28) u92 92),Z1002,Z1002⟩,(R u43 Z2246 43),(R (R Z3260 u111 111) u128 128),Z5018⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5186 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u94 (R u93 Z1495 93) 94),(R (R Z7401 u28 28) u92 92),(R u94 (R u93 Z1495 93) 94),(R u94 (R u93 Z1495 93) 94)⟩,(R u113 Z2616 113),Z3733⟩,⟨⟨(R u8 Z354 8),Z5407,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1849,(R (R Z7761 u28 28) u92 92),Z1849,Z1849⟩,Z2841,(R Z4154 u78 78)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5757,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,(R u8 Z2058 8),(R u107 Z3042 107),Z4692⟩,⟨⟨(R Z1067 u29 29),Z6895,(R Z1067 u29 29),(R Z1067 u29 29)⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3434,(R Z5066 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5231 u23 23) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1578,(R (R Z7485 u64 64) u128 128),Z1578,Z1578⟩,Z2673,Z3829⟩,⟨⟨(R u65 Z440 65),(R (R Z5542 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1889 u108 108),(R (R Z7841 u64 64) u128 128),(R Z1889 u108 108),(R Z1889 u108 108)⟩,Z2872,Z4246⟩,⟨⟨(R u80 (R (R Z825 u72 72) u78 78) 80),Z5788,(R u80 (R (R Z825 u72 72) u78 78) 80),(R u80 (R (R Z825 u72 72) u78 78) 80)⟩,(R Z2096 u102 102),Z3105,(R Z4915 u78 78)⟩,⟨⟨Z1127,Z6965,Z1127,Z1127⟩,Z2435,Z3488,(R Z5093 u78 78)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5276,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z7629 u64 64) u128 128),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,Z2734,Z3876⟩,⟨⟨(R u43 Z522 43),(R (R Z5570 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u38 Z1966 38),(R Z2942 u105 105),(R (R Z4400 u23 23) u87 87)⟩,⟨⟨(R Z933 u90 90),Z5871,(R Z933 u90 90),(R Z933 u90 90)⟩,(R (R Z2204 u105 105) u108 108),(R (R Z3180 u30 30) u64 64),(R (R Z4952 u23 23) u87 87)⟩,⟨⟨(R u8 Z1218 8),Z7016,(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u113 Z2513 113),Z3614,(R Z5129 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5164 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1383 u28 28),(R (R Z7192 u28 28) u92 92),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2557 113),Z3683⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (R Z5336 u23 23) u87 87),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R Z1782 u102 102),(R (R Z7692 u28 28) u92 92),(R Z1782 u102 102),(R Z1782 u102 102)⟩,Z2816,Z4108⟩,⟨⟨Z618,Z5678,Z618,Z618⟩,(R Z2046 u111 111),(R Z2998 u90 90),Z4572⟩,⟨⟨Z1025,(R (R Z6843 u28 28) u92 92),Z1025,Z1025⟩,(R u43 Z2250 43),Z3322,Z5039⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5190 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u94 (R u93 Z1499 93) 94),Z7419,(R u94 (R u93 Z1499 93) 94),(R u94 (R u93 Z1499 93) 94)⟩,Z2648,Z3760⟩,⟨⟨(R u8 Z360 8),(R (R Z5425 u23 23) u87 87),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1862,(R (R (R (R Z7768 u28 28) u64 64) u92 92) u128 128),Z1862,Z1862⟩,Z2847,(R Z4172 u78 78)⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5769,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,(R u38 (R u8 Z2062 8) 38),Z3052,Z4716⟩,⟨⟨Z1096,(R (R Z6907 u28 28) u92 92),Z1096,Z1096⟩,(R u45 Z2332 45),Z3451,(R Z5071 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5248,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1598 u23 23) u29 29),(R (R (R (R Z7530 u28 28) u64 64) u92 92) u128 128),(R (R Z1598 u23 23) u29 29),(R (R Z1598 u23 23) u29 29)⟩,Z2677,Z3858⟩,⟨⟨Z472,(R (R Z5547 u23 23) u87 87),Z472,Z472⟩,⟨(R u109 Z1931 109),(R (R Z7850 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2879,Z4280⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5801,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z2100 u72 72),(R u45 Z3117 45),(R Z4920 u78 78)⟩,⟨⟨(R u94 Z1135 94),Z6975,(R u94 Z1135 94),(R u94 Z1135 94)⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3500,(R Z5101 u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5284,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 (R u80 Z1654 80) 94),(R (R Z7647 u28 28) u92 92),(R u94 (R u80 Z1654 80) 94),(R u94 (R u80 Z1654 80) 94)⟩,Z2762,Z3880⟩,⟨⟨(R u107 Z547 107),(R (R Z5574 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,(R Z2017 u47 47),(R u26 Z2959 26),(R (R Z4414 u23 23) u87 87)⟩,⟨⟨Z971,(R (R Z6721 u28 28) u92 92),Z971,Z971⟩,(R u43 Z2214 43),(R u94 Z3191 94),(R (R Z4973 u23 23) u87 87)⟩,⟨⟨Z1240,(R (R Z7026 u64 64) u128 128),Z1240,Z1240⟩,(R u113 Z2518 113),Z3618,(R Z5135 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5176 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1407 u92 92),(R (R Z7238 u28 28) u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u49 Z2579 49),Z3707⟩,⟨⟨(R u8 Z309 8),Z5354,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u107 Z1818 107),(R (R Z7722 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2830,(R Z4124 u78 78)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5692,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u38 Z2050 38),(R u43 Z3009 43),Z4588⟩,⟨⟨Z1034,(R (R Z6868 u64 64) u128 128),Z1034,Z1034⟩,(R u45 Z2300 45),Z3392,Z5046⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5196,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1507 93),(R (R Z7434 u28 28) u92 92),(R u93 Z1507 93),(R u93 Z1507 93)⟩,Z2661,Z3764⟩,⟨⟨(R u8 Z369 8),(R (R Z5522 u23 23) u87 87),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1873,(R (R Z7829 u64 64) u128 128),Z1873,Z1873⟩,Z2856,(R Z4184 u78 78)⟩,⟨⟨(R u80 Z756 80),Z5776,(R u80 Z756 80),(R u80 Z756 80)⟩,Z2066,(R (R Z3077 u28 28) u64 64),(R Z4904 u78 78)⟩,⟨⟨Z1102,Z6933,Z1102,Z1102⟩,(R u45 Z2336 45),Z3456,(R Z5078 u78 78)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5256,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u93 Z1610 93),Z7574,(R u93 Z1610 93),(R u93 Z1610 93)⟩,(R u113 Z2708 113),Z3862⟩,⟨⟨Z500,(R (R Z5553 u23 23) u87 87),Z500,Z500⟩,(R u38 Z1953 38),(R Z2888 u128 128),Z4352⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5813,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z2177 u41 41),(R u109 Z3139 109),Z4930⟩,⟨⟨Z1140,Z6986,Z1140,Z1140⟩,(R u49 Z2505 49),Z3521,(R (R (R Z5108 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5301,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7672 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2775,Z3884⟩,⟨⟨(R u107 Z557 107),(R (R Z5578 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,(R Z2022 u47 47),Z2973,(R (R Z4420 u23 23) u87 87)⟩,⟨⟨Z986,Z6736,Z986,Z986⟩,(R (R u43 (R Z2225 u41 41) 43) u47 47),Z3211,(R (R Z4977 u23 23) u87 87)⟩,⟨⟨(R (R Z1252 u72 72) u87 87),(R (R Z7035 u64 64) u128 128),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,(R u49 Z2525 49),Z3652,(R Z5150 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5181 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1411 u92 92),(R (R Z7255 u28 28) u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u113 Z2604 113),Z3713⟩,⟨⟨(R Z348 u72 72),Z5384,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u107 Z1830 107),(R (R Z7754 u28 28) u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R Z2837 u87 87),(R Z4142 u78 78)⟩,⟨⟨(R Z693 u16 16),Z5707,(R Z693 u16 16),(R Z693 u16 16)⟩,Z2054,(R u107 Z3033 107),Z4620⟩,⟨⟨(R Z1040 u92 92),Z6886,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u45 Z2311 45),Z3397,(R (R (R Z5059 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Z87,(R (R Z5225 u23 23) u87 87),Z87,Z87⟩,⟨(R u94 (R u93 Z1554 93) 94),(R (R Z7451 u28 28) u92 92),(R u94 (R u93 Z1554 93) 94),(R u94 (R u93 Z1554 93) 94)⟩,Z2667,Z3774⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z5528 u23 23) u87 87),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R Z1884 u108 108),Z7834,(R Z1884 u108 108),(R Z1884 u108 108)⟩,(R Z2865 u64 64),Z4216⟩,⟨⟨(R u80 Z810 80),Z5783,(R u80 Z810 80),(R u80 Z810 80)⟩,Z2080,(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z4909 u78 78)⟩,⟨⟨Z1111,Z6942,Z1111,Z1111⟩,(R u109 Z2356 109),Z3463,(R Z5084 u78 78)⟩⟩,⟨⟨⟨Z187,Z5271,Z187,Z187⟩,⟨(R Z1623 u87 87),(R (R (R (R Z7596 u28 28) u64 64) u92 92) u128 128),(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u113 Z2719 113),Z3868⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5557 u23 23) u87 87),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,(R u38 Z1959 38),Z2893,(R (R Z4382 u23 23) u87 87)⟩,⟨⟨Z922,Z5849,Z922,Z922⟩,Z2200,(R u109 (R u93 Z3147 93) 109),Z4936⟩,⟨⟨(R u8 Z1213 8),(R (R Z6996 u28 28) u92 92),(R u8 Z1213 8),(R u8 Z1213 8)⟩,(R u113 Z2509 113),Z3572,(R (R (R Z5112 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u38 (R u8 Z251 8) 38),Z5309,(R u38 (R u8 Z251 8) 38),(R u38 (R u8 Z251 8) 38)⟩,⟨Z1731,(R (R Z7677 u64 64) u128 128),Z1731,Z1731⟩,(R Z2785 u102 102),(R Z4052 u78 78)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5582 u23 23) u87 87),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,Z2029,Z2984,Z4492⟩,⟨⟨Z992,Z6789,Z992,Z992⟩,(R (R (R u107 (R Z2241 u105 105) 107) u108 108) u111 111),(R (R Z3236 u47 47) u64 64),Z4997⟩,⟨⟨(R Z1304 u90 90),(R (R Z7117 u64 64) u128 128),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u113 Z2549 113),Z3660,(R Z5155 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5161 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),Z7160,(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,(R u113 Z2554 113),Z3679⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5328 u23 23) u87 87),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1779 u102 102),(R (R Z7684 u64 64) u128 128),(R Z1779 u102 102),(R Z1779 u102 102)⟩,Z2804,Z4088⟩,⟨⟨(R u80 Z596 80),Z5663,(R u80 Z596 80),(R u80 Z596 80)⟩,Z2041,(R Z2995 u90 90),Z4512⟩,⟨⟨Z1005,Z6825,Z1005,Z1005⟩,(R u43 Z2247 43),(R (R Z3261 u111 111) u128 128),Z5023⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5187 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 (R u93 Z1496 93) 94),Z7411,(R u94 (R u93 Z1496 93) 94),(R u94 (R u93 Z1496 93) 94)⟩,(R u113 Z2617 113),Z3735⟩,⟨⟨(R u8 Z356 8),Z5414,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1853,(R (R (R (R Z7762 u28 28) u64 64) u92 92) u128 128),Z1853,Z1853⟩,Z2843,(R Z4156 u78 78)⟩,⟨⟨Z724,Z5758,Z724,Z724⟩,(R u8 Z2059 8),(R u107 Z3044 107),Z4696⟩,⟨⟨(R u93 Z1077 93),Z6897,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2329,Z3436,(R Z5067 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5232 u23 23) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1579,(R (R Z7502 u28 28) u92 92),Z1579,Z1579⟩,Z2674,Z3830⟩,⟨⟨(R Z455 u105 105),(R (R Z5544 u23 23) u87 87),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1890,(R (R Z7842 u64 64) u128 128),Z1890,Z1890⟩,Z2873,Z4248⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z5796,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,(R (R Z2097 u72 72) u102 102),(R u45 Z3108 45),(R Z4917 u78 78)⟩,⟨⟨(R u94 Z1129 94),Z6967,(R u94 Z1129 94),(R u94 Z1129 94)⟩,(R (R Z2456 u47 47) u64 64),Z3491,(R Z5095 u78 78)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5279,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7633 u28 28) u92 92),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u38 Z2748 38),Z3877⟩,⟨⟨(R u43 Z531 43),(R (R Z5571 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u38 Z1967 38),Z2946,(R (R Z4404 u23 23) u87 87)⟩,⟨⟨(R Z934 u90 90),Z6713,(R Z934 u90 90),(R Z934 u90 90)⟩,(R (R Z2205 u105 105) u108 108),(R (R Z3181 u30 30) u64 64),(R (R Z4967 u23 23) u87 87)⟩,⟨⟨Z1219,(R (R Z7021 u64 64) u128 128),Z1219,Z1219⟩,(R u113 Z2515 113),Z3615,(R Z5131 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5172 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1398,(R (R Z7228 u28 28) u92 92),Z1398,Z1398⟩,(R u113 Z2558 113),Z3684⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z5337 u23 23) u87 87),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1784,(R (R Z7693 u28 28) u92 92),Z1784,Z1784⟩,Z2818,Z4116⟩,⟨⟨(R u45 Z622 45),Z5679,(R u45 Z622 45),(R u45 Z622 45)⟩,(R Z2047 u111 111),Z2999,Z4576⟩,⟨⟨Z1027,(R (R Z6846 u28 28) u92 92),Z1027,Z1027⟩,(R u43 Z2251 43),Z3328,Z5041⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5191 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 (R u93 Z1500 93) 94),(R (R Z7424 u28 28) u92 92),(R u94 (R u93 Z1500 93) 94),(R u94 (R u93 Z1500 93) 94)⟩,Z2650,Z3761⟩,⟨⟨(R u8 Z363 8),(R (R Z5428 u23 23) u87 87),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1866,(R (R Z7807 u64 64) u128 128),Z1866,Z1866⟩,Z2850,(R Z4173 u78 78)⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z5770,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,(R u38 Z2063 38),(R Z3073 u64 64),Z4718⟩,⟨⟨Z1098,Z6910,Z1098,Z1098⟩,(R u45 Z2333 45),Z3452,(R Z5072 u78 78)⟩⟩,⟨⟨⟨Z141,Z5249,Z141,Z141⟩,⟨(R u93 Z1601 93),(R (R Z7556 u64 64) u128 128),(R u93 Z1601 93),(R u93 Z1601 93)⟩,Z2678,Z3859⟩,⟨⟨(R u26 Z475 26),(R (R Z5548 u23 23) u87 87),(R u26 Z475 26),(R u26 Z475 26)⟩,(R Z1939 u102 102),Z2882,Z4292⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5805,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R Z2101 u72 72) u102 102),(R u45 Z3119 45),(R (R Z4923 u23 23) u87 87)⟩,⟨⟨(R u94 Z1136 94),Z6976,(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3506,(R (R (R Z5103 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5295,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u80 Z1659 80),(R (R Z7648 u28 28) u92 92),(R u80 Z1659 80),(R u80 Z1659 80)⟩,Z2764,Z3881⟩,⟨⟨(R u107 Z548 107),(R (R Z5575 u23 23) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,(R Z2018 u47 47),(R u26 Z2961 26),(R (R Z4416 u23 23) u87 87)⟩,⟨⟨(R Z983 u87 87),Z6725,(R Z983 u87 87),(R Z983 u87 87)⟩,(R u43 Z2222 43),(R u94 Z3202 94),(R (R Z4974 u23 23) u87 87)⟩,⟨⟨Z1245,Z7027,Z1245,Z1245⟩,(R u113 Z2519 113),Z3619,(R Z5136 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5177 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1408 u92 92),(R (R Z7250 u28 28) u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u49 Z2588 49),Z3708⟩,⟨⟨Z341,Z5362,Z341,Z341⟩,⟨(R u107 Z1819 107),(R (R Z7726 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2834,(R Z4132 u78 78)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5697,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u38 Z2051 38),(R u43 Z3018 43),Z4600⟩,⟨⟨(R Z1036 u92 92),(R (R Z6873 u64 64) u128 128),(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u45 Z2301 45),Z3393,Z5054⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5202,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1518 93),(R (R Z7447 u28 28) u92 92),(R u93 Z1518 93),(R u93 Z1518 93)⟩,Z2663,Z3765⟩,⟨⟨(R u8 Z372 8),(R (R Z5525 u23 23) u87 87),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1875,(R (R Z7831 u64 64) u128 128),Z1875,Z1875⟩,Z2859,(R Z4188 u78 78)⟩,⟨⟨(R u80 Z758 80),Z5777,(R u80 Z758 80),(R u80 Z758 80)⟩,(R u8 Z2067 8),(R (R Z3078 u28 28) u64 64),(R Z4905 u78 78)⟩,⟨⟨Z1105,Z6934,Z1105,Z1105⟩,(R u45 (R u38 Z2337 38) 45),Z3458,(R Z5079 u78 78)⟩⟩,⟨⟨⟨Z161,Z5257,Z161,Z161⟩,⟨(R u93 Z1611 93),(R (R Z7577 u64 64) u128 128),(R u93 Z1611 93),(R u93 Z1611 93)⟩,(R u113 Z2712 113),Z3863⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z5554 u23 23) u87 87),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,(R u38 Z1955 38),Z2889,(R (R Z4373 u23 23) u87 87)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5816,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z2178 u41 41),(R u109 (R u93 Z3141 93) 109),Z4933⟩,⟨⟨(R u94 Z1141 94),(R (R Z6991 u64 64) u128 128),(R u94 Z1141 94),(R u94 Z1141 94)⟩,(R u113 Z2506 113),Z3525,(R (R (R Z5109 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5302,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7673,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2781 u102 102),Z3885⟩,⟨⟨Z565,(R (R Z5579 u23 23) u87 87),Z565,Z565⟩,Z2025,Z2975,Z4476⟩,⟨⟨(R Z988 u87 87),(R (R Z6747 u64 64) u128 128),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u107 Z2238 107),(R (R Z3232 u47 47) u64 64),(R (R Z4978 u23 23) u87 87)⟩,⟨⟨Z1254,(R (R Z7036 u64 64) u128 128),Z1254,Z1254⟩,(R u49 Z2526 49),Z3653,(R Z5151 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5182 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1412,(R (R (R (R Z7256 u28 28) u64 64) u92 92) u128 128),Z1412,Z1412⟩,(R u113 Z2605 113),Z3715⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5389,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1833,(R (R Z7757 u28 28) u92 92),Z1833,Z1833⟩,(R Z2838 u87 87),(R Z4144 u78 78)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5754,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z2055,(R u107 Z3035 107),Z4676⟩,⟨⟨(R Z1041 u92 92),Z6888,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R (R u45 (R Z2312 u41 41) 45) u47 47),Z3399,(R Z5061 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5226 u23 23) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 Z1560 94),(R (R (R (R Z7452 u28 28) u64 64) u92 92) u128 128),(R u94 Z1560 94),(R u94 Z1560 94)⟩,Z2669,Z3794⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z5529 u23 23) u87 87),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1885 u108 108),(R (R Z7836 u64 64) u128 128),(R Z1885 u108 108),(R Z1885 u108 108)⟩,(R Z2866 u64 64),Z4220⟩,⟨⟨(R u80 Z813 80),Z5784,(R u80 Z813 80),(R u80 Z813 80)⟩,Z2081,(R (R Z3102 u92 92) u108 108),(R Z4911 u78 78)⟩,⟨⟨Z1114,(R (R Z6945 u64 64) u128 128),Z1114,Z1114⟩,(R u109 Z2358 109),Z3464,(R Z5086 u78 78)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5273,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1625,(R (R Z7617 u64 64) u128 128),Z1625,Z1625⟩,(R u113 Z2720 113),Z3873⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z5558 u23 23) u87 87),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,(R u38 Z1962 38),(R u113 Z2921 113),(R (R Z4384 u23 23) u87 87)⟩,⟨⟨(R Z930 u90 90),Z5851,(R Z930 u90 90),(R Z930 u90 90)⟩,Z2201,(R u109 (R u93 Z3150 93) 109),Z4946⟩,⟨⟨(R u8 Z1215 8),(R (R Z6997 u28 28) u92 92),(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R u113 Z2510 113),Z3575,(R (R (R Z5113 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u8 Z261 8),Z5310,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u38 Z1742 38),Z7678,(R u38 Z1742 38),(R u38 Z1742 38)⟩,(R Z2786 u102 102),Z4054⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5583 u23 23) u87 87),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,Z2032,Z2986,Z4494⟩,⟨⟨Z993,(R (R Z6792 u64 64) u128 128),Z993,Z993⟩,(R u43 Z2243 43),(R Z3237 u47 47),Z5001⟩,⟨⟨(R u26 Z1315 26),(R (R (R (R Z7136 u28 28) u64 64) u92 92) u128 128),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u113 Z2550 113),Z3671,(R Z5156 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5162 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R Z7162 u64 64) u128 128),(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R u26 Z1333 26) u28 28) u30 30)⟩,(R u113 Z2555 113),Z3680⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z5330 u23 23) u87 87),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R Z1780 u102 102),(R (R Z7686 u64 64) u128 128),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R Z2810 u23 23),Z4100⟩,⟨⟨(R u80 Z602 80),Z5670,(R u80 Z602 80),(R u80 Z602 80)⟩,(R Z2043 u111 111),(R Z2996 u90 90),Z4556⟩,⟨⟨Z1018,(R (R Z6828 u64 64) u128 128),Z1018,Z1018⟩,(R u43 Z2248 43),(R (R Z3262 u111 111) u128 128),Z5027⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5188 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 (R u93 Z1497 93) 94),(R (R Z7413 u28 28) u92 92),(R u94 (R u93 Z1497 93) 94),(R u94 (R u93 Z1497 93) 94)⟩,Z2628,Z3758⟩,⟨⟨(R u8 Z357 8),(R (R Z5419 u23 23) u87 87),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1858,(R (R (R (R Z7765 u28 28) u64 64) u92 92) u128 128),Z1858,Z1858⟩,Z2844,(R Z4166 u78 78)⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5759,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,(R u38 Z2060 38),(R u107 Z3045 107),Z4704⟩,⟨⟨(R Z1091 u87 87),Z6898,(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u45 Z2330 45),Z3437,(R Z5069 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5233 u23 23) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1582,(R (R Z7511 u64 64) u128 128),Z1582,Z1582⟩,Z2675,Z3831⟩,⟨⟨Z459,(R (R Z5545 u23 23) u87 87),Z459,Z459⟩,⟨(R u45 (R u38 Z1892 38) 45),Z7843,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,Z2876,Z4252⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z5797,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,(R (R Z2098 u72 72) u102 102),(R u45 Z3111 45),(R Z4918 u78 78)⟩,⟨⟨(R u94 Z1130 94),(R (R Z6970 u64 64) u128 128),(R u94 Z1130 94),(R u94 Z1130 94)⟩,(R (R Z2457 u16 16) u47 47),Z3496,(R Z5098 u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5282,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z7645 u28 28) u92 92),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u38 Z2750 38),Z3878⟩,⟨⟨(R u107 Z542 107),(R (R Z5572 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,(R u38 Z1969 38),(R u26 Z2950 26),(R (R Z4408 u23 23) u87 87)⟩,⟨⟨(R Z958 u23 23),Z6716,(R Z958 u23 23),(R Z958 u23 23)⟩,(R u43 Z2212 43),(R (R Z3182 u30 30) u64 64),(R (R Z4969 u23 23) u87 87)⟩,⟨⟨(R u8 Z1220 8),Z7023,(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u113 Z2516 113),Z3616,(R Z5132 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5173 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1399,Z7231,Z1399,Z1399⟩,Z2575,Z3686⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R Z5338 u23 23) u87 87),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u43 Z1789 43),(R (R Z7695 u28 28) u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2821,Z4120⟩,⟨⟨(R u109 Z657 109),Z5687,(R u109 Z657 109),(R u109 Z657 109)⟩,(R Z2048 u111 111),(R u43 Z3005 43),Z4584⟩,⟨⟨Z1028,(R (R (R (R Z6847 u28 28) u64 64) u92 92) u128 128),Z1028,Z1028⟩,(R u43 Z2252 43),Z3337,Z5043⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5192 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 (R u93 Z1501 93) 94),Z7430,(R u94 (R u93 Z1501 93) 94),(R u94 (R u93 Z1501 93) 94)⟩,Z2651,Z3762⟩,⟨⟨(R u8 Z365 8),(R (R Z5429 u23 23) u87 87),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1867,(R (R Z7822 u64 64) u128 128),Z1867,Z1867⟩,Z2852,(R Z4175 u78 78)⟩,⟨⟨(R Z750 u47 47),Z5771,(R Z750 u47 47),(R Z750 u47 47)⟩,(R u38 (R u8 Z2064 8) 38),(R (R Z3074 u28 28) u64 64),Z4720⟩,⟨⟨Z1099,Z6915,Z1099,Z1099⟩,(R u45 (R u38 Z2334 38) 45),Z3454,(R (R (R Z5074 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5251,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u93 Z1602 93),(R (R Z7560 u64 64) u128 128),(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u49 Z2688 49),Z3860⟩,⟨⟨(R u26 Z478 26),(R (R Z5549 u23 23) u87 87),(R u26 Z478 26),(R u26 Z478 26)⟩,(R u38 Z1949 38),Z2885,Z4312⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5806,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2155,(R u109 Z3134 109),Z4927⟩,⟨⟨(R u94 Z1138 94),Z6978,(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R u80 Z2476 80),Z3517,(R (R (R Z5105 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5299,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 (R u80 Z1665 80) 94),(R (R Z7650 u28 28) u92 92),(R u94 (R u80 Z1665 80) 94),(R u94 (R u80 Z1665 80) 94)⟩,Z2771,Z3882⟩,⟨⟨(R u107 Z551 107),(R (R Z5576 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,(R Z2020 u47 47),(R u26 Z2962 26),(R (R Z4417 u23 23) u87 87)⟩,⟨⟨(R Z984 u87 87),Z6727,(R Z984 u87 87),(R Z984 u87 87)⟩,(R u43 Z2223 43),(R u94 Z3203 94),(R (R Z4975 u23 23) u87 87)⟩,⟨⟨(R (R Z1248 u72 72) u87 87),(R (R Z7030 u64 64) u128 128),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,(R u113 Z2521 113),Z3620,(R Z5137 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5179 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1409 u92 92),(R (R Z7251 u28 28) u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u113 Z2602 113),Z3710⟩,⟨⟨Z344,Z5377,Z344,Z344⟩,⟨(R u107 Z1827 107),(R (R Z7749 u28 28) u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2835 u87 87),(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5700,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u38 Z2052 38),(R u107 Z3028 107),Z4604⟩,⟨⟨(R Z1037 u92 92),(R (R Z6877 u64 64) u128 128),(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u45 Z2309 45),Z3394,Z5056⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5206,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 (R u93 Z1547 93) 94),(R (R Z7448 u28 28) u92 92),(R u94 (R u93 Z1547 93) 94),(R u94 (R u93 Z1547 93) 94)⟩,Z2665,Z3767⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z5526 u23 23) u87 87),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1879,(R (R Z7832 u64 64) u128 128),Z1879,Z1879⟩,(R Z2861 u64 64),(R (R Z4198 u23 23) u87 87)⟩,⟨⟨(R Z776 u111 111),Z5778,(R Z776 u111 111),(R Z776 u111 111)⟩,(R u8 Z2068 8),Z3080,(R Z4906 u78 78)⟩,⟨⟨Z1107,(R (R Z6936 u28 28) u92 92),Z1107,Z1107⟩,(R u45 (R u38 Z2338 38) 45),Z3460,(R Z5082 u78 78)⟩⟩,⟨⟨⟨Z175,Z5268,Z175,Z175⟩,⟨(R u93 Z1614 93),(R (R Z7592 u28 28) u92 92),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u113 Z2713 113),Z3864⟩,⟨⟨(R Z507 u78 78),(R (R Z5555 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u38 Z1956 38),(R Z2891 u128 128),(R (R Z4375 u23 23) u87 87)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5842,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z2180 u41 41),(R u109 Z3143 109),Z4934⟩,⟨⟨Z1144,(R (R Z6994 u28 28) u92 92),Z1144,Z1144⟩,(R u113 Z2507 113),Z3566,(R (R (R Z5110 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5306,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7674,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2783 u102 102),Z3886⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5580 u23 23) u87 87),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z2026,Z2978,Z4478⟩,⟨⟨Z989,(R (R Z6754 u28 28) u92 92),Z989,Z989⟩,(R u107 Z2239 107),(R (R Z3234 u47 47) u64 64),Z4993⟩,⟨⟨(R u93 Z1292 93),(R (R Z7043 u28 28) u92 92),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2529 49),Z3654,(R Z5153 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5184 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u94 (R u93 Z1493 93) 94),(R (R Z7291 u64 64) u128 128),(R u94 (R u93 Z1493 93) 94),(R u94 (R u93 Z1493 93) 94)⟩,(R u113 Z2613 113),Z3716⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z5397,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1837,(R (R (R (R Z7758 u28 28) u64 64) u92 92) u128 128),Z1837,Z1837⟩,(R Z2839 u87 87),(R Z4150 u78 78)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5755,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u8 Z2056 8),(R u107 Z3037 107),Z4680⟩,⟨⟨(R (R Z1063 u23 23) u29 29),Z6889,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,(R u109 Z2315 109),Z3432,(R Z5063 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5229 u23 23) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),Z7475,(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,Z2671,Z3800⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z5530 u23 23) u87 87),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R Z1887 u108 108),Z7837,(R Z1887 u108 108),(R Z1887 u108 108)⟩,Z2867,Z4232⟩,⟨⟨(R u80 Z822 80),Z5786,(R u80 Z822 80),(R u80 Z822 80)⟩,Z2083,(R (R (R Z3103 u92 92) u108 108) u128 128),(R Z4912 u78 78)⟩,⟨⟨(R u94 Z1123 94),Z6959,(R u94 Z1123 94),(R u94 Z1123 94)⟩,(R u109 Z2361 109),Z3465,(R Z5087 u78 78)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5274,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z7619,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,(R u113 Z2726 113),Z3874⟩,⟨⟨Z512,(R (R Z5566 u23 23) u87 87),Z512,Z512⟩,(R u38 Z1964 38),(R u113 Z2924 113),(R (R Z4388 u23 23) u87 87)⟩,⟨⟨(R Z931 u90 90),Z5859,(R Z931 u90 90),(R Z931 u90 90)⟩,(R (R Z2202 u105 105) u108 108),(R u109 (R u93 Z3151 93) 109),Z4950⟩,⟨⟨Z1216,(R (R Z6999 u28 28) u92 92),Z1216,Z1216⟩,(R u113 Z2511 113),Z3609,(R (R (R Z5114 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u38 (R u8 Z262 8) 38),Z5311,(R u38 (R u8 Z262 8) 38),(R u38 (R u8 Z262 8) 38)⟩,⟨Z1755,Z7679,Z1755,Z1755⟩,Z2787,(R (R Z4068 u23 23) u87 87)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5584 u23 23) u87 87),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,Z2034,Z2989,Z4496⟩,⟨⟨Z996,(R (R Z6805 u64 64) u128 128),Z996,Z996⟩,(R u43 Z2244 43),Z3255,Z5012⟩,⟨⟨(R u26 Z1316 26),Z7152,(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u113 Z2551 113),Z3672,(R Z5158 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19647 ok19647)
