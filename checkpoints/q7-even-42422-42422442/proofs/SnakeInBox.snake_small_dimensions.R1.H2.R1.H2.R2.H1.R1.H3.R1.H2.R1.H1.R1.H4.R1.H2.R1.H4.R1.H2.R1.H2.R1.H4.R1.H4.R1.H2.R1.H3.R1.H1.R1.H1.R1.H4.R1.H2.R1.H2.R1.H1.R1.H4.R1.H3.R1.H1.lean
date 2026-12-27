import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s31982 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195235) (lf 90117) (lf 90117)) (node (lf 104464276209806) (lf 774702701744455704) (lf 104464276209806) (lf 104464276209806)) (node (lf 565315) (lf 105565599531066) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 13960200254) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731907719) (lf 107212987154460) (lf 9731907719) (lf 9731907719)) (node (lf 102815948431499) (lf 105563719712796) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893197963) (lf 11409186858) (lf 13893197963) (lf 13893197963)) (node (lf 909415) (lf 8707746005082144538672) (lf 909415) (lf 909415))) (node (node (lf 87420906365067) (lf 927848737702264884) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288702993) (lf 864790095105261598) (lf 3288702993) (lf 3288702993)) (node (lf 679955) (lf 6125057697579801018376) (lf 679955) (lf 679955)) (lf 14020088513050675347548)) (node (node (lf 954846693886673028) (lf 684626310076760080) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7010591510958326464662) (lf 954857687324721196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608356753915930) (lf 8781388847497343172622) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162411))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 711652312329994264) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111478853765) (lf 954873085050912840) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 6494019616045590200356) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 109964249595932) (lf 1138699) (lf 1138699)) (node (lf 3288703013) (lf 105565196288028) (lf 3288703013) (lf 3288703013)) (node (lf 130305886871693) (lf 950350791846445092) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846332147) (lf 1098982775032021054) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175854089) (lf 918841538581725238) (lf 26939175854089) (lf 26939175854089)) (node (lf 100617462112403) (lf 7379535385880762466334) (lf 100617462112403) (lf 100617462112403)) (node (lf 9003002017000365523092) (lf 81373255860236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3318163)) (node (node (lf 12282175639) (lf 900799095143366672) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 837768495059386420) (lf 1531963) (lf 1531963)) (node (lf 6510321693) (lf 6567779561946705330196) (lf 6510321693) (lf 6510321693)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 734170311808974864) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 810731504132325400) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893165191) (lf 1008922873085821012) (lf 13893165191) (lf 13893165191)) (node (lf 1925227) (lf 8707908128071660404772) (lf 1925227) (lf 1925227))) (node (node (lf 42333143932939) (lf 837759151492251678) (lf 42333143932939) (lf 42333143932939)) (node (lf 130304007577765) (lf 918836583665713180) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920488879339946054) (lf 127557510299752) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 134705544077493) (lf 1099008065410072684) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 936828446616682632) (lf 954865386523361338) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987412501) (lf 954849990743326750) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023623) (lf 7231862344203410636812) (lf 2023623) (lf 2023623)) (lf 3375377)) (node (node (lf 828746454143238280) (lf 7822194185559232315408) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3959857181) (lf 8265096207105371308084) (lf 3959857181) (lf 3959857181)) (node (lf 1585320401457348696) (lf 12349374500) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375437))) (node (node (node (lf 10134560903) (lf 107212048400400) (lf 10134560903) (lf 10134560903)) (node (lf 15637717129) (lf 900825488791502872) (lf 15637717129) (lf 15637717129)) (node (lf 7969930299079227113608) (lf 950350790370050062) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792478797) (lf 855785095679164458) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552868493) (lf 918841537910636588) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259855) (lf 954876376337989660) (lf 4228259855) (lf 4228259855)) (node (lf 114912858317001) (lf 76974940848136) (lf 114912858317001) (lf 114912858317001)) (lf 206716105818200)) (node (node (lf 46730922074131) (lf 116561320345684) (lf 46730922074131) (lf 46730922074131)) (node (lf 1098979476296319140) (lf 7379535393577343860780) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14564368585) (lf 1044949472155336716) (lf 14564368585) (lf 14564368585)) (lf 3375389)) (node (node (lf 12550627475) (lf 7379535378184181071888) (lf 12550627475) (lf 12550627475)) (node (lf 4228309023) (lf 7822320307239519846454) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 12349472816) (lf 1892515) (lf 1892515)) (lf 3359063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 105563317043224) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 8265042167208377647162) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 134153170223166) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490004103) (lf 98966985670684) (lf 13490004103) (lf 13490004103)) (node (lf 1053944578930204834) (lf 810742494416699420) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 59928551710789) (lf 1507411) (lf 59928551710789) (lf 59928551710789)) (node (lf 131407344877774) (lf 1098992670099800112) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 113810124972175) (lf 1008905279020367907) (lf 113810124972175) (lf 113810124972175)) (node (lf 12953460909) (lf 7822230222052832739358) (lf 12953460909) (lf 12953460909)) (node (lf 1728659) (lf 6494019600652427411464) (lf 1728659) (lf 1728659)) (lf 2023663)) (node (node (lf 954862087250813060) (lf 6715299469142098378768) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076653868811560468630) (lf 7379517383576880857140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 1098979473678565390) (lf 1810587) (lf 1810587)) (lf 3162419))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 12148056197) (lf 864785696656031768) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172896167502018) (lf 112163071950924) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 8707655926492527198244) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 116559171977244) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416781) (lf 1008905279020367900) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323533) (lf 1062965521542905892) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224480056519836713138) (lf 1099005864776204392) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1225005488064806924) (lf 954870335600754742) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 102816619585683) (lf 837756400431480862) (lf 102816619585683) (lf 102816619585683)) (node (lf 680007) (lf 96766418878476) (lf 680007) (lf 680007)) (lf 3547567)) (node (node (lf 12282224791) (lf 6346391609265000529936) (lf 12282224791) (lf 12282224791)) (node (lf 3959840811) (lf 954868686199095348) (lf 3959840811) (lf 3959840811)) (node (lf 8389369933) (lf 9002749779680795328532) (lf 8389369933) (lf 8389369933)) (lf 3260741))) (node (node (node (lf 11074117765) (lf 810737552788455440) (lf 11074117765) (lf 11074117765)) (node (lf 15637733541) (lf 7527091320773662916632) (lf 15637733541) (lf 15637733541)) (node (lf 57729259986953) (lf 950340894631034892) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 7010555472807673069606) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143965709) (lf 900827138461597726) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062946280693907620) (lf 102262903357468) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644899552838074382) (lf 1062965523690389572) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1103514964915290292)) (node (node (lf 936845489248239752) (lf 102265521143866) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64324987297813) (lf 864790096044785708) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 6494019602851450667020) (lf 1777753) (lf 1777753)) (lf 3490065)) (node (node (lf 972878684850667656) (lf 864790094165737488) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8389091357) (lf 7379535399074901999670) (lf 8389091357) (lf 8389091357)) (node (lf 15101305041) (lf 130852890460196) (lf 15101305041) (lf 15101305041)) (lf 3359055))) (node (node (node (lf 11208351879) (lf 810737553325326360) (lf 11208351879) (lf 11208351879)) (node (lf 15637880969) (lf 105563317829656) (lf 15637880969) (lf 15637880969)) (node (lf 8560262142083443753096) (lf 1098994317085540366) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792233005) (lf 1044949474168602666) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046280383705464964) (lf 94566322036780) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 2886000655) (lf 123153624596508) (lf 2886000655) (lf 2886000655)) (node (lf 114912858284177) (lf 6051171642093026263048) (lf 114912858284177) (lf 114912858284177)) (lf 2056315)) (node (node (lf 46732801155093) (lf 927851487487967304) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 8264979109117012951084) (lf 1499191) (lf 1499191)) (node (lf 14564270233) (lf 9002677718788222386190) (lf 14564270233) (lf 14564270233)) (lf 3359007)) (node (node (lf 1946378253) (lf 8264979093723850162192) (lf 1946378253) (lf 1946378253)) (node (lf 106115691372703) (lf 918834387863830582) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990851) (lf 127555160834096) (lf 1990851) (lf 1990851)) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 1008889885857382424) (lf 1368227) (lf 1368227)) (node (lf 97926090784102505085681668) (lf 918836586887086138) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 15839395948) (lf 16443547813) (lf 16443547813))) (node (node (lf 10268778629) (lf 107214597963804) (lf 10268778629) (lf 10268778629)) (node (lf 26941055131685) (lf 900814488306286620) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249052438445024641036) (lf 12751462462) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7315726385) (lf 9003074054247129382960) (lf 7315726385) (lf 7315726385))) (node (node (lf 7600770206283894702214) (lf 98964368424995) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105564995944592) (lf 864791194616905758) (lf 105564995944592) (lf 105564995944592)) (node (lf 102762089264516544363790356) (lf 8707655911099364409352) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1835200)) (node (node (lf 1677910023) (lf 8264825971336519286800) (lf 1677910023) (lf 1677910023)) (node (lf 12953526455) (lf 8264961099116549947444) (lf 12953526455) (lf 12953526455)) (node (lf 2056395) (lf 1098992667818098702) (lf 2056395) (lf 2056395)) (lf 3326259))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 6715425574329711493144) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 116561118462036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 855785095276511268) (lf 1908841) (lf 1908841))) (node (node (lf 10403045515) (lf 123151745310748) (lf 10403045515) (lf 10403045515)) (node (lf 7315234829) (lf 900819985864507420) (lf 7315234829) (lf 7315234829)) (node (lf 130306960629901) (lf 1062965521677123622) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389566565) (lf 1098992671039324222) (lf 8389566565) (lf 8389566565))) (node (node (lf 97316511015053) (lf 107214598537270) (lf 97316511015053) (lf 97316511015053)) (node (lf 8929061901273753084066) (lf 954868684722700318) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 103367511432038938879508502) (lf 13959790604) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3326217)) (node (node (lf 10330573011789929414664) (lf 864777999537651728) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001528610987) (lf 8265042163909842763828) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101305037) (lf 936846588960456724) (lf 15101305037) (lf 15101305037)) (lf 3211591))) (node (node (node (lf 13221798021) (lf 878301992559493136) (lf 13221798021) (lf 13221798021)) (node (lf 12416508041) (lf 819738703387082776) (lf 12416508041) (lf 12416508041)) (node (lf 12101532535098123534344) (lf 116010825908236) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16846282987) (lf 9003056034351061729318) (lf 16846282987) (lf 16846282987))) (node (node (lf 81000834017446539126980612) (lf 89620801880094) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693858444) (lf 116561118134300) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 113813078204559) (lf 129756533751916) (lf 113813078204559) (lf 113813078204559)) (lf 974903)) (node (node (lf 82814444134824463330082835) (lf 109964250579016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 99517816152213) (lf 8264952087519248678956) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385241) (lf 7231916387398939181068) (lf 5973385241) (lf 5973385241)) (lf 3277077)) (node (node (lf 1946378251) (lf 8264952072126085890064) (lf 1946378251) (lf 1946378251)) (node (lf 8388976669) (lf 8264979114614571089974) (lf 8388976669) (lf 8388976669)) (node (lf 1892581) (lf 13960003622) (lf 1892581) (lf 1892581)) (lf 3490127))) (node (node (node (lf 1122313) (lf 878304192119652376) (lf 1122313) (lf 1122313)) (node (lf 1044936279761125512) (lf 927825094444171288) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5167996939) (lf 950356288330924052) (lf 5167996939) (lf 5167996939)) (node (lf 130307833233612) (lf 936846590839504944) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1171471) (lf 819754092724666420) (lf 1171471) (lf 1171471)) (node (lf 7449436175) (lf 864785697058684958) (lf 7449436175) (lf 7449436175)) (node (lf 123709085556881) (lf 8781289765007005958152) (lf 123709085556881) (lf 123709085556881)) (lf 8255266875)) (node (node (lf 99516071190675) (lf 954876383787122766) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437512784544503480342) (lf 927847087897952300) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 761883) (lf 13959806990) (lf 761883) (lf 761883)) (lf 3490079)) (node (node (lf 10551960965571011592206) (lf 927847086018904080) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819325111) (lf 8265096208204882935862) (lf 12819325111) (lf 12819325111)) (node (lf 7852597349) (lf 12349489202) (lf 7852597349) (lf 7852597349)) (lf 3375457)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 10773132750418740527108) (lf 6715326495137909162008) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747322053) (lf 954865383906115642) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274567) (lf 130857453863016) (lf 7047274567) (lf 7047274567))) (node (node (lf 110511187435657) (lf 12885188636) (lf 110511187435657) (lf 110511187435657)) (node (lf 3020251173) (lf 1008900880973791260) (lf 3020251173) (lf 3020251173)) (node (lf 12249124504285601103884) (lf 15838576723) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 202317388120112) (lf 8707718984583891894322) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 927828394254614662) (lf 837769597188259894) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 92484965266054652776169490) (lf 7822239229252087496734) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9003002018649834406084) (lf 78074720927756) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3252619)) (node (node (lf 3691241495) (lf 810727101253779472) (lf 3691241495) (lf 3691241495)) (node (lf 106115288703129) (lf 7527109350565335220276) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810525) (lf 12349243412) (lf 1810525) (lf 1810525)) (lf 3178813))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 7527082313574408159256) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893181639) (lf 8265096220299510841420) (lf 13893181639) (lf 13893181639)) (node (lf 860233) (lf 7231979450987862016036) (lf 860233) (lf 860233))) (node (node (lf 13624500363) (lf 810734798842003486) (lf 13624500363) (lf 13624500363)) (node (lf 95119232770189) (lf 1008906378532012060) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 1062965522348212272) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852433461) (lf 1062977069367787624) (lf 7852433461) (lf 7852433461))) (node (node (lf 97316510998665) (lf 900822184887869498) (lf 97316510998665) (lf 97316510998665)) (node (lf 1482805) (lf 918821193724297246) (lf 1482805) (lf 1482805)) (node (lf 1777815) (lf 134149814779916) (lf 1777815) (lf 1777815)) (lf 3244301)) (node (node (lf 1261056275853246472) (lf 6641602564839673528336) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1126004372998013082) (lf 918833288352202804) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 778319) (lf 1098992668220751892) (lf 778319) (lf 778319)) (lf 3408201))) (node (node (node (lf 4764803079) (lf 900827137522073616) (lf 4764803079) (lf 4764803079)) (node (lf 11879620745) (lf 7600896311467144855576) (lf 11879620745) (lf 11879620745)) (node (lf 114912455598217) (lf 1098994316951322636) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772246187) (lf 8707655929791062081578) (lf 15772246187) (lf 15772246187))) (node (node (lf 112709673787531) (lf 837764092583575587) (lf 112709673787531) (lf 112709673787531)) (node (lf 7449485355) (lf 1008916274136809500) (lf 7449485355) (lf 7449485355)) (node (lf 936862535504150670) (lf 1071984268823871592) (lf 936862535504150670) (lf 936862535504150670)) (lf 2023607)) (node (node (lf 12013756563) (lf 113262785462350) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025317) (lf 7822239236948668891180) (lf 134702591025317) (lf 134702591025317)) (node (lf 729161) (lf 1044936278015803404) (lf 729161) (lf 729161)) (lf 3424537)) (node (node (lf 3959676955) (lf 7379517363785671557136) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 927847088569040950) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 104465013653546) (lf 1876131) (lf 1876131)) (lf 3424597))) (node (node (node (lf 40133852274697) (lf 927848735823216664) (lf 40133852274697) (lf 40133852274697)) (node (lf 3959791659) (lf 774706000279355420) (lf 3959791659) (lf 3959791659)) (node (lf 13893214411) (lf 1071972719723921428) (lf 13893214411) (lf 13893214411)) (node (lf 1067481769849749676) (lf 1098979475960266800) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2080497675) (lf 878304193998700596) (lf 2080497675) (lf 2080497675)) (node (lf 7449600015) (lf 8264916051025648255006) (lf 7449600015) (lf 7449600015)) (node (lf 1008921229322190992) (lf 104462731952136) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16846315707)) (node (node (lf 117108257235077) (lf 1008922877850550356) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957911) (lf 900814491796176940) (lf 101717107957911) (lf 101717107957911)) (node (lf 679963) (lf 134149948997646) (lf 679963) (lf 679963)) (lf 3260709)) (node (node (lf 86441664369572064459407374) (lf 8265096187314162008080) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575609) (lf 918839889582719034) (lf 12953575609) (lf 12953575609)) (node (lf 7315693605) (lf 1704120) (lf 7315693605) (lf 7315693605)) (lf 3490145))))) (node (node (node (node (node (lf 90119) (lf 3228003) (lf 90119) (lf 90119)) (node (lf 104464276177038) (lf 810731499300290584) (lf 104464276177038) (lf 104464276177038)) (node (lf 581699) (lf 7527172404258653405242) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 127556100358206) (lf 16443580645) (lf 16443580645))) (node (node (lf 110510650499207) (lf 94568939094044) (lf 110510650499207) (lf 110510650499207)) (node (lf 129205167038635) (lf 954849988058529820) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772246155) (lf 14161362986) (lf 15772246155) (lf 15772246155)) (node (lf 909391) (lf 1044949474571255856) (lf 909391) (lf 909391))) (node (node (lf 113809185431691) (lf 954862082686615587) (lf 113809185431691) (lf 113809185431691)) (node (lf 401453) (lf 7379508364282998194206) (lf 401453) (lf 401453)) (node (lf 1745107) (lf 7010501413119470108680) (lf 1745107) (lf 1745107)) (lf 2056439)) (node (node (lf 954862087250813074) (lf 5829855753602429288464) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9076653869361651925158) (lf 1008900882853265452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 7010555459613533536270) (lf 1810643) (lf 1810643)) (lf 3244331))) (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 6641602569237720039448) (lf 12148121765) (lf 12148121765)) (node (lf 125908377247941) (lf 109964048695368) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 828755800930730020) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 112163272884252) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 900818886352863260) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 116010826104868) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443662515) (lf 1044942878038360132) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175837705) (lf 927848737836482614) (lf 26939175837705) (lf 26939175837705)) (node (lf 133602945179827) (lf 7527109338470707314718) (lf 133602945179827) (lf 133602945179827)) (node (lf 729159) (lf 6493920523659648335884) (lf 729159) (lf 729159)) (lf 3326211)) (node (node (lf 10671546515) (lf 954842291477118992) (lf 10671546515) (lf 10671546515)) (node (lf 4228341811) (lf 900825490670551092) (lf 4228341811) (lf 4228341811)) (node (lf 6241820749) (lf 828752501322055700) (lf 6241820749) (lf 6241820749)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 878285499884830736) (lf 11074084997) (lf 11074084997)) (node (lf 11879637157) (lf 6863008534118911098904) (lf 11879637157) (lf 11879637157)) (node (lf 8486430125394151096454) (lf 950356287525617672) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 9003056033251550101540) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217674763) (lf 878304192522305566) (lf 42334217674763) (lf 42334217674763)) (node (lf 130304007577741) (lf 927843783054671900) (lf 130304007577741) (lf 130304007577741)) (node (lf 12322848423038629232654) (lf 129756533555308) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 134706416615636) (lf 9003083092232709718120) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 7674638247921714299016) (lf 954870335869190202) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3557072917) (lf 1008893186271871006) (lf 3557072917) (lf 3557072917)) (node (lf 1630359) (lf 8560027917512914272268) (lf 1630359) (lf 1630359)) (lf 3408145)) (node (node (lf 972861642219094152) (lf 774698309066784784) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389091381) (lf 954862085371232308) (lf 8389091381) (lf 8389091381)) (node (lf 1585320401457348696) (lf 104464611000356) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391821))) (node (node (node (lf 11208302727) (lf 107212584484888) (lf 11208302727) (lf 11208302727)) (node (lf 12416589961) (lf 918839887301017624) (lf 12416589961) (lf 12416589961)) (node (lf 8560226109437932765320) (lf 950356287928270862) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8389501005) (lf 936853187506716714) (lf 8389501005) (lf 8389501005))) (node (node (lf 112711552835717) (lf 954870334929666092) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600049) (lf 113258019799068) (lf 7449600049) (lf 7449600049)) (node (lf 123709085573325) (lf 7231754255613330292744) (lf 123709085573325) (lf 123709085573325)) (lf 1693418338862825560)) (node (node (lf 15944596496389) (lf 123158390112352) (lf 15944596496389) (lf 15944596496389)) (node (lf 1098979476296319124) (lf 7527109346167288709164) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14564368537) (lf 1062963870664851468) (lf 14564368537) (lf 14564368537)) (lf 3391773)) (node (node (lf 12550627467) (lf 7527109330774125920272) (lf 12550627467) (lf 12550627467)) (node (lf 106115691405495) (lf 900819989354315830) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990891) (lf 104465416306736) (lf 1990891) (lf 1990891)) (lf 3408215)))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 900803493189877784) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 900822188377571386) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 13960249412) (lf 15906676933) (lf 15906676933))) (node (node (lf 84122371432581) (lf 98960543219740) (lf 84122371432581) (lf 84122371432581)) (node (lf 1053936882281627786) (lf 819749693805658140) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 42336231399437) (lf 1728696) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976937) (lf 8707908134668730171440) (lf 7449976937) (lf 7449976937))) (node (node (lf 113810124955787) (lf 1008905283517022260) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879686289) (lf 8264952079822667284510) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 7010528434717234380808) (lf 1744981) (lf 1744981)) (lf 1958079)) (node (node (lf 1237015) (lf 6862873421732043227152) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 7527091336166825705524) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 8781532962685419290638) (lf 1728715) (lf 1728715)) (lf 3227955))) (node (node (node (lf 872488965) (lf 3473785) (lf 872488965) (lf 872488965)) (node (lf 15369412773) (lf 7822194189957278826520) (lf 15369412773) (lf 15369412773)) (node (lf 7822338331541218279556) (lf 954876383585796174) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781927) (lf 828760198977306660) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403029131) (lf 116561319460892) (lf 10403029131) (lf 10403029131)) (node (lf 3020201997) (lf 98964368424988) (lf 3020201997) (lf 3020201997)) (node (lf 130306960629957) (lf 1071972720797663268) (lf 130306960629957) (lf 130306960629957)) (node (lf 2007157) (lf 1099008063799459948) (lf 2007157) (lf 2007157))) (node (node (lf 1225005488064806920) (lf 1008913531129298998) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 133603213631667) (lf 900825489194156062) (lf 133603213631667) (lf 133603213631667)) (node (lf 974919) (lf 12349177868) (lf 974919) (lf 974919)) (lf 3178761)) (node (node (lf 12282159239) (lf 6641539514444890226704) (lf 12282159239) (lf 12282159239)) (node (lf 67624193450035) (lf 105565196877876) (lf 67624193450035) (lf 67624193450035)) (node (lf 6241755165) (lf 828759098391920660) (lf 6241755165) (lf 6241755165)) (lf 3293509))) (node (node (node (lf 13221601413) (lf 810727102260609040) (lf 13221601413) (lf 13221601413)) (node (lf 12416589991) (lf 7600878297068635340824) (lf 12416589991) (lf 12416589991)) (node (lf 57729259970569) (lf 9395920908) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 8707655927592038826022) (lf 16846266603) (lf 16846266603))) (node (node (lf 42334217707533) (lf 954870333990141982) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707655931444491223180) (lf 109964048269340) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967751) (lf 1071972722945146948) (lf 131405666967751) (lf 131405666967751)) (lf 134705476960436)) (node (node (lf 1204243) (lf 102262903431226) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 7379508371979579588652) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288981) (lf 7010528436916257636364) (lf 6510288981) (lf 6510288981)) (lf 3522833)) (node (node (lf 972878684850651272) (lf 7379508356586416799760) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 3557138461) (lf 7527109351664846848054) (lf 3557138461) (lf 3557138461)) (node (lf 15101272273) (lf 96768163708966) (lf 15101272273) (lf 15101272273)) (lf 3408207))) (node (node (node (lf 13355835527) (lf 878300893584719896) (lf 13355835527) (lf 13355835527)) (node (lf 828759099600830600) (lf 900803496679899160) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663051) (lf 14161182740) (lf 1663051) (lf 1663051)) (node (lf 110016824868412175078228012) (lf 1062963872678117418) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 918828891648401546) (lf 107213927448620) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449436199) (lf 6641602572536254922782) (lf 7449436199) (lf 7449436199)) (node (lf 123709085573265) (lf 6272532570977943535624) (lf 123709085573265) (lf 123709085573265)) (lf 8389615731)) (node (node (lf 46731190509573) (lf 109964250021960) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638307680295) (lf 837764097012875308) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008925627771322520) (lf 96766553096206) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3408159)) (node (node (lf 1946329101) (lf 837748703850086416) (lf 1946329101) (lf 1946329101)) (node (lf 12953575607) (lf 7822347328837284118582) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 129754184122416) (lf 1990819) (lf 1990819)) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 83571205439512) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 7822347331036307374138) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 15973613678) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187370117) (lf 102258473984028) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288703019) (lf 918828887084204060) (lf 3288703019) (lf 3288703019)) (node (lf 12249124496039062568972) (lf 14161576004) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 202317522370664) (lf 9003083061446384140336) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 927820697673220230) (lf 98966986260532) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1466419) (lf 7379517371482252951582) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 855785093397463048) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3162371)) (node (node (lf 3691192343) (lf 684626316519211024) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719513) (lf 819754096549871668) (lf 106115288719513) (lf 106115288719513)) (node (lf 1663131) (lf 8781695092272004923406) (lf 1663131) (lf 1663131)) (lf 3359031))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 6862999526919656341528) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 123158188228704) (lf 1630279) (lf 1630279)) (node (lf 860263) (lf 114361558663204) (lf 860263) (lf 860263))) (node (node (lf 11476787339) (lf 123158389325852) (lf 11476787339) (lf 11476787339)) (node (lf 97318390292645) (lf 918834384642424860) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 1098994318696153126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389566549) (lf 9003083069142965534782) (lf 8389566549) (lf 8389566549))) (node (node (lf 114908697059469) (lf 105565599850554) (lf 114908697059469) (lf 114908697059469)) (node (lf 8929043885775664726162) (lf 105563720482846) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777875) (lf 127552744914956) (lf 1777875) (lf 1777875)) (lf 3391755)) (node (node (lf 1261056275853262868) (lf 7379409277394614468624) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 855786745484361882) (lf 900818889842688052) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832804045) (lf 9002812830075578630164) (lf 14832804045) (lf 14832804045)) (lf 3293511))) (node (node (node (lf 7231862348606289805445) (lf 878304191582781456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637880999) (lf 864793393237540888) (lf 15637880999) (lf 15637880999)) (node (lf 12101532535098123517960) (lf 950367282910494732) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040943819) (lf 9003083055948826001446) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000834017453136196747268) (lf 86869740642334) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3288686631) (lf 123158187999260) (lf 3288686631) (lf 3288686631)) (node (lf 131405532717199) (lf 130856045379694) (lf 131405532717199) (lf 131405532717199)) (lf 2023667)) (node (node (lf 10403094675) (lf 112163072270412) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573477) (lf 810742499248603180) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288969) (lf 8707655913298387664908) (lf 6510288969) (lf 6510288969)) (lf 3293461)) (node (node (lf 3959660571) (lf 810727106085814288) (lf 3959660571) (lf 3959660571)) (node (lf 1423169371576303644) (lf 837769594571014198) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 1925349) (lf 96768432144426) (lf 1925349) (lf 1925349)) (lf 3539279))) (node (node (node (lf 13745036271623) (lf 105564056256536) (lf 13745036271623) (lf 13745036271623)) (node (lf 1044936280432230536) (lf 8265096191712208519192) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 7181295691) (lf 116010825973780) (lf 7181295691) (lf 7181295691)) (node (lf 130307833233580) (lf 855785096081817648) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 2080514063) (lf 878301994975412276) (lf 2080514063) (lf 2080514063)) (node (lf 4228177935) (lf 7379472335485979164702) (lf 4228177935) (lf 4228177935)) (node (lf 123709085524113) (lf 9002650693891923230728) (lf 123709085524113) (lf 123709085524113)) (lf 2056435)) (node (node (lf 117108257235091) (lf 1008919579315667022) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730988573316399126) (lf 954868685662224428) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778315) (lf 127552879132686) (lf 778315) (lf 778315)) (lf 3522847)) (node (node (lf 10551960982613777399830) (lf 954868683783176208) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819325087) (lf 954863184882860086) (lf 12819325087) (lf 12819325087)) (node (lf 7047258181) (lf 104465550524466) (lf 7047258181) (lf 7047258181)) (lf 3408225)))) (node (node (node (node (lf 1597575) (lf 3506545) (lf 1597575) (lf 1597575)) (node (lf 10773348927599370608674) (lf 6862900447727854010392) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125907840344261) (lf 1008908579434659898) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 134155988795496) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490069641) (lf 12886237212) (lf 13490069641) (lf 13490069641)) (node (lf 3020251149) (lf 94566321848348) (lf 3020251149) (lf 3020251149)) (node (lf 114912724082885) (lf 15839420524) (lf 114912724082885) (lf 114912724082885)) (node (lf 1990771) (lf 9003056040948131495986) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 878304194132918326) (lf 1187857) (lf 1187857)) (node (lf 92487031319406406334308386) (lf 8264961087021922041886) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8117540287063797563540) (lf 6051171644292049518604) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3260675)) (node (node (lf 10268893331) (lf 819734300642738192) (lf 10268893331) (lf 10268893331)) (node (lf 12416622745) (lf 7600896326860307644468) (lf 12416622745) (lf 12416622745)) (node (lf 6510321749) (lf 104463537258516) (lf 6510321749) (lf 6510321749)) (lf 3244349))) (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (node (lf 12282290311) (lf 7600869289869380583448) (lf 12282290311) (lf 12282290311)) (node (lf 15503794375) (lf 954875279510765644) (lf 15503794375) (lf 15503794375)) (node (lf 15638257865) (lf 936856485638996004) (lf 15638257865) (lf 15638257865))) (node (node (lf 1155085) (lf 878300893987373086) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 100063880069148) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 1098994319367241776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329169461) (lf 1071984268622545000) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697043081) (lf 900827140340645946) (lf 114908697043081) (lf 114908697043081)) (node (lf 3557187621) (lf 8265069173412979130398) (lf 3557187621) (lf 3557187621)) (node (lf 1728711) (lf 6125057699778824273932) (lf 1728711) (lf 1728711)) (lf 3260685)) (node (node (lf 101715094462613) (lf 6715389541134645952528) (lf 101715094462613) (lf 101715094462613)) (node (lf 1126002723126591642) (lf 7822347327737772490804) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778271) (lf 9003056024455457079316) (lf 778271) (lf 778271)) (lf 3424585))) (node (node (node (lf 4764852231) (lf 927848735286345744) (lf 4764852231) (lf 4764852231)) (node (lf 15637815461) (lf 7822257240352062128152) (lf 15637815461) (lf 15637815461)) (node (lf 128106595131529) (lf 950340894765252622) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 9002803834970951778346) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835723) (lf 878304193461829676) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228259879) (lf 109959484866588) (lf 4228259879) (lf 4228259879)) (node (lf 1071971074416656526) (lf 1071986467847127148) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16577781943)) (node (node (lf 7748434236364146507923) (lf 116561118134307) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 8264961094718503436332) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973286937) (lf 1062950676525318156) (lf 5973286937) (lf 5973286937)) (lf 3473689)) (node (node (lf 10671579283) (lf 7822239221555506102288) (lf 10671579283) (lf 10671579283)) (node (lf 4228341815) (lf 954868686333313078) (lf 4228341815) (lf 4228341815)) (node (lf 1925351) (lf 13960036394) (lf 1925351) (lf 1925351)) (lf 3473749))) (node (node (node (lf 9740205138888510980100) (lf 954870333587488792) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7181131819) (lf 810734797835190300) (lf 7181131819) (lf 7181131819)) (node (lf 15772262603) (lf 1098994317488193556) (lf 15772262603) (lf 15772262603)) (node (lf 130307430383788) (lf 936853187909369904) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 43432789794827) (lf 105565197197364) (lf 43432789794827) (lf 43432789794827)) (node (lf 11142328842870677880846) (lf 774706005648179230) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 1008921229322158224) (lf 13959757832) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16846250171)) (node (node (lf 117110136316053) (lf 116561319788628) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669491) (lf 7822338316140471222316) (lf 135802102669491) (lf 135802102669491)) (node (lf 1007691) (lf 6125057700878335901710) (lf 1007691) (lf 1007691)) (lf 3309861)) (node (node (lf 105014032031887) (lf 954842294161932304) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575601) (lf 927847088837476410) (lf 12953575601) (lf 12953575601)) (node (lf 7852564549) (lf 15839199340) (lf 7852564549) (lf 7852564549)) (lf 3514795))))) (node (node (node (node (node (lf 155659) (lf 3260771) (lf 155659) (lf 155659)) (node (lf 855771350710796430) (lf 819738698689249304) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 614467) (lf 7600959380553625829434) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 129755123646526) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268778631) (lf 107213926793244) (lf 10268778631) (lf 10268778631)) (node (lf 129204227498123) (lf 1008893184392282140) (lf 129204227498123) (lf 129204227498123)) (node (lf 8634004080183119200394) (lf 14161412144) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 1062963873080770608) (lf 16040943823) (lf 16040943823))) (node (node (lf 87420906365063) (lf 954862082686738484) (lf 87420906365063) (lf 87420906365063)) (node (lf 401425) (lf 7527082316872943042590) (lf 401425) (lf 401425)) (node (lf 1728707) (lf 7231862342004387381256) (lf 1728707) (lf 1728707)) (lf 2056431)) (node (node (lf 7822230218758660702340) (lf 6346364587667236257808) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925142) (lf 6863008549512073887796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 7231916388498450808846) (lf 1810635) (lf 1810635)) (lf 3359023))) (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 6715389545532692463640) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289221) (lf 927853686309896268) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 8707628904894762926116) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885787659) (lf 113262784528412) (lf 2885787659) (lf 2885787659)) (node (lf 3288702989) (lf 918833285130780700) (lf 3288702989) (lf 3288702989)) (node (lf 114912724033677) (lf 950363985986175012) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880243) (lf 129756332228716) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035244958226898321416) (lf 954863182198259747) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 102816485367955) (lf 7822257243650597011486) (lf 102816485367955) (lf 102816485367955)) (node (lf 974937) (lf 90169349013516) (lf 974937) (lf 974937)) (lf 3350935)) (node (node (lf 12282159251) (lf 1008885487810871312) (lf 12282159251) (lf 12282159251)) (node (lf 4228341803) (lf 918839889180065844) (lf 4228341803) (lf 4228341803)) (node (lf 8389369941) (lf 936838892378947604) (lf 8389369941) (lf 8389369941)) (lf 3178821))) (node (node (node (lf 13221568645) (lf 107212047613968) (lf 13221568645) (lf 13221568645)) (node (lf 12416508069) (lf 864791194214252568) (lf 12416508069) (lf 12416508069)) (node (lf 1646665) (lf 1062965519663857672) (lf 1646665) (lf 1646665)) (node (lf 7315742795) (lf 9003074047650059616292) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944059559941) (lf 105564056305694) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739076749) (lf 954865381221548060) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920488879339945998) (lf 134154580066420) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 134706416615604)) (node (node (lf 936845489248256140) (lf 1008913531397734458) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 7852171301) (lf 6715425585324827770924) (lf 7852171301) (lf 7852171301)) (node (lf 2023575) (lf 8707601870102859120652) (lf 2023575) (lf 2023575)) (lf 3440913)) (node (node (lf 972878684850667668) (lf 6715425569931664982032) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 3959791645) (lf 1008905280899776564) (lf 3959791645) (lf 3959791645)) (node (lf 193520556818524) (lf 13959987236) (lf 193520556818524) (lf 193520556818524)) (lf 3440973))) (node (node (node (lf 13355786375) (lf 878288798956634136) (lf 13355786375) (lf 13355786375)) (node (lf 15637881009) (lf 927847086555775000) (lf 15637881009) (lf 15637881009)) (node (lf 8560262138234951729288) (lf 116010825924622) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8389500973) (lf 8707718980185845383210) (lf 8389500973) (lf 8389500973))) (node (node (lf 774698310208405636) (lf 94566321848355) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449485327) (lf 1008922871206674460) (lf 7449485327) (lf 7449485327)) (node (lf 114912858316945) (lf 936825697433911304) (lf 114912858316945) (lf 114912858316945)) (lf 206716105719896)) (node (node (lf 29139004497941) (lf 12886237308) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098977826827436180) (lf 7600896322462261133356) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272265) (lf 8707908114877520871436) (lf 15101272265) (lf 15101272265)) (lf 3440925)) (node (node (lf 837756402512576650) (lf 7600896307069098344464) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691405471) (lf 7822338321638029361206) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925315) (lf 107763951239216) (lf 1925315) (lf 1925315)) (lf 3424599)))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 927825091356753944) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 7600977394952135344186) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 129755526299716) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731907717) (lf 107214463729692) (lf 9731907717) (lf 9731907717)) (node (lf 1053944578863022218) (lf 837764092583575580) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551661581) (lf 12751364158) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976881) (lf 9003056039848619868208) (lf 7449976881) (lf 7449976881))) (node (node (lf 113810124955783) (lf 1008905279020490804) (lf 113810124955783) (lf 113810124955783)) (node (lf 106114751766673) (lf 810734802667208734) (lf 106114751766673) (lf 106114751766673)) (node (lf 64327135043605) (lf 7010555456314998652936) (lf 64327135043605) (lf 64327135043605)) (lf 137455464202430)) (node (node (lf 1677910035) (lf 864774701002719248) (lf 1677910035) (lf 1677910035)) (node (lf 12416639157) (lf 7600878312461798129716) (lf 12416639157) (lf 12416639157)) (node (lf 2056403) (lf 1044949472289554446) (lf 2056403) (lf 2056403)) (lf 3277107))) (node (node (node (lf 1409359877) (lf 3506553) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 8264916047727113371672) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 113262583578702) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 936846590034198564) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476770955) (lf 123151745048604) (lf 11476770955) (lf 11476770955)) (node (lf 7315234853) (lf 837769590141796380) (lf 7315234853) (lf 7315234853)) (node (lf 121509793800333) (lf 950357389050527782) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389566579) (lf 1044949475510779966) (lf 8389566579) (lf 8389566579))) (node (node (lf 1225005488064790536) (lf 100063880069155) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 133602945163411) (lf 918839887703670814) (lf 133602945163411) (lf 133602945163411)) (node (lf 581655) (lf 104463000387596) (lf 581655) (lf 581655)) (lf 3211529)) (node (node (lf 1253401) (lf 6715326490739862650896) (lf 1253401) (lf 1253401)) (node (lf 105015911276715) (lf 7527172400960118521908) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389369885) (lf 936845489448812564) (lf 8389369885) (lf 8389369885)) (lf 3342661))) (node (node (node (lf 11074183301) (lf 878300893047848976) (lf 11074183301) (lf 11074183301)) (node (lf 11879637129) (lf 7822239225953552613400) (lf 11879637129) (lf 11879637129)) (node (lf 12101532535098123534404) (lf 14161117196) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15906726091) (lf 9002803832771928522790) (lf 15906726091) (lf 15906726091))) (node (node (lf 42334217805837) (lf 1008913529518686238) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 112163071557660) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912858267791) (lf 1098994320709419076) (lf 114912858267791) (lf 114912858267791)) (lf 2023543)) (node (node (lf 1812111379) (lf 107214866972730) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740181) (lf 7527082324569524437036) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973385289) (lf 8707628891700623392780) (lf 5973385289) (lf 5973385289)) (lf 3391763)) (node (node (lf 1269787) (lf 7527082309176361648144) (lf 1269787) (lf 1269787)) (node (lf 8389042221) (lf 7600896327959819272246) (lf 8389042221) (lf 8389042221)) (node (lf 123709823844560) (lf 12349390886) (lf 123709823844560) (lf 123709823844560)) (lf 3440975))) (node (node (node (lf 13356032135) (lf 878301993096364056) (lf 13356032135) (lf 13356032135)) (node (lf 1044936280432230564) (lf 7822338305145354944536) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5302231115) (lf 950349691261059092) (lf 5302231115) (lf 5302231115)) (node (lf 130307900154029) (lf 9003074050948594499626) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828891447050372) (lf 819754091852234787) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228210703) (lf 6715389548831227346974) (lf 4228210703) (lf 4228210703)) (node (lf 123709085556937) (lf 6493893499862860808200) (lf 123709085556937) (lf 123709085556937)) (lf 8389615723)) (node (node (lf 46732801187861) (lf 1008918479804039244) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 900825490133680172) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761931) (lf 12349194254) (lf 761931) (lf 761931)) (lf 3440927)) (node (node (lf 10478164980977407000588) (lf 900825488254631952) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575583) (lf 8265069186607118663734) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 130853695766576) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391835)))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 6346391613663047041048) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 927843786141843514) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 16376266868) (lf 1892455) (lf 1892455))) (node (node (lf 13490004101) (lf 102265520603164) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131661) (lf 927836086473162780) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124504285601153036) (lf 1704019) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 202317522370608) (lf 855785096216035378) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 927828394321764490) (lf 98964368547892) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 32439284441139) (lf 7527091324072197799966) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704738771093) (lf 1071971069651173384) (lf 134704738771093) (lf 134704738771093)) (lf 3195139)) (node (node (lf 2080563219) (lf 711647907975233552) (lf 2080563219) (lf 2080563219)) (node (lf 12416639129) (lf 864793395116589108) (lf 12416639129) (lf 12416639129)) (node (lf 2056347) (lf 9003056021156922195982) (lf 2056347) (lf 2056347)) (lf 3424567))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 3691307015) (lf 864790094702608408) (lf 3691307015) (lf 3691307015)) (node (lf 5302198343) (lf 918844283468480584) (lf 5302198343) (lf 5302198343)) (node (lf 7047274569) (lf 1062950678135930916) (lf 7047274569) (lf 7047274569))) (node (node (lf 13624270987) (lf 13087244316) (lf 13624270987) (lf 13624270987)) (node (lf 97318390292621) (lf 927841584031383580) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 116010826203184) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389566517) (lf 1071971073677705284) (lf 8389566517) (lf 8389566517))) (node (node (lf 114908697059465) (lf 107215270133818) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929061900174174208146) (lf 900806795214782494) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777863) (lf 129751768203276) (lf 1777863) (lf 1777863)) (lf 3522827)) (node (node (lf 10330573011789929414664) (lf 7822131135164449013776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126004372998078634) (lf 7822338320538517733428) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123160135106764) (lf 1098979474081218580) (lf 123160135106764) (lf 123160135106764)) (lf 3342663))) (node (node (node (lf 1006706695) (lf 105564056190992) (lf 1006706695) (lf 1006706695)) (node (lf 15637733513) (lf 7379535382582227583000) (lf 15637733513) (lf 15637733513)) (node (lf 128107132035271) (lf 1062965519932293132) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943787) (lf 828759099868315690) (lf 16040943787) (lf 16040943787))) (node (node (lf 81000834017453136398098436) (lf 107212987924510) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 4228259883) (lf 12885917724) (lf 4228259883) (lf 4228259883)) (node (lf 131405532684431) (lf 134154580263028) (lf 131405532684431) (lf 131405532684431)) (lf 16577880247)) (node (node (lf 12013707411) (lf 112163273834572) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 6863008545114027376684) (lf 134702322573461) (lf 134702322573461)) (node (lf 794713) (lf 8781442889593360089100) (lf 794713) (lf 794713)) (lf 3375385)) (node (node (lf 2080595987) (lf 6863008529720864587792) (lf 2080595987) (lf 2080595987)) (node (lf 1423205655862738988) (lf 900825490804768822) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 1990885) (lf 97867943788586) (lf 1990885) (lf 1990885)) (lf 3375445))) (node (node (node (lf 40133852209159) (lf 107215269855256) (lf 40133852209159) (lf 40133852209159)) (node (lf 1044936280432214152) (lf 954846692208443416) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 5302214667) (lf 1044951121959649300) (lf 5302214667) (lf 5302214667)) (node (lf 1067481769849749676) (lf 114361558761520) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 43432789811215) (lf 837768490630152227) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449600039) (lf 7527046288075924013086) (lf 7449600039) (lf 7449600039)) (node (lf 1008921229322191048) (lf 96766150443016) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2056427)) (node (node (lf 117110136283283) (lf 113262784905294) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091763) (lf 1008911881190768684) (lf 105015777091763) (lf 105015777091763)) (node (lf 680011) (lf 129751902421006) (lf 680011) (lf 680011)) (lf 3178789)) (node (node (lf 10551960982613777399822) (lf 1008911879311720464) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 1008906380411404342) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 13960101938) (lf 7047258149) (lf 7047258149)) (lf 3440993)))) (node (node (node (node (lf 1204363) (lf 3539313) (lf 1204363) (lf 1204363)) (node (lf 10773348923200854310916) (lf 864778000074522648) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713432342661) (lf 918844288031883336) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927719) (lf 130857722298476) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490135177) (lf 12885450780) (lf 13490135177) (lf 13490135177)) (node (lf 7315234859) (lf 819754091852234780) (lf 7315234859) (lf 7315234859)) (node (lf 130306155323595) (lf 15973638254) (lf 130306155323595) (lf 130306155323595)) (node (lf 7852679219) (lf 9003074055346641010738) (lf 7852679219) (lf 7852679219))) (node (node (lf 9346855575561) (lf 105565331415094) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031319405306755432466) (lf 819742001921966110) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9003002018649834406036) (lf 6124958620587021942796) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3285391)) (node (node (lf 10671562903) (lf 837748699420655632) (lf 10671562903) (lf 10671562903)) (node (lf 12953526425) (lf 7822257255745224917044) (lf 12953526425) (lf 12953526425)) (node (lf 6510321741) (lf 13959856148) (lf 6510321741) (lf 6510321741)) (lf 3277117))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (node (lf 15503646887) (lf 7822230218754297856024) (lf 15503646887) (lf 15503646887)) (node (lf 13490512007) (lf 1008918475039309900) (lf 13490512007) (lf 13490512007)) (node (lf 15638241481) (lf 8781532974780047196196) (lf 15638241481) (lf 15638241481))) (node (node (lf 15944059559947) (lf 819744752982736926) (lf 15944059559947) (lf 15944059559947)) (node (lf 130303739125901) (lf 105565598990364) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 855781791305809970) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 112434676543674628493180980) (lf 1099005866386817128) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 114910844559501) (lf 918841538850160698) (lf 114910844559501) (lf 114910844559501)) (node (lf 3557187605) (lf 927828392979054622) (lf 3557187605) (lf 3557187605)) (node (lf 2023635) (lf 6272631652368769122316) (lf 2023635) (lf 2023635)) (lf 3293453)) (node (node (lf 101715094446217) (lf 6862963493724590800912) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227823600260169882) (lf 8265069185507607035956) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 93469494558756) (lf 1843297) (lf 1843297)) (lf 3457353))) (node (node (node (lf 4765048839) (lf 954870333050617872) (lf 4765048839) (lf 4765048839)) (node (lf 12416491657) (lf 8264979098121896673304) (lf 12416491657) (lf 12416491657)) (node (lf 128107668971721) (lf 14161133582) (lf 128107668971721) (lf 128107668971721)) (node (lf 1941613) (lf 7010564482205951082538) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743109) (lf 105564660326444) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288653839) (lf 954875276826345500) (lf 3288653839) (lf 3288653839)) (node (lf 1071971074416623758) (lf 1099008065611399276) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1693418338862825560)) (node (node (lf 1220629) (lf 116561118781524) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 819749698503360556) (lf 134702322458773) (lf 134702322458773)) (node (lf 729113) (lf 8707718963693170966540) (lf 729113) (lf 729113)) (lf 3490073)) (node (node (lf 10671579275) (lf 819734305340571664) (lf 10671579275) (lf 10671579275)) (node (lf 34638576148511) (lf 1008911881861857334) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990887) (lf 129753781469226) (lf 1990887) (lf 1990887)) (lf 3490133))) (node (node (node (lf 9740205143286557491204) (lf 1008913529116033048) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7181000715) (lf 819741997224149020) (lf 7181000715) (lf 7181000715)) (node (lf 13758980235) (lf 14161313828) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 9002866888664269963312) (lf 1957999) (lf 1957999))) (node (node (lf 2080497671) (lf 900818886352863267) (lf 2080497671) (lf 2080497671)) (node (lf 11142328850567661928462) (lf 6715425577628246376478) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 1008921229187940496) (lf 130851011411976) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 8389615733)) (node (node (lf 117110136283269) (lf 123156242071648) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091751) (lf 918828890305691692) (lf 105015777091751) (lf 105015777091751)) (node (lf 614427) (lf 7010501416418004992014) (lf 614427) (lf 614427)) (lf 3326245)) (node (node (lf 87421510402190) (lf 1008885489690476560) (lf 87421510402190) (lf 87421510402190)) (node (lf 12953526449) (lf 954868686601748538) (lf 12953526449) (lf 12953526449)) (node (lf 7852564517) (lf 16376070260) (lf 7852564517) (lf 7852564517)) (lf 3539297))))) (node (node (node (node (node (lf 548883) (lf 3309923) (lf 548883) (lf 548883)) (node (lf 303139) (lf 837753097467166744) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 7822320309438543102010) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 130854635290686) (lf 15638241445) (lf 15638241445))) (node (node (lf 110511187370119) (lf 98959536447516) (lf 110511187370119) (lf 110511187370119)) (node (lf 837764100167843978) (lf 86869740339228) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1679437) (lf 14161428530) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 1071971072335527984) (lf 16040911055) (lf 16040911055))) (node (node (lf 113809185431687) (lf 954870335466537012) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288702993) (lf 7600869293167915466782) (lf 3288702993) (lf 3288702993)) (node (lf 1990867) (lf 8781388844198808289288) (lf 1990867) (lf 1990867)) (lf 2056383)) (node (node (lf 954862087049461892) (lf 6641512492847125954576) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651826838) (lf 864791196093300788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056413) (lf 9002812826777043746830) (lf 2056413) (lf 2056413)) (lf 3457327))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 6862963498122637312024) (lf 15369347237) (lf 15369347237)) (node (lf 125908377182341) (lf 954875284074168396) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911047) (lf 828759099465662500) (lf 16040911047) (lf 16040911047))) (node (node (lf 80396297311661228071944203) (lf 116553869975580) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 7315267629) (lf 954862082686615580) (lf 7315267629) (lf 7315267629)) (node (lf 130306960662733) (lf 1044951123033391140) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846315699) (lf 1062977067757174888) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224988445433233416) (lf 954863182198366262) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 133603213615283) (lf 8264979101420431556638) (lf 133603213615283) (lf 133603213615283)) (node (lf 729111) (lf 93467883945996) (lf 729111) (lf 729111)) (lf 3514795)) (node (node (lf 10671546503) (lf 79173158928400) (lf 10671546503) (lf 10671546503)) (node (lf 8254906427) (lf 927847088434823220) (lf 8254906427) (lf 8254906427)) (node (lf 6241820701) (lf 8560027921910960783380) (lf 6241820701) (lf 6241820701)) (lf 3227973))) (node (node (node (lf 10000375941) (lf 810727101253836816) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 7379517368183718068248) (lf 11208532105) (lf 11208532105)) (node (lf 40136939708425) (lf 1071972718918615048) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742763) (lf 9002776811174164250662) (lf 7315742763) (lf 7315742763))) (node (node (lf 24740957921293) (lf 107215269904414) (lf 24740957921293) (lf 24740957921293)) (node (lf 792728653582860428) (lf 1008908577555300380) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12322920488879339913230) (lf 116012436930622) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 134706416484532)) (node (node (lf 936845489248256136) (lf 102262903357475) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 7852171285) (lf 6862999537914772619308) (lf 7852171285) (lf 7852171285)) (node (lf 1108004269683425430) (lf 8781388846397831544844) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3457297)) (node (node (lf 7969822186296669536392) (lf 6862999522521609830416) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8389091373) (lf 864793395250806838) (lf 8389091373) (lf 8389091373)) (node (lf 193520556818520) (lf 129753378816036) (lf 193520556818520) (lf 193520556818520)) (lf 3457357))) (node (node (node (lf 10134610055) (lf 878296495538143256) (lf 10134610055) (lf 10134610055)) (node (lf 15637815433) (lf 954868684320047128) (lf 15637815433) (lf 15637815433)) (node (lf 8560262142083443769480) (lf 950367283044712462) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315497005) (lf 9002866885365735079978) (lf 7315497005) (lf 7315497005))) (node (node (lf 918813498284261508) (lf 94568939749420) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228210727) (lf 116556554731548) (lf 4228210727) (lf 4228210727)) (node (lf 123709085573321) (lf 78074452492296) (lf 123709085573321) (lf 123709085573321)) (lf 206715971502168)) (node (node (lf 46731190542357) (lf 13087801468) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476296204436) (lf 7822257251347178405932) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15101272217) (lf 9003083041655174840332) (lf 15101272217) (lf 15101272217)) (lf 3522845)) (node (node (lf 1946378261) (lf 7822257235954015617040) (lf 1946378261) (lf 1946378261)) (node (lf 12953575611) (lf 8265060179407863906358) (lf 12953575611) (lf 12953575611)) (node (lf 1925283) (lf 13960085552) (lf 1925283) (lf 1925283)) (lf 3473751)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 954846689523630104) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 7822338323837052616762) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 15570960488) (lf 16443547845) (lf 16443547845))) (node (node (lf 110510650499205) (lf 100066497314844) (lf 110510650499205) (lf 110510650499205)) (node (lf 1417261) (lf 105564659351580) (lf 1417261) (lf 1417261)) (node (lf 12249124504285601153092) (lf 14161526846) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449944113) (lf 8781713125362212110384) (lf 7449944113) (lf 7449944113))) (node (node (lf 711647915559436422) (lf 1008913530995081268) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12953460881) (lf 6863008537417445982238) (lf 12953460881) (lf 12953460881)) (node (lf 102762974726248130400632900) (lf 936845488643506184) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1843393)) (node (node (lf 2080579607) (lf 7822104113566684741648) (lf 2080579607) (lf 2080579607)) (node (lf 101717107974297) (lf 7822239241346715402292) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728667) (lf 1071971070053826574) (lf 1728667) (lf 1728667)) (lf 3309875))) (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 774702707113295896) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 1008922877649223764) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 9002812838871671652388) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624254603) (lf 123156241842204) (lf 13624254603) (lf 13624254603)) (node (lf 59926403915789) (lf 105565330522140) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 116010826121254) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852679253) (lf 1062963874020294718) (lf 7852679253) (lf 7852679253))) (node (node (lf 79724190736521) (lf 100063880175670) (lf 79724190736521) (lf 79724190736521)) (node (lf 6863008549520194945170) (lf 927847086958428190) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 974871) (lf 107761535320076) (lf 974871) (lf 974871)) (lf 3293449)) (node (node (lf 1261021641035644936) (lf 6862900443329807499280) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015911211163) (lf 7822320306140008218676) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 8707655917696434176020) (lf 15101305045) (lf 15101305045)) (lf 3162439))) (node (node (node (lf 13221666949) (lf 819744752043212816) (lf 13221666949) (lf 13221666949)) (node (lf 15637815463) (lf 8264961083723387158552) (lf 15637815463) (lf 15637815463)) (node (lf 12101460469257547055112) (lf 950356287794053132) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906726059) (lf 1062963872409681958) (lf 15906726059) (lf 15906726059))) (node (node (lf 80999653353768227677749252) (lf 86869740380190) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 113262583201820) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405666967695) (lf 127557510496360) (lf 131405666967695) (lf 131405666967695)) (lf 974963)) (node (node (lf 3422724115) (lf 109964049014856) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025331) (lf 7822230229749414133804) (lf 134702591025331) (lf 134702591025331)) (node (lf 729173) (lf 828759097855049740) (lf 729173) (lf 729173)) (lf 3178773)) (node (node (lf 2080612379) (lf 7822230214356251344912) (lf 2080612379) (lf 2080612379)) (node (lf 8389042205) (lf 7822257256844736544822) (lf 8389042205) (lf 8389042205)) (node (lf 106994141370981130044981282) (lf 104464745218086) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457359))) (node (node (node (lf 7305658333200028598407) (lf 837759151089598488) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044931881714614408) (lf 918817895189413912) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 7181279307) (lf 950350790772703252) (lf 7181279307) (lf 7181279307)) (node (lf 130307497500845) (lf 9003083058147849257002) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828891648401540) (lf 819754099167117364) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449600043) (lf 6862963501421172195358) (lf 7449600043) (lf 7449600043)) (node (lf 114912724066449) (lf 7010402333927667777544) (lf 114912724066449) (lf 114912724066449)) (lf 8389615675)) (node (node (lf 83418980840616371454885892) (lf 112163273277516) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11437512780695877238806) (lf 918839888643194924) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1007709) (lf 104463134605326) (lf 1007709) (lf 1007709)) (lf 3473695)) (node (node (lf 1302559) (lf 918839886764146704) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 927841587118587958) (lf 105015911309471) (lf 105015911309471)) (node (lf 7315726437) (lf 134152230699056) (lf 7315726437) (lf 7315726437)) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 6641539518842936737816) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 8265096210403906191418) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986815079) (lf 129757942218856) (lf 7986815079) (lf 7986815079))) (node (node (lf 10268844169) (lf 107214866432028) (lf 10268844169) (lf 10268844169)) (node (lf 59926672416811) (lf 954857684640038940) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939107644646129676) (lf 1728720) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 202317522337840) (lf 1098979476094484530) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 927828394321764486) (lf 107214464319540) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 63225878470707) (lf 7600878300367170224158) (lf 63225878470707) (lf 63225878470707)) (node (lf 134704470204565) (lf 8707908112678497615880) (lf 134704470204565) (lf 134704470204565)) (lf 3227907)) (node (node (lf 2080563207) (lf 774698303697944592) (lf 2080563207) (lf 2080563207)) (node (lf 12953526453) (lf 7379535397975390371892) (lf 12953526453) (lf 12953526453)) (node (lf 1126020867216195738) (lf 96766955749396) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3506487))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 6912663591) (lf 7379508360984463310872) (lf 6912663591) (lf 6912663591)) (node (lf 98531217785703672605851654) (lf 1008916276016054344) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 860261) (lf 1098979475154960420) (lf 860261) (lf 860261))) (node (node (lf 11476885643) (lf 810734797835231262) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577771) (lf 954863182198259740) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707800064226900869260) (lf 950367285326413872) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852564565) (lf 1098992671441977412) (lf 7852564565) (lf 7852564565))) (node (node (lf 114910844559503) (lf 900822184887795747) (lf 114910844559503) (lf 114910844559503)) (node (lf 8929061901273685835922) (lf 7822338308443889827870) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023641) (lf 130851279847436) (lf 2023641) (lf 2023641)) (lf 3195149)) (node (node (lf 1261056275853262856) (lf 711647914283483152) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1126004372998078618) (lf 8265060178308352278580) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 794719) (lf 1044949472692207636) (lf 794719) (lf 794719)) (lf 3375433))) (node (node (node (lf 2617319431) (lf 107215269789712) (lf 2617319431) (lf 2617319431)) (node (lf 12416589989) (lf 7527109335172172431384) (lf 12416589989) (lf 12416589989)) (node (lf 128107132035269) (lf 1071972719187050508) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846250155) (lf 7010555475006696325162) (lf 16846250155) (lf 16846250155))) (node (node (lf 95117487743115) (lf 878300894926897196) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288686607) (lf 954873077803057180) (lf 3288686607) (lf 3288686607)) (node (lf 1071971074416656582) (lf 1062977069569114216) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2023655)) (node (node (lf 12013723795) (lf 113262583898190) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 864791195556429868) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288921) (lf 9002803818478277361676) (lf 6510288921) (lf 6510288921)) (lf 3408153)) (node (node (lf 2080595979) (lf 864791193677381648) (lf 2080595979) (lf 2080595979)) (node (lf 11658900732827557789724) (lf 918839889314283574) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 1876163) (lf 12349423658) (lf 1876163) (lf 1876163)) (lf 3391829))) (node (node (node (lf 13745036271621) (lf 918841536568459288) (lf 13745036271621) (lf 13745036271621)) (node (lf 1400875) (lf 1008889887736987672) (lf 1400875) (lf 1400875)) (node (lf 7181262859) (lf 1062965520469164052) (lf 7181262859) (lf 7181262859)) (node (lf 130307833036972) (lf 1062950678941237296) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 5301739535) (lf 837768497676632116) (lf 5301739535) (lf 5301739535)) (node (lf 7449403407) (lf 7822194193255813709854) (lf 7449403407) (lf 7449403407)) (node (lf 941365585509941392) (lf 12349145096) (lf 941365585509941392) (lf 941365585509941392)) (lf 2056379)) (node (node (lf 99516071190661) (lf 1008922875703066708) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957927) (lf 105564660006956) (lf 101717107957927) (lf 101717107957927)) (node (lf 1007699) (lf 130851414065166) (lf 1007699) (lf 1007699)) (lf 3227941)) (node (node (lf 10551960982613777367054) (lf 105562780958736) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 864796144299327646) (lf 900825491073204282) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7315693637) (lf 12752191550) (lf 7315693637) (lf 7315693637)) (lf 3473761)))) (node (node (node (node (lf 1335435) (lf 3178869) (lf 1335435) (lf 1335435)) (node (lf 10773348927598900822020) (lf 7822131139562495524888) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377215173) (lf 927851487286640712) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 134156257230956) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379382255801213173892) (lf 13087801372) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403964941) (lf 837768490630152220) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871749) (lf 16376291444) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577896691) (lf 1062953978012991550) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854093) (lf 107215270101046) (lf 26939175854093) (lf 26939175854093)) (node (lf 102816619602099) (lf 864793393640194078) (lf 102816619602099) (lf 102816619602099)) (node (lf 9002984002601856041108) (lf 8781289767206029213708) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293443)) (node (node (lf 10268893319) (lf 105562780172304) (lf 10268893319) (lf 10268893319)) (node (lf 864792845495992472) (lf 8264979113515059462196) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389402717) (lf 134150351650836) (lf 8389402717) (lf 8389402717)) (lf 3326269))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 15503515783) (lf 8264952076524132401176) (lf 15503515783) (lf 15503515783)) (node (lf 15503843527) (lf 1008919574550937678) (lf 15503843527) (lf 15503843527)) (node (lf 128108541542600) (lf 1062963872275464228) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 24740957888523) (lf 878301993499017246) (lf 24740957888523) (lf 24740957888523)) (node (lf 97318390243469) (lf 900822184887795740) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 116011228921918) (lf 1695823) (lf 1695823)) (node (lf 134706483601589) (lf 1071986467645800556) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 792713258540826760) (lf 927848738104918074) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 7852171315) (lf 8265096195010743402526) (lf 7852171315) (lf 7852171315)) (node (lf 1728663) (lf 6493992581253686394892) (lf 1728663) (lf 1728663)) (lf 3326221)) (node (node (lf 119309428007061) (lf 864785696119160848) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959857197) (lf 927840487606960180) (lf 3959857197) (lf 3959857197)) (node (lf 1585320401457348696) (lf 96768029491236) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490121))) (node (node (node (lf 9597689991) (lf 1008913528579162128) (lf 9597689991) (lf 9597689991)) (node (lf 15637880997) (lf 837753101896597528) (lf 15637880997) (lf 15637880997)) (node (lf 8560262142083443769540) (lf 950349690858405902) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501035) (lf 8707664936990316838954) (lf 8389501035) (lf 8389501035))) (node (node (lf 112709673787525) (lf 107215270019116) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449485351) (lf 112158508154908) (lf 7449485351) (lf 7449485351)) (node (lf 1071970524325265550) (lf 5239505895649074839560) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 206716105818216)) (node (node (lf 15944596496403) (lf 116561118134339) (lf 15944596496403) (lf 15944596496403)) (node (lf 828761849185206420) (lf 864793394579718188) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15101272277) (lf 936856484028383244) (lf 15101272277) (lf 15101272277)) (lf 3522841)) (node (node (lf 12550660251) (lf 864793392700669968) (lf 12550660251) (lf 12550660251)) (node (lf 4228341791) (lf 105565331095606) (lf 4228341791) (lf 4228341791)) (node (lf 1892547) (lf 97868346441776) (lf 1892547) (lf 1892547)) (lf 3539285))) (node (node (node (lf 84122371432583) (lf 107212585271320) (lf 84122371432583) (lf 84122371432583)) (node (lf 90068884532266470469812234) (lf 837756396002066460) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15772278987) (lf 14161330214) (lf 15772278987) (lf 15772278987)) (node (lf 909419) (lf 936856486444302384) (lf 909419) (lf 909419))) (node (node (lf 5301854223) (lf 900818886352986164) (lf 5301854223) (lf 5301854223)) (node (lf 1450033) (lf 6862999530218191224862) (lf 1450033) (lf 1450033)) (node (lf 696403) (lf 134149546344456) (lf 696403) (lf 696403)) (lf 8389566573)) (node (node (lf 810731505810817156) (lf 123158389555296) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642841255) (lf 927836089560449068) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007643) (lf 7231862345302922264590) (lf 1007643) (lf 1007643)) (lf 3162407)) (node (node (lf 104464276209814) (lf 711652306021744664) (lf 104464276209814) (lf 104464276209814)) (node (lf 106115624272048) (lf 1008911882130292794) (lf 106115624272048) (lf 106115624272048)) (node (lf 6778560549) (lf 107764890763326) (lf 6778560549) (lf 6778560549)) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p31982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40023c3c8190f0d20de1c78f7c8a3b140c28e4383870620da818c1650d6a3be62ae90308eb316ac06487591df207b2822c55d0b5a13fc0b386b30a26410e80c86e0a04b13fc0b39024a08305f40ba8026a07f06a481ec1df040940ee2a18541070940e606481eca06f11e42cb503586ce0ddc1b250338dc20d1c0d94f818aaa3b5435c8f80a06306cc7b986e0870720e44124381870215141c1502f8b4e059c0c78f8a9fd33fa436e502d834240ae2b181c4a053161c2c483b6a04f13fc812c6b30a25408e26781149f5316247d4502187e23e9280fc6d90e19407604c8f00a0371a2c38050199dfa209280bc08b00fe009a80ac6631e41404e0d4858920230fd40ff4793907e1e4a807c8250dc13d163708f450f251f8641f87e10a61403636986d70bd90f5e3cc83d6a0171aac37047cf90321f3a804c1670d663e2a803c6ff0931401603c81b6a007073c7fec5bb1ff940060b381b29fff073c2dd85551ffb16842e187f1107e1da4768c3e11da13fee1cc81c09ff31ad43704ed98da23b627fbc5550b42170a7fac3f31db514760bd851c9fe715647f8c6390dc93fbe33b8dea9fdb141c2cb4feb815e009a7f4c52b08a13f9e1f48fe500be080a7f2c3e91f563de40ed80268b83154c2e04fe38a8a3f861f28eda9fbf16842df4f678a063d9a7eec5bf031e1ff40f987738f461dca7edc5b109e217323cac8290f293f662d085570b7e3f5e0d98fd58fea3f4e41487589f5b16dc0ec85c10fe220fc0c783df1f593ebe7d787689fa3133c3444fcf8dea1bcc2f64fcd8a0e1bcc3544fcb8dee0fcc3864fc9821213627e2c5031f893f1e21985469f8b16cc28e4fc38a06147228cc4190a313f066e982eb1b953efe30086729f7b140c28c47f98ff61fe27ddc155065d3ee63b187569f6f072c0d94fb58b7603cc0fb4fb38cfa1a5a7d8c31f07653ebe41f87f09f5b1da40f94fab87d23ea60d481fe9f4f077408081fc9f17154427f8f8a9f4b0c7c1c24fa3823a07b27d0c1df1db60edc0d181a906653e460b68f909f3f0fbc0d48eda9f3b10e42334f9b907220da7ccc7f31da93e5e33b8f958192198c69a4f9388a61f5e3eb87b990721ee23ecc8290fb13e462d38f8f89fe152c2898f8d9dfe3b527c5c51303663e263eb88390ead3e1e3eb88390ed53e160d081c48ee31fec3b8476390721d8a7c1c07102553e063708f7f8ff21fec4164f7d83421b641c24f7b833a3b6a241c1e30906165a7bcc1dd03fd087601e821c9eef16cc20c851a9eeb1204776462b8c5a18ac2a341598bc6179c0ac83349ee720b43aec7fb0eb93dc630785170d953d2609880e481df18947a440b7816e165a075c0eb001a03ba79fc3d30eef3cfc3bb4f69842a3da27b7c60f0d893db60878f6b80ce151a3cec80f0f393da60aa83551e5d3d9e2d7851c9ecb02cc1454f63842a0d3c35183328f571fbc3d54f618f360f52250c4a10962165a7afc1551ebb011c0bf4f5b887a009a7acc4010a1a10527abc2150bb6178c1208017066d3d5610a8015003a09042ee83369ea7081c2fe834504353d46051811f019d3d3e2b085468ca7013c3294f4d8c9219ca7a5c1e303c2009a7a4c06904813d1e0aa817e8e6f20cc39b4f45907e208a389c71300113d0e0f083b68e2b1c540044f418c1a19ca79fc8210f35202e410880a8863101c25784308f1310042fd850d082d1d7e41887888e531ca43af4f3d880e10c2404c06d0a8d1dfe418877e8e4b173c39288089e77102403584d50c4e110a325c64b0c9a165a79cc1ab070d1e36327828a8e3b1c743c64f37880e0144309842c8ea7101c0288613085d1c8639087528f0320c43c04f358c9e19d225ec539070d12de25e8585096d1cf63f7873c9e671ce4798c8210f4d3cbe3518334900720843bb47198e32200c2e74f2d8caa0a2a33dc5af0abe173233bc6770ba619ea795c7411e5320fc3b44f278c3e3b7a792c6050c7d045e2c984b4822b045400a81169e471a8c1a986c8986b30d435a8bac9e4318e475c4da7868a0d1c6d34d0d84e609ac303863e9a1702e42cb4d098d4633be30186c299d734246758d0b05ae33ba675c2e105aa33aa684cd0d19da0bb46844f1f816a165a78ec0b30c9e0a320dac52d03693c6e41587bd90321ef278cc56509e6173278bc63916053c56281855f0a8d3c4e2718f1188f21362787c0ad056a0392786c6550d113c2e32b828a9e131bec37c85ec9e0f3b941028f0583ba009a234c43b087a0902231c4690a6a118a329c4070a2e183c21846518ca619442cb4f038ad2071a780c56903913bfe3f98efd90721f5a77dc5a70a2207b43ec8ef990521d9277bc5a103da170477ac76310721fca779c46d09211f4624084de8e4f1c9c3e84ef1873605ec0e34eef887211e427084d89ddb10e427384d89dd71bdc35383349dd319541464ee78bba178c35383b58d121c320e5c769107e1d520e0c1cb0a7207021d9c3b50b2a0eca772c1a303b60812771c2270c7a09b2770c68502253b7e301863e9dbb03240944edb83be07fa76cc31506d93b5e2ae86e09dab16dc2a5859b0b853b4e0ff81db02fd3b460cc81f29d9f16742484ecd8b6e155c2e34ecb8b3a3b262db85bf8aae16fa057c0ab015e165a763c5e70ba601341184d4182aa0cca682c2070439338e6828035005e338a682cd4100563412762c04701cd) (ReplayFast.packedGroup 6 0x443e01f84b4a21b180c76f910b8bba1b0a884c0b31e59441e3b687cd101d441687c8f732169440e29681b6a20314b422750ff8cba1a52841c6ab2105134e32884d3090943f621c84d8a1f711f425a50f9832606da87bc045085543d63598fe98c723fa2879c305025520863048672835706ac4104f7582063dd2878c18f039e07c2877cf290fe2170a876c59b0d663b5477f850ea1d716842e181cf0fe23ca40f850e9881e144424790e78f8e1f6a872c59b0d72431a871c23304dd43862888efd0fe6170a3ebc5a3081e1f5c28846cb8d961c442798b6d0c7213ac5b8843509e22dbc2368b770cc6437e34190dd89821a4c393c72710351ee622687b9091d436e51485571fad43667e981b2a1af068c01350d58cc61a52223cefd0f66111c28850d38c1e10b280cd0190a1d434623c84d6a19b10d426346cba19a1c4433d8df90d963672867c683098d1b2e5b98b770d6638541ad86c78d961754363500f8aa21acc2d285131f163bf4297900ea19b1c4433d8b731452059c54750cb8afa130a864c59b0d66431e2e18eff0a2543160d1815aa18718a412050c188921f8285fc605085942f634584c0a0d33f4c3e1855d20d2400285dc55d02ce4094856cf8903613ce611d8f38a14340ec2304fad9f5a1b7283cc63908a53fde3e18efb1f1e103435585209fcf1c4c3a74fe58d6642d27eccf7f06393eb6295844c9f1f18e43734efba0fe1f0c31c90789def11b42604ef1863e0e02773c04f0859127624e85968e2b10d407f880e82c300b40b0807b0e2a1cb241fc43908bd20e6355870090670104022851a906306ac414c0650a8d209e355815d0a3d20860d280269033123c260878d0f81203e2dc90ac900f158c850480583523f92400c1a91fcd1ffe2db8fd88ff713fc77d47ef8b6e3bda3f6c6a51dcd1fae2ab8fac8fd3166c7c7421d8bfe08723d1c5b71fed171e2b18ef083eb16ec0fa431d8b6e171a18dc20d06350c66106831c84ff083418c420b841609fa209c4010825105620084148823100420844178802105a10dc207043508861038220898716e4261451389fe144a287c4ff0a1d17162db85c483f316ec0fc41f18b7607c20fbc5bb03ed13262dc84c8898f16e426344c18b721302262c5b90989087e103821e8433081c10c40a78f46029a3d8c7fb0f611d263fd87488f7f1fec3df471790421c5a3f1c8330fc51c5641987148f8f20643e3474790321d1a3d9c8290f651f0e41488268f6b20e43da415190720542391c8390e451e8641c87c28b0320fc2c04785907e1e12399c7a10e651eb63d087ac8e9b1fbc3a6472f8fde1cba3a8c80f0ea11f9e41887e6886f20c421b471390621c4a2e7c8050b9d1f9e3ff85ce8fcb201c2e747e39002173a2c0c7eb0b011ed63f685808a631f9c29847b38fca14c23d8c7e90a611ebe3f18530886f1ebc21b474d8f6610da39ac7b1086d1cce3da843682a31d340a840a78e6a029a391c733014d002639180088e371c6c00447178e2e002211cc209047117062db85c0a17306640f9c5bb03e5055e1a786a302ae0de419945198ac216cc28c50b7833a07fa85ac6d11dad41f62b4907c9f7708547dd478980761e22077c21101dd3d961098f649e3b084c78e4f238c223c8a797c2151e5d11a61088468a16718a47864f0b84263c2a775c2151dd53ba61098ee88463083c1184429880e10a2217c407085d1aa628386a882b714240ad424184220902143c213050d148628185208a37140c28d451f8a06147a242c40b090910ae203842aa12b02ac762442d880e10b2221c40908850a36109828c8513084c144428b84260a2a19ac21506690cde10a833686670854199432f842a0cba198c2150661350610a8d40a07f159484a43ef87de40fa7e6c6d31f9942c60cd81c2a15f10ec2a350ad83e215f426150ab887213a423350a98cc611b424745bf8aae16dc0db8fd50b7d429e23c84b8a14b064c1b8506f82d241ba851c4390a8d42860e281c902e6405a84fc071081a118284ec3ef03520e1282ec46b017612e241ec50d1975202e331909a8f4f202c3d347bba0ba1eea3eec7dd10791ee63dc87c2a13719f434947d78fae11327efc5b71fbd1b8e80c86e2a13304040828026a04b15742d69024a12f159c38850958b6213b42e64769907e1da476845c38b6e170a849c1cf1da1424636886e0a11f06dc7b986e4a11b11e4845c5b109c612ca844c8250db9421e1c7817b205942162dd818f03e5420e0ae8fc2a1031394259507f90521eea3b3c7a30ecd41f60ce809903851e2e410878aa0f73dfc3725079889a14ac372507787ea407a7e4c43909d23f2283ac6d10dc941ce06f80268a2313fc288507182ca169c837c6b91f1541b62d3906b82ce3e2a834c52f0dc9419e4088696a0cb10d422850638f1a1d0281cc5ab2071418634c905f904e417641488148e3f00243f7871e906f0fc441b505b8b42073c7eec5bb1fb941660f18f2d84263cb282bc6010bd941560c781b2a0a705940d9505183c611f42cb504f89fe0574289504d819234c2825c6cd0da2151c0d08b569da316ec76850498a86070a3eec7fb0fb91d2e3d1874a8f9301ac089478d907e1f220dcc2130f1906be0dc8527035d411e27f854f02da1ae42d385128a33140c28c4f778a063dda40bc819102d20de18f88369ef70fcc7bd50018aa2)) (q (ReplayFast.packedGroup 6 0x7fa8f4c6b31725479e0b780c10e3d339e68c8ce7024635aa8f2c5550fdd478e04e839503423c028c6c59f0d6a46342e151b7a36e117a8f0c3e3063e40a277fc1991f69062677f9046830706240078182a3bf03243f751dd82ce1ffa856d14b098d3e8e35986e08fbf18941204767831e073c2a881670b4e42b428987d50fbe3ca43b38fa303e1476e0b287fea3b3032405e841323af1eb400451d5809203928e9c09504e947460598026a39f022401351cda12628928e5c1b70e4a01cc00446fb87d21bea8e4c167201d471e76a87f31dfa40928e2c7e70f49470e3b487f0a0b30c7c37b91230db20ecc82c870c9e83193c7a051c1839e3b4479487f11fbd46fe89784c6a37b1aac3e190b4a37702b414551b988f2237c26b51b7808a3cf28dac6110d8546ce07f81f0a3633dfc76a51af83160e128d6c40d096946ae7d78ed4a3531a0c26251a7a1de44528d2c30501e604aa8d1c6310d2d468603c863922253ed61f08fb4a33f0f740ec87f11e5242e28cec65901720a2a7d2c5390a6e0f8c7d2519b83b246661ef81f4a32f012411851958c7618f42f651938e6600228c8c609231f19242f6518d9efe42d28c5c7e50f56104a8bac63d0836117a891c31f223f1bdc1db4f9781ea3e5c2624e0d81ea07c25bbc7f51fa61fc43c98193036606dc0ae807106c609cc189823306dd2dce0ec83df21092a3e3d6877c91bf1a1c34285ec8fb7009c365c1dd021607f223ec6cb08fa1f6c547817b11bd2dc626388dd0f992db60e781f28fb72db43ed847d0e2216bc36585670a363f0c307839b038220cc04e842c96df113478d86dc8fb71f6c5b6c8df151d2d26221854691bf2d241e78b768fb71b2c388847d0b5e159c7e1867b0a3640fc5b684e316e210d4355840d0a06156431c839b089a07143de8543105645d223ecb77151e46345b9847d16ee237c0ae87110d9605dc1cd87db16e2447c5b6842b16de2ddc20786630cee383288fc56709ce027421c904b88c2447c23347db96de11b42a785a30fb62db433190e88fb7168c36587110ace0274780853f0a86198c359904b0a261f6c77e87c7104a123c89186dc937f20d438048df96ee26fc46f50e78a1e439c24c49bf88fa26fa8c2c6e30a1d26fe5b78b730d962a3c1cd81c1012e027404889bf01d62db421580c9081e34ba578c6ef0b0123763e186e488fb1b2c5b98b770b4a462c0ae918f15e2067423e88dd11bf2d241e78a8e91bb1b2c388856711ba237c0b88177004e02141cd81c888fb1b2c0ce8711207e2db42b385b10b9a138c5b884350a9a3f6c4df847d03ba07f407880a9060a1a0c26387cb0f1a3bf44088511230a1a528c7d18b02ba2dcc5bb85a50e2240fc5b686cb0ace16c42e684e316e210d42a68fdb137e03d435986390a263bf43ec8825220e14bc36e518b96ee2dcc36587110ace2a3c8c58af1033a07141cd918d879e2d228c5c711207e2db436585670b6217342718b71086a15347ed89bf01ea0f3c5a4839b03820714038818b21ea441a8c4c05f0225461e3d8882ca30b197420684baa28345040f85183815e03928c0cedd0d1a125238cc7190f3545fe3018edf22fb1774362517b8ee620ba77acef50b851a8635086c4a2f302a407251778dee1c328bad04b0db945ce6fe83451b8145c621c84d6a2df06840e4516d810a067c0e14fad8b663f1428d86ab081a3eb28b5c57b092945a63e1907f1f5944e63319139091d459e2368580a2cb15140e25163886a3bda870c59b0a96103c8705161820e009a8afc42f0c1612e28aec0690481456e32e8698a2b3025c0e0515786561aa28aac5350a86071a7d9c0f102423ecc26f50f5a0fe1f0c87a50cf886a433a8a9c6131e793e063688f809a130d7c6848366a2a315140e4514b8f9e1fda8a2c19d0391450629684c2a24313bc2308143083a0364013511587ba076485c50db860a1a627cbc57d03e12d7e21c84f896af018c1364a29881a1aac7de480f8ec607b2365cb5f14521b2c4df8b771f2e40fc5b680790ab6436c5b9867b09c62dc421a8639222611445ab87b71e521e344078af107ea06a410180f1219d436e5148b5f207e2db42ad86cb137e01e454790250c7242ec3ed852d22292dd6064912096bf28a454786cb137e2dd47ef87f51fa641fc3e1914b16e6155c5bb8f970b662d7c5b680790c721144296852b228a436a5afca29151e2dd47ef87f50f86452c5b985610a321aac7bb83c902ba2d7c86d90b5031e45045ab4f9796ee1b2c4df8a8f16de03ac7cb412580e204928a7c3050d2945360c99000a2972ddc5478a2902ce2dd42ab90c8a29310342484f93881e168c7c98510a28f410c28951458dba057488151438a1e1f763ee8700a2833e7c578513f8a5e16fa89ec43501ea44f488350ada15a144a89ed07f08a144ee24a91398af61c0289bc5a502d21aec289513583521b641fa8384a207156c3558521081a440c2275133808a027a898c05f013d203e0c780f5101d44be3e7876ea09f1aac827512d8aae44ae0b490e4a2530c1434b51278366449629786e0a24710343188464a24316ac3b187a103da15f4248511f8c7a3cf288ec04701c9446e82386b92085446604a91178842118288ac7bd08a11bee0ef831f07de0edc1d986fb1ec91ebe27f846708c610cc20687af1dfa143a889d0f91ee641d2888c041013d) (ReplayFast.packedGroup 6 0x34b407583090e670c146f1405d8ac211146488c8d13a2064c48689090a162c2c0798fb51ade1db408a8fd30f2a1ecc25f81b3036e0dc41b6805d02ba053c03b82371eee10dc399874f001205bc05080bd021e34b400580e6824f0324093461989f6112427c44dd89ba136c2a18593040911262b08f7684a70e5c1c88b9107b62e7c37b83e11616077c02d89d1073a28fc2ae890f121601649158fe11fc6080429c8543034e3f2c1db83b91f4202cc3f691a1004e133c88c8bb080b70e441cb8b91121e242c3f183f900b60f8439a8b0a80b70fe462587e3061e0e5c1ce8a3f07222e440c986d10aba2434487890b0e6a378c6468c9116161f941b88dcf0f2e091412982510ee21ec46e18e0319f207dc02d802f0bea087c30c844901fe1ccc3be47e585be0b747038d6f03ee133c3b78bbd0f9e1f9464cc46d2351312e1fc87e307220e5c5c8890f12161cd458583e11c011f8e046830f072e0e7451f8391172201643f180dd16a2037c5db866706063fba5b8c5db0c7d1f8e006800b03261b442ae813f029203c43f18b0b02320f8427481f717621db431c88dc8fc704fc078814903261b442ae8109177a1f9423691a90f9a1f0c7e981b302ba1f8c2b084212016147a3f2cbb709de2ec43418639086a2dc23f1c48709ea0fb40848203040204fc29c85890ed3011c025851a8e9b15748fd4735a45642642e7471d827e02342e7d22b040608040d38f0488e70234040802683cf012490240598ed21c3c1cb805923622f041c88b91178a1694359819320d62aa202cc1e70ed20e5c8d88059072249120f3c05923621da41cb83910d66438c80781671539029e38080cb22d501668d885570ed20e5c5e1859f0b8646c41cb83910ed22e3c0c986d11786241448185570b6e1fc43f987f50fee1f0c7e988171fe242d483a8baf0d5a1ac431981b7036600b40a68bb5014e11ac2ba87e1086601640f38bbb086e1cd427084d70e561f8c33e807b0cbe453a0f3c059005a2414481847308ea1c946258008814f0e5c3b491b10aae240c4828bc307222e3c36881930fe21fcc3fa87c31fe242d435686b120ea18cc7e981b7036605343c987fd0b3e16dc3a687e70fca173c3a7871d014e1bf40f34c4b82be2a9a053c02d23620e5c1c88769171e064c5e18905120615e4280816f005a07ac1e4831906da0dbc02b82f305ce029c38f474d872e1da45da8bc30b3e16dc376865f03ce2a9c0f58c99189612a464a41e78f6a079c553414d805a1e842cf85b70cc61c84237848f082a1e943d487e70ea21bb40f5816f0a0205343da446f8aea11b423787e10fca01643a64721892a126423791c50829198637f849480eb167c2ab85b70b7e06cc016844900ea112c3f085750a02124424786610fca1c848f352459726064c8ee8aaaa3630e5c3b4870f073a0e4451f8a3d1462290422e86d10d6646c4370524387ca077c1db524183be080291fc5390a8611928d5d1ab217148f685a923b9efe3f7a91cc18f23b948de220810709b144ae04d8460a1c746c485a4f8b83263f4c3ca81b706e201c48714f818c1e11923b4cf8b073a1c3c22e923722563e2c91b839d0ed20e447c08a04a32718648c95237873a1c3c22e8f8b0ed20e4491b86b50b3e170c3fa87c30dc21b4455b52378ed22b9a819c5c30fea1f0c7e99032a457076c0d181fe8d771aec3f450c78b36431a547ca8f082543160ed90c4a4370f740cc8ed903b21e5c3b881f8a28f068c7f04f8b8ed21c3c1ce8a110ed21c3c90d839715ca05a435c86c71b3d1da691b91470e1e0e741cb839108ba073c7c5921114e6411c3b487d4a423073c9154f8b949e2fc4908818f02ca3e2a91bd237228e16841ce870f08ba073c1c885c30fe21fcc7948efd208e3b445265237a28e48d60c791daa3b303148ec51478e1e486c1ce839108ba0fe41fe9235228e0f3c53a514788ba1ae42d3904702da451c77e86d10fe6170c527523582ca48d435c85a7208e451c77e86d10fe63f7c1e78bf4a46b05941e092350ffe062c0c98b191fc22f3a91ac16517e21b440c98d9b1b2e06cc77c8755067e1e4c16d836ea467064c3ff523188da1312917c6ab1df1446e2a7911aa45b073c2ae922b82ca0f847db521d9db2487488a522981e60c1409450e98326063c57e4f8b8b4e3e2a86bc1a721ad42f623690bd21d1489e8c386e4a44b3c7416352238aca13cc23350438d66410a371c54f0dc6144a910c1cf2109426e32e909aa43f157403c90f8a087410c2874ed983323b6290ec7710f2d46fe8df81f8a1cf168c20790e6a4370e741cb81829db30f7476c5219824235e27dbc1991f6e42e290bc6f50e1909e618a8278a42b200c39c4e5d858e3c74168427987b609e472e4e219c420a8414c82ab1a91388690a8d3f0536388290ac293054a34f2909c04d0c2208c2908cbf10d722e4222ec55508b9483e0c78fb7210948360278f3c88bb153c2ae8a7288ab117422a8546a417188c3108546a413166c28952078f4212523bbc7770435481630682c50461480e0c7819307da2bf27ebcfd71d9548060c981b2a3ff1ae42d19146a3fb103c28851fb8c7241d28fcc6b913a547de3708f7f0b8547d62ae87c31fa61b9429781b2a31b15748c64f0b876e3c2c1d941b9857a06e28f9c30905a147c614185eca3df064c77c51ed8d721ad453a51eb8a72))) (q (q (ReplayFast.packedGroup 6 0x1c491f418d81921d8c0c68b748d9f3f7c3fa8fd320fe1f0c2d085570b661b3c0e8815d121606bc29780790dc22e2435585188d9f155c2068419171201e488085be83a3155c28d85210ac21aac5c486e100f244fa0c6cfd3121607b48fa81af031a06440e885f300ee01e445b46178dce1b842f7852f0c2e1b3c8e548fd815a039a30dc0c90b421aac28f840d200d05362f8861b029923be2ab8079063a3f5487c48b9872e01744cc48b7a3ae105238ec211041e09ba02ec30f0e1e016c2ab8059072e0e4402e818b0a5e064c874920303fe080c47988ef153a16242ca8109020a1cd47ef8ec7011a1fd43e186e10dca1aac318826f186a1156026852080bb01741c8839701f60ed41f6870f00b6155c02c86d111e623bc54e87351fbe1ffc3fa815d0f8611545c486390dce1aac77d8ff7081a16248f5851e88ab02342b084210a36147c2c486ab03fe1b9c318923e876b1b4457e405d8e1e016c2ab80fb00b20e5c47e805d14f6168491e8fdf0ffe1fc43f987f502ba1e843e18fd30dca43e40388f170ac21f942f886310d5622dc45c850b0b660ed45828b0d0a3e1ab42068b91160642ac8548b06876b158478b405d91fa0c3c387805b00b20e741cb839107da48ac02e85390a8a069c1da871d08aa3e2c04688ff04de090476385d10d423f0c0278fbc91ff0134028851a8e3b14e42a283b5034e0fb4187870f00b601641cb85870b1216cc386820102121c744058735042a0edc625480b8bbe1794344471d87223b1c187808d186a202c91f84f4876b1c3c02d85570c620ed42cc86d3a0f6170a1dac3ed24561c3c02d8059073a0e5c22a8f8b076a180c2138fbc876b016400983ed061e0e5c369804f008e3ef438e86c50d4204242ee85e307691b4e7e1851b0d8a10842ee863e88ab176400885eb02fe1b147e1405d87da23f4187870f00b6155c02c839d072e07fc2c4805d0c6209a422a8f8b111248ec372445587da080c08488ff07da080c08481ff0b12140c79380470292115429b86d31f7a180c362445587da07fc2ca870d08aa3f6630f863f1f6b174c3444f2787da07fc2ca85890a42146c29b85611e4e1c3202ec39107da07fc2ca8203020a3b1c08485930b123f84187870f00b601641ce839718963e2c0468c35101609bc099804d044a146c2b084f500ba12ea7c5d22b0e6a05fc203888d0a423dde355923c9d8f090436b86290e19312e2ab820f11ee22241ed8fdf1f161fd261ac30f00b2023447fc4250096108427a814891fb0c3c387805b0aae03ec02c8397072223cc4778afd153a0fb47ef87ff0e6a1fd40ae800b011a1f0c37086e50d5618c447f81ff0b1216547e185210a6e014447e48ff801614e42a2851f1f8601442c388fd84de430c386480b811a09bc0248148880700b484281f70af2073c0eb81d500aa1ecc0b784031fcd03ee387805b0aaa01641ce839707220fe447e8a3101f62e2431c8f05063a1b343fa87f70f863bec8fa88171f1e10340ae8b930d5614842c385b30e1a202c5c540fb87220e5c0f7839d11fa28c487483fd0e1e016c2aa805911fe2e2c2ce90ef01f523fe2b08f7702ba1ffc54e40fb83de43a42aa859d0b8616fc3fa8fd3121600b40f790e9153a073c0af81f101e601540788071088a23c447689c500f6051c274872b171a03ec38948fd87fa0fe4387805b0aaa16dc02c83970da206646258f051f6a2edc47e85610fc623fc2e187f10fe61fd43c987a10f863f4c76390b520ea242c0db86ab0c6e18cc348815d00e2147c2068c350932123c05d81230afa101423781f10d5a03c409f89d2986b424c55248ff8b3e16745dc48fd8da22edc78281990aaa142c47f88fd1766167c2e187f10fe61fd43e18fd3216a41d448581b70d561ac4356863302ba01c40a68c35154616cc0e7852103e203c409089cb028e129409f4fb587c2378a3f2c7c31fa61f92782c5551fb23fc23f1c5610a323ddc355815d0fc53b1e104820d06dd324640b8694991b32343328663169932365dc866716a5312e1fc870f00b60e741cb83e103321b442aa8bb7222a07cc51981cd0ae2170c3f8879306da0c4c88f4bb78aaa2ec679487f106392e4631a8074898315d42604a3f8b3e170a4e8c21504260ecc47b490d8ede1f3c3b685bb01ea10d43d985750985203e407876a921715740d949098aba46823f2c55d216a420c0d944118abe16bc12986a31a8210423f1c6d123dd1cce35184378c121b1211bcfbd046e3f0a208c6c50c1e146a129cfc31f7a055411bc04f02fd02562c385890771017630686730cee178c76385b309461b14290405b87f20e5c02d89d1073a28fc1c88b9103261b442ae8253191a324402e8bb100f243e467c875504c609443f08de31b9e10d416f82dd177a381c6b784cf1c010176129839700b627441ce8a3f07222e44368855d121e242c02c805d046e173c6b782030842025491f8cf904ca04846f14237872e01641ce8a3f07222e442ae86d100b6094c02e922b121e242c11b8cf904c6094404a80891bc6373c01382d30166376211bc253072e016c4e882371b9e092c3994237872e0e7451f805b13a201cc03b805907222e442ae86d104a601749158561088a32446468193121a142c11b87e3090e3ddc20c815d02fe37fc0d9800b001a10443aa81130f4a1f8425f84368fc72aa44e88bb70192) (ReplayFast.packedGroup 6 0x876103821ca50b06747f0524f8abe493a909c35d24254a0e1938fcca01316b480450998726068484c52818b821fdc40b8698a4a70c7c115822924a53d3e2818f4e89a7165c05a84d2a0431b64810527f834202742e3481988da2062902d20506cd1f1e24c87c71da943ce03c90f2a4bb13a492e527d880e10242b0912a9c6b3aac1a28e34a4f749ec48386b3122d49ee35c86b512f549e61cc83fea117101c205908aa4ef0f641ff52758abe16bc7de5273880e102c2d884f1096549c620384090aca13cc895526f89de4972936c4070bd2175c2b1851b1f7a05ec36247dd8d661f72935c09d24c53aee75c8e830d1a3aea934c071027d499e36892658b3a2e22931c407081215a42325261842e0ab45c843af875e165a92fcefb0591496e36c925a8f8f1f1c3fb525d880e102404c856908c1496e0d08546a4b306a41c34675856e19d292bc3eb1ef94956111830904e939661818e58a4a70e0411d823d1e963c241db525184460d823ddc7bb0d311206081848109b142f621a85ab0ab6103c0b385110fae1f543c690bc8fbb16943ee8512a49f16bc28d524d8a9e144a925c3072493199434a52478aaa4322922c5c51f5e07d291dc56f0afe3f7290ac3670c1248161af86a30d8510c6025860b0861480e038812c837302b40dc51fb815a0a1a8fbc69d0631423e01a908ea3df1cbc3bd51e7806a028c847c0cf044109fe0c7908e8297052c3af827ea3af015403d51cb872e0ffa067d215019d08e602b8238a38b046c08a51b18236039a003c319000e1c928d0c38f0391457633685eca29f02cc774513f839e16840f6510187320712759c0350431399e059806902310bbe7338e7d1cb60bbc7494e67a2023acc16c8e66a2030b541718e6ea1d300bc68250e780da01a426c50e38c9e0adc7b24fd18c9218a47e850ab806a3412854c5671fb542662b381c4a10700fc0978644a0f71924338445b88b61814022842ea0d71534873500b82a602c401350078aa628fa7f8c55306393fbe0348ec69fcf148c29685c31f5e07ca7c5c1a907d2080a793c5590c7245a278bc563011605e40e14efb85120a3405682d09d9f0114302845b08593876327860d057619d270cce1d1bda1a4470c4e25857201240764d5d8c7222826a6c28d058d32462aa8c910639352e40b87f6992332443fb4c4b888a18fa61ac367175b055419b4b9197220a6c1558e249723353414c8d44826304c409e84d8971315548fb48b98042004c076488b937a2a340648b62910f221c732829b1ab9221e14e82b11a9521a63a587fc9097032409648499092033406389e2909326740658ac08e9f195414446cf812218d604280268c3702bc3b480e48c2f0424344414d808e061a07dc62922b9017635a8a5e80b70fe407d839d072e017450b922b072228c4368870f00b61554435886900b229042cf814d0b86161c2c485b30fe21fd410081ff14721e343e180f10a72150c2a281a71fe61c3451b867d246228ec08584cf2232009a0a6c59f0aaa170c3f987f50f421f0c3708ff30d5628dc2b085191f7a28e42068663091e1264235846d14763f244c380c9140501d6262856d0b85017630b840700ea1c3c02d855701f6016428583970722017453d88891116221c4cc8a9d11de1b440c98ecd15461fc43f987f50ac21f8c21087930f863f4c3f28aa5216a41d487c81b30b1201dc0398aab0d5a05341b78371029e0f640b7922b040207fc3a780670e260284013461780ea1c3c02d855700b20e5c1c88617153a23bc0c98ecd15461fd42b087c31fa642d441381b28c2f01d445c41a387da1cd2093c59d0b8501d6387805b0aae0164285839707223f7c02e87f10fe61fd43d087c31fa6049c4e288471096064c368923d20ea1ffc35585f102ba068c28f85210ac216cc4e589cd13a618d4356807483471c3c02d8fdf0fea01741cb81270aae016420681a30ac23bec4e541a38e1e016c02e83970722049c4e281930ffe057491e8fdf0fea1f0c2ab90750be21aac7e986d11096211c07d89ab0fe61e843f880590a163f143f289cd0b12274c3568b91139610847ef87f51fa6155c87c80710f8641d4318884d10920fe491585cf03fe150c0d38467004e042c27c41278e1e016c2ab8fdf0fea3f4c0938193036e01e43ff815d01f601641cb923d0d56186c0d1851f0a72185a30dd23d0aae3f7c3fa8fd3032606dc03c87ff02ba1fcc3d08b030ac21f8c582861b1619068e387805b024e064c3ff81eb0e1e016c093923d0d5601640c987ff02ba1b3c29c8fc30b123f140d181a7072e155c7ef87f51fa606dc03c84070f8641d431880710fe61e8402e83f907fa080438e88b71a5a34a45d684211712009a5d6c6ab1f8a2ecc30d8bac971302cc16a8d26916f012c32246cf872e0164387805b024e155c7ef87f51fa6064c0db8079247a1aac3ff815d0c2e3f0c2c483f903fd191605480e68c2f3f842b081d1976606361e48b96824f1c3c02d8fdf0fea3f4c3e187f30f4216842ab80fb00b2142c1cb839111da23c457e86cf171603240c6815f02c6049c2068ecf0932191423886170dfe2e4a093c50b0b423f7c3f987f511da23c43678b8b031a05743fe874b0f8607442c48b93116e2e2403c81270b7e03c40c581fc916f3f7c3fa8fd30f86155c2b0851f0d561b9c37083c90c6214bc5c281b71fc2)) (q (ReplayFast.packedGroup 6 0x155451f53a382ba4c662d29318a743038425b4083883215847ad808308c14e7e09b8e8ca73b03840a452898b62138c94490d0a737138c2e6539989e619ea9cbc5670b994e562b885c2a727167c5c447278d2e1c9c263539182d2403a9c7c68922ed4496293912489971b640d091770996151a7b7c51b1ede3f0a9c6c46d086a4e2e31c90dea71345f49c3d30d0d114e1679d85468dcf18e42ac87c30dce14ac7f953838b7a1c4240ec6990e9620729bfc40f26fd4e061cd932ca6ff153c2d1850ea15f1b6c8575161857245827c0c569013a0e6c1119155240a0d9c6848f80a5a711ac969537d8db20fc48bb537b83420e540e35379834202741ca8f02a6ef0e548ac537581760b1a8c2c54f23094dce0ae8366890b19642425371863e49429b7c4350f714db633e917686f30de42a3536b8abe3d9a9b4c5650872139c2304f5b88123d6a8c3c31f230d44ee3d08f9b227547fe18291fea30f0e341b1509f89fe157484f86e10866461a8fec5a30c7247f43eb8efd0a5620947f95367871a3ce29b2c55f0ed2434a8dbc4e7087215948db92b2a6c7182c300845ea13f15743708825105a3bf43ae850f213e06da9b0c55d0f863f4c37281b70c6201c4959535f8c722e8a9aecc21185618e423688dca6b73ca45b953598e6e1cb2514c7cd26811b9e3e1907f0dce28a42265357871a37e298ace11262a383a022c40d008a406431892b2a6ab18c413840cb8196199c24a53539e5604a29a8c8250f42123a9a7c4eb246d4d363559274a69710342474f738aba01e431c81b71ee61b7a9a4c4eb0cf54d1e300863ea68b0d341dd53438c721a5a9a0c0ff1931437607f81f9225e326246ec69321ba205429588dca0bf1b7c82f8692a67f17642f586c4a2fb17448be533d868638da99dc5d70bd21b1299cc04b0a414cde2f486c2a627090421f862909bd482e2e893129d4f175c2ef863e9d47482c31f40ef84d603bc13a4d599d4e35642468ea2a66b03cc90d45e18bb21784108820f0c7e09b2999c0a900be043a998c38707021b5419a515380a2454a912c223244a4c7a997c3051ce54cb61118366986b30d41b04b5782aa0cd2044cb57011209d2995d0bf22fe49d2869c55f1ece434c9274eab9d5639e43488ea8a65302e41465327887a3d3a992c20f04260b1a24cc275232a3b7a249c4930ada126276fc27504d6189476f532387f637da990c3e707fd4c7e11191f2a17f115c85f531d823e07c298dc155069a0cca98cc54f204d1056305864d0ce1087e01e85ff082a1eac3bd821d079a087a98bc64f0ce14c56300863f2627176c33853118c9e0a32987c43d01121192986c5d30bc61b12985d2f9086d4c263318e1ea60f174c2f186c2a6074c0c164530584da19a413a53038ba63bea980c60f00963cf297fd2f925d12bc60c78e0c937f1bbc57889bea5fb0b0c33b52fb8d464b4297cc5d50bc619c297bc3051bc14bd61f583fe95e316ec57852f38d6a4b5a978c60d04614bbe36881991df1458605680e88207040c8b052ed85020ee2975cf291dfd4ba630486c2a5cf1b443e18795216a0db4355831306c54b9622084dea5c7053c18c52e188723d3a5abcb5704e94b7e5e4807913a912f629b84bc96af2d5c04f52dd8d66029a96dc0f3060204a296cc5d104813f5e0c98fd6a5af15542e187f50f863f4c89352d5821208025afc46516be118a969c0f109bd4a8e21c848089133e6c77e85a90a9e1acc287848925454b4630886c4a59f1824966d07b242e19c2685c6f71a160ee2244c4890e014b2e304925e8cd3018c12040a79f361e842d48669014d4b26107835ea58f18c423352c580b609ca961c63108c54b062ae81b70dca01c43188272a57f08ac1b352bda0aa3f567ea8ec89f2701c40ae8f92a57720cc0e152b98d664a6a8ffc68319321c9c34a506fa3fe14bc83752b78d06326439390d4a56b002c006810ea56715942738f9ca2d74184372456f8ade45aa958c335071141be2d1906ea55f46548e7c56509ce10e422f8467008a473a13fc55d04fd4ab66fb83a51bad0e0e36e83830e013a6674c86b50d662ea274ccbab0d7230c2732ccb919af335c3478cda9cbf397c73283a91d31397e1d283a31cbd4aae20485050a8d4aa606b80dd004d42c62b18173216140662a790189aaf110427a415b864a056a691cd570a1a348a0adc19b02b5459629b9164a54f067c03750498a6a4122952cc650a8d4a8e27f85a30f694a8645488ab004d4a7e448888f004d4a760bd9296a34306848d046df8dbe14943734f938c723e4a94dc5a30a9e18e42079019a0321b9a578c1d915e13d163688f451db14a660d08097072a07223eec54f0fb94a5e1cd9158a52b0d9c1af86a3066d22f645e88bf004d4a4e46888d5004d43f627490fca523198c31c846d086a4372947c56509ce1732946c5a9081e410a8ffc55d02d247fa945c203040214e42c485cca51314d42e64f1b9f86493c355840d0dce3c6c226525589d6173429a853909b2164c0fe488b8b4647f2424c8491115414e0c99052a20b157488251138aba444a872c55521c93e4e2a68f928faf15343eb4f8f8aa63e3a33ac64f0ce9448e1cb9254a233158488c50ed8a9643b287cc3f1224541d62ae90748a03157487c41518a020542712c0ad1c494a1e05982869f4b0e2c7d250118352404289bc551226d) (ReplayFast.packedGroup 6 0x1c4485484f31e3216648258f671d3128a6022827f1862045c53487112152159c61491e318464a6c74c91a11f263e1213fc045022e29a438890a9185219ec2758c2d09e6308c2d78563145101160228f1b04fd409e038815d038109fe08b80450e2240fc530863909e209fc359850b275909fe022827f1e3742a438847dd8aaa0e0e8e18a3e84ff011408b8a6727721c42022c1170b761c4413f804514c6309c2b384ff0d66153c1c18c1d0c7230cc5eb81990da21b744118f290fc210cc21a8c2509d617342c283e109b22b3407881cf03f10e0e35985a50ace412c94c8bd6808b09fc38880451e360e0c35987dd2536409a3eec6b30ace16a478c84f30132161c2c4904b155e198c3ee9049258e437a3eec91d02ba1f743778bc720de0f449a2847ca1bf41249da8460a0970264279854f09fe159c2dd81990da21ebc37086312519409e78d8711008a159c565936f07360f4423e8f7584464f0a1c1c04504fe1c445688f7518420e0c31c866312ba25842b3839b012e4f0494b81c902e2150c0cf8027209613ac813504b8902409e86f8c2a9eeb09fc5688383008a026438884f30ace09fc7b3c39b2782412c80e4f1b8e220114619c56725310e0e1e78ba8808b1c442d4827f022e16ec5048a670d66153c331929b14c215942798c33008a29140cc86d1070618c404d87ae8707153c35985a90dba0e0c41287a11dfa15bc0f59026808b1c4413f811714ce1acc94d8a611e32162433184ff10e621d42d4804514ca11b44df90f914a5011636c8f190b0613cc2b284391eea428c0d5808f008a118213fc711022e09fc5318f1b174a0f3c5664f1b8cf613cc60e84eb184a10d42ac86390b5e157c0bd8f1a84ff1c4433d84f3022e4d5c13f855915964a749b7427f822e1c449ab867b09e613ac98a936104fe4d449b786630c723d9c0bc932b26b93d9e2af8f6722fe4d729a8c67b09d613cc0bd924f081a4d4479387c5107644e29a8c5a917aa307c331846d26a2424213fc67b09e6421c36c936f0cc618e413f83f122ee19f482f427f8cf613cc9b7863909d609fc1e48bfaa6bb4d7470d536f879e2e8a9b0d3570cf613cc27585a915962b3c331863908da10d43dc840d24ea493c0bc817b26564d769858e16a6af19ec27984eb14c24e2c53253158b52157c35586b51ece49d4206935702f62e8c98a8ba6a6af16a45308a65262b198c2ac863908da4dba946d185104610343f0843308c141be1e78b8698670f3c51a47658c1618247de47578d6a42420f9c43501fe4ec208bc1f3270630cc837903f184618e47ed855f09e216c456a928d1862059c2d381cf0aba063c800906d20d21d5c3948e990eca3bf441781ed0a2241d405d840d17be045c87c528d95aa3f6c2af8c011862059c8fec1cf0aba0f7c907506f83e64e0c6198c2915aa41bc6188167039e15740c7900123fa1d546118f290f1a3c640f8858501e23bb49a08c2ca0df07cc9c18c3318522b540e7818f0cf613ac616934101fe32563e9877303e128a63738a2891ff10d407f93d483e7063c83781cf0e2207cc7ed855f0a6a13c481f85bb079e40246108ba90c7223fc6158f1301e207c49c693ab0eda2f6c3e1907491ff308431c8435192a4d5c9138bda83e741bc0c7900903e509fe33190de83e741bc0e78711031e0f3c94681f3184e2ea4331827f1e32162487c8bdb0da23b441f0876d21ba4d84615427f984e15746108639262a13ac615868326b907ce83787110cf613ac27985af0abe16b40e7855d031e23fc9f086390dce1db440a81f103e61a4c34c80f107b219f417f91770d9a1b9413f882d00e21d7409f81b302ba4d929f0c55d183a307c9f0815d20aa4f7c3aa53e188da493c206848f0f824f7e3c6934091ff063c3318c1d11fe3092946d28d271b0f245fe528d879219ec27584f30b5e157c0c78bf711fe2fea84fc60b0ce541be388906f1fb640fc278855f213e1acc56586392759427e7ed855f15a141be388938d15a21acc56693e109e61c449c68ad120de2a849ef8abd251a427c78c86d10b1243e4557538d8e224e3433d53e384460c2c16853e1a5362b2a9efc71127be4e3627584f3159a198c565938d159d437e236843521bd4f7e388867b15a21acc2d284ff0dde07642ae818f023616ec8078acd0cc64ae4244889d113226fc3b5875708e207c40db805502c14a3695c8acaa44f15743689226a13f15740c785bb0b522b44359928d213e2b2a788c4e51e214f7607f9230a6b74d6c3f8514988da45229edc3dd1fb94f662ed8672a097150c82553d78da22e229eac3df237f1a0c8df53d3884a12d29e8c4ef083212d27b5c06b1ed53f762cf8fdca79f0e2c97a53cd861a0ffa95ec59f25794f2e02f80269f47153c7d151398b5244e29e4c55925194f1e2a786b321214f160c7819914a1056e0f0815aa2bf457c25a53c3812e0c2c0e4827504d6067c3ef53c181224efe0bb81c0a77b1aac9ddc6310dbd4ee6278867aa6a74d4c0fa44238d82108c29053b788f2139425c51f582ba47d29a2c17102ee412c2a18f5b03920a049a253b5881a40627c2c38f1f094ece1118a00a7631a0c39353af8bfe08829b6c6cd26d94eb670a910d1c1d427e2b2909ea75714e49d4c38d20414e9e3b480e691ff10d437380ff220d014e21088330ed223fc029538b88da10d4331938aa74b)))) (q (q (q (ReplayFast.packedGroup 6 0x2d405981f896771ad49c94b0b8aaa43aa0fcd32101e20ffc16683d90e0e1974905859704821664139863103f22c2c53e8afd079e2c72585cb0b039e49145f690dd17cd2c2e55a8ab3155a076486e41f98da207e4369c5550da507e60fc8b3b16162d0c34186b520bd07e60fc8aa924362b1a0fcc1cf03f21dbc40b86930d0630fc1e78bbca48b073c922488981323fea434d43503a321a409440fb833a0fb40ff80fb0a6e222448b891303a122261e480fb0a6e06741f681ff111222340e8c05b21c103ee38781d1288203ec5558aa9153a2a9c2cf86d127df1acc5c44f7f8aaa18e42e08f7f0db903ee0e883ed033a07fc2ca870d01f619f438783c9178a245c48985a10aaa170c3fb881700b643842b48bb30c721a5c17f8303060a2d4c4e9809727de1cd2a20c19d07da07fc2ca870d0b1e16247bc922b0ac64aec2a38f3b1eb622241e48912a1c307240e2805f0082402a552c5090a06061a0e8cfab03b64a140ce839307d20774101933100d20844a209443004e511402081c90ace511c9428fab033a0e4c1f481dd03b6080c998806904225104a218027288a01048a8804f008e057499485950b261624a248aa521c2074455150e1a1c22f0c5ce83c9154d2a965dc8aa507922e62a24c4b509763f443865447973e2aa41e48bc4a88b3eac0ee81db033a0fa4101928507264cc403482112882510c01380910381510e2f48013066a061c8b28384a88306741f482031f56076c9428393266201a41088589257649b440252bb8ac605e495d543f81be0522a1ec1d903320f740fc543b80aa00ac08e807aa87302cc1464d3fa0824daa5a4cd3f16913a5e293852d08a138de7638fef034e081228ec5630a39014e2b080529c530f8c1064d539d2e0cec71b4d4589ae136c220810e81a3028c0684d3f85420ab41558d5296932d2415382b11a7d2d2671482a51a8918ae3158b488caf195c1445437833a3c0241fc4e1107d50d62ce85c4a0c711b407b84c520c63b72a19c15302fd50c604e92b2873f016c1cf525586520ddc013822504dd460608492550b0a162426c854303f915c61c9901c803f15b43f88571003d325623680f50b5603240e781f1192a1dac3b787a10e8e4602a17c19d040517be01585ef091a50b62258412a8570dfc07d4da39b6a0d146d14f658c9e3d92a13d1151f5e4e928dad1b506c550060e4824d07fd4ca60d083931e02024c40052538b42170a904cf4b206d15b63c68f2927ed01d63b780750f9e148c263401f8b8a0c742b694268033006400f810ea2af01641cf4f578a9648227aac54b2801127e36a9156882b127c20a488b8a9a222a32cc659265115ce1bf83ad1eaa3d5c146446f8ae611ba819c55720653eb62ac8fac841b083c9294007841a001a30dc5030c3543d62a690f4a24f157489351698ab245a27d0c27f1f41427e84f84b488f711ec32d54298b3e155c3fa8fd30fe63e6c380834720a9509e2938c948ae315c42e24c9581ea32542624f9781ea509c2e283d90fe21c34794878d0cfa3e5aa13c5c521961fc2a12c56108c9508e77f94219f5e1712a0fc607283b013411845178a2e5072972c40b080e12ea842c7551fa63ca43fa9084a57f11e497247f9872e4afa3b8c7f90ee24216764857121094af62ab92bca83b208425d50cb8f1a3ca407a81f703ea14b4865541b813a50629ffc39b27fd4a8e27492a2a0f3103c83c516180924582a0cc569247e071aa0bc55520a95056111835ea8270e3413a5411a1de4662a07d19913a546d68da835ea40702ec901540d8c721a4aa05c4bb096e11e427d52c9842a4b22a04c0871e05501e17281f6a80b11e426d54038d7242423d4c7510f5150062cd850ea7ff0274781514181ea1e34794857f0af645029fec4250a354fee2248f690a3147d6224851902ba48ba7fbc5550c720c743fa91f51fed4fe62069138a7ef03d47cb53f580e2448a390c663092610043904fe980f23fa287fc47909c24fa425c867d21fd4fce07986831f2f3e5c29684c6a7e303cc87953ef844a09aa80dd01b0db94fb635986dca7d70f7c7ee519983b246629f4c47909c245c29f3ceff14853fb623c86871fd94f9603c812aa5d74bac3f853e18b3a170c3f88f290f1a4f7a7f6c5ed1e123fb29efc46d01ea450203ac76f1e521f3c3f88074a33303cc8cc53d58d724f528dcc4e523714f568238efd104a1b7a9e0c6e70fe94ed631c92809deb168477a913ea75b0e6c9e04feb8a7e067c7f5539d887e151a0c4c1891da94e369ef87f0a2a314dc8a853618c621a4a9aec1670a2541c60c79070a6af0f7c5e340ed815e03b29a8c1eb09254d1604d830b022d4cae7e185210ac23cda0f9c30303e54c560268186843717e410d5297a55204fa946c6d11fe53f5690790550ae23f521ebc75f07ad45ee8bd8ff2a38710d47f891a18fe21e3477b415b82e2056a7bac39b1ee9437e09f814909d20462837c56902f2014a825c329030d412610a821107113e4e2b192989ecf0e6c1384f458a9e1ae47a24f1b871a03ea514c1cf02ca483a3ebc70b1c01120646f870c84ff085410983b2822f13bc9ce4045822e01144b3896514d209fc6188a29184618e438890a90ace30a494d8e99012e0e6c94b93c1039205740b88543033e1f5c0138435185a13ac2404a29808a28a45ef827f1862045c53480990ad2) (ReplayFast.packedGroup 6 0x43aaa3aca2f031e51ce8ed8a9aa8e3416c54d546fa86a1ff43a58a9b28db0324914546b834206745ae8eff15f5498e387847c921b1bfc34a47b38716498a2bcc90d0f6615e4706539b839e4e6c81c513d8ab601e489e54698c722bca404c211041e09b2315c8090c55519e0e780f328cd434e012801302fe434a6a0c6a31a813ee607989ba8be73ee48004031806217caa33c30501924d4aa32c3eb070d518e0f887f10a4f149c2e1418580820612a30c04f0855517e2ab9052837f06fc0dd85469da715847de8fc308423b4a0fdc1fb016251766a28114a3ef0a748fb4f5980763d628fbd1f71b7a517c1538dd2a3ef1974a30414f829e47da7a4c0a91e91349ea2e8d27053a34d2a30c2ad05323772a2fc2571bad5176158829b1bb9516e4cc86b5134d51661498d26a8af0a3c33b5455851e03aaa29d45305520a7c6e954539bba0a546f542979a5234d414b8d26a00b3a5c80247dba75a009a042c19d275a0e6c97681c9038a13dc04281710fb53ad60bd936a8fcb064c3f24d159a2a112c75a545180d2044a22ac05108a9513e808859520ed513686b8546a897469407987410e8a3ca483f8e9703ed511e1c986d9070d51161878097027d510e00d802102255106346869119b10c0637f8cba82a70c040a9543782ce14420c8c055032206c25c8cff507e61bdc2a28b9104014bce2d6816525e54d762d3935ca85b16bc947405382fa014a9f5c5b109c612d2881c5a702ce07b2779c5ab01923bca0d7d10302ba06ba9efc15d01763bd29ecc091038d4f460ae9038a76307442e2539ba3021d824e0c2231381054e063812c810710742c9858909de11249e887a902a650cc06c8083208110762c9858909de107406f84b4836b06d422748b7894a22da7ddc3511f754e4e10a8211070117ce2f9942ca67b077c37b83f30771364e6c98d8b089633c2671c03119c54c8e3008670a62316cc20c84b2a5db0e6c780c09d1e014aa671082c708f9498e18f83e31de20d8492ec24307fd495e08e81b09c5f155418e87f7102e1ff43a582ff1f563e7c0d483e91f52077410180f11c5e26f4879812916c202ec42490ff24ad38be1f481a904063eac0ee8e2f24af044c36c8f38a43713e428c84fa9c5f3eac0ee8f9f050e0fa40d482031f56165480f84cf1c020e946ed4da39c5e368a8fcc21504260ef28c5c50706693fae247868b08993cce2ac916a9e1f03dc9d84da39b462c3205ac0b5022538be35a86b9168138ae694811d19e912067e784809bf73ccc0694da38d662c226d0c5d127b127e64fc820c93f7066c7f549f98d6647e24f9c1091f15279e6d183472679276e1a28e2a939f0cfc6a949c18612448c13680631d8d021e0438093136b009c7a592ec9347135408a42af8bf20abc855498f9fa64012106c9f3041a368242ec5b1273508364f989e710ba4a144da820d13b6155480189a290bb27e442e820d13b6263c0c987ff134521764fd89f91346263c0b28fdf0fea1f0c7e989cf10ba27024e7c3d1134521762ae820d13b6064c0db807120ea18c44f99123139d083610689cf13f60f3c4d1420d93ce27cc1f1831f071621746fd820d06c137ee4f3831f13e60e2c1f183b3260e43e40f183ff06120a2a6d9c53721c136a60ec93ea93f327e438789f293cf279c4d183c913f5368638789f88a530e4c92b44c98ed61dbc3da87cf0a52132269ec4e328092e46269870c8f932e44a1744cd8ace06a436c83f52022404ca178f790b1e17342a384cd0f912e4687081fe859709dc1654789833e021c7804751845e19bc16580db81b6038c013471b84fe1bdc36c83b91e723d2a214c4012315105e20b8de105260a9c1528428882f105c6e082ad05320aac214cdfb1bae06e46954417885234ac14d82b11bae37ec8718d6d082e4c8a214c04904860c3c6e691791e1e35b41748dd6882f0bcc1218dcc874736641a38dfc8693115c214420787460ea46ec416f8c8e082a066c0e5015607f2061c0c306860d1419d8db28187030c19e83471c5d030e6d0833f1b5103065c882b1053a34f205fc3490a1a081c2fd84010182088405f80090e361eb43a88789019a05ba05fc0bf0186105c0b740c18a1a10043ba87790ef61c4c3a887ab02de03043c4505f8062417c03d51ef8352407c2ca8204a00b156c8024f5b8ad23d6c013808708c146063c68f29039e4f7a8a8c4eb2301437e0cf810503f91ea604c85690b66106422484ef20de11840b98f5b01b243ea20bc7a9082d35061aa8d40a1bb403423fc47f09bd42c600b801d02253dd698882d083cb054c0f24117822e02642b4805925323c040e0819b216203747ba8186a1630264186811700b23c040cf819b286e07042b492991eea437c0068186a03b166c2ce85a115b9045e04c830d022e07e61078211073a09aa08bd39901320c3408b856903f2006c2ef80210bca498c92e8631253a0e7494c8f01038250dc8a8818b02ba49b4990858721622f9c86f868901761c341ec8bbd112e076480e50b1928a25fc1e1890e97cf2f9c46a505fa3de087280ec8811146437445241f9813242c40fc92a9033e402e1ce901c97db1ad4368939297cf15542cf85c30fea1f0c37286df0d6a0ed25dec5a1227e1d8c3f985c483f30e7404c830d029213a4279813f2162140c08b8f01038250dc0c5819f034205ec0bc900b004e)) (q (ReplayFast.packedGroup 6 0x23ac4b7897b022e354a860d0c92112216c2de84f921820f244b7897b1aa7354c4b550c9a11216844b985550b861fc47948bbd24da16247eb83c91262445446a50c18ad2101c204809d08c14226844870f12e5422645983c912fd41963598978a05b0384339502b82ba059c224897a91d70f241e288eaa00b03248814f77a4f63dda7f5c3c911a93f5e1f690b69eef4d741e089069de703d422588589d9721ec359887e9c5f18c49354d539daa1fd483f87f30f42166c2a9843508da103c7f591c29a7b064c9134ce18b6649b25dec5050812158c92d4b838bca177c344944e95e31acc4b049dba49e484c93a48ff83b223fa4bac3f523dd25ce44f83c912cd25c67cd908892d31e348664959840e37ca49fc1d915e1030693080c09247276c6a94901a1de2db242dc85b12b122962b1851a90b7216c4ba487990164df242dc8a50fea3f4c3e1870f12e6155449f8407170625c45de86ab0d6a24045bf887919c215847d28969124623bc368907510b618c402d830f16ed33862038b7f10f224fc28f8fbd02ba4784485819312452296452870f0f4625ca5dec70f12e6155449f85e50bbe1b8436889230d124df25c1c8a50e1e25cc2aa893f0bd2142c5de8b8302da059c4808879073246d492987f50f860c7c7d186d112452ef63878973171315540ae90c897071c3c9238972970316bc936493f92ea24fc1e488a496ff158ca224b7d83524aaa5bcc55320c92dae0648d6496bb07442e14b53831e44f257dc6090bd92a6e97c925e945f0e74780454d8a9a18e49f649c3823e33823fdc1d30ab6103c06481670ff523a61cc88e782f640aa402c5e306651f7e3f683328f7b09ac3ef82748aeb09046864491861e472a114c67d01e234f204cc0790c723fcc415882d0f7a1d7480240738aea02645178a9b00e62bec82d822907be2daa114c09900e616f4a3a407380e62d741148f9f16d508a623e8a9b07822d4c24888e9138601cc5ae81a90db20fd41c6838506463ce404c8a2f15363f7c3fe874b11d6239c1018f79289e2014078811304524f9446f8b790c7a38bc8e948e980e62d741c683f5013228bc54d8fdf0fee205c47588e7061e1cd4a278229011a19f48d18274892301cc5ae83f515360f045a9838d08e30bfc1ff4073813228bc0398b8308e2124457d407388e22bec03988e58e1e0112248d47516d60f74a3844718aea0264517847116a6064ca39447180e61244238847c8aeb498c5c1449188fa124454d8099145e1c3c5c18fdf0fe205f404c8a2f1fbe1fd43e18fd30aea2de42b084211eee147a2bac099145e155c2db83390aea016c644457583261b4483a90c10a01124654d8099145e064c5c0926323ba2e0a238c8eb11ce068a039c099145e498c5c185570b6e270c0c988e911ca1b444778b7916fe2e043f1856116fa16747658fd70fe21fcc36985bf171205743d0807700e61aac28f840d15360324779815f092215d423891930fc12dfe04c8a2f24c62e0c0c991dd153502665de8afb08fa40b45ae819d24c62e0c5bf854b0132270c47588e71daa1fd43fb87c3102e0fb485b82030b2a500c5a9839921c214dc2b4870d16f219f487dc639225140b623e8bbd15f606749318b8316fe166c47588e726520e4c1f48fab04062a6c5bc90e10b8214dc3f983871dfa01a48238805275a2d4a5decb7f24c62e0c04c89c31daa1fc47949165177a2d7454d8b7f24c62e0c41b818916a52ef65bf9263170602644e192eb1da92dfe04c89c324c62e0c8808afb177a2df4a1a87f1205a2dfc8c08a9aa05b02644e1910115f6498c5c18bbd16fa50d43f88f291702158c8168b790872140c92d947a977b2e048168b7908922a6c0bd8b53177a0f045b54bbda2022bec5c0902d16f22a6c0e7926317061684224817302f205742d984190132270c47588e70b8a2ef43f880bb1e5243ec2708b7f003e383433e819926fa2d72880cb81205a2de42b1819d153611f49428b6b22022df49ef8448a203074c9318b830132270ca1a87f30ec640e41e0815d22022d4a87dd0fb1eb540b69318b831fe22a6c8168afb08fa06742b19285073a2dac0e293df82f64f7aa22c17b0a3d40b68168a9aa2cb46645b5502da4c602644e187f11e524594a22946b16ba4454816546b872611f2a22c0991386158ca3581c4a2cb498c04c89c302f62d4c1e0902d88fa40b45b5409981322d748b28f9317014f7e1e08b52a2cb498c5c18a9b03122d4c23e809916ba402e18793ce81332a6c8058afb0332498c5c1809916f2154c23e90eb01e20e748ac93df288902668058afb08fa15a404c916f16ba06649318b8322ca057454d855516163bd4a37c0f1017651128b7c39322dd459604c847d073a0702805c47d033a45948058b78a2cb067423e83ed040604245bf926317062a6c2d088eb11ce068c78b8b8101e242dc2ca84350b821fc43f9878d1dfa131c823867d16a61c341cc817722c94826a008ef0a05b2e0c54d947d16a60f9c37b855511d6239c2d0925303121fc45c08f290a06158ca35947916ba0e4c36c946f24b6511c8168f9716fa01b40bc8b7f0b664822a3cc55528f151f62aa905916ba2a6ca3cc19928ed51d65178afb170651e4a3a8b531706011454d905b20b20f845ae505987ce4162a3dceff16b951e623e89c315f61c3c5c18a2f0aba063c54d947781e6) (ReplayFast.packedGroup 6 0x198646489788a2f13e402c87ef0a2e186618793208a2f13e402c8013004a06043f79321004201642f280130bae096c18480e50ce60a2c2f485d70d860e8c9028d2711ad13e638787ef080e004c20585e50812008433087d90ac221b419c88c700b64c84184826701ca118427c8619243616cc28b48c78fde158443683390e1e101c009840b0bca1024010845f09f2186490d805b0b664c8418480e50a2d1f662cd81ef00360084088885b080e004c04f8ea709f633ec7078d711de6382a330c7ef0cc21f4e1f384908ee7057c38b46618fde0f9c43685370cc11c562f285d712d5130e20388b5118e22cc26186ab0d6649d445544c3913e24ec42d859b0fde1c5446388b3123624fc07f88a3114210d4431818f08da101c010910709861f643e9937f0ee622ac0f881f7249e49d486981cd07b22f9a49fc71510b624ec45084350b36231c459891b10c6063c42280f5131e441a49dc8c711661c5445188b50b3607bc42d85e50042175c00d867124e2198c088884501ea35d248dc8a3116a17942f485d7170223ac3618671261123ae20386ab0d6a1acc4468b7f1155231e42d87150b36228c2aa938d024d1c5645a87ef0b36216c2058505118e22cc48d8863274a063c3f88f290e2a21144758e0d0b66073437b85968e2b231c459859b123607bc42d802100361c5445084ef023203fc6b84715916a4e943f8878d1e52218c0c78714923722d446388b30b3e166c42d80130bd2009401085d70036338436192a10d6623ac93788a10b821fc43f9878d1f3603fc4508435098e130c2bd87011aba3a9c3468ebd273e3652475c8b500360084012801325421acc2f485d70d86166c0f7885b0222211446dc0f51af1231e387889e90f321e43f7480b818e04a200fc683003d1fbe3f7885b0b36231c387880b10e2225c4a28555129a167c2e1893f0fe1202e44b89450aaa25342cf85c30fe23ca44058853039e25341e783d111f2236c1cc830d07fe4f3c1ec90b91235202e2aa859f0b861fc43c68f2927e5166e405859a90ef493c1ad92749017202c43b85450bca177c1f9938e90ef3fd4405459b8b361fbc4a2870f1269166e40593830fde166c94288771fae225c2d08589129a49b49f7894290ef4a143f786d11706246a2cdc7ef0b3621dc49d8b8312361b444a688e38b3e233631c86d291871b440c987e086bb3ef41ae851a90ef0f947f186618bca177c9c7459b91860f942cd86ab0cc23f8429c88e3119a21da471c3e5092249ea330c59b0cc249ec43bc56110d9198643b859b0d56230c2aa885b080e004c0128021003623ac47185610a32147c7de815d0b32170c3f987f50f421f0c7e98f0b104e4a7c498892108da03243304f0b8aaa480442848e38b36004c01280210036238c95086b31169238e46188770b363f7c3fa8fd30f8623ac76b892912f641d4280863100e2448c1e888e29daf1acc8a6893090ef166c2aa885b10863b2c355851910fe218c43b859f08da049c06487f30dfe481a2cdc8c30b361584436856107ca077c20385e5004a00847cf9241288623345f3851b012a40a41458f6327992f9e1aa835b279a3c2a466c4070bca008428f8fbd012a40a4145834d279921b62038013004a05fc99d851e8b37230c4368f9f0b362326494923d1155166e7cf85550b36232c9eb889090db230c2aa831d0fea1f0c2aa8f9f212221b2461c5550fde21c446488c29197059c86348c98fde23243f789430d662532464c6ab10e2155420385611f7a225c2c48fdf0fea1f0c7e988271f56246a463c7ef1269230e46185c30fea1f0c20490911dae449448d86cd03523d3c4a1906d112d230e2d08896904f42d44139200917b3f2c440c5451fe9219618f838b2369202e44088c7119a17942aa87ef1186177c2d085c30fea1f0c7e9871107ce202c4328689080e004c01284090042006c9be9177117a14dc36690750a023fcc318807108ca2322405c8c70e221fbc46183e7119a15542d085c30fea1f0c405937d22ee1b3446586391c5e2322465c8d50aaa101c5f386dd0d561acc5bf88ca918f1c3c463496ba4e640b44b54d53839e07d25bed1f71bd525ce0f5812892df1c3c4aa45258b3a149429591a10b8525ae203840b09e216c425a493f9e52245e0c781cf236501d62d081cf01ea01d42b6946291d7008400d811307dd1fbe4b990890fde0e842aa88b50b3e170c3fa87c3078e22141e1888d16f2004c2f480250042175c00d929f072e088c61a92950d561b0c0bd90b510c51fbe4b790890b4225cc2aa85c30fea3f4c3f98efd002600943f78181079217a42eb86c30aaa21fc4bd914d1eee24c41c5932d11d51fbe42d908912e625bc1e4893f10fe16841e089170bae179433881d3080e23ac4b585610fde057428f86ab247a24c45bcc3eb071628be18483fe8fdf15543f780bb263d24fe2d085550b861fc479481d3080e102c2d983c910fe0f0448b8a2f0fde02ec47584b512d615843f184ef1262218436c893f16fa23524b5c5550b861fd483f8ea712d618e49fa8b78945f16cc8158ff712d525be84485a112e615542e187f11e521414204896f0ad2496c6a991151fd606745174d53879224c24b7c973211225bc6a985bd1d4e13ec7078639079225aa6a9d26f1d4e177c00d839d012e0c3c1ff827307d609024b7c85b12e6422486490c10792))) (q (q (ReplayFast.packedGroup 6 0x135e1d08f1c88af140c243848d19960d263028348845f0d8c0198cab045e1a3c653422f86c608bc019873a845f0d8c0198cab042e320c117862505be3282151c2a306c6085c64184d7051e00cc6558f6508ad0d8e1b1803318b6318466c869119b5318662d836300660bfc3468e6498bf31dc66e850d199112e6019944086c702ec62d83630066317c25c825f1985317e15280bb0b06316c2c58363097600cc62f81eb18f21a3463b4c5f84462a4a62dc2171707243c641473b99561a3465444b9891a1a34665445785ca317a117c2130a0e141411743638b16140c2c191530ea6115c25c42958426141c282864f0c1a17b2117c64f20ad00ce63582171906084c019822f2212453c17f80bb05a20a541d0828f18da07ac39d82db006631b410b8c8322120a3c8a783a106720d8c652473b867232841b1cf3f04310a563148f1b1aa20d9a117c1eb052a0a940198c6d042e320c19c83631ea21ce439d88030f3a3acc6518ca1045e0f5e1d083d286c70ce46328c5f18c20864117877907421e741e9429585ba3172117c6291dd200545c14033845e085c64182130caa3274019829518ea316c88482bb190d0a5615283590426195417f85050a06142429d853303d60a541b18223152e0a2c16e850d002a319c8a98753060a0974890899686c70b74634429584464422019c2a5045e091410b8c8306b20d2c19c8cb318de32b40f580332212453c15d83a11962053c37f83d6806707ac1528295074200cc6598cad18c2053c7a8873d0f1d0a56111874e845f0d8c65f821719060bfc1528295042619542838505045e17b431482db195d0d8e10b8c830426195464e8cc106c60aec6a543638caa084c283850522121d3c63283ad05ba0d8c65786111a45327628385050c3e181c2f64c878d2231da62dc2dd18b520863248820852b0ffc23e4217852a085c64e8c8706960b54652c70b1949085e64e8c87042e09dc17f80bb0a0601649544c8785aa1c2c65f4c6d806a00cc636437f86fe430a14ac295190d17f62fe8220852b0ea42c7858d04ee0c4c1dd8c6b052a09dc17f80bb03d62a3411182c69aa3141c28291909a971a446614d238c5217b264ec2d91939342e16c8c8299c714fc29981c8992b140c284931497cf0f140394b818c3e2e020c2c1bd03092e0e1c68240969f1acc5a74b818a0e1414300918e954b19243444a8f809e060202ac055024201ea4e7c047154925160208944931f00fc282850901524f2a26bc2a3055232a2188c28f062107ee26b81fb09a125b600d8021021d25ae7d7919892c715a404e8f9c89a314ec2688596881f308c2078c309247005c00e810e8763273c49143af87620eba4a2c155030124fe6918d509277077c88f480b860e202a495c30510ad02fe0548133099e514201cc039017d21e6182887890eb169443a45ff807a17fa465c54b119524a62ae920092430684a23491f8aa250da48dc2a32155243e15d8f40829f0d040a749078c923efa480c07119c522de09988b6825f04bc99948f38aa24d72242c5fb1eb102e605c84848e43422c03a446f8b521c82201c5bb08051016202846e91b71a147f648d78ab23fa2464c19325cd231e94c93c290fb10048ec487b8a9e41e2265c3f109950226005808890f303dc95b47c78b3a1f1a43ac54f2085219e2ae8ff890cb155c7ea485f81ee47fa42dc1e31a1520362d793648f4b1a5c6a58ed48e7f168448046f9833a3c5c39a4647807e45e224fc6f9093d034e32380a50f4a1eac3d68781101a1cfc105866b0792034a2ffc5ff151e087242cc5f91a0921362d993fc900f084c00680210166173a143d287050d1fbe70c87ef0d1a1a3c70b47ef9bd61a2c6f4428784020774143466196661acc598459b8b42491228bc3e50212490227cc4f12515061e0c38027033e201a261d22b065e37ca0b5c5a7018a05ac0f6407580ea4e0c03a89670b36130c03a84f912c6101c43a8517249e49d40ae86ab10f24bbc48f451790ea2584359902e89f301d44b1885b0b3601d40f785e90042175c00d8b810d860114088896712c2215c35988da86670c7c928828a80eb1fbc1f38075092213e426185170f461fd43e185550fde0f9c2f4802510f20ccc330909124f640a4936466191e60f3c49840758986145c3d187f50f861fc479485a10aaa1fbc37b84f90b36073c0f7885b0042006c0888075109a06243308861041a1d5c5de88508cc31e8c3f88f290b42073c07a8f971c1a198436c8199126121364268f971c1a1b640cc88f280eb1e8c3fa87c30fe63e6c3f88f290b42155437b81cf106e216403a93e11f2e38348a086cd033224c4490901b19c21acc49448598aaa101c43088510da2217c7bf86dd1c5e216242fc6ab0d662dfc10645178e1e25fc27c859b09861fbc0f7885b0bd200842eb801b0a2e044442f80f50cc2243c1cc88371256066464a896d19c21b0c4338d888cc30ce435a933b1af1145e4bf87d3079e243a27cc70f0b36130c3f7885b002617a401285d709f21b0c22e818110f621943308ecb031e219c3d18b0b0fea03d402c8fd31dae0834494830f0da2145c5bb4867a0ca25fa330c87b002600940c085e90bae1b0c02c918706ce088c330887f07a2219a330d02f0cc121ee22e927b10f621f44bd83cf120d21f64659071121d21ee43e887b031221aa3ecc2231a11) (ReplayFast.packedGroup 6 0x70262dc68320c5311e08587d092b337041a18d98840f256410383a51ba931161fe8df6976f03cc0ec8bb703e92bee0cf9408941b0d1c848493b82da144a479cefd11e5232618783fe8eb3059c3ac900090f711e484046cf873a1b3c0e047418a1a1c02293c7410e8e3ca43fb852703e11ffe813887a8f4f3f4c464815d125119ae2fb86f30f4e19aa144c28b233a0a240f18596852f514c14b47eb8fd60f6c1f08b1e8fd74d5c58847b187364f6239ed04108911cee93a8ee726d51c0e1f9893a8de717dc01b84128d8b02cc08946b999f635c40908de68c5f379c67d81231a6115ce2fa8d048ae31a0c50644b98b6640da244c3ed25a90e263608fc2859702ec1654375847a0e1a18ac16d02ca299a100c62b071106ee10081bb079206ec10086f7062a0f3c5ca4315837608042d686f70b2a16443748587062a1c3c5cf85b70aaa0dd47eb8aff039e494c3f987fd1dfa3e6c3a583d1168e12e45ce86b31eae143c244870103d610345cc865d0976038491489c689731bdc2ca8fd715fe073c2aa92530fe60f445a387630de616442c3836502ba3bd405d84b9172e0d940ae8117138e40e45cc851908321b1430484ba8973155492985630fea161c37344579da22e121bac6f7062a06ec3878b9f040216545198fdf0fe61fd477e9025173a0dd457f83ed23d61bdc2ca85870fca40445c243758dee0c5410081bb0e1e2e7c5198fdf0fe63bf48128b9d0fea3f4c37985870e0a0dd47b7815d282d0dd60c78b0b01e23f7c3f88f290dee164429a84df122e2e6a18ac1bb079e08060dd86f706ea115c54f8ac704022fb4556420189721bdc22b8a9f03760c541008a070d6a16547eb8a7f0de616342c386d907d606841c98f7d1dd62d5c00b801d06ca1b1c2b88abf0ad20eb4851899d1586044407a8d888ae31ad431c8ea889731bdc22b8a9f03760c541008a0706ea2b1c3798bed155a0fac1c989211efa2d5c12a81c088af12e41ba8aa9037615542ca83150402280c7eb8a7b0b3e115c55191e3234e2a7222bc31506ea2aa40dd85950402280c7eb8a7b0b3e17043f88f29078e2a2422b91151539115e18a820114060fac22b44c392d64e921bac70f062b0c54550420184020dd4550870f155112e61e181ba86eb08040dd86f706ea0f0c56343758e1e0c560dd86f707862af20b4c16915a108060dd86f704022af41e18aa0840306ec37b8315153e08046d48a7a84030dd40dd83150dee2a7c54e822f040229ea117c1d927b5080618a8a9d0da2064c0d682010de616542c383ed045e07fc35585391ede057477c431583761ad4100859f0de61bdc2c383c3274a4b5c3fa815d0f863dbc2b08f8f157d08be2ca858703fe48ac29c823684031b1c0dd8201154e1acc02d8dfc840306ec37b83c3225a2b120ddc22f062a2b541c88201045e06ec509855d062a1b643838ad50de61bdc2c885870e1e2ba48968ae71fee2b6c2b084b91ede2b7c0ae8b57024e0e143fa818b21b112e622484190a322d5c36286030c120e1481d8539034a3dbc0bf8769106612ec2328adf15b618e46ac433182d21ae46da4315840208bc37b86f306622b2455d83150e0e0f6c6f941bb8e0e08bc2ca8ad51fae2a1c37b8ac904021bcc2c685870e061c3c5748555077e01cc22b85bb15920cc455d819907ba0c547a286d11db232f45738e950f2e158c1b281bb1f8e1ec222bc393145d08be22b84b9033a165411744b98ae2080426186f70e1e12e22b8c2010dee15c42b946258c0a180c7de457188ae080437986f70b0e15c438386250db206841c9838516ae0d942aa92530fe63bf41e090471831189637b83c117a60f8437b81cf07822f4c2aa90b91e521fc492945718402130e37b850488af15c422b84c304021bdc0b287ff031e15ce1e08b288ae3115c10084c302ca1bdc2b8870f183647f45a1457188ae080426181650dee30048fe8b3288af080437b84570a0b0f0460044578402130c28286f707da1c3c22b8c1a8a0b1bdc2ca83c11fbe1fd47e9945f20222f4a261c2010dee0f0452f44b98782306a22bc6f70b2a40445fa831507b6130a100c7070b2a115c58686f717421bcc37a901104022e4c198943907b6256222bcbab1556115c52086f709722e8222bc50508ae2ecc3838bab15561bdc5d086f30e061c3c5e285a10b821fc47949115172606841c9838516ae4dda282c4571756274c5d986f717421c3c5e2896b1fe112e63878bc50b421faa22dc3df28cd115e5d5870f17562aac37b8ba1178a1e8c3f88f29281e1bdc5d087a30fe23ca488a8b93075a2dcc52043ad834215c21bac59520210d962b18f6e86c70b1c71080728693089c16382c90cde039a151d09f0ced08be38381fe842f14248c540d5871e071a019c3630066085c64182130a0e141429d853d01aa193c117834906ca15cc151862f15f60d9a1b2c5070a064ba41b243498066163429e870c845f00cc10b8c8306c608bc06a42a38a0e1424151422f8c02163428385090a7a08bc1b383650e1a0a8e1d68375066d08be28385030d85035619c836318da0a8c11782190ef61cf401982ff01760b4425c83490176160c2c585030d1a31e466981eb08ae2a4c06a84bb0246116c623434985fe02ec1688c6d0a0631dc0f58cd10c4a116c1a48c45090e048c06a46258a062a5c2838cef18bd12e601984b919ad)) (q (ReplayFast.packedGroup 6 0x30e6493928516820f9c58c8bed161230e41e88af698730e645174b598c62448a4a2cb4116322fb458449279ffe24963d187f7102e1ff43a587f50f862fcc2aa83e7124a249c2d081ad128a2d64106830501e643ac09593b10a5e06540cb802b017a1c4c3958bbb0c7201f25ddc6990dfe1b725acc39907fe0c345ac494597e60f3c5c74315862a25145628ad11f3e2b9c5078557150628fc0c787f50f863f4c1c181b795ce0f8c45586c7154e1ad41e686df036e2a5c318807100b20c2413a8eab044a243c38d4945977625145fe4beb87ea06a44a189412022513c10187350cfa03c4084841d182643346034945862a3e7c5dd8beb1289309e1c68ef097d7155c598818f21d60114079820c9777251418a85bd14da2eec4a0894317d6309c0d48c390db25194315820d1fbe1ff43a583051f1603c40e8880b01762d9c18492248c571b640d481a313e6404420e858f0c5530e65dd8adc984f2eec4a28a6d164a3f7c3fb88170fe23ca40c7855721d603c482d891705f20b846098eef2686301a5f5c38b15b92eee18a8f9f17752f8618282fa97770c541c1894514da2eec18a477382c61dca5ddcfdf0fe23ca45bd8b0921e203c482d87f7102e4df433e891705c22eec7779343175d2dee7ef8b7b02ca1fd47e9941696f70f3c5a04a3d839a3eaa4a2ca67062a296c485ca75079e28f41c1cb7920b10c56536831507064e0a453c0d920e50e0e1c188a718322b145e78fdf0fea3f4c3e190750a0218c4038912307a22d9a453c383114e155c5f98a3f0fee205c3f88f29156e0f9c37b890b1632077c3818e37128a2d661e88b589217155c0c7905b21d6242c17082f926862f82485c557031e43ac48b80f11dde2faa453c38316f62b9c17ac557147e100c54183e50fee205c3fa87c30fe21e4c0c986f70e060c4c368907506de0db431882f500b212444e0820d24962a5a201c7f51fa61fc479488a70326155c19c86d1121614041f0840296f72dec607c3e503be1bdc99e87031c6e251445e88071e592f960c986d12581129625282d0976b105c0394b7b87063f7c3f88f29166f424c1f38fdf0fea1f0c37b90750c6201644e0841715ed28ae8498b408707296c5338a4d07060f940ef8a0f14ea1bdc3818e37128a0f44515494580b20c2411189c11a1225141354383941e29d42de8a1f039e11741c14315862a2a9c5738bed156d0c5659b831517e64bcc5c743159fbe1fd47e9945f17862ea47ef87f51fa6517c5ce87c307ce1bdc8ab923d20ea1404318807123822c240ef8e3704e60c241e88314966f28f453a8bed14992b7660c8ac514b64bcc5ce4a6d99522ed46138c3b15ba0f445bd8a6d16f22f92536ca6d166e309c61c8c0f19a30f8404a4ca998760f3c56e4a6d94da303c61ccc3b07922b72536cc391ef629b261ccadd03be334461c8c2718764bcc5da90f917ca334461c855719521fd43e18fd320ea14043188071072e448c20b8b7a99a31c3c61348018ace45bc40080412131332e07993f119933cac8784cc199820ab41588d42998335941558e40997f0b441638765262d0ebe05c83ae997b47ec5a44cb387d21cd2658cf3706b91cee2d7855f22fe189439d4cad8abe4c2c3b2873a8663455c3638330969f159c0ce81c289a316c481b40b580d614ec2cb84d101690c5635a8b4e8187085410780c282d30c540b48a0899572e545d583c9154132a680e85c2994f140c3b480ec994b0e748ac4ca3872e079a650cca105320a846e94ca19b7e0a4c6de4c9d993a353c1538d5a993b0ac41528e76991f0c947a14c87881a4b0a514c55d14511aa63548e550542388a354c2990526389a315c56b0c55008e008802303024b222f9c1cf031e17cc881432d8bd61b54013832d0d5131e62ee86db256131de9c989f3188b01d439a4291a3ee191c1488dea8c8f47dc6ee42918522371a066c03f0c8e03322ffc04102fd0aa61548cb486ef14fc29e8384867f016c13a42898ba2442a04ac3e70bfe370c1bb8e05012a0a2470486ff00e60c24111822507fe016c1ce8347067e366c7a38df285130f9c62283e70bfe370c64786f706724bec98683b320520edc6f98df70512078419e839d044a05fc6cd45ff87ce31dc18483ff00b60d142ff8e0898ef0f9c1bb8e05012a01cc37f8e090bfe311602d8df6920f1b447bf45ff9bee0cec1a183911be6366c0aa8f6286ef0f9c37b83770bfe370c15d82c107660ee41ff834b25f63824112805b073a0d1ca198d9a8bff0f9c62283ff00b60d147048339067610dc3518df286ef0f9c64786f70cee0ddc3278289094e38021bbc3e718ee370c33b84871bb231e432489070ce6174430586891bfe0ddc6e78e0105d2133c6b7437787ce380c04a86f70bfe37dc1bb83b28bff3b1c03185ff089633e263cc3e70dee4df470382eb05e2373c7f78d6e98ef0f9c306890f0ce637643248e0705d60b646e782431bc502561f38c771c0a31e44878c7907ce31dc702828f191e376404a829b1a5902561f386f70092079c2488095230531e61f38dc318f20a646ec4c7987ce370c63b8e0503720aac6964c7787ce31dc1568dc298ef0f9c8fb828f056234b4056828b0ba6465c24891d498eb0fac4904c6f87be2eda0e2c1c503364a520e8c1d11d9931b67d281a1241131a62d8939698cf14641aa844898cb19f4a274c6182f6) (q (ReplayFast.packedGroup 6 0x293422e8ffc8d7b008c48581e8866716442c983b6804716fc7ef87f11e5200b42da81e916f6008c199894521262e3a199c1e9005a16d42df802306663f7c3f88f2914562fca199c1e9005a16d42df80231fbe1fc47948a6d166e3f7c3fb88170aae0ccc58c402396f63f7c3fb88170aae00b4536802317862c24199d05b031e09dc875402387ce0e2c7d8905900460a0414183770666175c99b45bf967e16fc5f88059188229cc1e7896b178116fe01685b503d231044bc8977079e2f041bbc38b07c60c7c1bb8fb10db24df482c902110b619540d583331c524b3c1af82cb808e47ca13bc66315b907a60f48c1903d20b2c13b8ae6859707a457381e914ea16fc0f48fdf078a1fd47e987c3059601cc5ce8bf2859700b45368fdf078a1ff43a581d3071601cc165820d01920c1435e45bf83d2310213dc30d128107a60f48ac504f60f0c553427b83d22b1450788ff04f616fc55b427b87161bbc0168a6d0b5211741f586d90cc6049c3f987f7078e3e6c40b8a970e021aac13d81a905960e14106832104460d9c182818100822d6434c427b88ba00b453681270fe23ca45078b73150507a647f827b11fe0f2452d8fdf0fea3f4c3e183d116ce07a44bd8b9da0ea140431893f483d30f240168a6d11fe296c7ef87f308ba07a41e88b670cc63e6c3d085a907161b645ce8b2503525194165820d0192477c2b7815d0e02088c3559034973b00b45368a5b1fbe2b8633187f7102e1fc4794905b21e22b7617082f90d2909ee13d8adc92f70f245e741e98b5215f40e98a5b1fbe198c3f987a103d2125247fcc1707922b92016c70f090e00b447f8c1715ca25ec5708b9c809b01345e04ae1a50a2cfc5708bb199a22fc2570c39907c631b24bdcae1090e00b44bd4ae191fe121c0168c1715c23e7c6074ae1890e00b45728ae1173b2f041e78c4095c323fc243802d182e2cfc04a83e107062fc24bdcc4115ca0f3c5e0496b87c20534849494187d20e2c1ff480187260fa49c98800924318e421a83051e1d23fe3878487005a2b94369c3c9188105363d3876c818b066447f402d94da03140168ad10da6053455b8751150615548cf831c8ea322a4455819d07da42dc1018ae70b3e1b441e18aa7073243842b488cd15ad1b4e5078ad1029a2adc57385bf87862a9c368859f03261b4c2df863100e2448c1e38a96829b2b44573814d041a0bee1e383c3152e2a9c165c30d279d05360a68a8309862b9a0a6cae7115222ac0a681a320223e2c4f9841d01e22b8456b8683086a42b4803414d83520fac36c88a9115608341658a0f072642dca2790132456080c7bc85931e721b3c95081130fb6053402784cf09690b2e0d48ae70b3e0fac36c88a911560e8476687f10fea1ff43c287c320fe1d2c1e38a9707862a9c1c59465070a08cc190832306123ce4111830505962b843a88ad711ae1bfc9da42cb860a1a0c07b8c9102520bec32e82ca8ea33bbc9f488df229e1d42016c0c5062e0314016881f8fce0fb4184805907fd00b6016820d018a1e8c3f88f29079246645a0402d818a00b43f3c3c50de30f24039402d805a031418a83eb07264f3218ac7a30fe23ca41e483148c5725ac3d144778246378218acbf3222a2d02016d383005a031453683151fbe1fc47948b7308ee09ec1e486d907d606a41c58385064651948248fdf0ffa1d2c0e985bd12f618ac10683c5060a01cc1118309047a1af405d931f06c6193c33785ec8d7b4794096815d00e21f64891447787922d0218bc3c9186109ee1e4827787822f0a016c0c512422f6c13b833914ce3f7c0c987f10fea1e4c3e18fd312b6257c1ed923d0da241d4280892906da0dc431b8633005a057c18b823504f60f2435e427b83a616841d085b7103e1f9c389864104f61bc40508477051a32042c0492192420f245f94921862a3f7c3f88f290fea0f6c49083ed128201643d34941a2ae37da490c3c914550c561e48a7484ef0f045d440c5862a03145628ad112824a141f18a830aaa2e74106830501e60c743f887fd0fee1e143a5881724524df449080bb15ce19f411992490d2a0bec54b865d04ee0c241664b9d87260f8c464494195a22adc9428a830aaa2504106894397623bfa4a0cab707ce1244573859f0da22a9c35a8f7f15ae0f3408b8a96818b031418a8a6d12822ff23edc19d1ef21f6a4a0ccd7164a250c4a085a10aaa170c3f887f50fee1e343e18817173a2f3c9948c070c72513c5f58cd8973b15540ce894312820fb47eb80591e0230641018595180e1d5c8708639173a14dc9d6870d0346336633e91290419335e5fe8fff179e06841c983eb18321b647be94650aaa4e943f887f50ffa1fdc3c687c30e96205c66b820d01e60f441828b0b16ce04ac297807116762e745ac8bba99af250c4a083ad180e18e46698c1309ca383c12a824f194a051c0a4815501be040a669c0ff219d32a67cf8b30818b03149c14c3b879e30c261cc4df00e9031618a8c39018a20dc9428baf96820f3c58440c598720e4c1f18c6d18720e8c106804d018924161828dee92070c1406393b0818b0f8c2d0890512061e8c9be892101e60c143f8867d04662c2c9d88c910f0a06540cb80c5018e02f417d87170f0605ba1d1c39307c60eb40268baf0f464df431c87f70cfa205c2388696809b1b1c1c983e322e60e8c7be804d2095) (ReplayFast.packedGroup 6 0x9fc04342118422126238dc3f10e35105e147841691871574461412199ce38ac09089c294cf06741cd88e694b702bc9d340d583420352269c1df0dee0fbc269937c883f1b0420f9274949b1a0c8b14a4783be2e42515c6250c7d21360be884c943f1dac3e593f683c313c42d7850308f213449a781e1114e4f4c7a54a0f863e42724bdc6db273925e6204840b187125de185929692e742c4772496b82b219424aec95d2461257e023851e92bb452c2e2466d8cda3532325c64b0ce507f60fe85cc924b06747d3915100ea24924adc39b012e45124a2c38d26e1249e2dc9166924b405c0138177169d24360f58b5c91fb23f41b0407f833e01fc0e4490b82da059c4c348ff8446494447ed04f06bd237627190d091b713c49d042118422083c13541e98ace0e6c0f448c78cde45723d8c1770f6122ae33e8544900316c427190a68f2306a49d4478f82123112391c5a720023e2448f471f8db20fd492c45459f960fcc2a2903c877b0fcc0ef83bc88eb177423a46d391be045235dc07128950bf607b82fd02561a5c119807126a907f62c481fc898b05b435d44758bc61a221bbceef148d0dc60848f10864b16d426943178d960434013427d8a66134211ac56707ea3ea4808944f285e3c642c78f3b24b508a634180f7219904a62d882fb0b9901362978b0b05c21cfa016c02d004601345988f7b062d0136011802d009a011410681cf046a2f6c84982f50eda1dbc53687c30f2a1f3c3a388170b6206641f086d1008a0834182856712c22574114836d18420c4c2768129185622a4a1893bd1f9908d6011802d062e20dc61d8ba88453066436886391fe6208c4158f29102e38340f88697045230aa0afc30518b5053e1bb8ff482531a0c07b8695098a04a432e905c805b008c3888023005a2f6c3688a67032630c44b0895d0da6053c0af820d013240c46108ba9046a29b443c8c2b07a21c0c99e847d064e0c941418281255d08d6368815f041a0264610856503be25844ae85b109da08d461593e90872200211ac3050d0603dc11a882d1036243485a42358eba1d244b9892882bf0fcc0ef86f70aba25844ae915124823fd445e8735185614e429f85430cfa3f6c26984c114da1724610866308da023c96388dc829f008c01686d307422f6c3688a6703261574618895f12b62cc40e783e12126483c3b5876d02c6057c3e18fd30f2a3fcc85a90750a020dc41b68c210d621ab4318863300e208d40a792b30f1e1e44615872f0e3e1c9407f807b08ea02f413e8722898316e436886391fe610d44118d3d0f1a1302454d3e9087245d446f481f8fae384a016c023270600b2400d17511b50dde29c8fda805b1b4c0118a67185e2004106802d14da032461d8ba9063e1c0c1bb8b30805b008c0168b3105f6077c87c81830d8e2ea474c81691b7100b60118a67005a0832400c04519511d469a0912f122d1b4e011831797fa008c18b459b871a0e1c67d8255049a3a0a17dc3f503521b642769011289e080c2c78f3b0b96151a026c0230e2100b681f8ccb1841008e0268ae7009a008c17d8a83250a2b140168ab70e1e1d44572402d809a00b453686630b52008c17d8a83250a2b1445488ab10024ca45728ad7276a0f0c17f8941154d0bee0268ae7005a29b401182fb07260e6455b8aa70da21ad4932859a85f7013417d8ab715ce1b4c0168a6d041a16a4387942315c90bee0268ae705f61b4c0168a6d041a198c026870f26fa2b9433e830519211b4e30c82fb809a2b1417d820d009a0f7c5db859a85f70134562804d05f62adc5738023005a29b433185a90e1e2b942aa8127078e1fc43fb8a971e52205c08b943d15ae16fe9da82e528190bee02682fb15cd166e3878ae487471b541c241b78ffa1d2c914404d809a008c0db9285005a29b41d1820d019250d43fe874b0b3648a45d7459b836e008c1cc802d14da01341d1820d286a1fcc7cd87a101924a142d5859b1682198c1e885550ade125457b87010afa088c2df459b809a06dc0168a6d074608342cd8023286a1fc47948eff1249166e0db883700450e8e0db8023250a1f4c5d783a3004606dc493804c874706dc011804d0fa60e8a293c09d0f790c5647e82c8809b008c0db804d250a1c3c5d88b3e809b06dc011870f106e01320dbc02d14da0c540db80230e1e305c0ce85ab07da080c2aa80f1024e1fc43c68527041a032418293b08a4f03c40848c9918250c5640f81b68117022c1cc93be83d3088c46341b783d200b453685ab00460c5410680c9036e2c94a3380f324520f843a18527179e1d8c60b93d1213106de53683c9036d0c5618a8b251832166c3878c168b3700b453686630b56008c7ff85c5179e1fdc1d68817180e50349da82e305ca166a18ac70f11fe0c5436948ff878a0f2403983c1061a4f3c5e148698d22383a201c0c906ef03cc664922885eb0f84a3340238e1e008a0f4c1cf03a62c920dbc45b1681008e0118ae7141e2b940f481b7156e00b45368557024e1fd43e1875705ea2a9a0dbc1e91f3e008c572802d14da283c2ab812715ce2a0c0db8ab70806463455341b78046283c541818f15ca00b45368557024e16d40f487f51fa61f0c45488ab005a0ddc0db46bd819221a2011c02d03d216d401183e503be49040ff853f0dee134c45e45bf8d564dcc8ef40238b7e008c50f81cf0d7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfb47038e090cfa151452186d10aaa1a0c52c8bbb0c6209b404484990b224c4a1b1c223274a1fdc40b87fd0e961b640d4883327260e141918375079221c472a8e23060a174c33e925f12ea231c07886bd14ad01de13d87e706c601dc1cb8bb480ef1e8c3fa87f7102e1fcc77e83ed07a2409401684511a9e1e8c3f98efd204a0f443fa8fd30f861e8408d88d916aa1404484923d20ea01dc5b086b10d5a18cc3f1884908de2d8a228c39707da1b6482c81a9070a0c14228867d0d061c345b2858725c21edc5b04451a68643545b08c6716c50d8e1f68d4f1c4d09ee420827b1fbe1fd47e9907f0f861fcc77e855707da38ac184839704460d8c3fc8d8f109e21444ea933d0dee1c0c702828309320c9c0388631232a276474b8451036214ac0ae86dd0d560d9a3fcc3ed04460e5c18486d903521e449c983851e720dd442989eb06420c8c8128e55005a1b043fc817d2082377478380a9058d0d8e1cb830906c60f246c789dc86c7074c1d083ed04460e5c18486d903524e4c1c28f3907920dd4190832310c239542e9925f0c02182413a87f902ba01048f28ddd01760d8a72ac5ed1c833f3c80f86550c920b22714c3c913b9363e7ef85570da248f4421c6ab16ed21061f684910fce353c4de83d113d509ee71483ed04f639041cb82230922210c420898b131215543d181df267a1bdc3818e050da21fd4141828109320c9c3e191950c621b7435583670082363a720c3ed092238be1e4899284f738a43c8827b13260f244c54e2987da38a42488d4f131538a61f684911c51353e45e8d4f267938ae1f684909c53264c1e3898496ef1fd43e190750c622dda656c50b23d92cc60118b30830f061c0bf48a989c222a23edc5af19590a7e91587da838b3e140e241fb83f6136a069c29f01a525ae10b896a92bb16744ae432d8bd20cb2335c48d0cd508b61168367008e0b1a713ca5f07a2289a711c3051c0d386618289929c0b0f9411183090f7a03bc7024e0981e23e0c0774e078d2e1a54318865d04ea480c1684e05834e40f2701c5a1018e2d726ffc3d114a125a607f8968812715a40494dfb8fee205c9a14df388f213949db9237114d36ce543816714411f260ce87c8819b0674066911d03810e1e03a811300d24e4c6d9838698ef0fa41c7808b18ed37a6212940a9bc706744744de187a22ca26d7cdaf1d0214347484ddd8426474478347a58d061e926ecc6651cb12b9e1c786d907ea2b9c79c87da9bab05ec2114ad18d561acc56880229b9f3dfc4f04dc38f6e2a426e0ced114850dc608483710a86080a6decb73182136e658e874d1669366e17090ea9b3316cc7fb8b209b2b192480f44238b66108a3dbc0790f8641fc7e987b69b233fdc4f047b7835e235a2bcc6d122350cc607f8578838f06b4285833082ef308c4fb87b714d1024e1c781a102ee024c0e34cc98a16059c6644b538abe30c20ecc1d9157915e621a85590b7606643688579220d25a6669912f23351ede6168b531665113e22787b701ee1a0c4b44a0fa266443a419c38d141d01960328f128c9710bc32540618abe20cc04f806100ca3c526c7d131040935e635a8e789aeb18e4a254d65914e12da6adc1cf1aa607c41ec91ae9ab3011450e4b538c722d4a6abc1cf163d34ae2b3914496e3174c5b84cf78b1e3daa23bccf708ee34aa5d7c503175d35463738c229a9f44249204b19a5462c626a6c6830981352e278943e9a8745f43444d2f8da24292691c999226e0832690c18b0b8d33e601689c099df112c75b4ce7831e155c8754cdd8a7e071a34fc69f25a1336e147828a99b302b415c91d499af187c607482980c220a2664c1691469305ea268f6c875f123460b40b9a1522b3205bc0b9075e02da312c5b30c4932a65f88ad4840b435c1024c8184da18a49824c6d805601ea62dc6b3004531162b08b5e89ef111427b442d888a10b2620c11b021d30ee32a82b5237530e601780cf0ae530be03486c49833000c03d4c17806e37ec2094c13860a26c2607c4cf1e19301e32c84df08824c4a5fec305133d27c65fe80f301fe27c25fec9b101ee2cba5f9c64f0cb202de05b828c97e31acc4e04beb965a198c5994bdb9a4234bc2868d38979f17542f18672978301145994bb797fa1acc6004bb193620324596464b896e12d42c9864a975f1d943254b9d87d20ffa445c28f11152e4612180c08c9b19348b84b8f8cca199c614488b969238843b28f348fff1ffc4454b7b87260c345b3434186820db252dc50314b52d9e1f183fe96b301144eb4b419fc2451c29c8157046d2cfe2af885c813302642978f72966f11e49884a739e1229ca198c18306611b56394882f0e990d962b181a106ca3f0c36a86a307092c962b1926d21c11b6e06489c886eb1b6c1ba4b1983564b82584c6ab0d661474016456d8ada419a57bc0c90add2b9e0b883212189186e07585b30c352b9628193271aae151a56bc65d15b92b462d9851c958b3f1479b4a1997da286255bcf01172d2a9e87b9461169d24960b88924952f455423042fd8d060bf2541cd911b1e0a24983868894eb45249274a73a3e20ee2266c7cf1ded08d611a84cc94db1b64a3243bd8dee0ef22b9c02f0ae51bce24686f293870d4c97d491f8b4e247a48dc5f5123527060118ad08e3b1c7492a408592b60212413c55d104d12661cb89c0810f) (ReplayFast.packedGroup 6 0x2e2a22ac8bd067d101603b80831fbe0dac3fa8fd30f861fcc3d087f100ba16844e989c5216a14044fc8071216a1ab483a85f10c621b440c988470aae16f43a6863313961f8c2b089cd16be198c202934a86d73e7c19fc077010601747ef87f30ec60cfc0b2854507820dac22a92f3182228f481c4455a25a008c7ef87f51fa605941e087c30b664bcc89386ab0a321edc605436ba5e60daa19fc077067e0e7c2b58309084b0fb41ff437186e22e4a19fc0770376020c02e907709ea15ac1848521067e3eac212858903ba50cc7b490951dd21154163442586123eac0ed8f2f0b12076c0ac932b15360cd219fc07700ba020c27a856b061214842d984251ed205545ab817f0a3217542ee8455008218fc19f442580ee017404184f500ee16cc0dd90770a4225ac1f681a90db2412402e85910d1210740ed81dd1e5e10922c8c5dd0d0e25cc19a452180b644d2212c5b30a42101c212802700b63ce22b5c56b00e60f245a3456b87a20f145d043ab8756274a27ac0230306059c46591c713f22e841e2807300b60c241828daa87570f244e3436b93d60c961e089d28107020c0ef832500ee06ec1f2805d0b7a0dac3d187f30fea1ff43e1874b075615ac38183bd083a15541e78e1914a229bc3688a0d1e0a1b945ba884b14d618c42068071188912e61f28d4e883b140c25c43bd92e61f7a1d5c36b0f461fdc40b87fd0e961fd43e1808303be0c9403b81bb07ca38dc8fc886b148228c41cf83d10aaa1b441828a2306124cf41b18281044a2eec102863101e23e0c139436b864a01dc02e8993130e2fb44c443259f3e020e32b8083079e297a0c6c40d1e4d020e1e0865680bb16f4388805d064a020c2a285911fe9020e03b832507da0e7c02e922b037616f47ef87f50f863f4c04181df117a3fd428b924123f219f429c818b0a7e01d407881a3031a19441b58827084213d46fc436b971625745c6418da3ba008a041c077064a0fb402e8083091204242c4859304063f2429c8fdf0fea1f0c0c68b930e9a2eca0c6cfdf0fe63bf43fa902500461f941b84083831a0c9403b83ed24560cbc02e8fdf0fe60e7c041836b073e16842db8ba11772074c2368df11bee32241d587b486d70fb4915832f1fbe1fd47e987f31dfa06ec2de83711bf213d4812923d1252008c355815d1be237dc2b08fc306d6162471b8dcc831b01dc02e8fdf0fea1f0c192839f031a2e4c3a68df909de2eca0c6c18d09de37e20c6cfdf0fea1f0c1b8874d03190dc61e48b84864b01dc1f681bb0b7a1b648089013289e3e7c7c589f30cfa1074078832507820f3c60a895d18210c96041895d17320f245dc4083977e0f245cd405d8ff21ac403b83ed245606ec2d085bd010601740ef88bd1fea145c92091f90a7214fc2a1807503460c941b888330842023c91f84610c3e335c3448805077920ce3688b3b0deb2334535405d8d621fe404186f506e220cc02e926690670f043584371879e2942041c7f90d6201dc1f6922b06e2020c0ef88bd1fea14e429f88330ca316cc3288d43046d020e1f6837100ea1fe43588077245620cc4208519089210642b084ef267e05fc02084610106150c0ff48418ff21ac442086b10b42213c02e890714a9213e35885a1109e17043fa87c32519213e1e18a6a908329441e18a429067008c0c186c722ae05b46568db48ff31ac403b83ed037616f40d486d92022404ca278f9f1f1627cc2c7841d0ad61bd43fc85611da642bc9c347f981e219f42d08f3b0a8e15242e187f10f1a48c452c83c914e11bd652b83c314dd15ae0118f8d08b910764f98075035241246598f8b020a164c2c78f9f2456229c20e8f3b0a8e15ac21284bb2892192463c86168d6301dc1f685551482168432b88bd0a2e490433e8a3b01e2170c3f8878d1932131c51c843507a228dc9a28a228caf01dc29545918316476a22ec5a10b7a008c22e8cad127515167ef87f51fa6155c82983c125e62f4a295ca3309bb0f24520446f97ee0f246114469978e0f245ef43a39fbe1fd47e9914c8693195c3a7907686470f441e28c0080ef01dc9c1427b86460e8a136c0f70b42240a0e8c3ed0612353a03bc27b00ee09b40e887910612088c3d187fd0fee1d2c40b845084db0ce402d41d184f60c141f6826d00ee0c2413d81d104461e8c3f887850ffa1d2c3fb88170692155c08d8e091c0e3b9433e929502ba1a0c6c78bd317de074c8ef8be91dde4afc88887bc8693046c52f8e1914a20f6c7118e091b060bf433e82f705e229c47248c071cad07461f687a30fee205c3fe874b04460c240e883ed03520dd436c838506464e4c1118309023621fc72a8e230ba619f4341925f12ea29c43048f1d021608b41a4426d80ee09ec9d287fd0fee1d2c40b8309072e088c136879108a30c141b1ce091156381a136c27b060a0fb413d807704da0c241cb93a50fe60f241b182230aae1fdc40b87fd0e961fd47e98efd023616f47048e071dca19f494a897902ba40946c7802d123205f43418bcd08a2212c0d88bcb03164afc783445187da137448c897904460e5c184807125be448c3de826b08d24fa42b0863d034e4374572436384464e943fb88170ffa1d2c0e8c3051c0e19f480f89750dea03c4a1c937503a109b613d807707920e5c18483ed06c60c14111839706124e943fb88170ffa1d2c3fa87c30236)) (q (ReplayFast.packedGroup 6 0xf444d44521906e11c62908581039e3b5423887f31dfa0f844c4902513b9151618f83e307161514778458180ee260c0b388cb1fbe1aac3fa87b31fa624a44d641f5839e07d22b5c7d303010dde8758b6d01e20b8407f82f921aa4d0c52583771491151692e88fc8a4316841c5831f0a96170c3f98efd11fe41620facca5092205741ec8ef528de07d2116c0770459137610a820f11f9122e5868579163911c682d91ab13110c6e1e08b928303008c0c0831b091613741e78471138d122e24584dd83122e82245c3cf238e28ca1d3c07715fe1314594431b8046060418d83a71daa1fd43e183990a96168424589eb0d66491c876815d081a13744ea86d11b9e13d636e863128351376011818106360e641d38ed50fea122c4f5924702ba07047c280710ad243d44f0448b80463b543f88f29039e402c2388ed117a511c6923845582ba32921d3c077135e01dc2d08b290d660e9c58786d11efe2c845c48888874f2ca41d693cf16420bfc18693b50cca2bba18dc3a70046060476a87f31dfa0ce418d8455204a262a22ac455072e008c19c831b1daa1fd43e187f31dfa0f441d590251486491c368822302ba15346848a550136448a22ac0230672115418dced50fea251c4a58a5f02a30c6c0a844558716008c76a87f31dfa0f441d5830d1daa1fcc77e83d10756491c0ae8223240a485498143aba04a289a1d3c023030201dc50d8167248e2ca20c0c02303020e9c22a83c11daa1fdc40b83ab08e23b543f88f29222a0f041e48b9288e306ec36c83eb075a0e4c386867d07922ecc238934288ab060420943a78302008c20983c1074e1372209c3c9080b01dc1b0c3c1161906061b080231daa1fc4794911503021014714818107320fac1e483c5145e01ca202c0231daa1fc479491150fea41fc3f98efd0732074c20283c9078a01cc08b830d17c60ffc31c87ff07b22fa40fa8b6d01c203c49348e9686c3060403b836100ee168420283c9163a1b445f38117119a2cd2202d3cf061a1f9a0c0c023030210141d38e2e880b06040118ed50fe23ca488a83a708aa10121d3ced50fea1fcc77e87630fe23ca40e984ff0b4216dc465905b21e2440c48f83a7078a00dc2fd85810916034439c8f310636104a22ac18100463b543f8838b1e52445422a93cd0fcd060603b818106c30f244db4181804601dc0c083c9045b36cc5109233163906060e9802300ee16841c583c91b6628844658fdf0fce1aac3f9830d04461d8c1b3836103da05540c080bb001a3dd4116445587b20fac82d8405879229420a8ced50fea3f4c3f98efd0ec61fc479481cf0a96059c465818f21e2440c48f892902a10c6e31c906882a31abc0d88191014650ec01b872b0ebe1c4c18d8150877b2c0c2bc8b12873f03c487e84e90cb239ec16b8e62870f158c2e387b10c690dae1aa834f15f50cde38b8f60862b24845fb41dd8af22f7a0edcf792312080a095c19d25d9049618280f70255033618a82d080ef4e0c02ec0cd00ee017494281250312008c0ed891917da25220edc19d1fae16241f68203073a2c92092c0cd00ba4a140ce812511ee0e644738158824b033402e819d07da080c7eb858900ee4a140928b8517424e9436887f50f860e745928ab70a9a008a092c1dd019a01740ce83ed040603c47eb81db0b2a162403b92850732239c1ff802305fe0dac19b87c90a6e15a4386867d024a302c6fd87a2824b1b441cc83ff05fe16845848dcf274a491c3fe815d03d61d2c09281c0866f17a44a68337248e05748da436b80ba0fb41cc83ff05fe15540ee80cd033a080c0788077250a2754701830916a90776066805d033a0fb410192850b42042403a81dd0da20e1c1b5857900461be459d894886d74a1447b836a870f0e641c3436b833a080c0848075250a0dac37c8ba10046491c359815d1efe41f45cb41dd80ba06741f68203021201d40668077250a24641b586f9170a062401140cd80ba06741f68203019a0e641cf40cd80ba0ef41f6807707fe0c241f6819d04063f5c0ee81db250a03349438207066e2f3c69386f0877b01740ce83ed04060e1c1cfc3c101f50e1e0ce88e702b20dae0ce820301161e3a0c3c00b002e061a19fc3030f4907463458e8682b308542ec820f0bd61b0c1b040838bba0a2461a407780ba06741c983e91f564e4c7d482030b2a41dc592867d0046020c76a87f7102e01dc0c49285033a03ec87d8ab680ef020c02e819d07d2080c7d5859520ee0e4c7bc852906ea01dc1c384cf18ea01a477092851dd2478c9c98fa9164a03c42c78941275a2b9c17f83090486175c35e8673019a192c06088e0810701742948fab0b2a41dc1c983e9033a0dd403b93931f52080c5928023010627e47c8928501f6271a041c05d0a523eac2ca907707260fa40ce837500ee4e4c9428ae710c20f244294077833a0fa41018fab250a31dc0ac861680bb4e0c04181d100ee01740dd833f03be0fb42ab8fdf0fea3f4c829836b073e10148ed912d0316008c38183bd207a107418280f10d7a2fa2202c1d125e6020a1cfd2f313b9074603b83ed01063f7c1b5839f0fea3f4c3e1833f03be06ec20281d117251016041807700ba06ec19f8fdf0fee205c1b584050fe63bf4812802308aa19f427a87f51fa60fb41cf87c303be074671b81d117c913d60ef83ed0e060ef420e830521aa) (ReplayFast.packedGroup 6 0xc487640878046152c2d0804d02da032c2e187f7102e1fcc3d08151023601dc45d83d1060a2bac1f386f7248e43b41d3840d160615a407b8439036e2c1477784e11246021c23040f780ee168458380f71219032e011854b009a032c2d085c30fe23ca477f804d0046032c0e7854b0b42170c3f9876302d61ff43a5816d02a220dc09283a1125e24b491480f31616031c05e8197032a0cda065c16d02a220dc37b83e7024a0e6402680230a9601dc2d083050b861fcc3fe87630f421d2c0f68b3d02a62cd40968309019601ca096c077024a05b41f386f702a220dc2d0804d03da2cf40a98b350872008c2a585c30ffa1d2c3f98efd0f421d8c18288d504fe0e640658073093223fc111863d0c760c9c70485ed11be11fa065c077009a008c2a585a1025a380c2be80f101963bbc59c41538046152c2d0804d0b861fdc40b812500ee05b40a88837163a1b4418288d3119e0f9c1d086391efe4d0c9da86b70d5e19f433f86810e4a45dc3cf854107aa16842e187f7102e1ff43a5830500ee054c3338e031f6611e459c41ed809a0c14011826d0f4a01cc3188498825b1684063812d204e07b2092c2f102490eb618283a6824b008c026816d02a220dc1f3815b073204941d6854b0b42170c3fa87c3248e1acc87686d102ba103427a43ad87a2008c2a585a100ee170c3fa87c30dee0f9c1d6924702ba16421d6caf307571b442a6412587a2152c2d085c30fee205c3fe874b0fe61e8437b8077117e2bb492390ed060a05742068125162e0e9c58985690872021c0db846109c22c521d3c7f7102e1fd43e1854d26da4d0a092c305124204943d28b1300e218c4a0c43a38a9616842e187f30f420324331856f0a9616842e187f31f36032433187c70e82477a0dbc5a10192198c86a86bd092a19f4969416d809a008c2a580770b42170c3f88f2902da06dc5d09199161906de1d181b702da23d4011854b0b4201342e187fd0e961fd43e180f3075643aa1d1c0230a96168402685c30fe23ca48cc81b782da008c1e483a682db0e8c0db816d0046152c2d0804d0b8603cc8758195032e252c4a387f30ec6073c0b587fd0e96202c91480bd066d06de0db816c875714bc0cb81950d6643b42a686dd245218dc43e43a382da0bc60a88023009a152c2d085c30fe61ff43a58efd234a01c49d18ffa845b4c1c3618f23259506de011854b0b425044026416d82da0134011854b0b42170c3f9807716520f140398efd02a20e643fb8817036e088c47e822301060c2498286311a12436c5d6865d0bc6497a0dbc15103420e6403b8023009a05b459483c500e60fac13d8529061201dc182854b0b42170c3f9876316520f1403981d302d623544678efd09ba1fdc40b81b70fd214448ef81ed0d5e1adc59c80bb1b560d44168865d118e4ed434a86150cfe10a20dbc077060a152c2d085c30fee205c3fe874b02ba07ac09693b100e203dc7819155167a2cd431c934305e23ecc17c86591cc105b6011854b0b42170c3fa87c300ee0f24359816d21222c3a0b6c023009a01dc0a8854b0b42170c1e4924702ba1acc1cc87fd0e961fd43e181eb060a068409680711e063e3c59041518046152c02681511daa05b411683a31482491c0f581b68747008c76a87f31dfa1fc4794854b009a05b40e785a10a8a14841cb83d103021684011854b009a3b543f98efd0a8a1fc4794816d239908b60a8804d0046152c76a816d0a56008c2a5804d02a23b540b687f11e5208b48cc8a5e845b008c0268ed5045a152c0b687f11e522de41e493e6845b152c0b6822d0fe63bf41e883c9075508b65f38a5e82db1fd47e987f30ec61fc479481cf02ce063c8789257220505460a88077004605b450b8da3119505b601185a10a96170c3f98efd0a8a08b40b6839703030c24990416d9dfa409403b83d11429054603b8151161a0f2457f41518046152c2d085c30fe6060477e9319045a05445bc816c830301dc6d981670792286a0b6c0770fce2bba0a8c077078a3782026c15108e2008c4fc8f91004611c40a889f90a96274c9d287f50f86013484889c4809b008c0c0847102a227e40b689d30d8e0e8c9d287f50f864df433e87f7102e491c0ae854b26f2272c2a6804d26850e8e0c1890b1b3d05b603b89ab098a26da0a8c02303120544011816d1daa1fc479481cf08e20eb422a8151004605b476a87f11e52073c23883a3075b1fa476891e887470544011816d1daa1fc479481cf08e2059c7688a3082a305441c9861903010546011816d1daa1fcc77e8151247211720a8c02302da3b543fa87f31dfa11c40c083a10a9616841d187e90a2210043598a41122205421d1c47103021b1c1f1802302da3b543fa87c30a96059c52086b307a2288c186805b224a39e46cd8ea082db008c1d1847102da01dc1e7848a874711c40b68077076a008c1d185a11b46122c7bf83bd022e16021d1c18900ee285c1d18afc82db15ac1d6818116f611c4011854b00ee16846d185b702da144c77e87f3079e171e2e08b348b6f01dc586858187a22baa2b5c471004601dc6d188cb142e0f3c51045219da22942238c0230b023b543f88f290302424c1f381810ad6008c29086f708e20e644ee924707a205744dd85918fb212622c0c023030215ac29084711f323bf403b85a1135a1b444db86b31efe26cc98c815d1f02))) (q (q (ReplayFast.packedGroup 6 0x4e943f88f2903ea032a0b5c103024b421c00440d582f6158c06a81a10732140c5de83eb18ea09ec123927f06ce1b0409241038792040c3d187f11e5205ac8498a4282d71e8c026810315c21e8c3f88f2921262f2a081c10307d61b6400485a10f461fc43fb8f290f1a0f4440b816b144e198c9a08a5902ea03cc4c5830d02d905d62aa85a121d6354c0c592e114aa503417193b482db2b741cf85bf14a905ae3d187f7102e040c3f88f2902c7416c13b90f082a7174c2ed8e4082a313a421c91191631040e02693a50fee205c3f88f2914ae155c0c790eb01e2416c49e838b07d64e4c36c800905f2245c17080f3181a4d0c4f18c0321fa2c642c2805281a316849e2942116d9032e4f194231795021e3d0815d0a3e10349a8407d879e2e62026c08701a201f45d081bb0196013400485a10f4648d43fb8a5f102e040ca118bd2820716cc36c83eb072614a438683651ed219f428c90fb1815034604380cb00fa01341e781bb001216cc2d087a30ffa1fdc3a5881701a2508c5c240d18db20fac7cb901f173619f41829229268602ec87f8b96810f021c065c07d00ee032c05e8b28819701f420940878c56013203ec07d001216cc06585630a3a05ec28d86ab0892103404380d11815021e2d0807700fa002406585b30a3a1aac0bd84490ac6146c2068087210e1e8c3f887f51e5244547938be2810f2cd404385c6819701f402680770206297c0658b28820701f4026862b00ee00242d98a211fbe0f143fa80730f6e2cd418487e3279e2c7203ec04d001216cc03e85630a3a05ec28d8ce10d56112420683c902061e8c3fa80090a06158c6ea817b0b66147435f8449024a146c20686ab0b423c9ca118bc8825b2d544838b60824b0e6496483eb0db2496c63a80d5106218b42408442820701dc59080d18f46021e31c91690fe901f602683c900fa021c0658a431c4e15540cc8397061249dc39f4087879201f402693cf010e032e2ab818f28ed021e1848e2680fb01dc02680090b66286c6f08fdf15de1fd43db8b2106121f8c9e78b0e809b00242d98555009a158c03e92530fea021c4f589490f521b9c60540878aaa032c92987f500fa0134004808701a203de1e789c681a3158c2d98ad102f6112428d818d13c1021e04380d1079e155492987f11e52073c22b40d19f260022065c07d009a01dc4d78b2900ee002446087a91642158c2d085c10c721fd43e1907f1f5a05ec05ec3cf15fd01f6004804d0aaa01f492983c90fe23ca488a80bd13ba421c19240bd8aaa494c3f88f29222a00242b183c9010e4a6418d40878aaa494c3f88f2903e901f6004804d00ee16841e489b711a21ea459a85630b664f042e3404d8012021c3d187f50f86032c02689eb14be01f45e987e30e9a302a03ec18f23b62e843d1905b07b21fd47e98555001216cc1c5807d1fee302a026c0cb010e1e8c3fa87c3001202f497980d1138e03dc1b881250e9a013207bc1bb0f461fc479490f101e2416c1ec87f7102e407c33e810301ee0132081c5191dde4e22068c0bd0196021c3d187f50f860024068810313aa1f8c3a689e0820700242d981251fee040a092c7a30fe23ca487880f1031e1fd47e987f30ec61554004844909de057489f81b1017601c4187814282074bcc5e4805b061e363a068c0cb017a021c3d187f11e5200242d980d11b2243c40788eef122e2792068c38b20b60f640c787a30fea3f4c2aa8009020601f40684103a0b61e8c3f88f2921e21fdc40b82f901ef0b849a140d18f461fc479490f1031e416c3fa8fd30fe61d8c2aa80090b66121c28180f7227e06c40c883d1005631b49ac80d081ef03dc1e88b6101c20c34878891705f20bb41708c051aaa35249db870517e503de87880a30176058c49c893701e2121c48b80fd180a1dcc23c84e5276e501439c864905460a3c06840bd8196021c4c580bd079e28ca05ec1cf0f461fc47948dc100120fac1c580f7017a295207bc38b07d621bc43887a30fee205c3fa907f0f861fc43c680090b6618e407b817d02ea040c6698a58820711e42728df30206426c26d40f78c7221bc43884231f5a14d429c827b19a646e452c40cb80ee021c3d187f50f86002450d89af1652032c58787e30e9a2c82065c07725e62bfc00483eb071602f403b8d990011021e2aa808724a61fc47948b73019501f62b0844908321464277815d00f9032e1e480871326032c1e08a408197155492987f11e52445452883eb00120e2c05e855524a61fd483f81d3001216cc2d08a6b0c720f1403980e107be25a47f38a71089a11e427291ac810f002403b83c9144210144db87a30fea1f0c0438b1d0fc636e2043c0090b660fac1c58087017b158422484190a3213bc1aa903b2255021e03b80091fee2cd203ec1b106aa01c4850404d972e0f3c60540318732088c1848afb0a4d00260118189009a008c2a585a102da032c2e187f30ec601dc0048b0d039e05ac48889150fee205c3fe874b02a206b40799423234a0c1491490eb172602f40cb819526fa1c4c33e872b268601f2004c08702da0134011854b0b42170c3f98763039e05ac1e887f7102e1ff43a587f50f861fc43c280cb02a20e8c0799423234a48a487580bd0a5e065c0ca80f711e247a447690ed00121b743d6803081ef0c141d0937d18ea19f41198be10d2a1a5c0b787831e62) (ReplayFast.packedGroup 6 0x8c04186b3260a18c418d87d8866f0c240bf432587ca09fc7848a73064e490a18dc15d0dc508461088b2704220f845e842f981e635b2178c99d132a269c6d489a4854726045038a131422130c4ff427787da1f22136d1991559094e37b8f4b0771072e1f386f7025906de368916a82ff002c99040cd96860024543400b819a1c3c1cb81cd019a0e4402d81b70e1e030c1cb839d02ea0fb400540c3912e0f0c45a400b801648ac06e817f03464cfc06141758316072c0ba81ec8397072c556400b861a4c940d1922b001608940468e5d12ed08de5638aad157e2b2436888e284230f6c1ef8b1a83eb233455141b78e1e06da0e5cbed159106de06681b7072e07320dbc397019a0e4402d81b7039607b61e18aba839703340e58391036e016c02c81ed019a062c368819311de0f0c56d903323ea167456f4175831648740ba41b7836e2b1a0f6c9a7078626720e5c39703960736026818883970e745098a030786281a0dbcac9155a2fb454f41b1934e065e4ce8195878626620c8cbd107922fd20c6cab907b62b1a0c5cae9158e0f0c55441898312306c1e08bc483130f3c1e48b9e8303306c1ed8bf481f703ec54f416ba0aa072c8784163894612920abc6a5263504b60108015001a007409641038b521c02066c70f0206016438186f702c616cc99e828107ca09fc2818309072e3fd47f192411f42060429c854302ae17a497c8c17044a03344af82d0820705ac0818a850722016c081817594fa2fb4543416b8dee0f9c081839d00b60e4402c816b02ea15740c78ab915d21b441f0875710463ca43c9836d06260edc0e68ed082eb040c1ce8a1082d705ac0c781890b3216cc764817515661fc43fb8abb0cc63ca440b94290afe48ec56e81f0831315540ba8abb257a28fc35a8ff702ba1fcc55887a11f361584224851b27f22aca0bac55507c21dc4432882d141905ae5028bed1425058e1ce839716820162081c70f02c605ac081817483031bdc7d085170fd905d602d839100b205941e78b4317ea077c38181930da224a418987550eb61ca43c9878d0e8e20bc1b6836f1fe60b6c1798c3723ea30f464c8c3f09123b744fe416382060e740b1805a82d70fe4081839d00b60e4402c816b0b5e058c1e7855d24222fd20b5c103073a016c1c8816b0d561c3c0b18165031e0f3c77c86d117e905ae37b839d00b60e5c1c8805901ce15242af856102c605941e79055186e1b545fa4163879e29da081c39d00b60e44081839d00b60e440e792350f461fc479481630d6a14820b1c555246a494c3f887f50fee3ca43e18817224a42441bb8a50820701dc081855700ee16842e187f50f86040c0b291db246614bc4338b1c8207286451040e784a63d0c11b40cd819a109c0258102819b039c066860b020503464e186a3042101fe03f8009039e058c06a80d10fba05aa0b6c39918c105ae00493a50ffa1d2c1e889bb01e6469458580711a41058e184807f009a04961cc932080ff0e5c092807f009a058c0b5809502da0f846ff416d87c228920b5cce7039e3f7420b83e11f71058e0c0804c825b09fc4da41258fa60132081c2c705a20a0c33840f786a22b1428f40cb8d7e4a0a05ec4b3037212d203fc383009b01fc03e8077009a0d8403b807d009a02f4065839d163a1b4403f80090b4205ec1e2807304464e0494a86ab03363dfc9ff8b34819701dc03e804d017a2c7403f840514420e5c1e28d8f061201ca026c07d00fe02f402687a30fe23ca488a831a809b013406580f7017a01fc03e87a30fe23ca488a8be908b6277207bc00901a305ec65240cb817a01f403f83df01a102f603f807d017a101403e807f078a2de403940bd801201f403f80bd0ac6032c94c83c118de274a065c125017b01fc03e804d01961e8c3f88f29017a2dcc22d8992819701fc03e85a10f461fc4794878d01960f14039830d07d603dc1ef919b26822db4538852f073e1bd207bc7a326b601fa065c7a30fe23ca403e804d017b36f4537407f80fa155403b8b29017a002403e8077165201fc5d0923514be158c3d187fd0e960134608929928da27aa03fc07d0aaa01dc594807f017b400c5e9407f824a01f403b8b290f461fc4794807f21262f4a03fc07700fa2ca452f818f161601fc07989ea80ff01dc03e8b290f461fdc40b905b009a30440c78b0b061e01fc039866715b901fe1ec8949129a088c0a98ad724bd01f61e4807d00fe01dc05e407f80ee01f40268b23274a1fcc3d08f9b07a22bbc03f8b0f001201dc2d08663072e0c246c78a1b02f64e0465286ab135e2bdc380407f80ee01f41e88b7915dd01f61e480cb039e013400485a10206158c03e93a50fe61d8c09683d1079e01fc33180f7019205d481c407f8012158c47b88f9168e2e140cc8b0b00b6329404b80f100fe05cc4bb412d97322fb45e5407d8012040c2b180cb009a4e943fe874b00fa4a64a3680f682070134065807d0f460f3c3fb88170fe23ca40b18a3281970f240b58103073200240bd8563039e01342d080cb274a1fc43f98f290ec60f44096818b02da03240c4418b87a21d8c0e785a1137a21240c4d0390cc605d67cd87a10ade20e4043416d93aa088c9c086d1252a1aac0cd93ff1b9d04b61cc800902f6158c2d0888911ce07140c58f3716da2dfc1ec86ab24f20c3409640cb82d6040c02685a10aaa)) (q (ReplayFast.packedGroup 6 0x16cc42d80e71e5a20846f4871a832b13f4826819482a714648be930d1042054c3444195879e2d320c8c98525e626e20c4c14d0b3e002c0c48383279e013417f93a50fe21ff43fb8f290f1a1d2c40b8665078e281c4ce8a7f03164fcc64892db158619f49f4884883134e943fb881707220fac0dd901f0cfa0ffc17f9248830345cc28a8958829b0fac0a641758cca0c1c9da414d872606842b1940118e9020e2ab8553141500c644b8180801700c4005808307da4f3208bc1cf101e4882077c66d05a1020e0ba8031061a4f3c04140d189d249f2041c1750e1e03440778337010606440a68b4307922c9a041c33701de05d438780d10e1e020c5278a770da20622041c031061a002c08b8082831300c418d929d079229720a6c1cf0016044e1f0814d1da103be387811301a305d45bc818901a22844542817500162ae40ca80ef158d065655c8a1107420f9c0e586f7191e063c45888ad115e22cc19c803100160a3c1f087a70eda0f4c85c81f70f3207540eb80fd044611cc3898e31005e344a068c18902ea00c418680d1150e284c0ca93cf1575065600583e10aaa1e9c3b687f5272a42e2068c17500620c349e780d0831b4e943fa87c30d663e3a0c5c18f16e62afc31c940d25020b8ca0340d1831205d4018830d00160cdc9d287f11e5203445028a7d16e62ab2068c7f11e52155406180d1222a27fa0c4c17500620c34005811726424f3c041c223253a020a0bac70f00620c3400592f502e906062aa83c30b3e1ad49d28a0725ae1fd49c8815d0f86008c7c786e1157e05442248ac30a4a2b020bac33702ea0604018804d155629ec54e8a9f0b3e1b441178a03022e07d20bac33702ea06060c4818a82eb01340ba417f8bee0eba0a9c4e1166d006600c896d0da503be1ee814d2229020e041815280631c3c0bf8b790062063419b804d13fa0c2400580ef07da060499740ef8062063402689fd16862fd44bf897d02fe088c184800b01e60bd41828c3d1ad6248c0778e5d00be036a0c6c03100160c240c6416b82ca15740b5417f8e1e00c4184800b02fe4bdc4fe417f82fe00c4184800b009a063697b89a682ff05fc0ca80310612002c19b83ff07da06345a18bf513fa4cd460d418d809a06320cac0311556044c5e2418d95762aac543921d159105fe184800b16cd054e982863f268e4c0a044c333017a0eca018c70f00620c2400584248063054c18493cf01120cdc026815304460c240058031042205fc0ae819107922c9c52e81cf0aba3eda0bfc367252a1aac00b83c90f7a2f4452e8071220900c60448337009a054c01883c902f62f44368831a80630844111830900164e040188edf079205fc0388b271aea30220bfc3c913d1054e04483370399044e184817f009903463fa87c3155a281c2aa86d106a1030e36887f5237a2dda048cd2313010226044809101a2030c45981530315030e044809101a2030c184800b0b3e044c11193a50ffa1fdc3a588170aaa06320a9c3eb001606a413d822306ea1c7c9c986d91e720c240a98e5524be19bc3048601206a504c0208f07210639720c6ce23060a19f44ba80f11cba02ec5ae411381120fac0dd901f0122030c00586d91e720c1400583090352080c7bc8113099e39d2068c0c30112002c048871f06120fbc9be933d185e133c1828e74818702241f5800b012206a41ba91350e3e4e4c36c8f39061221144d280c3133a0654111827b0642054c72a925f0c12180481a94130082009c78380a91cb9030e1f5800b0db23ce49c980c313021c7c0d483ef0f224df499e8c2f09aa2664a2d93a5225a1fd401187c31e9e3e3c4d040c3908a4a1414f819681230c2400592f701120c24005809113022d9c1784091934a02241f58309001606847be8091133a065406a827b004608b4923815d270102461f5800b03420dd47be884527261b6479c83092042072c19583291332009c048822504ea054c72a80d10c020b2c4f34089838a0c2400583ed036202241828337031a39ca044c59f036207141f68309001602244478891060a15542e187fd0fee1d2c40b80c3155a0f0c54e82231c46382433e86831dca2ad494a815d248e008c0be826d0a861104783426d8fa2137c2c9820481870c14184800b0e060d8c11189c31af22a72044c1b1038a0fb4184800b04da030c2cf83090016155436885c30fea1f0c3ab832501120c6a1a8c84321690226111859f0aaa170c3fb88170ffa1d2c3fa8fd30f861b441828e231c1219f47728979252a2eec0ae817d0c6224a44048089260a15c4013843f188d0c9654f830507b639ca061c3ed033a3f5c93c922b1e02080c7bc85890bc203ec59280c300460a8e367815d21c909b60d881c507da0c2400581df0dee4a1471b93a50fea1ff43fb87c31fa61d2c40b828f17da2f9450193b308a106c60e289a50b3e266c1f6830900161b441368981119a2684151899d03620f6c9d287a70fe90a8e4cd89a5108a0fb4184800b03be1bdc71b8bed1dc62664192863b093109b69429279032d0716184800b066e071415192f705e10716005826d14fa29fc36883c314f6088c18d8563038909b6184800b06a209b455c821103161b44111831b02f64e040188ad91dbe18e435d4351934a266ca13899c8637008c2d2831a84db4e943f88f291dfe09b20e2c17b03890c6e11183090016) (q (ReplayFast.packedGroup 6 0x7a043c075080e102c9f5407f925601f60058303003d01ce16780c1003f01cc00f847d00fa01fc1e7870f16a101fe03e801f00ee01fc575801f08fa00c403b8aed17da01ca03fc01f08fa00c403e807f168a0f3c039407f9ffe007a03ed26300fe007c03e807308fa0f2425c8b6880fb0244931807f16b601f4516801f08fa2be40e7833900b6044a03fc07d003e01dc3d187f30fea1f0c085807300fe285485a923320ea1aac0ae847d001201dca3484490ac22bd433180868217007c03b809115da01fe03f847c80fb498c048801f08fa01f45ad807715da01fe03f807280fb01f4378801e80fb01cc368801f08fa498c0a9814d00fa4a1409282ff0216155403f8a3f02da1fd43fb809d0f86205ca348bba8217042c23e407d88fa01f45b44125824a11f20a9c01f08fa498c285800916d211f4285800902174a1457c8cd108f90246931801f08fa00c404886f116d1024682c847c803f11f400f809107b21c3c0398a9900622a2c2488bed1511024623e80910e1e2a62048c091140211f400f810b07ce2a34652815d00e60f0c544929d248e0532085c091140211f400f830f073a0ffa048c47d00622a2c368801f012229e41f6807309222cec544409183261b443b8908510ca1404416879720ea42d469780710c620d04119830f2589007e9318a9908fa00c45458997003e2a4c2aa81270fe23ca40488eff14f102469318a9908fa00c45458555003e2a4c09387f50f8601cc3ab8a89072e198c33b83ed1a9e2a341ed8e9e803f02445489263153201cc2cf801f27d219f42708eef08fa00c45458555132e22144418a3f0fea1fdc18294230f86205c53c87570d2e042c0868a890c621cf44b1814d1fca2802048d263153211f40188a8b132e23bc500807308fa00c454586d10aaa167c51f87f50f861d5c5448ad11efd007e54a801f24c6265c54c8a010aae0c743fa87c308fa00c4545819300e623bc3688fe510f22a44048814c803f498c54a89971532054c00f8a7882a7067423e9285151a1c3c54c855507da01cc0ed83c3147e2a243f988e907323bf40a693a3038105462d787b680b30164780414d804611f207cc2ff01f23aea05ac0b5016201ac08740fd9d06074474240f98d1e3afa075cb7d0526191a06ac0d505420ab46f540d59b7e0a9c6e34091a3ea2a4a018c0310722002c5da405d9a520a846924031812201740188009001603548058a8881ab02440188009001603540a8409180ba00c4048805907d22322048c3eb00ba046c01880230012167c005809101aa3b5492387f10fe61acc8768f291f3610041e38893140e29fc0c6818f0cca2afc380830f013615fc37481f1203e03c43a780fd01f2058467540d580620164018800b20b21b1c01186b31bf9024602e808387d60e4c464405d80620024005805d07d206a40418f9f151a0f0c544838b1ef2513c79692ac80bb00c4011854b0012167c0058083132e29e476a87f10fe63ca477e805d140244dc544854523322a3202ec0310012002c041899707d60e4c7be802301222a2418f805c8123491c0ae8ed507862a349bc83ad1521020e01880230a9600242cf80831daa1fcc77e854501221acc76a87f7102e1fcc7cd8efd0b3e1fa47aa803b078e224c33283070e021a6496e93b50dd61bb43198637085102461e3899c810700c4011800901063b543f987f71dfa205c04883eb0376407c33e924a81070fac0dd901f0cfa00c400480230d663b543fb88170fd205749bc83cd15461994a06405d8b3e002c0268a8d14f2265c2aa94108063167c005803100ba0fa40d4808307161bec07585550922265c2e187f501aa1b6489a8a01060a0534549866310f24ed454a92e1152105362d993fb1b8503ae005803101061bec1c581a907d212445368349029a19dc0758b91052d0536041838b006244d406a83e90922002c37d805d0b664fec9d287f5078e281c4ce87b7157d020e018805d00160534544808302a30f0c546414d806206a41f4800b0722020c36c81bb14da44d479c8349173a06a41f4800b048648ac7d48f79066a3cbc5e7832d0182011c99c40839f3e00c6005814d00620604018838b02a60534005830f070601341f586d92726062c0ca86770312020c9d287f10f1a0f1c53f8ac12682225c0a88ac28107062c0418cb1147e161c3fb901f102e19f41e38665281a2afa0c5c59f0a92158451f87f10fee3ca440b83c70cca281c0c58a7e832b16cc36c8f39272606540c4822b06ba101c20c80f707020e1411e81a51f9e229c6f9901f1e1a0a5a0cacbaf0eca16546ca867281ef0d4c07b41918dfe3ae20c4ccbd052100c60a9814d001606440188883110a2a2453c8a01274a0f0c35a92bd0fe21fd4546815d0f1a1f0c7c786d926fa2a4433e815108922a549ee8a9280630e440a98191029a06241f586d903764e4c80f867d078e00c454f41898312054a0c8c153061e0e445b3804c83130f8c1c888c882a70534005818902a606061c1804d151a29e46d48a0082a706241f5800b0376407c1c8815314f2265c6fc902305f1054e1c8818907d60534005804d03020ffc12184bd02a50606005814d03120644026839107d60ffc0a985610302288c5758ccb1695054e17f81bb203e19f40ca81530f461fdc1e78817191a1a520cac1bb0c3621b40c885bd032a06ec30d901f0a06) (ReplayFast.packedGroup 6 0x4160b98026820300bc10c40fd8e160acc08082b504e603f4082820f01be041c9158051012204dc08542b5841e0ad402880430e220a8c11e8d4a856b1c2c08342b38e1613e4388427d864609f207ec60d051d03e607e80f90d223aea13ecabd078e2b520d5c27d10b9007e0d5801e851f0a3c7a640ef81de007a151c8db003d0a8672e801e8013002400f416382c6007a096c12d003d002e005801e853f4f8c00f4297851e353a148c28f194d06260c4801e85174e0400f4287a82a007a142c945003d07a60f4801e85070a3c8ea4281851e3d2213cc28f232d05b60b6801e84ef0a3c9784275a4a2007a139c28f1e5909b6147917884a70a3c943423f858a007a11ec2c1003d0896112801e84630a3c11842378572007a117c2bf003d08b6161801e844f0af400f40e381c6007a111c2bb003d0846159801e840b0adc00f41f9856a007a0fbc283003d07d6142801e83db088c00f41e585a2007a0f0c66f003d076e113801e83af0b1c00f41d58616007a06bc0d7003d037606e801e83a30a0400f41cd911632fc00f40e181c2007a0e5c459169d071669482a71a6906c65ed82a51b5e0ac449f40df81be041a0d5c223071a0d7a06dc6550105002600480da834700241c3419780122c620cac009182d0636004944c831700241024189801229ca0c3c00903c1060600488a8810b002404241758012435a0b8c00913f505b6004871c82c300247ad4159801234fa0a9c009239d053600492ae826300240d5412780123d2a083c0090e6903b600485ce81b300248ca40cd8012237a062c0092081025e004900c811700247e74083801217b2013c009004d01363dd8452802b002c20b801e802700241ce809719c6329418781f90016007c09383ff0262020c009808b02e24a7438781a30e161c1c076814d114e0364062878903ca0134250810708f6484c7dd822b1f9a17b411f801504e618c41e880cd187e07cc61b414d829204fc04884ef1b4215d40348d0c818b0024005830f073a025c671801f024e04c41ff808303f2004c045929d0e1e1c1c07680230e16068c6528171114e03643c481e50942041c23d92131f7608ac7e685ed047e00541398631018a0534563833f1585053600583c7003d03165648a8715762b6c0628ae281db19dc2da80ed012104c68fd9287027d049e1ce8618824b0024129410b80123592083c00b0312007a07dc3cd15a903a65ef866317ad0396004853f00ce3d2c78f802681a308f41c040c1996e20f46384087856234c202cc059113623ec1e7896480ff084c10793251c42007a03ac2c90522007a02cc00b003e0164109821500ea0ecc1e683bf129101d602c800b003e17ac109820f042a0fec14883f9086e0ec202cc05913a2002c00f85e70426176410a89130ce6199472f40598016007c109820f07f60fe435440258ba23ed2010c0bb092d006e1f98fa08033002410991d0802b110408392a68027002c1ce830f194a025c00a80130f7a4b64a0e4015801200540c3401384e6507c1354011802600441ce80090ad24a1444a82768027004c0188019033a4a14005801f07da080c91580fb065e4a1c13c4019802600c40f68a9c802706746f180590023004c9d68009033a3f5c2c492bb00460fb41019285001e004400682a301f5004e01885bd00260674942800b003e0fb410180fb077e08da009c009033a4a14018800b003e16f46f1839900460fb47eb81591ef2173c39a8287245616242c99179062e13ec367915f02ba19dc923888715760f6c56440098036004c03a85e50bbe175c3388019001218fc4a8896712aa18e43318eb909d61c42004c00901a201d200cc5d70036179433880130012101c0108019249e3b1442b896712aa3e5444f401b801201d459f80198e22004e00980190016007c2f285d70cf222e400d897f07a222ca00dc009080e276c06040138016002403a84070026179401085d70b6601fc04380e48033155400980250042006c0188019116a24c403b90032525006601885550016007c00484070bca10242eb8019112203a403f86791146049c3f987f50f861d5c44683970182042c4319075193a18c46ae82592849042e005801f001223ac0bd80a7194a211203fc0090bca175c03f40e9801201d420380130bca00842eb88b901ca16cc043c67310f501fe2d9810a8033002c1e8801e8013002400c870f12cd006600c8c5b15e2006600485e90bae1b0c03a85e5081203a438a80190e42021c46e870f0ce606e4385807f05864cf473e8e5b074a24d2074c0e912de0022074c5d7090e179433880090bd21b0c03a8407024a03a4331927126d246dc49582671d210496387800881d3258495c895080131c4400488b30016007c092866501d2002c2f285d70ce600841458131061e0242098c5e50016008407485d70ce60a2c00f85e90d8601d420584090262053473682931d210536074840b081201d409885e5001600842eb86730516049400f85df003649ec9e783031bb20904725849105d61c2c74740e9801617942eb8673024a002400f8013004203a4072859f00ea101c25b84e1108a05d445040e9801617942eb86730042004c074801f0516349a092c8b50013002c00f800907a225fa00cc0750bd210242eb88dd00323c4a089cd1108963a02085c67325c903062f28021051601ca048c297059a))))) (q (q (q (ReplayFast.packedGroup 6 0x59461185650872053428481a50a8d059631c93d481cf2b540dd85030b5e157c0738165166619ec27584e7099627dc6118ccb14d1059628181df083a134a07dc0fb1755039e0738bab15aa0f641f98b33145209dc53440e797562f7c368855f0b5e2b540dd827714d2039c0b28193245d09de7bd934913ee2ccc5ef855f0b5e2b540998eff207e35443b6425b858203ec55042598006417a11ec20f042601d2118c5a5203108ae4fb83cf133d079e2d7820d03ce08ac4f641ab835608344cf89f7012a3dec8e4806e83570adc04a933d07e6077c37b85af0a06291c7fa81ab2482069c3624095812a267a0f3c5650d661b442d281990b76267c817806f0af227241cd85c903cd08ae4fb85b1257227ba0f3c54f013a1ebc31886e3230a05742068a9681db1c3c2d78503154208ac5d380ed1e32272481f8ba5045e2c040f38baa845f16ac064939b230205743e08a7481db08ac5d38ba3086a2a845d585ad045e4ee45d2846d0cc64d7c39d85590f721034076422f93922e8c1158921174d08ae2af85af251e21745d28bab0cc64d7c3ed873b1c2d03b6243924f02ba19ec2af92750b5e140c5d5930b0cc62a8411580ed174d08ae55081e7160201149cd89c883cf2a842438a4707922e52076c4eb251e03b44e4935f16d506c604e8f6682ff08ac0dd413396662f7c61482f513ed03b60dd8a5a81a70b14060c6550c9201d204ac9df079227da03bc3c3079e2af2037c06f131a1c3c03b899080df01bc4c98095078e262a04ac983131a02541f089890e1e00c44c8407780ee2602037c00b131900ee3b68ed080670c144fb40239916097c64580330046116464b40338046014430982310a06454c29d853305e2119a011c06f00460d5c645402380de14ec299802306b200cc01d846504b632d201dc03300de008c1ac8259196900ce037803300460d64069817f18a1008e011803b193d008e01182950a7614cc12d822f08ca04e4a2a403b80460a5422281b1018231c465b848500761eb439880ed28aa046c156809b0266310c8eb8c6281db002c281823f01da32e20d8c02302fe034e641829301a505fe14a8e2481a707b4037402380de0a54107853b0a6609e423280d302fe06c40f38c4f00462e0470e8d0b18ad079e281803318e207ac4e041b198b200cc65d417f8a6614ec13c81e68047140c0118c5501db1bfc61840d38a6614ec13c84650c0e01bc14a844501a606c414a806f0a6614ec13c84650c0e09dc060823d01da08440bf40d384ee030462c823d01da034c62f423d8cea08f414d8c8284ef0bfc13b427980de096414e8279018209de13b803318b10a760378259053a09dc281802c84ef030401981b081a7333462c80370de617dc246803301a603041088c8281db03b413c8c5f04ee0ac462c42798a062702076c503053a09dc01180ec84ef317c15881b19892143462940ed8a060f44618406f80de03b40d8804304f209dc12e82a884f3141c28182790c221b2213cc06f192a002c0d882950a06027404d825d19f209e45508ba519921b6c624429d98f607ac62c41b18362002c299853b08ca181c28385030d923254299853b08ca097c2818279059e2ea20d8c5330a7611943038c9501da01bc14a85070a060be464186c91c3a06c467c4279998a0d1c63940ed8a7614cc07641e784b611920bfcc83088a313464d8c9318d602940f5817e80df14ec29989cf00de03b612d825908c901be14a853b0a6601bc00582790c0e119404d945480df079c0248295041e16342c585070a7614cc165846508c2181c12f80d9049209e411b865b01da04cc06b806e81db191428185070d920a7415d80bb0a061c2c0768bfd182633e42f9821885970a54107853b0a6609844c7845f02764584641825d048e14ec29e853f0a664a941748cae853b140c6388cb90602030465d834717850a56165858b0a76160c299829d09760a54232825905f22e0a14ac25b05f2320c31d8294853b0b2c15684ef09520bf412d8cd905390bf615684a900920b2c10785090a7614cc2328259053a02b4987802685f30a6c1498c4e85e313b438842cb855a13b40058710855b14ec299846104c2117a136c2ad009233641368c8318ba0a4c642824305d231fa156c2ad05960bc2156c2ad19b247dc64d42f18372320a118c00b072e08c2171d45700150b460bd88a4855b326c1568c7c802b0ff400a41759db6201c0ba42cf992631ac2868c9e8533376c14c8dc4859b37141568e1080df14fc29d850900dd0b2e14c8c7c8593008c5d442c782365152030c5af00c1006e37b801a858b3bec03a401180ee004207dc3cb01f5004e0098044807b00f49d740db8426036a161ccdb0015075e71081d682af0dec0ab4215842a1a8c04142ab860a0bf20c4c27f031107965a481e482b31b040ac429d99060a4c14e8cb881c7038c15542c187a20f2c5d5406588f216c403242bf8ab22dba037c06f004d0af656583cf18450aae11281e480bb0aac152805c855701741558dbe855331441548cc2857714cc66e40db8c3e036a14bc3f3052d007e18f801e85732f7403b8aae856f27d403b899e813f34c41558dc480cb0194507809e80cb017c03242b59c8e0b7c73742b39c7a112c68342739cb63a4c1758e4c819f033c6824219860a263209bc4a70939047e6f38d31023e35c2085c5b90991) (ReplayFast.packedGroup 6 0xfd436c82fb0066166a07ec3c90035016e1fa81a900b5037e1fa81a90ace016ea27820300b607fa00dc00b01be03f40d5801b180103f606f806101ee3dec7cf80fd021b002c534410b80162b5207ec00b0c7201e48898bde81ef002c60040df8016018405f80df01ee277c5ff80fd14a624245e38c6501dd03f6005856700c2156431c80fd17f6217411a8bf9060a2f1c33181b681fb002c18a40f781be08f400588811f9619f40d58f7b00c203dc0778a0881ef002c4408f7b01ee018410c8fcb0cfa18e434b88150f8603f467c83cf075628d43c88a4481fb01842af85af0dcd03de005806111023f2c33e81ab01df01e431c83050d2e206c40a875d0f7e1f0c87a88d719f216bc0d740df81be006e11e83f304fe4cf48a8814f052e22f408380dd1e1a11d4905829f0035037e00580bf00c22ffc8a8893317f610d431c810b01ee2f1c0d483f5289e3e9c101867d01e24a443938bf905fe0c0c07e80df01dd042e005915117f642a49c58bf881ef002c8a88bfb1a9a294a05fc00b270502f604881d70c1a19c204bcfd1017d0186005806113da025c5308c230536004c5954097801608f45658c23012e02f459580f71842140c2d783c9148e2fda07bc00b1596059c8078c22817b002c5658097183a308c03089ed047a253c3a882a9017a30842d7855f07922fdc1e78ba30196042c910876d0fca2f5418f90f907e24df419981e301ed042e00580cb047a16bc281806113da253c1ec83e110b62f5418f937d066603de066934f02b102f60058acb031e4024611409780162b2c61185ad00c227b411e85b109e2025c595810d1842059c07b83cf081a2e8c08584b5017a02ec0708117078e0f641f08bf71f622f52085c1cf0b5a11ac23c82a901fe245c341810b0ed61bf4479410d80162b2c11e8c230abe0f245fb810d109a4dba086c00b012e2cac5658c23047a0f3c5d1806113da157c28185b1129e1bdc82881870552245c3b687e517aa1b6418f813107e2080207bc00b012e2cac0c787231595025e005806113da08f46118acb029e06ca030c00b1846002c0d18b2b15960a6c530806123923082030c00b047a2b2c0d18b2b053629841e78ba30236253c28185af0abe0aac5fb879103be03ac381933d0dee0fcc5ea8e3703ee07442cb87e508d61f34030817d018a062c078810d056901862af80f70b5e4dac1c4834f042a09b404b861f00c209c2155c00b07922b2a14dc00b15963dec0d9c3c917ed068e005823d03660aac610829b1846157c2d785031596253c1e482ad17ee30740ad86f7109a4144013819f03450a6e005829b17450ad68d482a88367002c56580f314c243c43b787470f9e1db47e982ab184208f40c7855f2452032460e885d05521a0c26381eb0a4606ca155c00b01e62b2c1558a610aa243c40b3876d1fa64152155c00b047a153c56585a70a16046c61183cf0d662e8c1568c1d07922fdc41b80eb17aa424c1f0876b0ede0e6c0f68efd0e8e1e1c40b93190a1e0aac0ae840d05520ac690a908c855b002c56582f508de20dc5ea405b8b1e016a154c00b183d0a761828cf4808700fc02181e48537002c15e425b8016096a14ac00b07ed0a0e059945c85033a2475e86911d8109e621d818c84e700b42d386e283170fcc0c5426d851a025c7e541ef8e12268c84b8546817f18a405f8c0f00e50126024828082f304247ec4177808a2cb2075c1ef02f20c440bb8cd901d505e60f7945504da1bdc25880af02f107be0f7831103b907be0f7890f062201720f7c3110389031e7bd80c682f30a0c0bbc31102f23282063c2730e2205dc2af8cf904f2031c1e885f314d105de13c827303de1c44063827710ba40fc1e8817684f30f444fb4277971e5154a2b8d3484e70a5c1e88b32847b002c388422f80ee32aa0b8c5630ed205c20b2c16504e5033e01a80ce83b30334859407780ee141456a41c989d6139c4f6407d8bb2179c338823c802b159c0e4400b802a01f40ec822f04ee06e4056800b1c4a0a0c16186550fde2dc42778de684ef00540ec822f02f2002a117c015001603ac0ec8ca1194608bc1498dd6845f002c00a81d901d60b8c2548de683b3005400581d903bb0774152829b1ba50776a2c8d2883b3002c00a81c5121e01720e2c1c51bd60a9469a41c5856207120e3d153207e1d4a0d2c34f0e6505e60dc80d481870a34774921680b71c249c24031872a3d7a008cabd0e1e2b1c0188aad02f215544ce894314fe00445648a07147e2fb454f805b002a030a0bcc70f15922b1c0bc800b06061c3c5638ac90b3e19949da8abf002a39dc17184ef1ce905e60188aad17da016a0b5c16b03a6355a0b5c1d9150104160bc810482cb0ad416c82d31ca503ee07d8db1068638b207dc33d06763692073c0fb03762eac56a8c2d02ca30c40b58a69038e039c282416b95aa411c3ea8f291dfa05ac59981cf002627dc8658a1f1c1a0f6433e901f03322f7a0b5cf7b0a09039e5d580e702d630b20b2c67b17562b541e08c0101ce30b40b28a6902d62f7c2088703245a2cca0b5cad51f3e2ccc5e0816b01ea27da0b2c55f0b5e140c56a8f7b166623944fb80f5045e30a42768c23066218e45ef925b26fa3cec3138a2b1ae503ee5d58ad50a0a039e5d58ad501ce30c40ee8bab15aa039c61886c7037625941f886d9203e127c34280fb025a)) (q (ReplayFast.packedGroup 6 0x159408d8093106e496c07b85090b16116c8b880a904310346037830d021603cc08d80e7064601840198ccb0c72043441b80f708b625a410c830f0b620022037c01b00de086406c82c10aca04a2037c10b01ce0364160879101ee1b641fa801b0aca057c187813109ce162c068806f1dd9036600d80d91ef606ca06cc01b0236042c0738323021a0ab410c80c904ee0b2c0e980f707e61c0c99e8edb248248ac19381d103ee069c06c81530d890b2e085810d03260ab410c875902be00b4a16830e855b064c2b2810b09da1f8c13684ff229a1c8c3aa8729081a20bc83a8631107e117c18784330b72230a155c5b9099a14c2154c46308c218c42198d3c8547139c0304287a07e157c3128ea284eb346c16e8d3a84a733fc90c8dee846715a4030422b8abe16bc52d421f9c22384c3468de6841b0c341e8817c83eb06bc1e8810c8227044c74541e79cfe112c74141c988ca01820e3cdbf068a0d0c19d8def1b2e35046ef414583ca1824062411f828a047c01d413f83ca3c740eb4121827e048401d41b3825608ba0d8c3c9021906ae0fd80f703e607fc064866307a247240f6802d0fca1f14249840d043e21dc7194195868a17f20adc67b038d043e225806081a3320c1d28cc6818b079498b81d681874acc030409588720182037c253018607d4a1c403b854606cc01d83cf032900ee151803b0db208f40d582cb012a03ac37b831f21f24df41f8812d076616240fb93a9071a007c9b385390a860344062810f0b9a1a241068f1303924ae4155403b847a0ab40ad806f03561b4415481b3039e0a8c0f39045041a157c01d415b812a08ac0ca839b055a06cc0d582a901d6424c3b58efd02b609d414386ab02ba05ec10685a72499056e151823d045606540d980eb03da0ab40d582a907c21b440cc90930eda1e54189837304660cac19387c302b61bdc16581e716121b742a78559041a01842818eb503620364241906f06d6009a195c6310c7206c403043298c6218e4a188060864b40fc52341d98aca0182063cfb126fa032c0ec8c2680771f9401d400b8016031a13bc00b04ed05de005817681d7002c0754077801601da0e4c00b039105ae005816a81cf002c0734133801604ca019c00b006508ae005822a812b002c04a41e78016079a0d5c00b03550c8e00589648573002c15c432180162a8218ec00b16590c6e0058ca8862f002c5ca427d801609f2074c00b01d10c560058bdc8623002c234430f801630b2186c00b16650c2e0058cc88613002c6ac43078016254a181c00b176d0c060058bc085fb002c5f542fb80162ec217cc00b13e10bd6005866085e3002c5ac422f801608ba0b4c00b02d10ba600587ea85c7002c74c42cf8016255a165c00b10a90b1600588c48587002c43942c180162f7a15ec00b12390aee0058c24856f002c5d242b580162f5a156c00b13ad0aae00589ee8553002c4d842a3801627da14fc00b159d0a6e0058c2a852f002c5d3428b80162992141c00b165d09c60058bd884db002c6184219801630a2101c00b14c508060058a4483ff002c5e341fb80162fe20f9c00b14a507be005893283c7002c56941e180162aba0dbc00b159906ce005899e835f002c50441a3801622720cbc00b1131065600589c88317002c5c3417f801628d20bec00b150105e60058b1082cf002c58f416180162c020acc00b1439008e28180230ea505462318060829f002c5fd41318db206a4851409d813a018208bd03f00c1037e8098f19003503362748439019a1b640cb40cd8ac2023c88b40b5a56a268c382819501621342054c4391dde15942d886870d0a1c243828083015202c485384d126c6141c0664083832a0584283841b0105022e81f801a810b45c4030404580160112004c47909c6159c05c81a100360e5400483751e4a4d1c8464009801611e40d08ccf1d06363492d897b03de0c444918283016a110404581e1001205fc03940658b5e157c03086390ab21b443a6916b105a0bfc3ae892902ba493c4068f370399016e21a86390ab2334c0f986830f9a1e3483f8811089a5034206865d0545006e0058061047a006c56a863900b628240328acf12421a0c0d5929109822b34557944f27720bec7ec8475004a2fc43618ebc80cb002c00d805b141208f40309151035601e40428acd09c6019467d40b98e161c1c0fd40858016006c03081ab17fa016c5048ad5047a18e433192b90d3227040a8881480b7002c00d8ad5047a01842ac86390ace037c55786d100b62b3c8a8885d17fa2b34331916a80b7002c490868303564a4405c401b801608f407e80e700b629a42b3895b001603f411e805b14d206742b380e712ca006c03081ab022e00b44908c2d10ba1b2c5538c29078a0324207929b0d5602141458ec51abd045e005823d01fa299c073405b801608f407e801b00c2045c614813117be016c0d587fb00f230c42d787b70e8a00cc425405b801603f411e806122a230b402d90bd16a504c6005806101fa045c614823d0e9a208c416878d0eba487c0d59151149a30b208bc00b047a03f403081170a7206a45ef874d105a1d7490f8fdb0355045e005823d01fa018431c801b0742045c8a893b91f4e3f6c2788c2d005a14dc2dc843509fe34f45ef83f5289e13e406181791cd20e947564117801608f4030863901ce06ac03c890917be) (ReplayFast.packedGroup 6 0x14e019800d0b56014c279846d0d06198c64c87cb0f1a1e84408848f0d26026c643405389e6002c36c8033001a121c25f80ff0792059c9be82fd07e200949668eaf05da0bcc73590b31c9d00360068053215200ec490811680a7003406d808b0066014c02d83c902cd016e006903f00160fc437b84bf26fa009402982c5001a00cc2d880611fb218e4490803b09e203846b083cf03d605846db831f191e031c547808880a7003481f80611242016c01d400d8066003400580530076037c18e8013040640947c3891680a71acc0058053063a0f3c3b383c9056e080c41b81fa80a7002c1e480770f2207ea006c4bf005a0c1c0058077079207ec9be83f1004a031a005c00b00a600b4006803323920c24029802d00e208f4005800d0af2004c0b0820d03d10036029802d001608f4038803b001a00cc8e4815907c2424ca33876d04061f0c81f83ab00c100360298071001608f40328061005a1b4400690930eda1f0c7d18032801b00b42d3803305ea003418e82fb05fa44ec41293c6801b0b14276800d05ea0a0c08a82f90d062a0a032c23d007601c4029802d0af21b4400586391242034403282e907c203ac0b0828301960e6c0f6831d05ea0434139840d02ba0ac2068c03b1242014c0168071001608f406580d121261db43e183ab00650346141831d0b6211e427180b881974ae40194065924218e4222802d0a9e1b4403282830066032c95c831c819703a42718eb1221a3ab2032c3050b4e13fc2dd81cf033203cc849944b26a61dac3b681eb088d014e029806100e21b44065823d001601948bd909280cb01840ac8d4d05060194484803a80cb0b1401983c902ce1bdc0c382fd00c9032e11e85af0196014c068840d00c2002c11e8071006618e404791690eda1f1441d913921260c72068c053047a002c03880d12152103401d80610066039c9b586ab021b0c14368863912423c9c15f876d102a10cc9a1867d11ba424c14140e782f60f3c07640d1847a16bc065c2d1015203b2029c053207e08f203bc3cf056d014e02993990479014e0058053052a1bdc1ec8071047a1b44019855f0b5e00ec03b819928ce424c3b687c30fca080c04780f328ce073c36f86e10652148c8df82ba811f16bc58486b501d9014e11e85af001601c402982e907c21bdc78c807785fa0c74019855f0b5e00ec17d822b10f20a0c2738d630eca41ec326867080a708f42d7800b251e3c6408a80e6801700cc047803b001606b411e8071003611142b283cf239200b42d787e30792014c0fd831710f206ac273814e80a716bc28183250035002e047823d01a2006c2b2802d0a0616bc08682c300ee107c02981b103e6077c00583f30dee032c0c4812d0dae09e203bc41102fe1c0c03b410d81a208f4016801b1ef608bc2d7939702f6072c16840d1803601c42bc80d1033a3dec1e492ed062d034608680710af20a2c161817f01a20f240f940d1811e08f400580d0821b023c01d823d10f2043481f8202821b3dec04583c903f5023e11e807100364e6478c8589006600b42bc91c9011e3dec83e83c921be07bc4928316811f00cc16183c9011e07ca083c3c9029d03f695c806081d31acc01940db87a200ca05fc16101530f3c0194071806601c407e8071057202a401982bd079207fc047d15107e61c0c99e8ff5117a041c3f68543004a036c0479222815302a4019807105720af41e7818b07a20c4405f80d18dee0fcc381933d191e04b419381f7029902fe01980fd00e102a6019803b00e20ae4138892110f2043c030408389da0182038c0d101d205e4038820120b60c5408681790076519c0874071806603440748179057a02fc18a807105e2004c094946704e20ad4273800d81064fa4006801d0151034603080d1021b04340bc40d181d205e40e78033007603cc18280bf28ce354c9a98315056a1dbc05d87cf102e01c466980d104e103a60bc81cf00660f6417486f7047a01c40958061008a00ec0758921060a04b413880e900760c1407985590b62138c23c8d450cfa4d0c408881b1e521efc3a481f1245214b405d91ad089904ae11e903f02f204ac15a8403008a00ea095c033047a05e403882e90dee0f6415e820105e2004c18280eb025a04a4138808301d30ad407480c9103a48a2041c43909ce159477793e90e124ad449186850d0e020a094c3050d0615b2038c1790c6218e4030807104e20bc40af810fa07e0ad2038c17928624acc273820100e2063c85d867b0059043608d82f081ef03dc6f6410b828600ea00cc0910032048207bccfd024634da073c2f91add03661bd8378816b118c03081e71a1d024e6af8ce51ac201be231810e806708f4019803b00de006c180406f806600ec03785651fb501be019803b09e6159408580e7043201bc8a880df02564e6418782c1021a09b42dc86830da2064c2ae84ff01360aa4155840d0866247c9118efd0c62209483a406f80660c0401d40338216024c160806f061a073c08d909307c203cc3b78817016a0184198813300660c3c31c9353017603468ad8800816b01bc085809302360c8c2b280d1061e139c21c813321a23c4c0c087090a0e02d2068c0d90215024e08580d1012603660af903f0431024e068806f061a042c07981cf01ce0c8c18784e701260434878903f0cf61dac10c826d0ec64012049c43909ce))) (q (q (ReplayFast.packedGroup 6 0x93c126803a805300a400382ff03ae37140008e0b053208743bc879d1bb600c400482d705aa0b6416983d31ae238047098dd12856043a000c029000e00fc0008075095e075a000c087000100fe0148007007e01d40008ddb049e374417382eb103d00fe0008ecf19f6010c302800700520a646e28ddb007e08b469880a5049e04046e8877505d61e0470980d3074a1f5a01fc0070052075c08a84308003001c0148e0f0002379c03a81d70c1612bc347907b1c2500060148dc51c1e17d400382991bb600040398d310c16029401a806f008608843ba878101a60e9408a920d1b3a07ac19087d7242a384c125803e81a7082c320867080df0004014800700e6383c31c84ab00dd00067078639000212b4037c0ef047900060038029053208b47088e0f0d16384c000804b022a3cf2021c0291b8a0d141a18e150ca63672000c00700520a646e28ddb0c1e385437f83450e1638041d283d50f361e644018781032a00040b7403f85d63742014cdf904ae00a201dce0f19f601bc70540299bce044401f803b047e38440038ddb00860924014404390d2379a01fcde7000e376c123802985a63742003c0291a6200fc6e2809f000e08146f3811f00760a8402187790f3a37e40698345067638540d28df481a70e84024c00907a5010e48d8e0f04d237e2003c03f1b8a00a46988e11055e1dec3d580291a62010c67d80491ae202cc01f8dc51c2217e40f280330dfe197c70a80d31c263ba41d080d71c1e17bc705860f047a195433d87750ebe1df436382890d8618cc19c82150d36001c6fa40d7807e00a404381e481a71a2c707808784ca37e2024c0f1023a036a021c03f005207941318df8807f00a401f82110446379c01d8e1104c221a201fc087005300fc0218de7022208dc1138dc51c22012401480e310b200c43bc879d0222089c10f914f00c60e8433183d4809301240218de70222089c70882371b8a17e401f821f229e0e843858077025e33ec87487790f3a018c331803107a9018e00481b68093010c6f38111044e384411b8dc5007e00c410d87790f3a1a3470980c1229e0e841ea86ff1c2a21a430f86030e16085411e8c4b205203ba018c339068a0cec1a18e151bea36746fc80311a81010e01f81f921c60124166403f9ae204940568213192e379c06b8043022200fc19c82371b8a0d1419d83431c2a37d46ce8df902aa055c01381850a2a20a2021c0ad1ae2084c0dc8e11024a379c06b811105ba0b941708043046e37447098e011b8a0944031825506fe034c640821b004e37d41d0836902961dd2092c1b903f230ec1668e1304860bdc6e84087810e243c708411b80120c8208ac67b047900ee317803a82230a9c14982a51c22376c0dc8d30821f376c1d48df4821b4df40084109844e34a2083c0ad2361035e35c80d681ff05540de834d0bfd03f610383b3002103ce04a801b004903be0ec80830b9903ae2d2914281d3014c33d401180120042073c0950059038604a84d881bf046c27b40658236019206ec11b022100ee0a4803a81b7050401d40d7828e00ea00dc01b0075004e009803a81a313c401d40cd89d600ea064c13d0075031e09a803a817f04e401d40b9827600ea046c08d007502a60ea803a8103020401d409b821200ea047c0d70075022e06e803a811316a489d4077842605d2038c27f0249019622284fa80c311142174059888a10aa022c46700c100b622f8060804b1184030401f8842018200dc4e900c1004e04d8060801b1584030400b887a0182004c23d00660f2400d80090026003400f816709d600cc00d800b21f2162433d808b02ee3c6407e8b30803f0114004400d80260024006800b029e007c619828a803f0034167803300160fc49be8025018e472414d4013806600340388013001200cc0058065079e007c01981bb09d601640c380cd0fb61cec03b901500c1007e0bf803323920b22009c01f0026002200fc01b017d0026019801b001200b400f803b079e05fc2018ccb022e0ada032c3cf062d00b6004822f001201940198089006600ec18280f30ace002c0d086d926fa19f4016806109ce4b8485186c705c63352016c1cf0ab218e49a18811102a3ca43e181f10a5e153436e808f0059022600d801f879e0582004c065007600cc00d800b0012059c18f808902b20fc49be90290cfa4a3c07780608013002c00f8837003e00ec0798065006616b400581ef060a00240fd80c90cc648a43a1913b011e0c0a004c38f0ace06842d884e308f202e413d81810652002200fc0650076007c0f984031996045c0fd401f807603cc0e7800b063e022c05480c904ee0e3400f815d20721d8479486d91ab502a60058203199601841f89029251d022e9d5885c80cb00ec019801b001a002c141814f00ca0a6c1e7829707a2022414587670d560a12044c83700150196006803300160194145883700e30f3c14b40658076006c006828305f243c43b7867b0e8e43cc201806109da0aea02dc0611e3200ea00dc00d0036016c0058791020e00ca00dc00b202208f400d8589251d016e11e800b00b601940d486d900364b842b2802d05c6060c3638131061631ea032c00d01520a5a02dc23d046a002a006c00d0479014e03084f300750036019800d0016014c06f805a80a700cc006805327160182029c033001a014c02dc8790075) (ReplayFast.packedGroup 6 0x494113864f0c62018c0494005800a00d631c8012800b000c3478125121e08143188005006a013415980370072112c6bf870b05c238e201ccce90e160b8468140379fa209ba01ac005121e193c67d844b00c638ea002c64f0c620014004c06302a10016001868f024a089c4878631009a006c0028009216600d467482dd1a0100d648080351af60b6c3858d7c806b01543968737010e09d2004c68f1c7a341c6c08d47006e01549ac8086800b0494487820504de025c6e44003824a0814001890f1b7d000e09282050212049432782050c62001400180630169000e09280090142000a004c5f5019d000e0928205009a379405180030c62049410280050012112c67a4009824a243c32782050036417c676826f2166399c06f8078800b0494113890f040a04a42fa812502620494102864f00c604cc2fa8d6b006a0494113890f040a084c06380b31d120d140ca80090eea000c002875f00be00e46d68041004e0554738869d020a0c62099ce7f018e3612098c0a3019d018e3058062825f306406740af815e04aa07dc60b082a020c0424051a49e013407d402380a2008a027c051009d04b602882c6825701448d8412980a20512062c051018902f602880bc80fb014403e412780a20a42092c05128ad02de02880b681fb014407e412380a20732090c0512645047e028920a823b0144980411780a24be208ac0512615044602892fe821f014497e40d180a2420a041c05120f5018e0288670803b0144031400f80a2007400791b080b301b4861404b80a2012c02c842d0c1e4daa016c1d90059014600080d1047a138c02880828017002c0e44107874209f2082c3a1027d04061d0816a8023323c00840fd948e004207bc333002103d61d0822e81e70e848a740f182da0042077c4cb002103a68bb801081cb43e400840e387423ba206fc3a10519035e1dd801081a3035c000401983060062012c1d9004901860e88010809b01340304079917a0042039c68300fd01967cf8010809b013411e404f83ca01d40258106809b00cc032804d01a2138c03986ff081a3c9c3e6804e80e718e417f869910221e34027c22900fd013602686ab0066103479387c5107644e4031404d809a013c9b5840d0c720362026c065015200cc0318663002e10b430580e300e6183c02c855f0b5e3f0c2ec90bf00ca0bfc20680df01ca38d408d817b00e2156c03c86390099039613180e500e201e431c8d1681cb157c2d78fc30a060bfc28e822f03a2041422081bf0d9a0ca479940e3885a183c02c855f0b5e3f0c0ae850300ca00cc20680bb019246c405780630cc6124c3e2907f1fa6038c038851d0375038e2ad80790369037637b801080cb005c0b180650c1618140f28075009602b48d880cd017209bc06dd0b30fdd0196216804b01890146490807e802f10343098051002a08f400b8065085a0344271807100fe156c03c8435089d019600b8061847a00cc04182a300a6008e031887900fd006635a81691b69005e0ad823c802b08f400a85b103da184c0288023002e018431c8c6909360194019811b0d6a16c40dd85970032067c1438e1a8033083c00c40658c2601440328023041e3dc4350859722da0066093822e802f045c00ac1ed0066046c028861322a610b404e823d0b5e005412b86b500324e5c0748253116e005a00cc1ed002a095c8a9823d0b5e184c028842d013a019410786530d42070c0b8930b003100568a981ed0c260144019842d047a036c0b986530b5e027408d820f0d6a06ec11793971a56019c02982a300fe005407a80e51b11036e04e81c081b300cc67c80b10461035e068823c8013002484740d38012479a067c009019d02c6004831a814b002461c409b80122fc2043c0091ea101fe004829e80ef00240f04071801206ba037c009034501ae004819680cf00240be4019a2da070c0cd801880cb08cc2b1806080bb369c6dd83431c85010e3f287c4807f0a8c000403b88da123c40c87a10866204c9b0804480630764079402b8b9a161404d84d90a8607f200bc23d053a00042e48031002e03dc02e803f024201fc01d8091038a1fbc05981ed03b608940218c851b9634a46f582090c3a00ac3218065217e379424685f700ce19ac21486ff0d364b446f74067989645f46f78fbd05c5019694480831896188c310818d1ed60372021c1230d1a34d201dc60d121e07740f682251f82048c021803b00ca4c2c8be8c4b0105019669c927505c500c600085cb0479005e02e803f0002048403f806f0c1a0a3c0f682250446019400b81d90479005e385807101fa133c00b8067003a00c2033c217066a009c35380b1026e41ea00bc217002e01ac033832f01b24cc2032c1210c1a0a3c111822503da133c03285cb0e1608bc038c7050e1201c467b83b880df000409084cf007e02440e2914f044a4714385807680bb00fc12284768087048c3478d32807f0004090805d03ca075c059803f1fa201a415088bd188100fe004812103ae00041378cd701ee0c146e5861d1b7e0794135805d053a00fc3ba87790efe1e7411c83690542071c1eb403f82023d4c19d8def034a377a01dc4a3217d00c691580dc805300240f140078c1600b2000c0291bce0004018881e800300040038ddb008600ec126803e8087001c6ed824f007f0b9c6e840318002001c6ed82eb1ba2)) (q (ReplayFast.packedGroup 6 0x8c948805a80130074003944f021a00cc033800900fe11b400685af00464e2c02d400d803a00cc2d4866319f202c427f89be8013001c08680330016007401985a90cc6001ca278067021a33e405884ff019626fc23580088017007433181070cf60a8c066804d0c720c1493a86990d56204c7cd801a800f007403b823d0da2001c00585590c72032c67c85030abe16bc01980fd020e00342e6804d269900364b8801a801700cc00e823d03b2001c331800300160254151802b060a3a9473a80fb005a099c012400b800208f2003c07700ce06642dd823d0da200cc005807f000e00060118000800f007495c800719f1002e11e800b001a033433d400d803a08f400585af00ce00cc2d4866300ee1b440cc803f0ab218e44848071001a1b74411882510563ca47cd8089102e1c0434c857f2639003635586b50a3a046a005c01d047a00cc67c92b9007d001e00e846d0b52198c2ac8639086a1ee420692750d561b7441188250fc23e6c2bb8700800b0a8c2e6858501c10006029800080070014132823d000e001431880030066003400e86630b52002c08d86b50dbe20943d08efd1f361c042bd800f19f2153c289834304be3912007d2750abe16bc20680170042048a005c00b0672000c019801d0cc616a400380050c62003467c809b01b2153c36f88251dfa3e6c289801b0e020124375879b10061e2c01e92e31c8a0d2c74e400b805e001e002800304be099406a4005800600cc0068005081a08f4005800704b60f1c06c936b0abe16bc06e8357024e3302003c00b000a000c019800d009a001a005c23d000a000c019800d0016005c026800f009e03e414086ff1c7e0d1408d838d0c7200a2007c2630152008c31c80c2801708f4002840d000600cc006825b0cca00741c6839b0b5201dc0fa86390da2076443a8cf926d616bc1ab80d504c6030c03f846d0086123a003c1911d7900160068005006600743318003001a142c04d8e1e800b001467c40038006049402680008007000c00680330136001693a823c80070014001860104be09940624003801a386c0018033000e098c0118639018608f2003c003001a2412001c005024a00340548007000602f40eb8649048a0592003c1250152001408b800d1d1a001c08d80f50016183412280831ca20b7c761400b83ae390c02e806106763a6c07f931b04de08ec0784007803a04940548005006600340f6838d018a08f403b860b24ea1b4467c93c90026003a002c23d003a047c006800500160044003400b817619748358125009a49d467c4007801a18e475e4005802a07640928227021e047c0068005154a020c04a82a3000d00160b282ef06fa19a4120806d000a002a00ac015104a4eea00ac0bb0cba00cc044801c80231804625400f80a60542006c6ab001a18c401986df104a003c12f8129017600743318088801f0994006c00f0066004408a86c704b602a40068015047a014c00e8073252201fa00ac0cd0479003607c867d003a198c2d48f2100260544006840d008a00ec04a807e80230054019800f06b20e3400f8011022200bc11e4011802a003c0198359071a007c0548075002202e4137823d019a036a008c23d06b2003c0198015071a007c05480f9018201f4045808f069e0d6c3558029009618e443b86df051220947cd801b0d1203740188081004e1c2c008403181f209bc861870b01ee439a014c01303b209bc02c8044803f1aac09280d50cca007403b80bf01921b44790926502a200a433d811c802b003c00a8359025202a40928cc1047a18e4029809e802b003c08a825b015204a430886a1002e1a7c12e930d017a45f43638033003a198c07a8503001e08f42d780150d1202dc0744015819a3c84018400f8d56003c019801d0cc608f400a81150d8e096c00f812904ba005c182802302260a8c05a401f803a198c17f8023003e0ca483086de803f01c433d809905450056037806b0066007433185a90d560ce41ac838d073604a403b807105fe1b442ae90b522d6209431986371f36029c380801b0dd61bb438c8048801f00541ad8047001e04ac7ae80ad01560e5407a8f6301ba035a00ac0bb0d5600cc00e800f025a198c2d48089104a1fcc36f86390b8a00a400a86e10da201dc1c686c70376140c927801f0b5e02ba00ac1d90aba153c0388cf9013a0e6c9bd80ed249e3d8c00a8050805f21dc026867a80371bbc00e8663020500261518084800b01340224003801200140018125044e243c1028129005e04942fa81310d1e359c1a2801a805f049411380050006002438585f502620b84696401b824a17d4069868f1a6d0026001868f0012006c0638d77003604941028009000a023404080c7044e243c109802f00c2009c2fa8125025200d43bb8125009100d61a1833b068a35a40aa8d86805f006c00480050bea031c09282271a32033c05080e2803718e4092822700061a3c0028009009a00d401b85f5121e081400d90b3005e337c48d80cf02521de40508cf30f3a0d140718048805f17d42b9802f0ef61cbc097807b00ae347201bc63119e2362c6c98d1f04b2029201ac125121e081431880b3006e09bc26b863900d2006c03c81188013193c31880350012000c002868f024a089c102810b0072246c3bc879d121e010468a812901e6012467d834519dd010632780628073) (q (ReplayFast.packedGroup 2 0x198c0328067001219f495c940d19f2206c281855f0cf61d2407780cd27e201c2002c033003a002c67c854f0b4613fc00486630dde026c95c801b01d6076441a840d001a01fc34282a3012a0014073802501e6099c06881210121003600e800710be249c02d90130201002e00e80090cfa16bc019800b00fe) (ReplayFast.packedGroup 1 0x8f400e80090cfa00cc001807f25220002001c007000a000c019800b03b20a8c04a867b0b9a160c2c4925b01ca046c36380188017007400380050066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31982 : (runProg 6 (evenMask 217) (s31982,get4 s31982 0) p31982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h32 h40 h56 h60 h64 h78 h80 h84 h87 h120 h124 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31982 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z774 u80 80) u111 111),(R Z4906 u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5715 u32 32) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),(R (R (R Z7371 u16 16) u40 40) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u84 Z173 84),(R Z4124 u78 78),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1076,(R (R Z5063 u32 32) u78 78),Z1076,Z1076⟩,⟨(R u109 Z1931 109),(R (R Z6241 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 (R u23 Z2794 23) 56),Z7669,(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨Z328,Z4444,Z328,Z328⟩,⟨(R u23 Z1204 23),(R Z5237 u32 32),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6779,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z507 u78 78),(R Z4733 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1407,(R Z5497 u126 126),Z1407,Z1407⟩,⟨(R u45 Z2312 45),Z7079,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,(R Z4935 u126 126),Z908,Z908⟩,⟨Z1772,(R Z5755 u32 32),Z1772,Z1772⟩,⟨(R u113 Z2603 113),Z7411,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,(R Z4156 u78 78),Z194,Z194⟩,⟨(R u30 Z1106 30),(R (R Z5117 u32 32) u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1979,Z6294,Z1979,Z1979⟩,⟨(R u113 Z2924 113),(R Z7746 u28 28),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z359,Z4484,Z359,Z359⟩,⟨Z1283,Z5259,Z1283,Z1283⟩,⟨Z2206,(R (R Z6901 u16 16) u80 80),Z2206,Z2206⟩,Z3326⟩,⟨⟨(R u107 Z548 107),(R Z4759 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1466,(R Z5606 u126 126),Z1466,Z1466⟩,⟨(R u45 Z2333 45),Z7191,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3974,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z988 u87 87),(R Z4989 u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1828 107),(R Z5855 u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2681,Z7479,Z2681,Z2681⟩⟩,⟨⟨Z256,Z4210,Z256,Z256⟩,⟨Z1134,(R Z5140 u78 78),Z1134,Z1134⟩,⟨(R Z2017 u40 40),(R Z6550 u28 28),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2992,(R Z7838 u40 40),Z2992,Z2992⟩⟩,⟨⟨(R Z401 u80 80),Z4530,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1317,(R Z5301 u126 126),Z1317,Z1317⟩,⟨(R u107 Z2238 107),Z6939,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3392⟩,⟨⟨(R Z612 u80 80),Z4807,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u30 Z1525 30),Z5638,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R (R Z7297 u16 16) u28 28) u80 80),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4044 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1031 84),(R Z5012 u32 32),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1885,Z6114,Z1885,Z1885⟩,⟨Z2742,(R Z7589 u28 28),Z2742,Z2742⟩⟩,⟨⟨Z289,Z4340,Z289,Z289⟩,⟨(R u23 Z1156 23),(R Z5172 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2076,(R (R Z6715 u16 16) u80 80),Z2076,Z2076⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨Z463,(R Z4568 u32 32),Z463,Z463⟩,⟨(R Z1355 u94 94),Z5455,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2270 107),(R Z7022 u40 40),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3451⟩,⟨⟨(R u109 Z663 109),Z4850,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u23 Z1589 23),Z5674,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2514 113),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4911 u32 32) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5720,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z7375 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4138 u78 78),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1090 u87 87),(R Z5089 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1949,(R (R (R Z6253 u16 16) u28 28) u80 80),Z1949,Z1949⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7676 u40 40),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z335,Z4449,Z335,Z335⟩,⟨(R u84 Z1238 84),Z5241,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6806,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R Z511 u78 78),Z4739,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1412,Z5589,Z1412,Z1412⟩,⟨(R u109 Z2317 109),(R Z7135 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3553⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨(R u84 Z923 84),(R Z4956 u32 32),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1778,(R (R Z5766 u32 32) u126 126),Z1778,Z1778⟩,⟨(R u113 Z2614 113),Z7430,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4166 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1111,(R Z5122 u78 78),Z1111,Z1111⟩,⟨Z1985,Z6334,Z1985,Z1985⟩,⟨Z2942,(R Z7761 u28 28),Z2942,Z2942⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4492,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1292,(R Z5266 u126 126),Z1292,Z1292⟩,⟨(R u43 Z2216 43),(R (R Z6920 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3339⟩,⟨⟨(R u107 Z557 107),Z4769,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 Z1471 30),(R Z5611 u32 32),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2337 45),Z7200,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3998,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1019 84),Z4994,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1847,Z6034,Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z7504,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z262,Z4220,Z262,Z262⟩,⟨(R Z1143 u94 94),(R (R Z5146 u78 78) u126 126),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2022,Z6638,Z2022,Z2022⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z405 u80 80),(R Z4546 u126 126),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1327,(R Z5433 u32 32),Z1327,Z1327⟩,⟨Z2242,Z6959,Z2242,Z2242⟩,Z3397⟩,⟨⟨(R Z616 u80 80),(R Z4828 u32 32),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u30 Z1529 30),Z5654,(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u128 Z2475 128),(R (R Z7304 u16 16) u80 80),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4070,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1035 84),(R (R Z5019 u32 32) u126 126),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1889,Z6162,Z1889,Z1889⟩,⟨Z2754,(R Z7618 u40 40),Z2754,Z2754⟩⟩,⟨⟨Z296,(R Z4363 u126 126),Z296,Z296⟩,⟨(R u23 Z1160 23),(R (R Z5185 u78 78) u126 126),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2082,Z6733,Z2082,Z2082⟩,Z3105⟩,⟨⟨Z475,Z4596,Z475,Z475⟩,⟨Z1360,Z5459,Z1360,Z1360⟩,⟨(R u107 Z2277 107),Z7051,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3460⟩,⟨⟨(R u30 Z679 30),Z4854,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1604,(R Z5685 u126 126),Z1604,Z1604⟩,⟨(R u113 Z2518 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4916 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1753,(R Z5730 u126 126),Z1753,Z1753⟩,⟨(R u113 Z2557 113),(R (R (R Z7384 u16 16) u40 40) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4144 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1096,(R Z5093 u78 78),Z1096,Z1096⟩,⟨(R Z1965 u40 40),(R (R Z6263 u16 16) u80 80),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u56 Z2853 56),Z7683,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z348,(R Z4461 u126 126),Z348,Z348⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5248 u32 32),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2177,Z6825,Z2177,Z2177⟩,(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128)⟩,⟨⟨(R u43 Z521 43),Z4746,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u84 Z1444 84),Z5593,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2325 109),(R Z7161 u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z934,Z4979,Z934,Z934⟩,⟨Z1782,(R (R Z5777 u32 32) u126 126),Z1782,Z1782⟩,⟨Z2628,(R Z7445 u28 28),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z231 65),(R Z4171 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1115 30),(R Z5129 u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1989,Z6386,Z1989,Z1989⟩,⟨(R u60 Z2957 60),(R Z7806 u40 40),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z382,(R Z4508 u126 126),Z382,Z382⟩,⟨Z1302,(R Z5271 u32 32),Z1302,Z1302⟩,⟨(R u43 Z2225 43),(R (R (R Z6926 u16 16) u40 40) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3359⟩,⟨⟨(R Z587 u16 16),(R Z4774 u32 32),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1507,Z5620,Z1507,Z1507⟩,⟨(R u109 Z2357 109),(R Z7242 u40 40),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4004,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1023 84),(R Z5000 u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1862 u40 40),(R Z6062 u28 28),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2718 113),Z7559,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z270,(R Z4246 u126 126),Z270,Z270⟩,⟨(R Z1147 u94 94),(R (R Z5151 u32 32) u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2035,(R Z6658 u40 40),Z2035,Z2035⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z429,(R Z4556 u32 32),Z429,Z429⟩,⟨Z1341,Z5438,Z1341,Z1341⟩,⟨(R u43 Z2246 43),Z6975,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3417⟩,⟨⟨(R u45 Z627 45),Z4833,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u30 Z1539 30),Z5658,(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R u113 Z2506 113),(R (R (R Z7314 u16 16) u40 40) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3686⟩⟩,⟨⟨⟨Z141,Z4080,Z141,Z141⟩,⟨(R u84 Z1039 84),(R Z5040 u126 126),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u45 Z1899 45),Z6186,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7637 u40 40),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z300,Z4423,Z300,Z300⟩,⟨(R u23 Z1164 23),(R Z5212 u32 32),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2090,Z6745,Z2090,Z2090⟩,(R u45 Z3125 45)⟩,⟨⟨Z488,Z4652,Z488,Z488⟩,⟨(R Z1385 u28 28),(R Z5466 u32 32),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2301 45),(R (R (R Z7062 u16 16) u40 40) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3465⟩,⟨⟨(R Z746 u16 16),(R Z4861 u32 32),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u127 Z1611 127),Z5693,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2524 49),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z904 u20 20),Z4925,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1768,(R Z5741 u126 126),Z1768,Z1768⟩,⟨(R u49 Z2578 49),(R (R Z7389 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z185,(R (R Z4149 u32 32) u78 78),Z185,Z185⟩,⟨(R u30 Z1100 30),(R Z5097 u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R Z1969 u40 40),(R (R Z6277 u16 16) u80 80),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),Z7708,(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z352 u87 87),Z4470,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1275,Z5252,Z1275,Z1275⟩,⟨Z2202,(R (R Z6885 u16 16) u80 80),Z2202,Z2202⟩,Z3322⟩,⟨⟨(R u43 Z531 43),(R Z4755 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1451,Z5600,Z1451,Z1451⟩,⟨Z2329,(R (R (R Z7178 u16 16) u28 28) u80 80),Z2329,Z2329⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z960 u20 20),Z4983,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u107 Z1815 107),Z5823,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7461,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u65 Z239 65),Z4203,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1127,(R Z5133 u78 78),Z1127,Z1127⟩,⟨Z1993,Z6478,Z1993,Z1993⟩,⟨(R u60 Z2962 60),(R Z7833 u40 40),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z391,Z4519,Z391,Z391⟩,⟨Z1307,(R Z5290 u126 126),Z1307,Z1307⟩,⟨(R u107 Z2230 107),(R (R Z6930 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3375⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4800,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1516 u94 94),(R Z5630 u126 126),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7281 u40 40),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4016,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1027 84),Z5005,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1876,Z6094,Z1876,Z1876⟩,⟨(R u113 Z2726 113),Z7574,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z277,Z4325,Z277,Z277⟩,⟨(R u23 Z1152 23),(R Z5160 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R Z2044 u111 111),Z6678,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u65 Z449 65),(R Z4564 u32 32),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1348,Z5448,Z1348,Z1348⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6996 u28 28),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3434⟩,⟨⟨(R u45 Z634 45),Z4840,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1572,(R Z5665 u32 32),Z1572,Z1572⟩,⟨(R u113 Z2510 113),(R (R Z7324 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3710⟩⟩,⟨⟨⟨Z159,Z4096,Z159,Z159⟩,⟨(R u23 Z1044 23),(R Z5058 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u109 Z1918 109),Z6222,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2785 u126 126),(R Z7650 u28 28),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u23 Z314 23),Z4428,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1168 23),Z5217,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R Z2099 u120 120),(R (R Z6771 u16 16) u80 80),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u109 Z3150 109)⟩,⟨⟨Z500,Z4676,Z500,Z500⟩,⟨Z1389,(R Z5479 u126 126),Z1389,Z1389⟩,⟨(R u45 Z2308 45),(R (R Z7066 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3493⟩,⟨⟨Z750,Z4889,Z750,Z750⟩,⟨(R u128 Z1658 128),(R Z5709 u32 32),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u49 Z2529 49),(R (R (R (R Z7356 u16 16) u28 28) u40 40) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3769,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z775 u80 80) u111 111),(R Z4908 u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5717,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7372 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z174,(R Z4130 u78 78),Z174,Z174⟩,⟨Z1077,(R Z5067 u78 78),Z1077,Z1077⟩,⟨(R u109 Z1936 109),(R (R Z6242 u16 16) u80 80),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u56 (R u23 Z2797 23) 56),(R Z7673 u40 40),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨Z330,Z4445,Z330,Z330⟩,⟨(R u56 (R u23 Z1205 23) 56),Z5238,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6785,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u128 (R u127 Z3238 127) 128)⟩,⟨⟨(R Z508 u78 78),Z4734,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1408,(R Z5501 u126 126),Z1408,Z1408⟩,⟨(R u109 Z2314 109),Z7110,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z920 84),Z4953,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1774,(R (R Z5759 u32 32) u126 126),Z1774,Z1774⟩,⟨(R u113 Z2604 113),(R Z7413 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4160 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1107,(R Z5118 u78 78),Z1107,Z1107⟩,⟨Z1981,(R Z6310 u28 28),Z1981,Z1981⟩,⟨(R u113 Z2928 113),(R Z7749 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z365,Z4488,Z365,Z365⟩,⟨Z1284,Z5260,Z1284,Z1284⟩,⟨(R u43 Z2212 43),Z6905,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3327⟩,⟨⟨(R u107 Z551 107),(R Z4762 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1467 30),(R Z5608 u32 32),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u45 Z2334 45),(R Z7192 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3976,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1016 84),Z4991,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1833,Z5982,Z1833,Z1833⟩,⟨(R u49 Z2682 49),Z7481,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z257,Z4212,Z257,Z257⟩,⟨Z1137,(R Z5141 u78 78),Z1137,Z1137⟩,⟨(R Z2018 u40 40),(R Z6554 u28 28),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7846,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z402,Z4532,Z402,Z402⟩,⟨(R u30 Z1324 30),(R Z5305 u126 126),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u107 Z2239 107),Z6941,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3393⟩,⟨⟨(R Z613 u80 80),(R Z4811 u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u30 Z1526 30),(R Z5641 u126 126),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7299 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4052 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1032 84),(R Z5013 u32 32),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1886,Z6122,Z1886,Z1886⟩,⟨(R u56 Z2748 56),(R Z7606 u40 40),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z292,Z4348,Z292,Z292⟩,⟨(R u23 Z1157 23),(R (R Z5176 u78 78) u126 126),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2077,Z6724,Z2077,Z2077⟩,(R u60 (R Z3076 u28 28) 60)⟩,⟨⟨Z470,(R Z4572 u32 32),Z470,Z470⟩,⟨(R Z1356 u94 94),Z5456,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2272 107),(R Z7023 u40 40),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3452⟩,⟨⟨(R u109 Z664 109),Z4851,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1599,(R Z5678 u126 126),Z1599,Z1599⟩,⟨(R u113 Z2515 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4912 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5723 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),(R (R (R Z7377 u16 16) u40 40) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z178,(R Z4139 u78 78),Z178,Z178⟩,⟨(R Z1091 u87 87),(R Z5090 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1950,(R (R (R Z6254 u16 16) u28 28) u80 80),Z1950,Z1950⟩,⟨(R u56 Z2841 56),Z7678,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z341,Z4450,Z341,Z341⟩,⟨(R u84 Z1239 84),Z5242,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2155,Z6810,Z2155,Z2155⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z512,Z4740,Z512,Z512⟩,⟨Z1440,Z5590,Z1440,Z1440⟩,⟨(R u109 Z2322 109),Z7155,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z924 84),Z4960,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1779,(R Z5768 u32 32),Z1779,Z1779⟩,⟨(R u113 Z2616 113),(R Z7434 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4168 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1112 30),(R (R Z5125 u78 78) u126 126),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1986,Z6338,Z1986,Z1986⟩,⟨Z2946,(R Z7764 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4496,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1293,(R Z5268 u32 32),Z1293,Z1293⟩,⟨(R u43 Z2222 43),(R (R (R Z6922 u16 16) u28 28) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3351⟩,⟨⟨(R u107 Z558 107),Z4771,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1479,(R (R Z5615 u32 32) u126 126),Z1479,Z1479⟩,⟨(R u45 Z2338 45),(R Z7228 u28 28),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3999,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1020 84),Z4995,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1853,(R (R Z6037 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u113 Z2712 113),Z7508,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z263,Z4232,Z263,Z263⟩,⟨Z1144,(R (R Z5148 u32 32) u78 78),Z1144,Z1144⟩,⟨Z2028,Z6642,Z2028,Z2028⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z406,(R Z4547 u126 126),Z406,Z406⟩,⟨Z1335,Z5434,Z1335,Z1335⟩,⟨(R u43 Z2243 43),Z6963,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3399⟩,⟨⟨(R Z617 u80 80),Z4829,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u30 Z1536 30),Z5655,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u128 Z2478 128),(R (R Z7308 u16 16) u80 80),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4072,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1036 84),(R Z5027 u126 126),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1890,(R (R Z6170 u16 16) u80 80),Z1890,Z1890⟩,⟨Z2759,(R Z7619 u40 40),Z2759,Z2759⟩⟩,⟨⟨(R Z297 u78 78),(R Z4364 u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1161 23),Z5209,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2084,Z6735,Z2084,Z2084⟩,(R u45 Z3111 45)⟩,⟨⟨Z477,(R Z4616 u126 126),Z477,Z477⟩,⟨Z1371,(R Z5462 u126 126),Z1371,Z1371⟩,⟨(R Z2294 u124 124),(R (R Z7056 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3462⟩,⟨⟨(R u30 Z688 30),(R Z4857 u126 126),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u127 Z1605 127),Z5687,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2519 113),(R (R Z7339 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4919 u78 78) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1754,Z5732,Z1754,Z1754⟩,⟨(R u113 Z2558 113),(R (R (R Z7385 u16 16) u40 40) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z182,(R Z4145 u78 78),Z182,Z182⟩,⟨(R u30 Z1097 30),(R Z5094 u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R Z1966 u40 40),(R (R Z6266 u16 16) u80 80),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z7685,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4462 u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1254,Z5249,Z1254,Z1254⟩,⟨Z2178,(R Z6840 u28 28),Z2178,Z2178⟩,Z3317⟩,⟨⟨(R u43 Z522 43),(R Z4749 u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1445,(R Z5596 u126 126),Z1445,Z1445⟩,⟨(R u109 Z2326 109),Z7164,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,Z4980,Z936,Z936⟩,⟨Z1784,(R (R Z5781 u32 32) u126 126),Z1784,Z1784⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7447 u28 28) u40 40),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4172 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1122,(R Z5130 u78 78),Z1122,Z1122⟩,⟨Z1990,Z6394,Z1990,Z1990⟩,⟨(R u60 Z2958 60),Z7815,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z383,(R Z4514 u32 32),Z383,Z383⟩,⟨Z1304,(R (R Z5275 u32 32) u126 126),Z1304,Z1304⟩,⟨(R u107 Z2226 107),(R (R Z6927 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3363⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4775,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1513 u94 94),(R Z5623 u126 126),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2360 109),Z7246,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3649⟩⟩,⟨⟨⟨Z87,Z4008,Z87,Z87⟩,⟨(R u84 Z1024 84),(R Z5002 u32 32),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1863 u40 40),Z6074,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2719 113),Z7564,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z272,(R Z4247 u126 126),Z272,Z272⟩,⟨(R u23 Z1149 23),(R (R Z5152 u32 32) u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2038,(R Z6662 u40 40),Z2038,Z2038⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u65 Z437 65),(R Z4558 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1342,(R Z5441 u126 126),Z1342,Z1342⟩,⟨(R u43 Z2247 43),Z6978,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3418⟩,⟨⟨(R u45 Z628 45),(R Z4836 u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R u30 Z1540 30) u32 32),(R Z5661 u126 126),(R (R u30 Z1540 30) u32 32),(R (R u30 Z1540 30) u32 32)⟩,⟨(R u113 Z2507 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3688⟩⟩,⟨⟨⟨Z146,(R Z4082 u32 32),Z146,Z146⟩,⟨(R u84 Z1040 84),Z5042,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u45 Z1904 45),(R Z6194 u28 28),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7644 u28 28),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u23 Z308 23),Z4424,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1165 23),Z5213,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2093,Z6746,Z2093,Z2093⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨Z489,Z4656,Z489,Z489⟩,⟨Z1386,(R Z5467 u32 32),Z1386,Z1386⟩,⟨(R u45 Z2303 45),(R (R Z7063 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3467⟩,⟨⟨(R Z747 u16 16),(R Z4862 u32 32),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u127 Z1614 127),(R Z5696 u126 126),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2525 49),(R (R Z7345 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3831,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z905 u20 20),Z4926,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1769,(R Z5745 u126 126),Z1769,Z1769⟩,⟨(R u49 Z2579 49),(R (R Z7390 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4150 u32 32) u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u30 Z1103 30),(R (R Z5100 u78 78) u126 126),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1970,(R (R Z6278 u16 16) u80 80),Z1970,Z1970⟩,⟨Z2893,Z7725,Z2893,Z2893⟩⟩,⟨⟨Z353,Z4472,Z353,Z353⟩,⟨Z1276,Z5253,Z1276,Z1276⟩,⟨Z2203,Z6886,Z2203,Z2203⟩,Z3323⟩,⟨⟨(R u107 Z542 107),(R Z4756 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u84 Z1453 84),Z5601,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2330 45),(R (R Z7180 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z970 84),Z4984,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u107 Z1818 107),(R Z5826 u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u84 Z2664 84),(R Z7468 u40 40),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z247,Z4204,Z247,Z247⟩,⟨Z1128,(R (R Z5136 u78 78) u126 126),Z1128,Z1128⟩,⟨Z1994,Z6486,Z1994,Z1994⟩,⟨Z2965,(R Z7834 u40 40),Z2965,Z2965⟩⟩,⟨⟨Z392,Z4520,Z392,Z392⟩,⟨(R u30 Z1312 30),Z5293,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u107 Z2232 107),Z6932,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3376⟩,⟨⟨Z594,Z4801,Z594,Z594⟩,⟨(R Z1517 u94 94),Z5632,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7285,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4024,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1028 84),Z5006,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1879,Z6102,Z1879,Z1879⟩,⟨Z2731,Z7576,Z2731,Z2731⟩⟩,⟨⟨Z283,Z4328,Z283,Z283⟩,⟨(R u23 Z1153 23),(R (R Z5163 u78 78) u126 126),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z2046 u111 111),Z6690,(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u107 Z3045 107)⟩,⟨⟨Z455,(R Z4565 u32 32),Z455,Z455⟩,⟨Z1349,Z5449,Z1349,Z1349⟩,⟨(R u43 Z2251 43),(R Z6997 u28 28),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3436⟩,⟨⟨(R u109 Z657 109),Z4843,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u23 Z1583 23),(R Z5666 u32 32),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u113 Z2511 113),(R (R (R Z7326 u16 16) u40 40) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3712⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4100,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u23 Z1057 23),(R Z5060 u78 78),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u109 Z1924 109),Z6226,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7661 u40 40),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z315,(R Z4430 u32 32),Z315,Z315⟩,⟨(R u23 Z1171 23),(R Z5220 u126 126),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R Z2100 u120 120),(R (R (R Z6773 u16 16) u40 40) u80 80),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u109 Z3151 109)⟩,⟨⟨Z501,(R Z4688 u126 126),Z501,Z501⟩,⟨Z1390,Z5482,Z1390,Z1390⟩,⟨(R u45 Z2309 45),Z7068,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3495⟩,⟨⟨Z764,(R Z4892 u126 126),Z764,Z764⟩,⟨(R u128 Z1660 128),(R Z5710 u32 32),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2530 49),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3771,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z776 u111 111),(R Z4909 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5718,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z7373 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4132 u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1078,(R Z5068 u78 78),Z1078,Z1078⟩,⟨Z1939,(R (R Z6246 u16 16) u80 80),Z1939,Z1939⟩,⟨(R u127 Z2827 127),(R Z7674 u40 40),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z331,Z4447,Z331,Z331⟩,⟨(R u56 (R u23 Z1211 23) 56),Z5239,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6786,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨Z509,Z4736,Z509,Z509⟩,⟨Z1409,Z5587,Z1409,Z1409⟩,⟨(R u109 Z2315 109),Z7111,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z921 84),Z4954,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1775,(R Z5761 u32 32),Z1775,Z1775⟩,⟨(R u113 Z2605 113),Z7419,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4164 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1109 30),(R Z5119 u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1982,Z6318,Z1982,Z1982⟩,⟨(R u113 Z2934 113),(R (R Z7755 u28 28) u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4489,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1286,Z5262,Z1286,Z1286⟩,⟨(R u43 Z2213 43),(R (R Z6917 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3328⟩,⟨⟨(R u107 Z554 107),(R Z4763 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 Z1468 30),(R Z5609 u32 32),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2335 45),(R Z7196 u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3980 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1017 84),(R Z4992 u32 32),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1837,Z6014,Z1837,Z1837⟩,⟨(R u49 Z2687 49),Z7484,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z258,(R Z4214 u32 32),Z258,Z258⟩,⟨Z1140,(R Z5142 u78 78),Z1140,Z1140⟩,⟨(R Z2020 u40 40),(R Z6562 u28 28),(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R Z403 u80 80),Z4536,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u30 Z1325 30),Z5431,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u107 Z2240 107),Z6942,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3394⟩,⟨⟨(R Z614 u80 80),Z4826,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u30 Z1527 30),(R Z5645 u126 126),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z7301 u16 16) u40 40) u80 80),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4056,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1033 84),(R Z5014 u32 32),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1887,(R Z6130 u28 28),Z1887,Z1887⟩,⟨(R u56 Z2749 56),Z7608,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4361 u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1158 23),(R Z5178 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2079,(R Z6725 u40 40),Z2079,Z2079⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨Z471,(R (R Z4582 u32 32) u126 126),Z471,Z471⟩,⟨(R Z1358 u94 94),Z5457,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2273 107),Z7027,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3454⟩,⟨⟨(R Z665 u78 78),Z4852,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1601,Z5681,Z1601,Z1601⟩,⟨(R u113 Z2516 113),(R (R Z7336 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4914 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1731,Z5725,Z1731,Z1731⟩,⟨(R u113 Z2555 113),(R (R Z7379 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4140 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1094 u87 87),(R Z5091 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1962,(R (R Z6261 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u56 Z2844 56),Z7680,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z344,Z4451,Z344,Z344⟩,⟨Z1241,(R Z5245 u126 126),Z1241,Z1241⟩,⟨Z2175,Z6821,Z2175,Z2175⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u43 Z516 43),(R Z4741 u32 32),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u84 Z1441 84),Z5591,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2323 109),(R Z7158 u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,Z4961,Z926,Z926⟩,⟨Z1780,(R (R Z5772 u32 32) u126 126),Z1780,Z1780⟩,⟨(R u113 Z2617 113),(R Z7438 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4169 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1113 30),(R Z5127 u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1987,Z6358,Z1987,Z1987⟩,⟨(R u60 Z2947 60),(R Z7803 u40 40),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4505 u126 126),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1296,(R Z5269 u32 32),Z1296,Z1296⟩,⟨(R u43 Z2223 43),(R (R Z6924 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3352⟩,⟨⟨Z565,Z4772,Z565,Z565⟩,⟨Z1503,Z5617,Z1503,Z1503⟩,⟨(R u45 Z2339 45),(R Z7232 u40 40),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4000,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1021 84),Z4996,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1858 u40 40),(R (R Z6038 u16 16) u80 80),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2713 113),Z7510,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z267,Z4236,Z267,Z267⟩,⟨(R Z1145 u94 94),(R (R Z5149 u32 32) u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2029,Z6646,Z2029,Z2029⟩,Z2999⟩,⟨⟨(R u1 Z411 1),(R Z4548 u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1336,Z5435,Z1336,Z1336⟩,⟨(R u43 Z2244 43),Z6967,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3403⟩,⟨⟨Z618,Z4830,Z618,Z618⟩,⟨(R u30 Z1537 30),Z5656,(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R (R Z7310 u16 16) u28 28) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4076,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1037 84),Z5030,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u45 Z1892 45),Z6174,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2770,Z7628,Z2770,Z2770⟩⟩,⟨⟨(R Z298 u78 78),Z4421,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1162 23),Z5210,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2086,Z6736,Z2086,Z2086⟩,(R u45 Z3113 45)⟩,⟨⟨Z478,Z4632,Z478,Z478⟩,⟨(R Z1383 u28 28),(R Z5464 u32 32),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2299 45),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3463⟩,⟨⟨(R Z693 u16 16),(R Z4859 u32 32),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u127 Z1608 127),Z5688,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2521 113),(R (R Z7340 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4922,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,(R Z5736 u126 126),Z1755,Z1755⟩,⟨Z2575,(R (R (R Z7386 u16 16) u40 40) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u84 Z183 84),(R Z4146 u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1098,(R Z5095 u78 78),Z1098,Z1098⟩,⟨(R Z1967 u40 40),(R (R (R Z6269 u16 16) u40 40) u80 80),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),(R Z7689 u28 28),(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4463 u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1255,Z5250,Z1255,Z1255⟩,⟨Z2197,(R Z6871 u40 40),Z2197,Z2197⟩,Z3319⟩,⟨⟨(R u43 Z525 43),(R Z4751 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u84 Z1447 84),(R Z5598 u32 32),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2327 109),Z7165,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z953 23),(R Z4981 u32 32),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u43 Z1789 43),(R Z5794 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u60 Z2636 60),(R Z7449 u28 28),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4184 u78 78) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1124,(R Z5131 u78 78),Z1124,Z1124⟩,⟨Z1991,(R Z6454 u28 28),Z1991,Z1991⟩,⟨(R u60 Z2959 60),(R Z7820 u40 40),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z386,(R Z4516 u32 32),Z386,Z386⟩,⟨Z1305,(R Z5283 u126 126),Z1305,Z1305⟩,⟨(R u107 Z2228 107),(R (R Z6928 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3370⟩,⟨⟨(R Z589 u28 28),Z4778,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1514 u94 94),Z5626,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z7255 u28 28),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4010 u32 32),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1025 84),Z5003,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1869,Z6086,Z1869,Z1869⟩,⟨(R u113 Z2720 113),(R Z7568 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z273,(R Z4248 u126 126),Z273,Z273⟩,⟨(R u23 Z1150 23),(R (R (R Z5155 u32 32) u78 78) u126 126),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2041,(R Z6666 u40 40),Z2041,Z2041⟩,(R u107 Z3041 107)⟩,⟨⟨(R u65 Z440 65),(R Z4560 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z5443,Z1343,Z1343⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6979,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3432⟩,⟨⟨(R u45 Z631 45),Z4838,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R u30 Z1541 30) u32 32),(R Z5663 u32 32),(R (R u30 Z1541 30) u32 32),(R (R u30 Z1541 30) u32 32)⟩,⟨(R u113 Z2508 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3707⟩⟩,⟨⟨⟨Z150,(R Z4084 u32 32),Z150,Z150⟩,⟨(R u84 Z1041 84),(R Z5045 u126 126),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u45 Z1905 45),Z6214,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2783 u120 120),(R (R Z7646 u28 28) u40 40),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z309,Z4425,Z309,Z309⟩,⟨(R u23 Z1166 23),Z5214,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z2096 u120 120),(R (R Z6767 u16 16) u80 80),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨Z495,(R Z4668 u126 126),Z495,Z495⟩,⟨Z1387,(R Z5468 u32 32),Z1387,Z1387⟩,⟨(R u45 Z2306 45),(R (R Z7064 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3488⟩,⟨⟨(R Z748 u16 16),(R Z4863 u32 32),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u127 Z1617 127),(R Z5700 u126 126),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2526 49),(R (R (R Z7347 u16 16) u40 40) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3832,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z906 u20 20),(R Z4927 u32 32),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1770,(R Z5753 u32 32),Z1770,Z1770⟩,⟨(R u49 Z2588 49),(R (R Z7392 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4151 u32 32) u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u30 Z1104 30),(R Z5115 u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1972,(R (R Z6282 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u49 Z2902 49),Z7728,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z354,(R Z4474 u32 32),Z354,Z354⟩,⟨Z1279,(R Z5256 u126 126),Z1279,Z1279⟩,⟨Z2204,Z6887,Z2204,Z2204⟩,Z3324⟩,⟨⟨(R u107 Z545 107),(R Z4757 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u84 Z1456 84),Z5602,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2331 45),(R (R (R Z7182 u16 16) u40 40) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z971 84),Z4985,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u107 Z1819 107),(R Z5830 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u84 Z2670 84),Z7471,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z249,Z4206,Z249,Z249⟩,⟨Z1131,(R (R Z5138 u32 32) u78 78),Z1131,Z1131⟩,⟨Z1995,Z6501,Z1995,Z1995⟩,⟨Z2971,(R Z7835 u40 40),Z2971,Z2971⟩⟩,⟨⟨Z395,Z4524,Z395,Z395⟩,⟨(R u30 Z1313 30),(R Z5296 u126 126),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u107 Z2233 107),Z6933,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3378⟩,⟨⟨Z605,Z4802,Z605,Z605⟩,⟨Z1518,Z5633,Z1518,Z1518⟩,⟨Z2435,(R (R Z7294 u16 16) u80 80),Z2435,Z2435⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4028,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1029 84),Z5007,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1880,(R (R Z6106 u16 16) u80 80),Z1880,Z1880⟩,⟨Z2734,Z7580,Z2734,Z2734⟩⟩,⟨⟨Z285,(R Z4330 u32 32),Z285,Z285⟩,⟨(R u23 Z1154 23),(R Z5166 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z2047 u111 111),Z6694,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z459,(R Z4566 u32 32),Z459,Z459⟩,⟨Z1353,(R Z5452 u126 126),Z1353,Z1353⟩,⟨(R u60 (R u43 Z2252 43) 60),Z7012,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3437⟩,⟨⟨(R u109 Z659 109),(R Z4847 u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1584,(R Z5667 u32 32),Z1584,Z1584⟩,⟨(R u113 Z2512 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3713⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4104,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u23 Z1058 23),(R Z5061 u78 78),(R u23 Z1058 23),(R u23 Z1058 23)⟩,⟨(R u109 Z1925 109),(R (R Z6234 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2787,Z7665,Z2787,Z2787⟩⟩,⟨⟨(R u23 Z317 23),Z4433,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1173 23),Z5235,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R Z2101 u120 120),(R (R Z6776 u16 16) u80 80),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u30 Z3165 30)⟩,⟨⟨Z505,(R Z4702 u126 126),Z505,Z505⟩,⟨Z1391,(R Z5486 u126 126),Z1391,Z1391⟩,⟨(R u45 Z2310 45),Z7074,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3496⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4896 u126 126),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u128 Z1669 128),(R Z5711 u32 32),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u49 Z2531 49),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3773,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4910 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5719,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z7374 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z176,(R Z4137 u78 78),Z176,Z176⟩,⟨(R Z1089 u87 87),(R (R Z5071 u78 78) u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1943,(R (R Z6250 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u127 Z2830 127),(R Z7675 u40 40),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z333,Z4448,Z333,Z333⟩,⟨(R u56 Z1217 56),Z5240,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6790,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨(R Z510 u78 78),Z4738,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1411,(R Z5588 u32 32),Z1411,Z1411⟩,⟨(R u109 Z2316 109),Z7126,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z922 84),Z4955,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1777,(R Z5762 u32 32),Z1777,Z1777⟩,⟨(R u113 Z2613 113),(R Z7424 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z218,(R Z4165 u78 78),Z218,Z218⟩,⟨(R u30 Z1110 30),(R Z5121 u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1983,Z6330,Z1983,Z1983⟩,⟨(R u113 Z2937 113),(R Z7759 u28 28),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4491,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1287,Z5263,Z1287,Z1287⟩,⟨(R u43 Z2214 43),(R (R Z6919 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3337⟩,⟨⟨(R u107 Z556 107),(R (R Z4766 u78 78) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1470 30),(R Z5610 u32 32),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u45 Z2336 45),Z7197,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3997,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1018 84),Z4993,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1841,Z6018,Z1841,Z1841⟩,⟨(R u49 Z2688 49),Z7499,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z261,(R Z4216 u32 32),Z261,Z261⟩,⟨(R Z1142 u94 94),(R Z5143 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z2021 u40 40),(R Z6606 u40 40),(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R Z404 u80 80),(R Z4545 u126 126),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u30 Z1326 30),Z5432,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R (R u107 Z2241 107) u111 111),Z6943,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3395⟩,⟨⟨Z615,Z4827,Z615,Z615⟩,⟨(R u30 Z1528 30),(R Z5653 u32 32),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7303 u16 16) u80 80),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4064,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1034 84),(R Z5015 u32 32),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1888,Z6142,Z1888,Z1888⟩,⟨(R u56 Z2750 56),Z7610,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4362 u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1159 23),(R (R Z5181 u78 78) u126 126),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2080,(R (R Z6732 u16 16) u80 80),Z2080,Z2080⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z472,(R (R Z4584 u32 32) u126 126),Z472,Z472⟩,⟨(R Z1359 u94 94),Z5458,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2275 107),Z7034,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3458⟩,⟨⟨(R u30 Z677 30),Z4853,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u127 Z1602 127),Z5682,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2517 113),(R (R (R Z7337 u16 16) u40 40) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4915 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1742,Z5726,Z1742,Z1742⟩,⟨(R u113 Z2556 113),(R (R (R Z7383 u16 16) u40 40) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z180,(R Z4142 u78 78),Z180,Z180⟩,⟨Z1095,(R (R Z5092 u32 32) u78 78),Z1095,Z1095⟩,⟨(R Z1964 u40 40),(R (R Z6262 u16 16) u80 80),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u56 Z2847 56),Z7682,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z347 u87 87),Z4452,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u84 Z1244 84),Z5247,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2176,(R Z6823 u40 40),Z2176,Z2176⟩,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R u43 Z519 43),Z4745,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1442,Z5592,Z1442,Z1442⟩,⟨(R u109 Z2324 109),(R Z7160 u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,(R Z4964 u126 126),Z927,Z927⟩,⟨Z1781,(R Z5774 u32 32),Z1781,Z1781⟩,⟨Z2626,Z7442,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z227 65),(R Z4170 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1114,(R (R Z5128 u32 32) u78 78),Z1114,Z1114⟩,⟨Z1988,(R Z6362 u28 28),Z1988,Z1988⟩,⟨(R u60 Z2949 60),(R Z7804 u40 40),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z380,(R Z4507 u126 126),Z380,Z380⟩,⟨Z1301,(R Z5270 u32 32),Z1301,Z1301⟩,⟨(R u43 Z2224 43),(R (R Z6925 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3357⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4773,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1506,Z5619,Z1506,Z1506⟩,⟨(R u109 Z2356 109),Z7234,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4002,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1022 84),Z4997,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1859 u40 40),Z6054,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2714 113),(R Z7553 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z268,(R Z4245 u126 126),Z268,Z268⟩,⟨(R Z1146 u94 94),(R (R Z5150 u32 32) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2032,(R Z6654 u40 40),Z2032,Z2032⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨(R u1 Z414 1),(R Z4554 u32 32),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1337,Z5437,Z1337,Z1337⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6972 u28 28),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3412⟩,⟨⟨(R u45 Z622 45),Z4832,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u30 Z1538 30),Z5657,(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u49 Z2505 49),(R (R Z7312 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3684⟩⟩,⟨⟨⟨Z139,Z4078,Z139,Z139⟩,⟨(R u84 Z1038 84),(R Z5034 u126 126),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u45 Z1898 45),Z6178,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2779,Z7630,Z2779,Z2779⟩⟩,⟨⟨(R Z299 u78 78),Z4422,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1163 23),Z5211,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2088,Z6740,Z2088,Z2088⟩,(R u45 Z3115 45)⟩,⟨⟨Z484,(R Z4644 u126 126),Z484,Z484⟩,⟨(R Z1384 u28 28),(R Z5465 u32 32),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2300 45),(R (R Z7060 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3464⟩,⟨⟨Z724,(R Z4860 u32 32),Z724,Z724⟩,⟨Z1610,(R Z5691 u126 126),Z1610,Z1610⟩,⟨(R u49 Z2523 49),(R (R Z7341 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,Z4924,Z883,Z883⟩,⟨Z1756,Z5738,Z1756,Z1756⟩,⟨(R u49 Z2577 49),(R (R Z7388 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4148 u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1099,(R Z5096 u78 78),Z1099,Z1099⟩,⟨Z1968,(R (R (R Z6270 u16 16) u40 40) u80 80),Z1968,Z1968⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),(R Z7695 u28 28),(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4464 u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1267,Z5251,Z1267,Z1267⟩,⟨Z2201,Z6874,Z2201,Z2201⟩,Z3321⟩,⟨⟨(R u43 Z530 43),(R Z4753 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u84 Z1450 84),Z5599,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7176 u16 16) u80 80),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z954 23),Z4982,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1807,(R Z5809 u126 126),Z1807,Z1807⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7451 u28 28),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u65 Z237 65),Z4201,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1125,(R Z5132 u78 78),Z1125,Z1125⟩,⟨Z1992,Z6466,Z1992,Z1992⟩,⟨(R u60 Z2960 60),(R Z7821 u40 40),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z389,Z4517,Z389,Z389⟩,⟨Z1306,Z5286,Z1306,Z1306⟩,⟨(R u107 Z2229 107),(R (R Z6929 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3373⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4782 u126 126),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1515 u94 94),Z5627,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7278 u40 40),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4012 u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1026 84),Z5004,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1875,Z6090,Z1875,Z1875⟩,⟨(R u113 Z2725 113),Z7570,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z276,Z4320,Z276,Z276⟩,⟨(R u23 Z1151 23),(R Z5159 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z2043 u111 111),Z6674,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u65 Z446 65),(R Z4562 u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1347,(R Z5444 u32 32),Z1347,Z1347⟩,⟨(R u43 Z2249 43),Z6980,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3433⟩,⟨⟨(R u45 Z633 45),(R Z4839 u32 32),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u30 Z1544 30),(R Z5664 u32 32),(R u30 Z1544 30),(R u30 Z1544 30)⟩,⟨(R u113 Z2509 113),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3708⟩⟩,⟨⟨⟨Z152,Z4092,Z152,Z152⟩,⟨Z1042,(R Z5049 u126 126),Z1042,Z1042⟩,⟨(R u45 Z1910 45),Z6218,(R u45 Z1910 45),(R u45 Z1910 45)⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7648 u28 28),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u23 Z310 23),Z4426,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1167 23),Z5216,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z2098 u120 120),(R (R (R Z6769 u16 16) u28 28) u80 80),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨Z499,Z4674,Z499,Z499⟩,⟨Z1388,(R (R Z5471 u32 32) u126 126),Z1388,Z1388⟩,⟨(R u45 Z2307 45),(R (R Z7065 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3491⟩,⟨⟨(R Z749 u16 16),(R (R Z4866 u32 32) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1619 u87 87),(R Z5708 u32 32),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2528 49),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3842,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z907 u20 20),Z4931,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1771,(R Z5754 u32 32),Z1771,Z1771⟩,⟨(R u113 Z2602 113),(R (R Z7393 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z189,(R (R Z4152 u32 32) u78 78),Z189,Z189⟩,⟨Z1105,(R Z5116 u78 78),Z1105,Z1105⟩,⟨Z1975,(R (R Z6286 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u113 Z2921 113),(R Z7744 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z356,(R Z4476 u32 32),Z356,Z356⟩,⟨Z1281,(R Z5258 u32 32),Z1281,Z1281⟩,⟨Z2205,Z6898,Z2205,Z2205⟩,Z3325⟩,⟨⟨(R u107 Z547 107),(R (R Z4758 u32 32) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1462 u124 124),Z5603,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2332 45),(R (R Z7186 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z972 84),Z4986,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u107 Z1827 107),(R Z5845 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7475 u40 40),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z255,Z4208,Z255,Z255⟩,⟨Z1133,(R Z5139 u78 78),Z1133,Z1133⟩,⟨Z1996,(R Z6538 u28 28),Z1996,Z1996⟩,⟨Z2982,(R Z7837 u40 40),Z2982,Z2982⟩⟩,⟨⟨(R Z400 u80 80),Z4528,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u30 Z1314 30),Z5298,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u107 Z2234 107),Z6934,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3380⟩,⟨⟨Z607,(R Z4803 u32 32),Z607,Z607⟩,⟨(R u30 Z1524 30),(R Z5636 u126 126),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7295 u16 16) u80 80),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4032,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1030 84),(R Z5010 u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1884,Z6110,Z1884,Z1884⟩,⟨(R u56 Z2736 56),Z7584,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z286,(R Z4332 u32 32),Z286,Z286⟩,⟨(R u23 Z1155 23),(R (R Z5170 u78 78) u126 126),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z2048 u111 111),Z6713,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨Z460,(R Z4567 u32 32),Z460,Z460⟩,⟨(R Z1354 u94 94),(R Z5454 u32 32),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2269 107),(R Z7016 u40 40),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3439⟩,⟨⟨(R u109 Z660 109),(R Z4849 u32 32),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u23 Z1586 23),(R (R Z5670 u32 32) u126 126),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u113 Z2513 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3715⟩⟩,⟨⟨⟨Z172,(R Z4116 u126 126),Z172,Z172⟩,⟨Z1067,(R Z5062 u78 78),Z1067,Z1067⟩,⟨(R u109 Z1930 109),(R (R Z6238 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 (R u23 Z2791 23) 56),(R Z7667 u40 40),(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩⟩,⟨⟨(R u23 Z320 23),Z4435,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1201,Z5236,Z1201,Z1201⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6777 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u30 Z3176 30)⟩,⟨⟨(R Z506 u78 78),(R Z4704 u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1397,(R Z5492 u126 126),Z1397,Z1397⟩,⟨(R u45 Z2311 45),Z7075,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3498⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4904 u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5712 u32 32),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2532 49),(R (R Z7370 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31982 ok31982)
