import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s37891 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277113) (lf 1153022671085568042) (lf 57349)) (node (lf 12886352044) (lf 105565599039546) (lf 12886352044) (lf 12886352044)) (node (lf 8781650092566125297862) (lf 1098994316682887176) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994218402152620) (lf 855771899257929736) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 109960357789828) (lf 3309923) (lf 1153052358839484472) (lf 109960357789828)) (node (lf 1515577) (lf 100060658843694) (lf 1515577) (lf 1515577)) (node (lf 1728711) (lf 950357387842568212) (lf 1728711) (lf 1728711)) (node (lf 7986913395) (lf 7674638245168773726220) (lf 7986913395) (lf 7986913395))) (node (node (lf 5704425477) (lf 15033172003) (lf 5704425477) (lf 5704425477)) (node (lf 105565935583414) (lf 1116992771199696950) (lf 105565935583414) (lf 105565935583414)) (node (lf 141302345441441) (lf 1062965521677123622) (lf 141302345441441) (lf 141302345441441)) (node (lf 141303956283625) (lf 87970862825492) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 127005875298439) (lf 927851487487967304) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535120437257) (lf 1008916274136842312) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 140752455139384) (lf 16577847527) (lf 16577847527)) (node (lf 3219847) (lf 1098979474886524984) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 3178821) (lf 1153022671488221232) (lf 1597575)) (node (lf 16308920467) (lf 138551351017536) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395977) (lf 950360685840629772) (lf 53331750395977) (lf 53331750395977)) (node (lf 131957436268774) (lf 8560081958509419560968) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 11476885643) (lf 3285391) (lf 1071986461069115452) (lf 11476885643)) (node (lf 67624059232307) (lf 105558217064494) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120967257) (lf 116010289201200) (lf 8120967257) (lf 8120967257)) (node (lf 68727329300565) (lf 1153055654421626892) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 153937533927432) (lf 109962102112302) (lf 153937533927432) (lf 153937533927432)) (node (lf 141300197744825) (lf 9150449853951027707962) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925349) (lf 1004410480452206634) (lf 1925349) (lf 1925349)) (node (lf 1007731) (lf 1153055654958497812) (lf 1007731) (lf 1007731))) (node (node (lf 837764100167843978) (lf 138551552344140) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 119310502109321) (lf 9298239987019668127816) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803303) (lf 1071979319612260414) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326221) (lf 140750240350270) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 1153035865627951152) (lf 4630814725)) (node (lf 134152768077972) (lf 136353267253326) (lf 134152768077972) (lf 134152768077972)) (node (lf 131956429430990) (lf 1099000914021089292) (lf 131956429430990) (lf 131956429430990)) (node (lf 13577312605488510992464) (lf 7674701293364533772296) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3154239495) (lf 3424633) (lf 9003056050843736145988) (lf 3154239495)) (node (lf 1126004372998078618) (lf 954876376337989678) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007699) (lf 130856850292846) (lf 1007699) (lf 1007699)) (node (lf 139104664461525) (lf 1153011674090078222) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10738679948) (lf 1008906378532118582) (lf 10738679948) (lf 10738679948)) (node (lf 1614019) (lf 8855446063959214129210) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 116010288382000) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050675216444) (lf 140748629737510) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1062946280693907620) (lf 12215222326) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 99740291179273090748661770) (lf 9150593980134220103758) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742763) (lf 1062977069569114216) (lf 7315742763) (lf 7315742763)) (node (lf 3440927) (lf 1099008062188847212) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 1062950674377441336) (lf 4765048839)) (node (lf 105015777091735) (lf 1008906383632629814) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470204565) (lf 1004407180038225934) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 639588116927201292) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5436219405) (lf 3441023) (lf 1153052362329145452) (lf 5436219405)) (node (lf 4362592311) (lf 7822257256844736544822) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 950352991003951142) (lf 6510321749) (lf 6510321749)) (node (lf 16577880247) (lf 1062927584633257998) (lf 16577880247) (lf 16577880247))) (node (node (lf 1400995) (lf 1116994970222878778) (lf 1400995) (lf 1400995)) (node (lf 1026937276495052932) (lf 1116998268757835840) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547813) (lf 1004410480989077554) (lf 16443547813) (lf 16443547813)) (node (lf 141304224751809) (lf 1062946279820984368) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 25841409253391) (lf 13825065006) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114897932) (lf 950350789967396872) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792478797) (lf 7674476113383164837896) (lf 68726792478797) (lf 68726792478797)) (node (lf 3195179) (lf 1153055656032239652) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155655) (lf 3195197) (lf 140748897353770) (lf 155655)) (node (lf 16107700401) (lf 116560715481146) (lf 16107700401) (lf 16107700401)) (node (lf 8781650092016033906830) (lf 950340894631034892) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 1062937482117349384) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 3228009) (lf 140750239547452) (lf 1006739467)) (node (lf 8120705081) (lf 1116992771199516718) (lf 8120705081) (lf 8120705081)) (node (lf 2023647) (lf 950373880517230612) (lf 2023647) (lf 2023647)) (node (lf 8255332403) (lf 7674674273965792755724) (lf 8255332403) (lf 8255332403))) (node (node (lf 1220741) (lf 16107044931) (lf 1220741) (lf 1220741)) (node (lf 1581121) (lf 8265096208204882935862) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909216) (lf 1099000915765919782) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 141303956185305) (lf 1098966279941685268) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1035927981061849222) (lf 1080973869248479267) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485877828) (lf 7822347338732888768584) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 116012436029500) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 114359947362364) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3293509) (lf 1071953475719888944) (lf 1597587)) (node (lf 12416606373) (lf 123158724870216) (lf 12416606373) (lf 12416606373)) (node (lf 6510223437) (lf 950363984375562252) (lf 6510223437) (lf 6510223437)) (node (lf 131407344877774) (lf 7674647250169005228040) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 5167489035) (lf 3441009) (lf 7674728344649111994430) (lf 5167489035)) (node (lf 34638576050203) (lf 1080969471201902638) (lf 34638576050203) (lf 34638576050203)) (node (lf 991321) (lf 10738098236) (lf 991321) (lf 991321)) (node (lf 13724936103172250566740) (lf 792721504877281294) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 483355) (lf 123158389325870) (lf 483355) (lf 483355)) (node (lf 106115288670369) (lf 8855337977568157040698) (lf 106115288670369) (lf 106115288670369)) (node (lf 1925351) (lf 1044957720505810986) (lf 1925351) (lf 1925351)) (node (lf 16980599027) (lf 855774099891798052) (lf 16980599027) (lf 16980599027))) (node (node (lf 1053944578863022218) (lf 1080980471888609364) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107132035209) (lf 1117005965339246668) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388489) (lf 950373883738456132) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522833) (lf 1098986071956291652) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221568645) (lf 3440975) (lf 8781713125362212110384) (lf 13221568645)) (node (lf 34638441930803) (lf 136353669906516) (lf 34638441930803) (lf 34638441930803)) (node (lf 696403) (lf 122606285078542) (lf 696403) (lf 696403)) (node (lf 13577312604388730732592) (lf 1153029265873731592) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 113259295359110) (lf 3187075) (lf 1153055658179723332) (lf 113259295359110)) (node (lf 173727132655674) (lf 1080980466318344238) (lf 173727132655674) (lf 173727132655674)) (node (lf 1007643) (lf 17181696160) (lf 1007643) (lf 1007643)) (node (lf 9298276040563618513108) (lf 6567833601843698991118) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 19193643034) (lf 1135007169977434147) (lf 19193643034) (lf 19193643034)) (node (lf 46734412161093) (lf 9298239979323086733370) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 1004410480854859824) (lf 7315693605) (lf 7315693605)) (node (lf 141304224719085) (lf 855777398426681386) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1062946280693858444) (lf 1409100) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59928551710789) (lf 9150593983432754987092) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 1099005867393450088) (lf 16040960235) (lf 16040960235)) (node (lf 3178789) (lf 140753864228980) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 8707718987882426777656) (lf 13355786375)) (node (lf 105015642841255) (lf 1080966176693944378) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098995421161226388) (lf 1044957718626762766) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507057660081) (lf 738678309214519308) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1225023082331226124) (lf 1409187) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 4228341815) (lf 7379562420672666271798) (lf 4228341815) (lf 4228341815)) (node (lf 8389369941) (lf 950357389050527782) (lf 8389369941) (lf 8389369941)) (node (lf 66528440393833) (lf 8781505941087655018510) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 160535408844834) (lf 900825483422752832) (lf 160535408844834) (lf 160535408844834)) (node (lf 98531217785703672605851654) (lf 9150512907644345892928) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449944167) (lf 1071979318806954034) (lf 7449944167) (lf 7449944167)) (node (lf 141303956250849) (lf 97867272781874) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 61026049810447) (lf 16643981358) (lf 61026049810447) (lf 61026049810447)) (node (lf 12322920481182758551622) (lf 950356287525617672) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 68726792429645) (lf 639585917903945736) (lf 68726792429645) (lf 68726792429645)) (node (lf 3457327) (lf 936839987327369254) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1153055656434892842) (lf 1106053)) (node (lf 11289920815357227327522) (lf 138550948364346) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 62127843434573) (lf 950350790235832332) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584210991) (lf 7674584199774221926408) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033517067) (lf 3178861) (lf 140750642249788) (lf 5033517067)) (node (lf 136902151184567) (lf 102259682132014) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023575) (lf 1062965520469164052) (lf 2023575) (lf 2023575)) (node (lf 16577880243) (lf 140746884087820) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159251) (lf 107214867365946) (lf 12282159251) (lf 12282159251)) (node (lf 35738222010417) (lf 9298167919530025418806) (lf 35738222010417) (lf 35738222010417)) (node (lf 876645) (lf 1004399485335765034) (lf 876645) (lf 876645)) (node (lf 9445854497302812360888) (lf 1153018271562596372) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10994736881380318601250) (lf 1117002671837872200) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 114912455614661) (lf 9298086864632337252424) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500755017) (lf 129756532932668) (lf 66527500755017) (lf 66527500755017)) (node (lf 3350935) (lf 134151156957244) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3375433) (lf 1153025970023153712) (lf 1409359877)) (node (lf 16443138213) (lf 13825065036) (lf 16443138213) (lf 16443138213)) (node (lf 7583965257) (lf 950373879980359692) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946225) (lf 7674674271766769500168) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11610988677) (lf 3195253) (lf 8707800055974254477374) (lf 11610988677)) (node (lf 105015911276715) (lf 1080973869248479278) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272265) (lf 116011228725310) (lf 15101272265) (lf 15101272265)) (node (lf 16980549875) (lf 855771899660582926) (lf 16980549875) (lf 16980549875))) (node (node (lf 12550627475) (lf 138549404860462) (lf 12550627475) (lf 12550627475)) (node (lf 869299194036617376) (lf 1080966172667117626) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1990891) (lf 1071979318270083114) (lf 1990891) (lf 1990891)) (node (lf 16846250171) (lf 1071946882005975076) (lf 16846250171) (lf 16846250171))) (node (node (lf 95119232770189) (lf 1117015863829921888) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560226109437932765320) (lf 1117015860944044108) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117024664621465828) (lf 1098994320709419076) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375385) (lf 1071971071261786192) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 7010591508201761865778) (lf 11074183301)) (node (lf 34638307680295) (lf 138553498501216) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728659) (lf 1004396184921784334) (lf 1728659) (lf 1728659)) (node (lf 132507192107185) (lf 9002947931467330224136) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1006739465) (lf 3416479) (lf 8781713142954398154832) (lf 1006739465)) (node (lf 173731159212093) (lf 1117015860944044078) (lf 173731159212093) (lf 173731159212093)) (node (lf 1826971) (lf 1004399484933111844) (lf 1826971) (lf 1826971)) (node (lf 8121147495) (lf 7674638246268285353998) (lf 8121147495) (lf 8121147495))) (node (node (lf 15101075617) (lf 900822184887795747) (lf 15101075617) (lf 15101075617)) (node (lf 97926681115941660810297348) (lf 7822320312737077985344) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 1062972119417978928) (lf 15906709733) (lf 15906709733)) (node (lf 140754468897004) (lf 140748898172970) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 61026184060971) (lf 16107536496) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162573) (lf 9150666047623862812768) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846282987) (lf 1099008065611399276) (lf 16846282987) (lf 16846282987)) (node (lf 3309861) (lf 8707691955289546227748) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 8707746009480191049784) (lf 11208417415)) (node (lf 135801968418983) (lf 138550008840268) (lf 135801968418983) (lf 135801968418983)) (node (lf 974931) (lf 1098994317085540366) (lf 974931) (lf 974931)) (node (lf 141303419117745) (lf 855771899526365196) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3422724115) (lf 12214362166) (lf 3422724115) (lf 3422724115)) (node (lf 516155) (lf 8855301946572114755638) (lf 516155) (lf 516155)) (node (lf 1843297) (lf 122606687060006) (lf 1843297) (lf 1843297)) (node (lf 13872496543863466033208) (lf 8781587005880947834894) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15369347237) (lf 927847081589604387) (lf 15369347237) (lf 15369347237)) (node (lf 15503843527) (lf 9298113881832055013440) (lf 15503843527) (lf 15503843527)) (node (lf 7986864231) (lf 1004407182856798264) (lf 7986864231) (lf 7986864231)) (node (lf 1157563659344281824) (lf 140749435043890) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 91277957943850287122169870) (lf 109963377180726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322920480632667160590) (lf 116007604027400) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13429788193594314358860) (lf 7674512142180183867400) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3162419) (lf 1153025969352065062) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 7010591507102250238000) (lf 1597573)) (node (lf 12282388627) (lf 116561118134336) (lf 12282388627) (lf 12282388627)) (node (lf 5436465225) (lf 950356287794053132) (lf 5436465225) (lf 5436465225)) (node (lf 110620845065368920025317422) (lf 7674611221371986198536) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13624254603) (lf 3309933) (lf 140751447654460) (lf 13624254603)) (node (lf 34638710399027) (lf 1080966172666970158) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385289) (lf 122606553661476) (lf 5973385289) (lf 5973385289)) (node (lf 66528306159701) (lf 1153035863212032012) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5972860937) (lf 100060054863918) (lf 5972860937) (lf 5972860937)) (node (lf 1441187619047669808) (lf 864793388137316410) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942183) (lf 122606955495466) (lf 942183) (lf 942183)) (node (lf 9445854496202495295672) (lf 1062930883168141332) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 102815948431499) (lf 123158389325900) (lf 102815948431499) (lf 102815948431499)) (node (lf 119311039013061) (lf 8855446071655795523656) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282160193960349040712) (lf 17180549180) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3383707) (lf 1044939577892864062) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 8560226095687728234544) (lf 2483134469)) (node (lf 16443187349) (lf 16643981388) (lf 16443187349) (lf 16443187349)) (node (lf 132506252353743) (lf 1062965519932293132) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695761) (lf 1044909887320457224) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 122887) (lf 3342709) (lf 1153051259730493502) (lf 122887)) (node (lf 102816351084699) (lf 116553870311470) (lf 102816351084699) (lf 102816351084699)) (node (lf 761931) (lf 116012436684880) (lf 761931) (lf 761931)) (node (lf 16980582645) (lf 1062937482520002574) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403094669) (lf 107214598144054) (lf 10403094669) (lf 10403094669)) (node (lf 1153027619828400288) (lf 9298086856935755857978) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 8929278100447367282850) (lf 140752455024682) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 68727732084797) (lf 91270203015206) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 130304007577765) (lf 1117024662070427760) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 1135043453861691468) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449416) (lf 1062972121565462608) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3490073) (lf 1071984265401319528) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006706695) (lf 3539285) (lf 1153025970157371442) (lf 1006706695)) (node (lf 101717107957927) (lf 102266124582958) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632900) (lf 950360685974847502) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363537) (lf 1153055654153191432) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5435940873) (lf 3539325) (lf 8781713156148537688168) (lf 5435940873)) (node (lf 4362592315) (lf 1135043453861691438) (lf 4362592315) (lf 4362592315)) (node (lf 2056395) (lf 1004407181514620964) (lf 2056395) (lf 2056395)) (node (lf 974903) (lf 828740400788733966) (lf 974903) (lf 974903))) (node (node (lf 352291) (lf 954870335869190202) (lf 352291) (lf 352291)) (node (lf 1026937276696404162) (lf 927847081589702720) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443613413) (lf 140751649767472) (lf 16443613413) (lf 16443613413)) (node (lf 210014640652350) (lf 855780696961564720) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 34637904994319) (lf 12482723886) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947140) (lf 950336496316022792) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 720652915320127496) (lf 15772246187) (lf 15772246187)) (node (lf 3227943) (lf 7674701308757696561188) (lf 3227943) (lf 3227943)))) (node (node (node (lf 73735) (lf 3162467) (lf 1153035866164822072) (lf 73735)) (node (lf 9076653869361651925142) (lf 1135023665873649748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827033) (lf 950352989795991572) (lf 1827033) (lf 1827033)) (node (lf 9445818464107209818288) (lf 1153011673955860492) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12013723795) (lf 13422362659) (lf 12013723795) (lf 12013723795)) (node (lf 516143) (lf 8265042165009354391606) (lf 516143) (lf 516143)) (node (lf 193520556802128) (lf 950373881725190182) (lf 193520556802128) (lf 193520556802128)) (node (lf 141303956300021) (lf 1153051256509267982) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 10847144912193109418018) (lf 1080971125838446656) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259987013) (lf 9150666030031676768320) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 1062965522885083192) (lf 16040927463) (lf 16040927463)) (node (lf 1157561459784024256) (lf 936849888300892216) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 7583703087) (lf 123157516910646) (lf 7583703087) (lf 7583703087)) (node (lf 131405532717255) (lf 1004417075240370184) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057823917) (lf 792721504474628104) (lf 132507057823917) (lf 132507057823917)) (node (lf 3359031) (lf 1153018273038991402) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 936842186350624810) (lf 90117)) (node (lf 131954281685164) (lf 109963645616186) (lf 131954281685164) (lf 131954281685164)) (node (lf 8191291231262545068174) (lf 1099000913752653832) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063399415980) (lf 882793497022201864) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 13422895238) (lf 3342691) (lf 1153055657374416952) (lf 13422895238)) (node (lf 4362543159) (lf 954863182198259758) (lf 4362543159) (lf 4362543159)) (node (lf 2023635) (lf 950360686377500692) (lf 2023635) (lf 2023635)) (node (lf 8255348851) (lf 1153018271025725452) (lf 8255348851) (lf 8255348851))) (node (node (lf 1243039678052057092) (lf 15033983072) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12886466746) (lf 1135007169977614390) (lf 12886466746) (lf 12886466746)) (node (lf 141302345375905) (lf 1062972118746890278) (lf 141302345375905) (lf 141302345375905)) (node (lf 141303956283577) (lf 855771900063236116) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 100066766635142) (lf 954873077803057187) (lf 100066766635142) (lf 100066766635142)) (node (lf 57730333745221) (lf 1080973869248512072) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 122608297689148) (lf 16040911047) (lf 16040911047)) (node (lf 3227907) (lf 140749837697080) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3195205) (lf 855780690384879664) (lf 1204363)) (node (lf 133603213631667) (lf 13422395464) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843418185) (lf 1004403881369075724) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080995317913796814) (lf 1153018270757289992) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13624500363) (lf 3309935) (lf 140753326932028) (lf 13624500363)) (node (lf 33539064422427) (lf 927847081589604398) (lf 33539064422427) (lf 33539064422427)) (node (lf 794713) (lf 122607358967856) (lf 794713) (lf 794713)) (node (lf 13724936103172250681444) (lf 738678309348737038) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1269787) (lf 109964249595950) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 9298023806540972556346) (lf 106115691323553) (lf 106115691323553)) (node (lf 1990885) (lf 950373881993625642) (lf 1990885) (lf 1990885)) (node (lf 1007675) (lf 792723705108496420) (lf 1007675) (lf 1007675))) (node (node (lf 1053944578930204834) (lf 1080977167783411747) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128106595131529) (lf 9298276015816687157320) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 140750239719486) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375377) (lf 936856485370658884) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9463472261) (lf 3490125) (lf 8707908134668730171440) (lf 9463472261)) (node (lf 134152365310100) (lf 138552290541646) (lf 134152365310100) (lf 134152365310100)) (node (lf 1080987069898670280) (lf 140751649472524) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 111225344864161882050265136) (lf 8560145008904202862600) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5301985295) (lf 3449251) (lf 1153049061109858372) (lf 5301985295)) (node (lf 1126004372998013082) (lf 1117005965339246638) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 679963) (lf 134155385176180) (lf 679963) (lf 679963)) (node (lf 16980549861) (lf 6494019603950962294798) (lf 16980549861) (lf 16980549861))) (node (node (lf 10335977612) (lf 1008913531129298998) (lf 10335977612) (lf 10335977612)) (node (lf 1630403) (lf 9150593969139103825978) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 122607358148656) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050138345532) (lf 792727003643379754) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8707655931444491223180) (lf 12483657786) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772278987) (lf 9298167932724164952142) (lf 15772278987) (lf 15772278987)) (node (lf 7449960491) (lf 1062977070374420584) (lf 7449960491) (lf 7449960491)) (node (lf 3473695) (lf 140753327358060) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 1071957873766400056) (lf 9597689991)) (node (lf 135802505339063) (lf 1080963977670688822) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098997070630109380) (lf 950367283044712462) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507057856689) (lf 7010402336126691033100) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5436219401) (lf 3473791) (lf 1153055660864077932) (lf 5436219401)) (node (lf 4362592303) (lf 8264979114614571089974) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 1004396186532397094) (lf 6510321741) (lf 6510321741)) (node (lf 16577781943) (lf 1071934784022216718) (lf 16577781943) (lf 16577781943))) (node (node (lf 1466531) (lf 1116999922454822970) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 1135012667535753280) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 950373882530496562) (lf 15369543845) (lf 15369543845)) (node (lf 141304224686305) (lf 1071953479075741744) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 61026049810471) (lf 14227767342) (lf 61026049810471) (lf 61026049810471)) (node (lf 1695823) (lf 1004393985495842824) (lf 1695823) (lf 1695823)) (node (lf 68727060930661) (lf 1152998479547695112) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244331) (lf 7674638259462424887334) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155659) (lf 3244349) (lf 7674701312056231444522) (lf 155659)) (node (lf 131954281685164) (lf 123157785346106) (lf 131954281685164) (lf 131954281685164)) (node (lf 1712209) (lf 1004384090159480844) (lf 1712209) (lf 1712209)) (node (lf 7584211051) (lf 1071944681372106760) (lf 7584211051) (lf 7584211051))) (node (node (lf 2885787659) (lf 3260777) (lf 936856480001851452) (lf 2885787659)) (node (lf 1405189058732695606) (lf 1135007169977434158) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1826967) (lf 1004417076045676564) (lf 1826967) (lf 1826967)) (node (lf 16577896691) (lf 1153022669072302092) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408773) (lf 16644595832) (lf 14295408773) (lf 14295408773)) (node (lf 35738356260921) (lf 8855392018564662329398) (lf 35738356260921) (lf 35738356260921)) (node (lf 1153045214564843680) (lf 140751649685542) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141303956185273) (lf 140748226986004) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1035927981061849222) (lf 1080973872671359048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135164195684672269221896) (lf 8265069196502723313736) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 122609505796156) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293443) (lf 127554087092284) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 140749300006960) (lf 7158066364012550996100)) (node (lf 12416606357) (lf 131954818023496) (lf 12416606357) (lf 12416606357)) (node (lf 7583965261) (lf 1004407179904008204) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 8560090965708674318344) (lf 1974385) (lf 1974385))) (node (node (lf 5167489029) (lf 3457393) (lf 8560172060188781084734) (lf 5167489029)) (node (lf 67624193450027) (lf 1116998268757737518) (lf 67624193450027) (lf 67624193450027)) (node (lf 15101272277) (lf 14161281084) (lf 15101272277) (lf 15101272277)) (node (lf 139104933028083) (lf 801728704132038670) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269907) (lf 131954482479150) (lf 1269907) (lf 1269907)) (node (lf 141300197695665) (lf 9150485882748046737466) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990887) (lf 1062965521945559082) (lf 1990887) (lf 1990887)) (node (lf 16980599019) (lf 936838893184614436) (lf 16980599019) (lf 16980599019))) (node (node (lf 97318390292645) (lf 1117009268907638868) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906121) (lf 1135020364117164108) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835899593) (lf 1044951125180874820) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178773) (lf 140750643003460) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 1153051258790969392) (lf 10000375941)) (node (lf 31339772796967) (lf 138552693194836) (lf 31339772796967) (lf 31339772796967)) (node (lf 1745107) (lf 1004392886386851854) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 8560226073697495678984) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13825597578) (lf 3219847) (lf 8707908152260916215888) (lf 13825597578)) (node (lf 1423205656265465914) (lf 1117009263874179118) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 12765696388744587329562) (lf 1004393987374891044) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 2023543) (lf 6789194530728616263694) (lf 2023543) (lf 2023543))) (node (node (lf 157234323734542) (lf 1135007169977540662) (lf 157234323734542) (lf 157234323734542)) (node (lf 55531042086981) (lf 9298276008120105762874) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564549) (lf 936845485086998576) (lf 7852564549) (lf 7852564549)) (node (lf 140754468946164) (lf 936842191719497770) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 26941189349415) (lf 13825835086) (lf 26941189349415) (lf 26941189349415)) (node (lf 42336231399437) (lf 9150666041026793046100) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 140753059340392) (lf 16846266603) (lf 16846266603)) (node (lf 3195173) (lf 7674638258362913259556) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 8781505964177399201848) (lf 10134610055)) (node (lf 105015642841239) (lf 954873083708735560) (lf 105015642841239) (lf 105015642841239)) (node (lf 729159) (lf 1062965520066510862) (lf 729159) (lf 729159)) (node (lf 141303419314385) (lf 792721504743063564) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1225023082331226120) (lf 1597612) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 4228341815) (lf 864791189114060854) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 1004400584578973734) (lf 8389369933) (lf 8389369933)) (node (lf 66528440295481) (lf 1153025967741452302) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1315106069256880132) (lf 900827140743299136) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893181639) (lf 9298086860234290741312) (lf 13893181639) (lf 13893181639)) (node (lf 7986815079) (lf 1098994319501459506) (lf 7986815079) (lf 7986815079)) (node (lf 141303956250817) (lf 855781796473192498) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 34637770711055) (lf 16912449582) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322785372643846045710) (lf 1004399483054063624) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 13429788193594314408036) (lf 7010402333927667777544) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178801) (lf 1062940778772791334) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 7010564485504485965872) (lf 1138821)) (node (lf 11289920813158002606098) (lf 109964048269376) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5436465229) (lf 1004393985764278284) (lf 5436465229) (lf 5436465229)) (node (lf 62129856700463) (lf 1153011673687425032) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9597722763) (lf 3195245) (lf 1044949469739221052) (lf 9597722763)) (node (lf 16711688377) (lf 927843783054671918) (lf 16711688377) (lf 16711688377)) (node (lf 9076798002143725928598) (lf 1062972117538930708) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846315699) (lf 7674701295563557027852) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 11544059980) (lf 12282159239) (lf 12282159239)) (node (lf 11806208975238779568176) (lf 9298239977124063477814) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942181) (lf 950357389318963242) (lf 942181) (lf 942181)) (node (lf 9445854497302812229816) (lf 828743699323617300) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10994736874783047434250) (lf 1135017070347386952) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 128106595147973) (lf 8855392028460266979400) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500738633) (lf 130856044576828) (lf 66527500738633) (lf 66527500738633)) (node (lf 3416479) (lf 17181179964) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483101701) (lf 3408201) (lf 7674728336952530599984) (lf 2483101701)) (node (lf 16443138197) (lf 14227767372) (lf 16443138197) (lf 16443138197)) (node (lf 7584096337) (lf 1004417075508805644) (lf 7584096337) (lf 7584096337)) (node (lf 62129856913489) (lf 1153022668803866632) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 94567463469188) (lf 3228021) (lf 8781587032269226901566) (lf 94567463469188)) (node (lf 138001528610995) (lf 1117002666804314158) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711950553) (lf 122608298491966) (lf 16711950553) (lf 16711950553)) (node (lf 16443662549) (lf 882793497424855054) (lf 16443662549) (lf 16443662549))) (node (node (lf 12550627467) (lf 138551552344110) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231119024) (lf 1116994970222952506) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925315) (lf 1098994318964588586) (lf 1925315) (lf 1925315)) (node (lf 1135045111048913082) (lf 1098968479770247204) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 130303739125925) (lf 1117015865977405536) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262138234951729288) (lf 1135030259721961548) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992019110461640) (lf 1099000917779185732) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408153) (lf 1098992669026058320) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 8707691962986127622194) (lf 13221666949)) (node (lf 11437512784544570728498) (lf 136355548954736) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1744981) (lf 950356287928270862) (lf 1744981) (lf 1744981)) (node (lf 141303419363561) (lf 1153035862943596552) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3288457229) (lf 3441021) (lf 1153051260938453072) (lf 3288457229)) (node (lf 1564735) (lf 1135030259721961518) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 950360687451242532) (lf 1728715) (lf 1728715)) (node (lf 8121147447) (lf 8560081961807954444302) (lf 8121147447) (lf 8121147447))) (node (node (lf 15033958561) (lf 900822184887869498) (lf 15033958561) (lf 15033958561)) (node (lf 97926681115943859833552900) (lf 8855337980866691924032) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 1071979318672736304) (lf 16443580645) (lf 16443580645)) (node (lf 210014909153390) (lf 801737501433020464) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 34637904994343) (lf 16644407416) (lf 34637904994343) (lf 34637904994343)) (node (lf 59929625468997) (lf 9298240000213807661152) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943819) (lf 1099008066416705644) (lf 16040943819) (lf 16040943819)) (node (lf 3326245) (lf 936838887815741476) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 1153029269094957112) (lf 13356032135)) (node (lf 105015642742935) (lf 1008922876307046484) (lf 105015642742935) (lf 105015642742935)) (node (lf 974919) (lf 140751649488910) (lf 974919) (lf 974919)) (node (lf 9445818464107210014928) (lf 936836692819181580) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3422773267) (lf 12482723875) (lf 3422773267) (lf 3422773267)) (node (lf 4228309039) (lf 9298023804341949300790) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401323098192) (lf 1004407181648838694) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 113643491687329514818043960) (lf 1153035863346249742) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1026915284114751620) (lf 954870336271843392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893165191) (lf 8855446067257749012544) (lf 13893165191) (lf 13893165191)) (node (lf 7449927751) (lf 950367285863284792) (lf 7449927751) (lf 7449927751)) (node (lf 1157563659344281792) (lf 101165807665208) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1450033) (lf 12214435894) (lf 1450033) (lf 1450033)) (node (lf 131405666967755) (lf 122604673794056) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057873069) (lf 738678308946083848) (lf 132507057873069) (lf 132507057873069)) (node (lf 3195187) (lf 1153052357631524902) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 7674674293757002055728) (lf 1138823)) (node (lf 16308953267) (lf 123158187999296) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192783) (lf 1004399483322499084) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090831) (lf 792708305234821128) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10403045515) (lf 3342701) (lf 1062977062656868412) (lf 10403045515)) (node (lf 34638710399019) (lf 1116994970222805038) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901717) (lf 122606687879206) (lf 8120901717) (lf 8120901717)) (node (lf 68727329415253) (lf 1153049057351761932) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 153935386148872) (lf 107214597963822) (lf 153935386148872) (lf 153935386148872)) (node (lf 1441187618913452080) (lf 7600923351756606799930) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 942187) (lf 950363986388828202) (lf 942187) (lf 942187)) (node (lf 2056315) (lf 140747420958740) (lf 2056315) (lf 2056315))) (node (node (lf 129205167038635) (lf 131954482479180) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035269) (lf 9150593976835685220424) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196222757368004680) (lf 17181597756) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3178765) (lf 1062953976402378814) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3375437) (lf 8707800048277673082928) (lf 4630618117)) (node (lf 16443023509) (lf 16912449612) (lf 16443023509) (lf 16443023509)) (node (lf 132506252353737) (lf 1062972117002059788) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695729) (lf 1062924286098374664) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 385039) (lf 3252619) (lf 1153052359242137662) (lf 385039)) (node (lf 138001260109995) (lf 123151745384494) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007709) (lf 122609506451536) (lf 1007709) (lf 1007709)) (node (lf 136905641205973) (lf 1071944681774759950) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10805747853) (lf 954870335600754742) (lf 10805747853) (lf 10805747853)) (node (lf 565315) (lf 8265096210403906191418) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 950357389721616432) (lf 1876069) (lf 1876069)) (node (lf 68727329366077) (lf 855775199403425830) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 130304007577741) (lf 1135039060579942512) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302231115) (lf 8265096221399022469198) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 1071979320820219984) (lf 1925227) (lf 1925227)) (node (lf 3522841) (lf 1099005863165591656) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 1153051258925187122) (lf 2617319431)) (node (lf 101717107957911) (lf 11543347246) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762089264516544363790356) (lf 1004403881503293454) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363505) (lf 720654015100207116) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5436219407) (lf 3359103) (lf 1153051262549065832) (lf 5436219407)) (node (lf 4362592315) (lf 7084387493895012302902) (lf 4362592315) (lf 4362592315)) (node (lf 1663131) (lf 1071979317867429924) (lf 1663131) (lf 1663131)) (node (lf 16712130803) (lf 7674674275065304383502) (lf 16712130803) (lf 16712130803))) (node (node (lf 417827) (lf 1008913531397734458) (lf 417827) (lf 417827)) (node (lf 954873085387358340) (lf 954868679756578880) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676933) (lf 140752455073840) (lf 15906676933) (lf 15906676933)) (node (lf 1720442135784570942) (lf 882802294725836848) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 61027123601455) (lf 12885426222) (lf 61027123601455) (lf 61027123601455)) (node (lf 100344237589254090412032012) (lf 1004379691844468744) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 6493884492663606050824) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309863) (lf 1153025969217847332) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598025) (lf 3195235) (lf 1153049060304551992) (lf 598025)) (node (lf 9076626847213796245654) (lf 837769590141796398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777863) (lf 1004396185324437524) (lf 1777863) (lf 1777863)) (node (lf 9445818464106941382832) (lf 1153012773467504652) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7748434236364146507923) (lf 1597516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691405495) (lf 9150485880549023481910) (lf 106115691405495) (lf 106115691405495)) (node (lf 193520556769360) (lf 1004417077253636134) (lf 193520556769360) (lf 193520556769360)) (node (lf 136905775554745) (lf 9003083042754686468110) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10847144907794593103878) (lf 1116999922857476160) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874311) (lf 9298239982621621616704) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 1071972722139840568) (lf 16577798375) (lf 16577798375)) (node (lf 9482761497348356702400) (lf 1044936279357980728) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 7583834161) (lf 131953610063926) (lf 7583834161) (lf 7583834161)) (node (lf 113813078204559) (lf 1062965519663857672) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091565) (lf 801728703729385480) (lf 139104396091565) (lf 139104396091565)) (node (lf 3424567) (lf 1153019372550635562) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 1062942977796046890) (lf 155653)) (node (lf 16107577516) (lf 12482871354) (lf 16107577516) (lf 16107577516)) (node (lf 8781650092566125297806) (lf 140751649439752) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135037413930598572) (lf 936836692550746120) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13422895236) (lf 3178857) (lf 936853181466918972) (lf 13422895236)) (node (lf 66524816023607) (lf 1008906378532012078) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728663) (lf 116008409333780) (lf 1728663) (lf 1728663)) (node (lf 7852679219) (lf 828739301277106188) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220755) (lf 16107044899) (lf 1220755) (lf 1220755)) (node (lf 12886466742) (lf 8265069186607118663734) (lf 12886466742) (lf 12886466742)) (node (lf 1153045214564909264) (lf 1071979318001647654) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 136905641238713) (lf 936836693356052500) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 126456052375714) (lf 954873077803057219) (lf 126456052375714) (lf 126456052375714)) (node (lf 57729259970569) (lf 1117002666804346952) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 116011630624828) (lf 16040911015) (lf 16040911015)) (node (lf 3252619) (lf 104464342564924) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 3227973) (lf 936845484885508144) (lf 1335435)) (node (lf 133603213598867) (lf 113263120072776) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436448841) (lf 116007872462860) (lf 5436448841) (lf 5436448841)) (node (lf 131957436268750) (lf 7010564463514253410312) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 7453250302387237781643) (lf 3342703) (lf 140753461166140) (lf 7453250302387237781643)) (node (lf 67624059232299) (lf 954868679756480558) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901705) (lf 122607493185586) (lf 8120901705) (lf 8120901705)) (node (lf 13724918087124272316500) (lf 747685508603494414) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 221203) (lf 13086851118) (lf 221203) (lf 221203)) (node (lf 141300197744817) (lf 7600959380553625829434) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876163) (lf 1004417077522071594) (lf 1876163) (lf 1876163)) (node (lf 8255332411) (lf 828752502127525924) (lf 8255332411) (lf 8255332411))) (node (node (lf 1053936882281627786) (lf 1117005968225271886) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107668971721) (lf 1008919572671742028) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835915977) (lf 140751649882174) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408145) (lf 1044942876427747396) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000343173) (lf 3539277) (lf 8781695110963702595632) (lf 10000343173)) (node (lf 134152767963284) (lf 123159530176596) (lf 134152767963284) (lf 134152767963284)) (node (lf 131956429430984) (lf 140752454778892) (lf 131956429430984) (lf 131956429430984)) (node (lf 13577312605488510795824) (lf 1153025967338799112) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9597698182) (lf 3506553) (lf 1153051260133146692) (lf 9597698182)) (node (lf 1126002723126591642) (lf 1135020364117164078) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007691) (lf 17181179987) (lf 1007691) (lf 1007691)) (node (lf 16980549845) (lf 765690006005432334) (lf 16980549845) (lf 16980549845))) (node (node (lf 10738630796) (lf 1080963977066709046) (lf 10738630796) (lf 10738630796)) (node (lf 1663171) (lf 9298167921729048674362) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 1004407182319927344) (lf 7852630117) (lf 7852630117)) (node (lf 141304224768237) (lf 801734202898137130) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1062946280693907596) (lf 12886310976) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893197963) (lf 9150666037728258162766) (lf 13893197963) (lf 13893197963)) (node (lf 8255266859) (lf 1071984269629177960) (lf 8255266859) (lf 8255266859)) (node (lf 3490079) (lf 1099009161700474990) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3440987) (lf 140749836877880) (lf 10134560903)) (node (lf 101717107859607) (lf 900822191598796858) (lf 101717107859607) (lf 101717107859607)) (node (lf 972894631594852500) (lf 1004410478573158414) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303419347153) (lf 7674485122781442850828) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1225005487863463944) (lf 3506559) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 4362592303) (lf 8855274924974350483510) (lf 4362592303) (lf 4362592303)) (node (lf 8389402717) (lf 950356289538883622) (lf 8389402717) (lf 8389402717)) (node (lf 1117028513516142774) (lf 140747018305550) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1351717) (lf 1135014320964337722) (lf 1351717) (lf 1351717)) (node (lf 5302198343) (lf 7822347334334842257472) (lf 5302198343) (lf 5302198343)) (node (lf 9003074085041038983332) (lf 1044951123972915250) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304224686273) (lf 1098975076840013872) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 34637770743823) (lf 15033172014) (lf 34637770743823) (lf 34637770743823)) (node (lf 61028331806735) (lf 950352988990685192) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722662989) (lf 720654014831771656) (lf 62129722662989) (lf 62129722662989)) (node (lf 3260715) (lf 1153018272770555942) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548875) (lf 3277117) (lf 1153025969620500522) (lf 548875)) (node (lf 1466419) (lf 131953878499386) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 122606285062156) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211047) (lf 1098966279136378888) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885804043) (lf 3309929) (lf 1044942872669356092) (lf 2885804043)) (node (lf 12953526455) (lf 864793387331960878) (lf 12953526455) (lf 12953526455)) (node (lf 2023623) (lf 1044951121959649300) (lf 2023623) (lf 2023623)) (node (lf 16846332147) (lf 936825693676208140) (lf 16846332147) (lf 16846332147))) (node (node (lf 1745045) (lf 16912769148) (lf 1745045) (lf 1745045)) (node (lf 35738356260913) (lf 8855446061760190873654) (lf 35738356260913) (lf 35738356260913)) (node (lf 9445746397715736690848) (lf 140752454991910) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 141303956054201) (lf 747678906030800916) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1400875) (lf 1080973869248479299) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877768) (lf 8855365006862502707272) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 127557509644348) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 129753110380604) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3293511) (lf 7674701315354766327856) (lf 1089541)) (node (lf 16443187379) (lf 136352864600136) (lf 16443187379) (lf 16443187379)) (node (lf 62128917192777) (lf 950367282910494732) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 828737102253850632) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1207006482449645572) (lf 3482023) (lf 1153029269497610302) (lf 1207006482449645572)) (node (lf 94905178124558541550665754) (lf 1135012667535654958) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368585) (lf 14966587452) (lf 14564368585) (lf 14564368585)) (node (lf 16712114419) (lf 828750301896310798) (lf 16712114419) (lf 16712114419))) (node (node (lf 1269899) (lf 136347495284771) (lf 1269899) (lf 1269899)) (node (lf 141300197695649) (lf 9298059835337991585850) (lf 141300197695649) (lf 141300197695649)) (node (lf 1892547) (lf 1062972119015325738) (lf 1892547) (lf 1892547)) (node (lf 16980598971) (lf 1044925284241702948) (lf 16980598971) (lf 16980598971))) (node (node (lf 97318390292621) (lf 1135023667417153620) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443769540) (lf 1135023662652096588) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803273) (lf 1062965523690389572) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277077) (lf 1044949473497514064) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3539279) (lf 1153052358302613552) (lf 11074117765)) (node (lf 34638441930791) (lf 131956428636256) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728707) (lf 1004393985898496014) (lf 1728707) (lf 1728707)) (node (lf 141303419363565) (lf 8707800026287440527368) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13825597574) (lf 3375485) (lf 8781695128555888640080) (lf 13825597574)) (node (lf 1423205656265465914) (lf 1135023662652096558) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1827019) (lf 950352990869733412) (lf 1827019) (lf 1827019)) (node (lf 8121147507) (lf 792711603769704462) (lf 8121147507) (lf 8121147507))) (node (node (lf 19193643022) (lf 1135014320695902262) (lf 19193643022) (lf 19193643022)) (node (lf 46734412128261) (lf 900825483691229248) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564517) (lf 950373882396278832) (lf 7852564517) (lf 7852564517)) (node (lf 140754468946156) (lf 1062942981286101034) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 34637904994347) (lf 14228488276) (lf 34637904994347) (lf 34637904994347)) (node (lf 59928820162629) (lf 9298239993616737894484) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 1071986467847127148) (lf 15906726091) (lf 15906726091)) (node (lf 3227941) (lf 1153018272636338212) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 9002866893062316474424) (lf 11208351879)) (node (lf 135802505322675) (lf 113261241024588) (lf 135802505322675) (lf 135802505322675)) (node (lf 974937) (lf 1062972117136277518) (lf 974937) (lf 974937)) (node (lf 141303419314353) (lf 828750301762093068) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1225023082331209736) (lf 12214255651) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 4228341807) (lf 7600923349557583544374) (lf 4228341807) (lf 4228341807)) (node (lf 1843423) (lf 950360687585460262) (lf 1843423) (lf 1843423)) (node (lf 66528306077753) (lf 7674728318260832927758) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1315106069256880132) (lf 105564055633984) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15503794375) (lf 8855392024062220468288) (lf 15503794375) (lf 15503794375)) (node (lf 7047274567) (lf 116010825252920) (lf 7047274567) (lf 7047274567)) (node (lf 141303956119745) (lf 936846589766008882) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 61027123585063) (lf 102266795671606) (lf 61027123585063) (lf 61027123585063)) (node (lf 12322920481182758551566) (lf 950357387037261832) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13429734148749317144652) (lf 7674485120582419595272) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3211569) (lf 1098969576328626214) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 7674647272159237783600) (lf 1204357)) (node (lf 11289920815357025861650) (lf 12885524544) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53331750412361) (lf 950352989259120652) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449960495) (lf 7674593206973476683784) (lf 7449960495) (lf 7449960495))) (node (node (lf 10403029131) (lf 3244397) (lf 1062963868517138492) (lf 10403029131)) (node (lf 136352328261814) (lf 954865381221548078) (lf 136352328261814) (lf 136352328261814)) (node (lf 1777753) (lf 1098994317488193556) (lf 1777753) (lf 1777753)) (node (lf 9224480056519836713138) (lf 1153025967607234572) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100065692762246) (lf 123158389948512) (lf 100065692762246) (lf 100065692762246)) (node (lf 1441187619047702584) (lf 9298276005921082507318) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827427) (lf 950360687853895722) (lf 827427) (lf 827427)) (node (lf 9187586568371679461560) (lf 8707691946493453205524) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10994736881380117200906) (lf 113262784528460) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 110514274869385) (lf 9150539933640156676168) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 130856849883196) (lf 66528037642313) (lf 66528037642313)) (node (lf 3449251) (lf 882809991307231294) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 3424585) (lf 8560172052492199690288) (lf 4630585349)) (node (lf 12416491669) (lf 15033172044) (lf 12416491669) (lf 12416491669)) (node (lf 123709085573321) (lf 1044951121422778380) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913457) (lf 882780298319200264) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1171471) (lf 3277173) (lf 1153035866567475262) (lf 1171471)) (node (lf 105015911211163) (lf 1135017065582231598) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885001) (lf 116011631378500) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028069) (lf 936836692953399310) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10805797013) (lf 864791188308672547) (lf 10805797013) (lf 10805797013)) (node (lf 1153027620231119008) (lf 1135009369000869946) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925283) (lf 1099000916034355242) (lf 1925283) (lf 1925283)) (node (lf 2072701) (lf 140748495519780) (lf 2072701) (lf 2072701))) (node (node (lf 130303739125901) (lf 1135030264486920288) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769480) (lf 1117024657037197388) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117020816129425608) (lf 140751649931332) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424537) (lf 140751448309840) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221798021) (lf 3473749) (lf 140749434224690) (lf 13221798021)) (node (lf 11437512784544570728486) (lf 138554572243056) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 64327672045637) (lf 1004399483456716814) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192074449) (lf 1153049057083326472) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5435940877) (lf 3473789) (lf 1153052360450097232) (lf 5435940877)) (node (lf 35738356244535) (lf 1117024657037197358) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056403) (lf 116009483075620) (lf 2056403) (lf 2056403)) (node (lf 974963) (lf 8781442890692871716878) (lf 974963) (lf 974963))) (node (node (lf 303139) (lf 900827140340645946) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 9150485886046581620800) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 1098994319367241776) (lf 15638241477) (lf 15638241477)) (node (lf 210014909153342) (lf 828759099197292592) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 26941189316623) (lf 16912842876) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132458639373) (lf 9298276029010826690656) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943787) (lf 140753327775852) (lf 16040943787) (lf 16040943787)) (node (lf 3162407) (lf 1062939679261163556) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 8707800052675719594040) (lf 7305658333200028598407)) (node (lf 7010591510958326464662) (lf 1080980470345105492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1540295949653000262) (lf 140752454795278) (lf 1540295949653000262) (lf 1540295949653000262)) (node (lf 9445818464107210014896) (lf 1062937482385784844) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10134659219) (lf 12483584058) (lf 10134659219) (lf 10134659219)) (node (lf 4228309039) (lf 7600959378354602573878) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401323098192) (lf 950367284655325222) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 13872496543862660726840) (lf 1153049057485979662) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1368103) (lf 1008913531800387648) (lf 1368103) (lf 1368103)) (node (lf 15503777927) (lf 9150593972437638709312) (lf 15503777927) (lf 15503777927)) (node (lf 7449927719) (lf 950373882933149752) (lf 7449927719) (lf 7449927719)) (node (lf 1157563659344150720) (lf 855785095008075832) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 4362477615) (lf 113261912113206) (lf 4362477615) (lf 4362477615)) (node (lf 114912858300559) (lf 936823494854443016) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127639725) (lf 747685508200841224) (lf 139104127639725) (lf 139104127639725)) (node (lf 3227955) (lf 792726996932493354) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 8707691961886615994416) (lf 1204359)) (node (lf 12550824083) (lf 131954281152576) (lf 12550824083) (lf 12550824083)) (node (lf 6510223439) (lf 950357387305697292) (lf 6510223439) (lf 6510223439)) (node (lf 132507192058063) (lf 7231916385199915925512) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11476787339) (lf 3162479) (lf 1071984262045827132) (lf 11476787339)) (node (lf 34638710399003) (lf 1135009369000722478) (lf 34638710399003) (lf 34638710399003)) (node (lf 729173) (lf 116009886548010) (lf 729173) (lf 729173)) (node (lf 68727597867093) (lf 1153051256375050252) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 153937533632520) (lf 107214866432046) (lf 153937533632520) (lf 153937533632520)) (node (lf 106115691389105) (lf 7822284280641524072506) (lf 106115691389105) (lf 106115691389105)) (node (lf 106994141370981130044981282) (lf 1004407181917274154) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1024123) (lf 8707800032884510294036) (lf 1024123) (lf 1024123))) (node (node (lf 129204227498123) (lf 136350381572172) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912455598217) (lf 9298167929425630068808) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196226605860044872) (lf 17181696060) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3244301) (lf 1071961175657136190) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 8781587024572645507120) (lf 2483200005)) (node (lf 101167016476820) (lf 123159127523406) (lf 101167016476820) (lf 101167016476820)) (node (lf 123159329751240) (lf 1071979316256817164) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129722499121) (lf 140746615652360) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 647183) (lf 3375481) (lf 1153055657777070142) (lf 647183)) (node (lf 855786745484361882) (lf 136347495530542) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 761883) (lf 127558315409512) (lf 761883) (lf 761883)) (node (lf 16712114405) (lf 1098966279539032078) (lf 16712114405) (lf 16712114405))) (node (node (lf 87971266199692) (lf 1008906378532012067) (lf 87971266199692) (lf 87971266199692)) (node (lf 581699) (lf 9150539925943575281722) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1004400585250062384) (lf 7315726437) (lf 7315726437)) (node (lf 68727329235005) (lf 882796797167697958) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 130303739076749) (lf 1135043458626453624) (lf 130303739076749) (lf 130303739076749)) (node (lf 7181279307) (lf 8855392031758801862734) (lf 7181279307) (lf 7181279307)) (node (lf 7449976939) (lf 1098994321514725456) (lf 7449976939) (lf 7449976939)) (node (lf 3359007) (lf 140753058922600) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 855785088431390776) (lf 4764803079)) (node (lf 135802102669491) (lf 113261241024558) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632852) (lf 116008006680590) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507191877809) (lf 6493893502061884063756) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288440841) (lf 3383707) (lf 1153052362060709992) (lf 3288440841)) (node (lf 35738356211759) (lf 7379535399074901999670) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056347) (lf 140751649669156) (lf 2056347) (lf 2056347)) (node (lf 16712130791) (lf 1153022669206519822) (lf 16712130791) (lf 16712130791))) (node (node (lf 1351843) (lf 1080971125435793466) (lf 1351843) (lf 1351843)) (node (lf 1026930679425286276) (lf 1008911876090331200) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676901) (lf 950360688390766642) (lf 15906676901) (lf 15906676901)) (node (lf 141304224751857) (lf 936845490254381104) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 61026184060943) (lf 13422362670) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827885064449117683724) (lf 1004380791356112904) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 630578718649188360) (lf 1941613) (lf 1941613)) (node (lf 3326247) (lf 1153049058962374692) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9195012228) (lf 3228003) (lf 8781713129760258621496) (lf 9195012228)) (node (lf 9076653869361651826838) (lf 864791188308672558) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023641) (lf 950356288330924052) (lf 2023641) (lf 2023641)) (node (lf 9445818463007429755056) (lf 6789194529629104635916) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1220629) (lf 13826023502) (lf 1220629) (lf 1220629)) (node (lf 105565935583414) (lf 9298059833138968330294) (lf 105565935583414) (lf 105565935583414)) (node (lf 141302345441489) (lf 1044951123167608870) (lf 141302345441489) (lf 141302345441489)) (node (lf 141303956300009) (lf 1153052356020912142) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10847144912192639614982) (lf 1135014321366990912) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259986953) (lf 9298276011418640646208) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 1098994319904112696) (lf 15638257863) (lf 15638257863)) (node (lf 3162371) (lf 1062950677867495480) (lf 3162371) (lf 3162371))) (node (node (lf 1369155863667154990) (lf 136351656640566) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 131405532717199) (lf 1062972116733624328) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127590573) (lf 828750301493657608) (lf 139104127590573) (lf 139104127590573)) (node (lf 3506487) (lf 7010591503803715354666) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90119) (lf 3178813) (lf 1071950177185005610) (lf 90119)) (node (lf 131954281685164) (lf 113262180548666) (lf 131954281685164) (lf 131954281685164)) (node (lf 8781650092566125265038) (lf 1004380791624548364) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135039063399366828) (lf 1044923083607834632) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1138699) (lf 3211625) (lf 1062953972912341052) (lf 1138699)) (node (lf 8120639543) (lf 1080963973643681838) (lf 8120639543) (lf 8120639543)) (node (lf 1827015) (lf 1004410478975811604) (lf 1827015) (lf 1827015)) (node (lf 7986896947) (lf 7010591487311040937996) (lf 7986896947) (lf 7986896947))) (node (node (lf 14295408787) (lf 16107462768) (lf 14295408787) (lf 14295408787)) (node (lf 12819316918) (lf 9150512902146787754038) (lf 12819316918) (lf 12819316918)) (node (lf 1013431976446263456) (lf 1098994318696153126) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 136905641107641) (lf 1062937482922655764) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 126455045701766) (lf 1008916280780783688) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729796874249) (lf 1135017065582264392) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 122608700391484) (lf 16577781927) (lf 16577781927)) (node (lf 3260675) (lf 107762877497404) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3260741) (lf 1062946276330930224) (lf 1597579)) (node (lf 8929061901273685835922) (lf 116561655005256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192781) (lf 122604942229516) (lf 62128917192781) (lf 62128917192781)) (node (lf 131957436235982) (lf 7231925392399170682888) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1155085) (lf 3375473) (lf 140753863868476) (lf 1155085)) (node (lf 34638576115755) (lf 1008911876090232878) (lf 34638576115755) (lf 34638576115755)) (node (lf 729161) (lf 122607895838776) (lf 729161) (lf 729161)) (node (lf 13724936101522781798484) (lf 765699907113009166) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 221195) (lf 116561319460910) (lf 221195) (lf 221195)) (node (lf 141300197744801) (lf 7822320309438543102010) (lf 141300197744801) (lf 141300197744801)) (node (lf 1876131) (lf 1044951123436044330) (lf 1876131) (lf 1876131)) (node (lf 8255266875) (lf 90170691387428) (lf 8255266875) (lf 8255266875))) (node (node (lf 8633913990596238000266) (lf 1008922877850550356) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311039013001) (lf 1080977167783411788) (lf 119311039013001) (lf 119311039013001)) (node (lf 136905372803301) (lf 140752455188542) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457297) (lf 1062957274937262148) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 1153049059767681072) (lf 11074084997)) (node (lf 1499191) (lf 131955623329876) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 950340894765252622) (lf 1728595) (lf 1728595)) (node (lf 13577312605488242360368) (lf 7674728314962298044424) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 113259295359110) (lf 3539321) (lf 1153052359644790852) (lf 113259295359110)) (node (lf 68723839311931) (lf 1008922871206674478) (lf 68723839311931) (lf 68723839311931)) (node (lf 614427) (lf 17181597856) (lf 614427) (lf 614427)) (node (lf 16443547861) (lf 7010528438015769264142) (lf 16443547861) (lf 16443547861))) (node (node (lf 19193348110) (lf 1080971125167358006) (lf 19193348110) (lf 19193348110)) (node (lf 1613893) (lf 9150666026733141884986) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 950367285326413872) (lf 7315693637) (lf 7315693637)) (node (lf 139105067245805) (lf 93469226270762) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1062944631225090188) (lf 13423181896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1053955576127045770) (lf 9298276019115222040654) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7181262891) (lf 1099005866588143720) (lf 7181262891) (lf 7181262891)) (node (lf 3522847) (lf 140753461575790) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 7674701319752812838968) (lf 11208302727)) (node (lf 135802102669479) (lf 954865387127341114) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098997070630109332) (lf 1004417075643023374) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303419347121) (lf 1152999579327774732) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1225023080049508360) (lf 3539327) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 532543) (lf 9297996782744185028662) (lf 532543) (lf 532543)) (node (lf 6241820749) (lf 1004399485067329574) (lf 6241820749) (lf 6241820749)) (node (lf 2039929) (lf 7674701296663068655630) (lf 2039929) (lf 2039929))) (node (node (lf 160531180961796) (lf 900825483422728227) (lf 160531180961796) (lf 160531180961796)) (node (lf 4899528711) (lf 8855365002464456196160) (lf 4899528711) (lf 4899528711)) (node (lf 1892455) (lf 1062965522482430002) (lf 1892455) (lf 1892455)) (node (lf 141304224555201) (lf 140749300826160) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 61027123585067) (lf 16107044910) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028197556295) (lf 1004396184519131144) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930637) (lf 6493893499862860808200) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326251) (lf 882796790993616934) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326269) (lf 1153049059365027882) (lf 77978150488493595035746308)) (node (lf 11289668611578869858322) (lf 136351925076026) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53331750412365) (lf 1004392886252634124) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211023) (lf 140748226887688) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885902347) (lf 3342697) (lf 1062957271447273532) (lf 2885902347)) (node (lf 16711622839) (lf 900822184887795758) (lf 16711622839) (lf 16711622839)) (node (lf 1630359) (lf 1044957719029415956) (lf 1630359) (lf 1630359)) (node (lf 16443662515) (lf 1062926485121630220) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408773) (lf 16913031292) (lf 14295408773) (lf 14295408773)) (node (lf 35738356228145) (lf 9150593966940080570422) (lf 35738356228145) (lf 35738356228145)) (node (lf 843877) (lf 950356289807319082) (lf 843877) (lf 843877)) (node (lf 9445854497302812360920) (lf 7674638249566820237332) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10994520702000933650442) (lf 1080973874818842696) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 99135754527527676485861384) (lf 9150512912042392404040) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642343) (lf 127558314950716) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326211) (lf 130852622024764) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3342663) (lf 8781505959779352690736) (lf 872488965)) (node (lf 12013838485) (lf 138551887888456) (lf 12013838485) (lf 12013838485)) (node (lf 6510223433) (lf 1004410478438940684) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946257) (lf 7010591485112017682440) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11610988683) (lf 3178869) (lf 8560226103384309628990) (lf 11610988683)) (node (lf 94905178124558541550600218) (lf 927851479636181038) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885013) (lf 104464342736958) (lf 16711885013) (lf 16711885013)) (node (lf 139104664576213) (lf 87970460172302) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1532059) (lf 136352529055790) (lf 1532059) (lf 1532059)) (node (lf 141300197630113) (lf 1008908577555447866) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892515) (lf 1071972721200316458) (lf 1892515) (lf 1892515)) (node (lf 16846315707) (lf 1062939682751217700) (lf 16846315707) (lf 16846315707))) (node (node (lf 130304007577771) (lf 1080987068958376032) (lf 130304007577771) (lf 130304007577771)) (node (lf 7969930299079227113608) (lf 1080987063388209228) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063176) (lf 1062972120760156228) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293461) (lf 1062963872007028816) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221601413) (lf 3375445) (lf 1153055656837546032) (lf 13221601413)) (node (lf 65424767508519) (lf 136354475212896) (lf 65424767508519) (lf 65424767508519)) (node (lf 1990867) (lf 950352989393338382) (lf 1990867) (lf 1990867)) (node (lf 132507192107217) (lf 8781587002582412951560) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 113259295359110) (lf 3391869) (lf 1153049061915164752) (lf 113259295359110)) (node (lf 173731159187514) (lf 1080987063388209198) (lf 173731159187514) (lf 173731159187514)) (node (lf 2056415) (lf 1004396186398179364) (lf 2056415) (lf 2056415)) (node (lf 991351) (lf 7010555459613533536270) (lf 991351) (lf 991351))) (node (node (lf 157234323734542) (lf 878307492936286266) (lf 157234323734542) (lf 157234323734542)) (node (lf 97926681079912863791333380) (lf 7600959383852160712768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 1062965522348212272) (lf 6778560549) (lf 6778560549)) (node (lf 139105000128748) (lf 1098971778305130538) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 26941189349391) (lf 15033794656) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 9298276022413756923988) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 1071986468652433516) (lf 15906726059) (lf 15906726059)) (node (lf 3260709) (lf 7010591500505180471332) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 1153025970560024632) (lf 13355835527)) (node (lf 100617327796375) (lf 116559775957068) (lf 100617327796375) (lf 100617327796375)) (node (lf 680007) (lf 1071979316391034894) (lf 680007) (lf 680007)) (node (lf 132506789224625) (lf 87970325954572) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1204243) (lf 12215148598) (lf 1204243) (lf 1204243)) (node (lf 4228341807) (lf 7822284278442500816950) (lf 4228341807) (lf 4228341807)) (node (lf 1827023) (lf 116009617293350) (lf 1827023) (lf 1827023)) (node (lf 13872496543863466164312) (lf 1153029266276384782) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11611185285) (lf 107215269232704) (lf 11611185285) (lf 11611185285)) (node (lf 13490512007) (lf 9150539929242110165056) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 950363987328352312) (lf 7047274535) (lf 7047274535)) (node (lf 141303419248833) (lf 1062947379332612146) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 61026049777679) (lf 105565330604086) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920481182758518798) (lf 950360685572194312) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 13429788191944845590604) (lf 1152999579059339272) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3244337) (lf 140748628918310) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1153019372953288752) (lf 1335429)) (node (lf 12550856883) (lf 113262583201856) (lf 12550856883) (lf 12550856883)) (node (lf 62127843434569) (lf 1004396184787566604) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449731119) (lf 7010528434717234380808) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 3260781) (lf 1071971067906097212) (lf 11476770955)) (node (lf 1531963) (lf 1008908577555300398) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 140751649538068) (lf 6510288981) (lf 6510288981)) (node (lf 2007157) (lf 1153029266142167052) (lf 2007157) (lf 2007157))) (node (node (lf 3825377289) (lf 100059182383139) (lf 3825377289) (lf 3825377289)) (node (lf 1441187619047702576) (lf 7379562422871689527354) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 876647) (lf 116009885728810) (lf 876647) (lf 876647)) (node (lf 9445854497302006923448) (lf 1153022669609173012) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 90068884532267569981440010) (lf 116561319460940) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107132035271) (lf 9298113886230101524552) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196226605860044900) (lf 134154579509308) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3547567) (lf 936853186835775550) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3457353) (lf 1153029268558086192) (lf 1409392645)) (node (lf 16443187365) (lf 16107044940) (lf 16443187365) (lf 16443187365)) (node (lf 132505178595529) (lf 1044957718492545036) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856716849) (lf 936823494652952584) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 122891) (lf 3309941) (lf 1153049060707205182) (lf 122891)) (node (lf 138001528610987) (lf 113254932774958) (lf 138001528610987) (lf 138001528610987)) (node (lf 1117015867454554312) (lf 114359947386960) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 139104933028053) (lf 1044923084010487822) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10805797005) (lf 900827140072210486) (lf 10805797005) (lf 10805797005)) (node (lf 1153027620231053472) (lf 9150512904345811009594) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1990851) (lf 140751649718314) (lf 1990851) (lf 1990851)) (node (lf 68727732084845) (lf 792724804620124198) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 97318390243469) (lf 1117024659922944112) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443753096) (lf 1135039055815114828) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117024664621465800) (lf 1062965524495695952) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3473689) (lf 1062977066146562152) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1105927) (lf 3490133) (lf 7674701316454277955634) (lf 1105927)) (node (lf 105015777091763) (lf 138555109113976) (lf 105015777091763) (lf 105015777091763)) (node (lf 64327135043605) (lf 950357387439915022) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074417) (lf 1153051256106614792) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288457225) (lf 3506557) (lf 1153055658985029712) (lf 3288457225)) (node (lf 35738356244527) (lf 1135039055815114798) (lf 35738356244527) (lf 35738356244527)) (node (lf 1728667) (lf 122606552842276) (lf 1728667) (lf 1728667)) (node (lf 974951) (lf 1153018271159943182) (lf 974951) (lf 974951))) (node (node (lf 319523) (lf 107214866579514) (lf 319523) (lf 319523)) (node (lf 117111478853765) (lf 9298059838636526469184) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 1099000916437008432) (lf 15638241445) (lf 15638241445)) (node (lf 210014909087806) (lf 96767761154096) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 61026184060967) (lf 12214255662) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 9298276037806919712880) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 5239505895649074839560) (lf 16846250155) (lf 16846250155)) (node (lf 3211559) (lf 140748494700580) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3539297) (lf 8781587028970692018232) (lf 1122313)) (node (lf 9076653869361651925158) (lf 1117009267364134996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777875) (lf 1004393986301149204) (lf 1777875) (lf 1777875)) (node (lf 8892402629997261095088) (lf 140748226920460) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013707411) (lf 12886237248) (lf 12013707411) (lf 12013707411)) (node (lf 516151) (lf 7822320307239519846454) (lf 516151) (lf 516151)) (node (lf 193520556802136) (lf 1004410480183771174) (lf 193520556802136) (lf 193520556802136)) (node (lf 13872496542763149099064) (lf 8781713106670514438158) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10846928735012479320070) (lf 1080969474624847936) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 9298167925027583557696) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1044951124375568440) (lf 6912794663) (lf 6912794663)) (node (lf 1157563658807279808) (lf 882806692772347960) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 62126769446959) (lf 116560447045686) (lf 62126769446959) (lf 62126769446959)) (node (lf 131405666967695) (lf 950373879711924232) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091621) (lf 765699906710355976) (lf 139104396091621) (lf 139104396091621)) (node (lf 3277107) (lf 7674638261661448142890) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 8781478938181588418608) (lf 1335431)) (node (lf 16308986035) (lf 136352327729216) (lf 16308986035) (lf 16308986035)) (node (lf 7583965263) (lf 1004400582834143244) (lf 7583965263) (lf 7583965263)) (node (lf 1080995317913796814) (lf 7674638242969750470664) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13624270987) (lf 3211631) (lf 140753058463804) (lf 13624270987)) (node (lf 33539064487979) (lf 900825483422728238) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288969) (lf 122606956314666) (lf 6510288969) (lf 6510288969)) (node (lf 66528306045013) (lf 1153052355886694412) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 153937533927444) (lf 107215269134382) (lf 153937533927444) (lf 153937533927444)) (node (lf 106115691389089) (lf 8855301948771138011194) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892581) (lf 950367284923760682) (lf 1892581) (lf 1892581)) (node (lf 8389615675) (lf 1153051256911921172) (lf 8389615675) (lf 8389615675))) (node (node (lf 129205167022219) (lf 136352529055820) (lf 129205167022219) (lf 129205167022219)) (node (lf 128107668906181) (lf 9150666034429723279432) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282196226605860028488) (lf 950373883335802942) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3293453) (lf 1098982773421408318) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3440973) (lf 9002947953457562779696) (lf 4630683653)) (node (lf 134152768077988) (lf 131955220676686) (lf 134152768077988) (lf 134152768077988)) (node (lf 131955422773448) (lf 1098994316951322636) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129454063665) (lf 7231979435594699227144) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5301985295) (lf 3408249) (lf 1153035866970128452) (lf 5301985295)) (node (lf 1126004372998078634) (lf 138546787221550) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 680011) (lf 129757338665068) (lf 680011) (lf 680011)) (node (lf 16712114389) (lf 140748226936846) (lf 16712114389) (lf 16712114389))) (node (node (lf 10738679956) (lf 1008906383028650038) (lf 10738679956) (lf 10738679956)) (node (lf 614467) (lf 9298113878533520130106) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 950360688256548912) (lf 7852597349) (lf 7852597349)) (node (lf 14020088513050675347548) (lf 936839992696242214) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 792728653582860428) (lf 1409070) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5167996939) (lf 8855446074954330406990) (lf 5167996939) (lf 5167996939)) (node (lf 7315742795) (lf 140751650029648) (lf 7315742795) (lf 7315742795)) (node (lf 3408159) (lf 1071986464424575084) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3539287) (lf 936849882932019256) (lf 2617368583)) (node (lf 105015777091751) (lf 954863188104085558) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704738771141) (lf 122605076447246) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419347177) (lf 6789041407241773760524) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5435924489) (lf 3408255) (lf 1153055660595642472) (lf 5435924489)) (node (lf 4362592311) (lf 837769591349788726) (lf 4362592311) (lf 4362592311)) (node (lf 1126021966727823514) (lf 140752454975524) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 16712130743) (lf 936826793187835918) (lf 16712130743) (lf 16712130743))) (node (node (lf 1368227) (lf 1116994970222805027) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 1080969471202000960) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 950367285460631602) (lf 16443547845) (lf 16443547845)) (node (lf 141304224751841) (lf 1044931881311469616) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 34637770743847) (lf 622638) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827939109294114947084) (lf 1004384089891045384) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722712141) (lf 7010393326728413020168) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162411) (lf 1153051257985663012) (lf 3162411) (lf 3162411)))) (node (node (node (lf 109960357789828) (lf 3260771) (lf 1153051259327840312) (lf 109960357789828)) (node (lf 9076653868811560468630) (lf 900819985864507438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777815) (lf 1004399483859370004) (lf 1777815) (lf 1777815)) (node (lf 1990771) (lf 792710504258076684) (lf 1990771) (lf 1990771))) (node (node (lf 5704425491) (lf 14227767331) (lf 5704425491) (lf 5704425491)) (node (lf 105565935583414) (lf 1008906378532192310) (lf 105565935583414) (lf 105565935583414)) (node (lf 123709622460577) (lf 1044957720237375526) (lf 123709622460577) (lf 123709622460577)) (node (lf 141303956299961) (lf 1153055654555844622) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 88859811120685952352403462) (lf 109964249628744) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 927851479636213832) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 140751649833016) (lf 15638257831) (lf 15638257831)) (node (lf 3187075) (lf 1071957877122252856) (lf 3187075) (lf 3187075))) (node (node (lf 132504104607917) (lf 138550679928886) (lf 132504104607917) (lf 132504104607917)) (node (lf 131405532684431) (lf 1071979315988381704) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135039063399416036) (lf 87970057519112) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3211577) (lf 8707691958588081111082) (lf 3211577) (lf 3211577)))))))
set_option maxRecDepth 524288 in
private def p37891 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e1445986a90dce1bb4725857f0cc616c253cd1751be2456c8b38e31046238a471b80f105320924185820f14ef1fc43bf88b1900e0b223ccc5cf0349067e0cf8e36840b03c4107419fa2b6067c3cc8e19040a3944458915b040a39442b0815d14e7004c0b947f78f121fda458c15d034244ac118879b825e0b023ccd15b22ce38c40cf8e41061638541028e510ac2055c0ae81df05361a0c6f08795809a05ca341c08b0592063c15cd17b100d067e70a815722ea37c48ad91671c620ae47268e37033e3864341802d009a01546f08e470116151c1eb916d015a38a43cd80f104960a7c3bf87f1041d1a0e1028e510ac2456c1c1c15d02e5067e1028e510572158470a915b02ba05cc726815d0026013402a81a51bc2391c2ea83d7033e393a15cce5322b60ae2127c2311c51081670a91751be2456c8b38e3102ba1a5c102824d1c82093c725855722be05cc723804d08ae29bc3318a6c849f456c8b38e31049a390471b824f0e76393472982b9864a0ae2127d15b22ce38c42b786ed0a7e45d46f888b10b360ddc8be86a9115e1dfc8ad91671c621bb429f91751be215bc458859b06ee45f435488b50f12209c2cb824f049a13cc1c18e4689e70d0402a856306b90e0e8ba8df106ee45f48ad91671c621bb429f869717ea2fdc19d8347007e0e0c1bc835308ea216c42e87990f2a21ac470846914ee1a0c72683d309e629e4729875f14e51a0e43c862b0ade14fc0ab855d0c0216ec28e86830ea929de8ad8a76a2fb114c22b8e4722ef0d0402a856306bd22c68ad91671c621bb429f91751be2221c3c088b10d52114c22b8e4714e30d0402a888b8ac60d823d7c2b10c4d0ae63338206840b38548ad91671c62457c723854b0572392c3768e310ade0814315859711161e24400828b061208023c6c78d0f5d181e2ae915b0e6a394c3338606857345d46f8915b22be391c22b869702ba155c0b9804d14e229bc15c87350c0d29be6f08e4717ee39341eb846914dd0ae68ad915f1c8e45d46f884570aae45dc714815d02e601346f08a710026152c0ab82b91c32022c30085290b7617242d88e4f0dce078c3548193115e45ee46487de8573173c0d382b9028529c671b8de11c8e1a5c331866d1c9a1cec1eb875114e145de0ab91751be2456c8b38e3101e21a1412582130fe21dfc41088af22be391c19d854b007e115c35283510dce1bb41bb8e4b1ca619b42db5175a2b6057402891751c9a15740b947f38fae232c3f95175a2ea45dc6f05179812e06928bbc13b1c0945d68ad915f1c8e0f5c8ad89c8a2e3061c00d81a4a2df44840a1515ba2b6391c2b181b91c9a38dc0db8de1035638640b7808b0b8245bc6f891711c5208c45fb91748f3f21a43cf517586820d741b09173895a119a8b8c0370682022c0ac829f01e206543ef877f0f56040c2298360a2df17040ac8235045e08ec7188e291ca20a7c2a2873b0d0a06543ef87e30efe1e1440388af0fea0b2c35182850421456e0db8de10356386404581b91c9a17040ac8e370a8e0f5c01d916d1c520a7c0ca915b0fbd45b601d833b045e08c46f88e5108ae02b41a9916b8f3a45a645d8824a2b71dfc8ad516782ba457c7239167002600b40288df1045208dc7148e511c6e056c078868508ae040c3d5877f0fe2085414b829f034238628b3d15f1c8e05740b98235045208dc290853b0aba37c47148e511c6e3934078845702b61a1439d86a7115e1dfc3f88215052e0a7c0d18e18a2bf057402a856302e529b61038913864638120cfca5b1226078c0f78e191bda067c04e81a0833f175472785d917f2067c52d915f018a01bc30b840114d9459644a916391761f328b0c06d0189457e7278bf9080a185c536515d8a9200f40b6515b8f3602b243ec78510fa14728acc5d50349455e2f687df119222428aac4ab0a0d180e30185210c0d454e0ac805f03c205ea8a8c7a3229f23743de40cd88ea1f04461885c8197032c00d80cca29b02f45e2514ba29645345c1841317194536215841f16fd452e218842508322e9a8a4d0dd0dda42028a3c05b0ade05ea8a2ca5514a61a74523514382de04241225141825a44fe05184dea27b02742e781a8a277161489cc5c90c5144de36786f5226b0c6446088c3102d20de4568836a267385470f81cb1c3116e633585b78b72147c2db51318ce20822897c4ed089612ac249511789de445a1cfc39f0726124a6a4cd491a8e124a614cc291856124a896c2b1044e14c40d4512b8bae0692894c5d10c3d449e16283b78e621cbc29c43b1876e11ec1d85125868211842af83608ba3174c2e884dea2470f0c26f85d108114486095812d0055447e436859f91a221422cec59f0a1e167288ec8d110d9446e1dd83daa23313b421a911786d6101a88ac36b09da10d420151138e5a1d3a313c5d50351189631385290c4944462548289221f0534090910d8f7a23743d8510b82521c8c0a591098eaa441e3e2910590ea2392881c6e30a710afe0d081a5025e175c2ec84de857b0afc26e82bca20317042f550ff8ad2170c30c50fd83ea406287dc5f50bfa14e287cc4a9050e1bc287bc2df029143d6319862f213543ce24b84e109ed43c6271842907b543be7278e4d0c62387a876c43321d7128c27d50e989c610a404cc4a309e5025604a809909bd439e0ac81e705360642872c15502d5) (ReplayFast.packedGroup 6 0x394c123824b0cbe1e2470a40379bc2157471b8e51033e387c07e868304820b4414b829b0e6a034c7208e531c0a37b401b865f0bfd1ce65fb824f1ca21ce40288df100aa391c22b805100aa05bc23489cc8e7338dc1278e511ca617c40cf8e1f0622460c0d98e19231a056439c822f1c521a1414f8a790fc61e143fa821104923814720832713b51e262bf81890b6201c403987090dfa124a39cd1951bc217c48c181b31c32022c0ac918d0aba38dc1278e510f12394c39a819f1c3e0c4414082410d060a5c14d82a31c821ce40c987df0efe1eac3f580d31c0a37b401b85ff0c5607f201bcde11be200dc0ae8bf717f214cc537919b88a6115c8c9c3611c8d29be2998531064e040c077822702a609ac136850122de1e4e03784928e7338dc1278e510f121cf439c8bf50b86171c26588630f26237c3ab47898be215748ca8de1033e387c71b8311049e39443c48a6f230606cc1178e19231a37c40ac808b05a2201c405877f0f0a1f7c45981930a36466c3534a6f8be2067c70f8e370622093c728802d00aa01447238df10676115c168880b0f0a209445983510d520ddc37386ed1c96394c32f85b68f130a041278e290f12460c02882408f13056c2f8819f1c3e38dc18881b31c3246348cf45f18be201541a0819f1c3e38dc188824f1ca2393439d8a6f02e215141b084f308a612b43c4822f1c521a148c986a68f132fdc23345f1833e387c71b8311049e3944726873b14de05c42a291951bc2391c19d803b07ae468c6f8822f1c521a148d5834f06ee46b43c488970be218ac31d90ef1c9615e42d951ad9c8e46546f08e4d07ae093c728819f1c3e38dc188873b234637c41178e29101a0b2c14c8e411c0a394c1938a14a357093c7288e371c9a1cec2a2819f1c3e209441387850f12225445a85f10d4618ac31d90ef0dce392c8d4c5790b61469e41391a5914222d28d1c3d700760cec39d854508ae0b441a99169101529be8ca824f1ca2457c8c18e4700a237c422b8a6ea32b067c70f8e370622093c728804d230606c40de8e19231a39340ac873b232a37c41178e29233f0a7c53c82b9059546560269183049e39440b891952337114c22b8e4723330d041b05195833e387c71b8311009a460c0de8171036238648c6824f1ca238dc726873b0a8a17040cf8e1f231218ac31d90ef1c9615e42d886e70d52464e459878510160b428c4c5eb03fa466c4495183833e387c71b8311049e39440ae81730aae15747258e4d0c761cec4e889c513aa1d9433e424f9c6e093c2b0819f232606cc8c491952306067c70f82371c620c4416488090f031e043f681fca3070a5c8ca819f0ac2093c8c981b3231206c470f815d233e027431381a91c9e14a48d08e1502ae15d411b82311c6238a41889199230546860368186a33f37840cf8e1f01a637b28cdc8cb0fd94656127819f1c3e05748ca8297233e38548cd8187003601b43138ded03ba393a8cfc19f1c3e05740eb81d5233b393c6f6809d0c4d466e0cf8e1f02ba14a42c281a91c9e02740ee8deca333091c1258e15232f060c0c2801b0a5206a28cac24f2326067c2b081b32312387c0ae823b046e08c46f88e311c520c440ad80f10592201c404877f0f021fc44438205042a091c12585130a320a1c70a8597030a15fc7255193849e15840cf8e1f02ba05cc11d82370462004c6f88e311c520c440ad91910592201c3bf912b0fe238541258204a323057414b81a0849f15840cf8e1f02ba38640ac918d049e05cc11b8231009a38c47148e371bc20c4414f8682849f463470c8159033e387c71b824f14f21f7c11b877f1c62201c8c7c3110591093e70c829f049d463670c819f1c3e44cc0e7918d00da37b28c6ce19033e387c0ae913303a2061c2c28e4e91371e4444d5183a30607f28c5c8c90fa9455e04583d722ae06528c4ce4d1c3e18ac31d90ef1c96394c8c3c5790e0216c28c2c64d1ca5460e3f781790fb31e143ec48838a3a1e4444151818b8206428bfc62b0c4145f62ff91758b96173426f516d8b9218828b3ce191c3e44cc0e682691c81456e29c802b030214e401586e3022609f253cca79032237842e081bd1c9929e6045818e94e71f5c303c8cb0fc1067e8ad815d033e45c470c86071c8229e40b98011030609a47148a73053e38da539d15b033e45c470c86071c82057453c81730022061c2c28e4f0b86060c1348e29009a37840458247230245d46f882050fea1e143f181948c0f067c8c08a730c0d29e68ba8df10ac239448ad819f22be155c1d8917d22ce38c472586ed0a76147c8b88e192302391c01f833b02ba06140c3805700da37b4046917f14f239041348e2901e21a1400786a522da1df28bfc24722ea37c42b08e5122b6067c8af8557076245f48b38e311c961bb429d91810c0e3904134917ea2e3057489581730a3e14848b85181a2b605740ac815b1c3238a489581730a3e14840c28217034544ae0088013030e14a40d24a73a2b6057414b8a791c32068c0d0852114e529e614d8e368c0f45d48ad915f1c8e29e472891671c620574303804d02e6155c2ae8e4b1c9a1bb48958e36a2ff38a434282050d4a1fc48b6c8c9115d44ae6f884570a9638c4185873b0d5222cc3c2880b0599181e8ba8df122b6067c8af8e4714f2394422b854b22ce38c471b830b14de157430382cd1016)) (q (ReplayFast.packedGroup 6 0x15d453746a78cb60c94104417f849a05fa1b0c16304d206120cec5bb006e38440aa81950536390413491bc82db00dc8d18e1081df074c0b180371c2205540d781ad1c6e39346f08549007205b43e687cf1176228444a87ad23ba44b46f88361033a089c0118015005203bc12281a90c4e040c29085bb1c9e114c35385ef0bda1cd431686c91ca61c0472546a787ae464a1b0c0371c2205542a4803902da1f3c45088b502c6148c29885370cfe1a3c0d48e5100261cec8cd86a6833b091c0d68de1006e38440aa81af1c9a152401c81d302da1f3445d879d0f9223243ea816317ee2fe48e08013004e021c0ce80ad048a0f5c723855f06c20d7429c845f0ace1b8c1b683b5092615fc2bc826b1c2a393c8f08e40a383091c0d68de11c6e074c71880371c2205540d78e4d0a9200e40b687c911921f543e588cb0ffe058c0d486270a4214a429985bb1c9e470439a873b1ca2394c8ef8e410616472c70a826f04e2074c718816305161b9c70286c9065e1dd48978073030d472e0b185752395477e12380371c2205541348e150aea05e40be81ef00ae03146f651c1806e38440aa85490072074c7188e3702da1f3c45088b50f9a22ec405889517ee2fe416885ef0bd646dc1858e5307ae18ac7258e411c8e09ac136839f06b216bc22986e70e021aa4728512d806e38440aa81af1c9a15240d68de1007238dc0b687c911921f548ee87cd117622540b180f70466394439d91df23c639048f28e15225a091c10d91c10352189c2998e4f005615d402b817ca38300dc7088155035e39342a481ad1bc200e40b687cd117622543e488c90faa058c013819d2382159c28b856f0a7217bc72583d70aaa391a896c0f702c62fdc5fc8227225a1a4c8a040a18142137a8f2c16304d2089c896852b0036062a8f1c73b006e38440aa85490072074c718816d0f9a22ec405830b05a147860aa81ed02f1477e01b8e110a92004c0298e4707ae17bc2dd81a8a3bb00dc70881550a9200e40e98e3102da1f3445d880b052e0ac4720830b0591476e04e81a4a3b31f543ef817ea3af45ec3e451d5802203128e9c8691051474639a85ff0a3e18828e7d18b0f9147363e688bb10160b3a8e5c0371c2205543ea87df02f205fc0f68e190c4e393a8e4c56f0b35471e04b81a082ff077c14d8191031e145c003817ea38b17042f751c182c600dc70881550352008c04e82271bda091c02f817ca37706b40d351b78c5a46ea0e9c1d3045637c471b822d1ca200dc70881550a9a00f40b687cd1176225472991c10c56196c33391b6a3871cec2f551c183a6394c1958208a37f0dbc01551b79c9e393439d91baa35f0cec22b835083a7387c0e991bf04b2058c0c18297006e38440368ded1c6e46bc3e487cd119222ec3ef880b236e38648d9c1cf011a46ca8dfc1d304b2058c8df852b030946fe0b18259044e00740c151bd82c614a429891b98316007411350e79c9e39043d7c5c321cd1e063c087ca84af058c00d8023031614ac11341d39c3e058c70a825703aa44cc0eb81d31bda393c720809d0f5d095e12b88c90f9246be01b8e110e7208b4728488b8ab200dc708802d008200f47238df1068211841b0473982aa15340b442579c2a387c0b180371c22055412b822b045a37c471b8e51235e222c70c91b90536390439c8e52911700dc70881551c6e00f40b387cd117622542a691bf0baa173c44591bca37f387c8df8de101a637b404e81a8a37f025c0d451bd9c9a393c87791bb8b7a17aa8d7c0371c22055470f8df1007a059c3e688bb1016385414b91b9236e386212bc7df0faa00dc7088155048e46bc12b81770ace143c28b85751c8200040038e4f02d6064c3e58e19119617543f68e37061a45fc0fe51b98fbe1f540c8818f0a2e001c0bd51b7852e0ac4720830d059146d63e688bb10160b228d9c155031d46c631585fea35f00dc7088155048e09640bc8e14a35b1f2401b8e11235700e48d1c15502cd467e31585b0a32b12b42495125807222e60aa854302d9062603981888f23014c89247198f2222e2388c71108fa1c62444c8bb111104c60998131005546466f68585231b01b40c5518382b20a6c186868294f315e42e4864b0c4129be0ac87d50fbe05ec0038192916f1f8c3ec915291171cec726477d8efa003a3f8c30906051eee0698de08eff394c2bc86530c41175e45d880a8a2b15a431a8596849f175c26f419f9176225201bc24f1ca200dc7188515033e01446f8824f1ca2015472384571c6e00b400980371c6205bc1148e2902b603c408187ab0efe1fc410a829f232238623cbc8c90fe11e36186829b05911e2609087858f2e1eea0cfce53049e394401b8e31033e14563428514833f00dc718819f0a2b08a4714419f9c6e067c6f880371c62056c07885150efe1fc410a8213052e0a641238e410e730c8417f45f18d4e040c3c688b68a2b093c7288e370a2a393439d8545033e37c445786a708a6115c7238341111514560cf8df1006e38c471b824f1ca205742ae8173036608a470c918d1c52056414f868501e2085453c87f511761f8a0cfc037046a38c201bce37049e39440cf8e1f02ba2fdc5fc8281062246546f085f10aba1ce428885130a2a14fc2a58e4b1c8e01548af81b31c32463404581930fbe1f8c3bf87850f56201c3fa80371be208bc714829f0422) (q (ReplayFast.packedGroup 6 0x5443b651df939610e44e851dd894613da8eac75511b623744098314a2ab13944149155119e11b446891d190da13da70ac4ed1c29471e2768508a3830dac1da51bd91a2233a8d6c2d9233b04a40a4476d8eda14228cdc38f232321444688832a31b1ae44ea48539186214a8c2c449092e11748b3d11f21e5455638e88290eaa233c899c8d111bd447622e9115823e43be42888d10f6538562598e149ca31d0427b911d119d393e10b82789c6302f40754e1990ea1f1270ac75f0a113786439887511892fd618a8a6d8f7a225646e881291170b7c1428f7490531c743a047f1840607dc7b347df8aae05ca3eac2e3137d1f36276915482d701040b547bb895a11923d7c289095204823c0c71d0ead1dfe1e291148b1316242c3849285571754310418982be16240c44257918a074e43a87b8832f1e5c3e4417f8aa216c20b3c5530b6103be2a88600801b00dc0e9800d1c2a222c3e488c90fbe1f547188e1102aa095c70c80ef1c8205fc71b40ef801a38540b3888b0f92232401b8e1101de387c12b8e191ca2393c89989bf0f96232c3f687d502aa1fc40fe862b038217240cb817b0ace18820cbc1971bda00dc077800d04ae44cc4df81bf01260aa602b80c484af065c6f6800d1c2a059c44587c911921f5401b8e1101de387c0b181550f02027472086271c9e075c2ba889502f20c248d64197801a385444587c911921f5401b8e1101de387c0aa81d50fc2017c70c817b0aea15bc7278e4b0baa1dfa006c16711161f2446487df02c600dc7088155001a390413491bd04ae065c0d48ded1c3205b472785850309065e0368182801b38dc3c08e19001a091c44587c911921f7c0cb419d8b9e025c0da81a6801b1e0470c888b0f9223243ef800d1c9e1ebc71b400d83a638c401b8e1101de387c3c08e19039a0c3c44587cb11961fb40fe862b0ffe0a2c37387d110d220a43e488c90fbe058c0aa8bf717ea2fe430485850f7639342a4863b0b824604725819305520aac001800d012202346f6819d04de09c436786210ea6148446f85af11a20ddc1cf88631c8e132c1e9834e8f7716140778e1f0f0238640e681d31c620c3c44587cb11961fb40fe862b22d91e060e98e3101de387c18787cd112a37b43c080970f751e060b380ef1c3e058c31381a90b9e1e0244ac16701de387c0b1809d227a189c3c0d0ef0f02222a3e6c16701de387c0b181db03b246720b3c1d31c6203bc70f829702ce39041878e37236a222a103c24d0aea47820cec57f2319059e14b80371c2203bc70f81550562386444587c911921f7c0b38e4f03a2170c0c8416783a638c471b80ef1c3e3864188888b0f9a22ec40582cb0f9223243ef81670b761704726918523a1059e07780371c2238640b18155032a0644046913322ce4642077c0371c2206746f08039238203bc0aa8207052e0ac470c816701161f2446487df032a17042e18e4d14da393a103c88b0f9223243ea88951c32081c7294895a38203bc0b180371c2205540d081a30046027429885d5044e47946f68e4f048e38540f7805f02ed081e8e0832511161f2446482070cb6393c2e188951c2a09a417e4207a3820c94103419d82c603bc8ee91c71c3238dc8ea8e4d11161f24464819d23be393c2e18895233638528efd1c101de29b63288a6c833b475472691dd11161f2446487df238203bc0b180371c2205546f6808d0fc23854134819d02da393c2c286510316007411385230c01475644587c911921f7c8e08163006e38440aa85c123aa006c043809323be064a8eac0ef23aa170444587c911921f7c8e080ef02c600dc7088155011a1f840c98e1503d209a472785850316004405951dda38203bc01b8e1102aa0a5c1588e1911161f2446487df23ba39342e091e3032947768e082b11c3200dc708829711161f2446487df01de05548ee818f23c7021c04691d5a3aa37b28eed1c105623864077816323ba006c04991df9bda07a40f08e4f1c2a1614134818aa3bb47546f681e923ba172472751d5a3aa02ca8eec1e903c2393c70a85850ca218822ebc5d70f99476625a8492840f03bc10351cb8b9e068a8e0ce411c6e472c8e051b982c61a4413891b8a39738141978e52a383074c718830b01de27128d6c24705fd39462e1889483cb17240e3419782c600dc70881551ca2061400e806d0a5616141138ded1c9e0a5c04685c303d2065a0b6c5c303d202340c940ef81de38640b68e1503ca01b47288e36a33701b472850e780460312728c88b0f9223243ef8163030e060c2c2826921cd244e2bf91a083cb05b470a80ef1c3237b448981e503d23944720491381de3864046816d1c2a00dc70881551c6e244c44587c911921f7c0c985c31ca3393c2c28360911700dc70881551115244e01b8e1102aa390414d818f0fc61f7c45d88c90f9a46b40b48de10a9206ec726416d81de38640e98e3102da244a3f0c05f03c205543f0817b0a1e145c0b491d711691f860aa87d50fae232446587c90fc205a428888b4922700dc70881551c82093471b91d911921f24445c1690e72059c2a48e51111639320b6c91301de38640b68e4f0d4e394a0b6c0371c2205542e181e30aea22540bc88c90fae1f2446587e10326000c0b649139226464e1238304a25b027c1fd8df1818a29be0358492901b228440648b5811a07840c9489583c6) (ReplayFast.packedGroup 6 0x237446188750f7a21bc3dc814d09f60364090437d84060d8c4e989c10da6498c4e784ed0f2a1d9c24a84b1198a271c1438f8324be270c174812902921ef43e088dd118622f43d8885d0dea0df409041a191d204bc096812b138606847a8829f1ee21a3c113526386c6274c25089c105ee498c09f80fd24e70a1c932c11f250a1ec2931c9c105ee048c097814913861f143919262a4bf04bc91e89c9847204fa42dd1eb11791fee46e885b08e9080e10189d51382271416f836313a60a14369871d23c2236c47088dd118622f43d887fb24ca0834129420393822714101927306c6274c14a828524be140c3b189d1041607ec80d842b1391497e4e089c506c60a5492f52739382271416f89cf24e623743de88db029213248f3527386c6274c250886b24e613da943d1f306314a1646e87bd11b60524930c4c923c1222e276843b09621412101c9c106c6274c4e28285052a12a44458f83250a080c3b1830113aa1c740979260a50b273c4e089c506c6274c14284a9052a222c942812f06014a1616f813f23ca03f446e811f0f7a1ed40a488c3097a21bc27b5283825e04fa930d26123c9207640f881ca3cb1ec48f2811ea503238c425c8ad109549fe3b3924d13a949f603d8120a4f71b143a5526593820d8c4e989c5050a1b4c14a84a9023e43e407e86970481497e4e9828524be2712926c2f724c948c63aa87dfa3da13da1bec37d08e91e563b385088b4f12942ca86f486c70d8c4e7876d138a0b9c25992310f2a49344e086df0e2a169c3af89d50ed2274447481fb0fbe270c8fcc2c7112b47e444a83168fbf085c120823f02121f7a926c363139e1db44e285a7050649321b1c5a706c61dac4e8876113aa1c7427291dd10d6237446d89bf24f30be490251f985e204a48fc527785f60cc21b1c36324eb13c40a9524b889e137a8fec57f0b650d8e4e282e706c612bc4e690f310d6272e46e87bd23f90d8e2d389c505ce492c4e086df09e248c43ca871506c61ddc33585ad138e020c21788eb80f638121b1c4a3138a0b9c92589c111d223ac4e58363090a04440899275138604bc396813f0282012c04a802aa4eb04a4901927389c627221b1c9c505ce272c2d3875d13a2492c4e086df24621e5438a858d0946082c0fd90ed086632847ae886f0926230c1b18397106a271c936c07b0719272e2d3875d13a213bc4e5860f2437189466045a7a4621e54388858d0b4e1db44e784a324da270436f8713095e12d490d89cd138e020c437807b085e230c72c88350f6a49c61c7926f88ae0472936c5a70eda49744e751df8e521d2a2d3d2310f2a27142d389cf09661c4c36f89c10506477a2d3c9c509e2054c2d347f188e60e322d3c79524621c444748f830506270436f8713095e2734879886b11ba1ef48d689c3042e1fc4120823f0b4e05ce0848172a4d71b7c38952698e3a4782933c07b0239499638e9243a4860522931c87511ca4782930c8dd11b6479a101c9bf138a274410181f71ea91f1e40f87c6a4bf26fc10081f52041497617b924aa4630a4c918525b89ba1d2a92cc25324af230c3fd5255823e494e437925191861ed2927c5e721c5491636e86db0a7148c614089c5248a48c4926c2e72496273c3af876913aa27440fd871d063248cc8f0524ba46e4784924c8db11ca237443a886b0f8a491e8ee84bd029149164e2828123be48c28ffc315025247fc40951df85ce1e5492289c3247a275438e923f23c2273c46d88e509da12cc46e88750a0a204c3e28319029a07ec05e91dea48b1c8c8d69243a20e4782920c107005548fe38e84e523ce47b48ee4bf597ea052291ec72d0e9548ee409881b11ba21d43de8873029248e625e84f6a46f132425d9235829247dc8ee5233912a236a459c8bb116548c614789c0a45f04a427a886b11ba0bb48fc51f7a3ee1ef290ed21d029148b61fb8622a45715442d9502983d240a2914c44b08cd489e40d8e19029548967ba83111eb1488e2258462a44321d443947f193a20c243f889bea43f0a3c389521da21a047a042c36f0925020e04180110109486e25784b3096a27344e789c709c248662178098a42f0a0c18c521583ea26fa909c58d24230a0438b520f910e166a906c07b0715482e35686bd0a71482610b82bca40f1c7c1638740a31b085c16047958f2a4632902c6110ead47de46e886a8f2b1a5c3ca89c30d7e27348fb89c50eda273c274849705e204a4901c4f7240321ac8ffc8dd23f31ef40a451f789d20b1c41488cf11a244ae3df91ac8f2b463489589c50d7e273424e91f905ce112434b84e923ee0a0c4e086bd0f2a117442888d10f7e47f60a691fb817626fa8fbc6bf139a13a489589c523f21a5c35e91f7138244743cac0fd042e23a40978794a23b1274224911c8f2b050c3ca823ca3ef1c7424e82e723ed47e689589c505ce1afc4e682810d720a3c4ea89c10e3a12748fbd1e711b6239446e887510261ec43e28319024247d606b814ca3e721cc43a881aa2570a4c35f89cd0eda273c270849708921a5c47486b90d7a27548f790f3138221b417d86df042e234415e827710a244ac22e817301fa08f28f8c4b50b5a1c5a899d13310a11db627684b30ed947be38e90f323c247b643591eb91ba236a8f4c217051e09e28f3c6d905c21d528f2c0fd027d478e43590f2a3c31b6417b87548edb)))) (q (q (ReplayFast.packedGroup 6 0x5648c0487b82aa45720bbc15702ed084e0ad82128423056c108421582b60852107c15b041d05ee0ab817a82f3055c0bc419382b2064a0c7c159031d06560ac8194832305640c8434f86760d3a1a8c33b06a10d4e19d835282d305540b4445d8892117222cc44908b11e0e45d878290bf232c42f48239196208a404c8cb10111f2e46587ca90f3232c4494841915a21023d3c8ad0f4d20b6461882c907b230c460482f91a220ba41cc8d11079204646e88388f1f20443c7486990222292433c811111d20ae408882a878321a41e0436990d20da2400c8a110011eb645087ac90c72324431477d91921df2432c8c91139147643f851c90c721e428e48619102147242fc87b0a39132e43384ca90bb2194265483990c2132a417c863099511d642f8474905b217423a43c190720f021b4c82d06d11e3e4178368801f1e3c00747878f0e003a3c1c783001d476e36789c58e4604a44e251b98ade05f60ab817ca1f31b4c87c47bb88961eea3cac4ed0f29161e2c391b882db05640b651a182c2476a8b8c15f234144f60b0913c8c4f0584313435986820d621afc34106bd1a56227869481f7114407d418b82be062a285c4ed0a15141e27685068a0b13b4282418782be061a0c2c15f0309060e0af818288d3112c2344465889611921e3c345078d0d6e1a0835a86bb0d041ae440389de100a286c4ed0a1906a60b081a8834705840d141a782c2069a0d2c161034910162778404880313bc200440789de101a204c4ef081138a60068e28844f058c113419d82c20672489c15f122521d60d591708f7312a495d88c510ea1ee409047bd91ba1ef2967c4b50b5a1c52708c0371c214b3627284f68f131e2427b4467895e112c0868466a597179c7be47bd8db20bdc3de52c986920e2a963c4270bce434a962c147098e0faa233c6bf08cd0266251812124a602623c4c78910ed4b0e42d86f0a583010c03e52bf8aa61b2495ec52b0b614aee36786f48a13112c08685088bef17dc3618750a57313bc1b58492a56f115c6aa48258bda067e0cf8824a56b235c421c8751085207e40f88d68de746441c4437d86fa1bca959c12104ae1bd2958c6b90e254abe9198318a55b03f491452ab90260c5a954c72b0e5214e2953c4dd0e9d20d64618834a54b494c08d48db91ba236c3aa47f591761fd290fc6df0d72487a175c72305d61b643aa5203a40611b410552a389420bc490152a18da61bd294fc5dd0e994a7605383de88b7112422d446388c60d5430050c38692430a454c6491182230c4545227895e489a94dc15d047d05ce11f817304814a6692b82548f17003c434878aa2b305848ac529785ee052294ac44901fa117242bc8370f6d207e43a88568f53207c3d4484791ba211a949c72d25231ae43a5528f808a01f2945c6cf25151e660b08798a51b1d8c445528b8c22191c3ac9289a3d6229a93fd251102d489e22592268637207418d48ab915a22aa931c47f09221c4a913c6b708cd48564098318a3ff207418c49d3886e445a3f4c8ad0fd1233e38f86cf138909de13b88ce937f0b648ff481583ea02ec913831686c746f440a41a1937e06840a88362938b0bc410548e9895223a21b1c36313a6271436782e705121ef446e8813242a0c62920c37d0de1273e07e811c937f273c1b189d309421b3c4df87c585f202ec3de814d11ba1f14435887509ee239425d8754821f043c9205231891e123413c4259848a0964121518d8772137a8bcc72d23192756272871d24611ef63de88db13a305244e5c4c90ea9271e27789c3819631523f8c4e90fe123a608f885184ae1bc213bc8d1117d09d613a849104ed1fc638e86cf0892126c34e88508fab1fc437741a18342270c094836313a61b3c1788723041744240a441a18416068447482fb025e085c15e82c102821cc48bc47b588921a7422e45098d8a119a105c36313a62714144850913860b648d687bd11ba204c10589d5058e0c52105c36313a612a44e282890a12270c8d687bd11ba1ec409087b5041612c403d89c68a1327143ea89c5025e0d8c4e982890952272c8f2420b8f6a13b42838509138a1d8c10589d08f6b1ed44e7525f81fa4a0a3dac36313a6271425082890f6a270c16c91ad24760c643de88dd0f6221ac8fdc1211383038c27d47b5938a0d8c4e98289094204bc09f80fd023e1ec43da88dd11861ef443784f7097a2702728c14914db29b418c420b841607ec4df80bb0c223aa47b18cc587ee032a4e6c6cf0de127068fd814690a31174428885711a221d445f88df11ae21ce37787530c5a1cfa1bec59f117d080e2728e5083430df44ea820306c6274c4e086d3034205444e784a109ca0a1c66284f710e621bc43a88c3118a1ed437881210d2e1a7403d89cd138e45ce2259172834327041019263139e331409f812309ae49fc92f8f9303423f22662c9c106c6274c14384a90da603f4662811f04ae43e2401c8d110054a16224834908b1497e1be89d506c6274c34b869d198a27342558466a20b010c05947f991ba1fe2662c37d13aa0d8c4e9869d021a27321bec9c106c6274c101837d050e05444e784a10da60bdc66286f524be0cb43b28327065e274480c90ed0c6a21cc8828758a4bf0d8c4e989c10da6080c1be8151139e128414382f7198a43e434b923d0e96270c38d81292485331645e88c1118a) (ReplayFast.packedGroup 6 0x17341e35465895a0ed2a31c0fb00555186025804f08c94fbe04980c890c310ac9f7405d897e0eec1de87fb10c201741b4545fa1ca51762cc945b90ce1f4aa2cc47f091e0eca9e4d3c90291515e2a190e5239e05eaa2ac6d913a9474627091d0a8a74e541a7545187ee1102a27c3bb07d951362fd874ca897185c75d52418d3a49021bec49b06fa1172a24c5e70e3e1d0a286c4b108761432920d24108b14f9e9f3814ea88f035c75e534f86ca4d3aa22c6d32835510e0df913d039129ee17b82f905e229eaa20c5fb038150fe0299198a69f01ec9a7543d897613daa1dd1ed09e950e6273845ca86f0e941cb8492a86b15f42bd84929793128c5e4543382b205aaa18c1690baf175c168542f8bf602caa16d40309e9495692a90e8a8570d2422d481f903e20a2a14c2f705f22a0a961d2c30ea937863788de109e94d6634e9358a84f12a4928811ea84b1cb43a687990589508e04681cf031d508621c850a8f3306d43cc541f897a12ec105541d833614e2a0dc49b0d3a13a49ac54198962471aa0bc85b05d550561c28faaa8271b6492cd25911c1504603d83491c7d503e72d8de501ba3aa2a06c36b086e0ed2a05c2df24760c52a04c47b0a094f3e9e783aca80f45ec0c9540585221b7c9eb540391b621aaa00c69d0de14ffe25a85ad07594ff617c8611278e05229fdc1f905da40c29fcc01300fd4fde3088758a7eb07e43088646a7e7027401553f183f203aa9f7c5e707bd4fb61fb8442a7d70a6416553e98cd214129f3d33107dd4f9638e9190a7bf1d9435c833327be1d429f1c09703494f8603392c0a7bf198c38853dd868a137a9edc5610d914f662cc8889101548be9178de121e54f5e3b591f0a7ab0be49dd53d38db20bdc4ea53d18abe4f3e0249198a79b138427a53cb88f610029e4d1f721e54f1e8838758a78b1d8494953c383f202ec07553c190d621b443791eb237a20f4439425780f6165412b53bf85de48129dec2f3277702ec0a6520185d204a490053b98bb2028c0d24e4f88fe11f417d8e4ea76f1a744395297a1f2464445e84c9229e4a5a9dac7fd24ae38649d9c8e124c14ec609482f10e46480a8bcc12f22f11e3e09782fb22f1003e3c7800ea75f04bc39693ad845a0b029d5c5592753172429c53a784ea08fc9d2c87505794e8e43091d3069d21ce38e86cf10e54e860738147014e048c0a1539f817a039a9cec0bd028d4e6e8b4834ea73304a49ab5397a1ca4e5641587d2a72740dc22b8f10a723156c1ae538f817a4c029c6c71f10214e2e03180c8a713157c1ac538781763b5a9c2d22109ed4e0e9a98142a70312341da537f86d610029bec4c507bd4d0e2f3934307b14dee46b922109f14de6027835aa6ef157c1af5375817a052a9b9c36507d147468e8845ca6e34a9c09f52c586ca4b129b7c69724794db60538142a6d7448409f536985d246729b3c7bd10d54d96307936387da131c0a3536186d611029afc5c90c014d7626c874ea3370d24273919b08b54d6e05e88a4a6b3490422e535785e205229aac69708b94d4e027835ca6a3207c39f531ba636238a9a7c0bd023a4d369288848a61b10dc986534b88764d262588506a68f0d9405e8849106a0e329a2c3df2687131439f534185921e1e4068786a67f10ec0a9533d81521df299dc12f0e5a4cb299cc12925b14cde35c8710a66b018c03f52c5817a4b12999c82d11c14cc642587c2810b01ac042532f8e3a4c4a996c74d0e96137c2ac85cd0c014a5634b929484371b8410d8694a65713143a95329812a02ca930d261252d4c9e2558508a64b12ac28253238a724c861e1861b08014c7e2de853d0b3217b498ec879110d4c6e42583eca6334bf485f53178e3a4c563678752a3c302ec17c9109029946468f0885b21f1095e9828257254108661c7919108b104460888218a2b302748ac48498f82212496245e38bc61cfa989c2f725f24782988c0430166006c03f530f8d9e1d52956c69725590ff62e883fd078d4a8614392a0a61b0dac201530b895a1422984c34925dd4c1e38e873ea60b0a1c09053038d9e2752980c36507d54bfe2cb885f110d4bf6024835a8fab16543ea48cf8226233a97dc75925f3239497bce1902994bd625987690a094bce259875f0a094bc68a7886b09ed4bbe270869d21e6447e88f8458a5db21ac8a78146a5d7116c8e8c59f23a14ba61f792810ead1bce27383490de6116a973c10d0d914b9636792e38e3a1d52970c5e70c89086610c80faa5bf157c1ae52dd8d3a13a488e52db8966141a96cc72305d2082a96bc4e10d3a4b5627a911f08b94b4e23484f304894b463c58860a577003401b823ea54715541ae4389907a0e2437b83470d2e11a23d5c77d0f5548be34e90f8a397048492891ca8def165437b51cb90de13ea8ddd14f10d613ea1c4c835107a16541c484730de90fa61dd83e8a36f085c13a519780a60d728c2c0a707b5460e30882f50eb1460638e9278a2bb15541ac51578dbe1c52891c36b0759442e34b873e91bb0114024846491a301a424948cf822200aa231c44b08c5232e2a391568d07056434142bf82c20afa464c129119d230e09492a29183128c91748bb89c2461245ac1cd230522b62779122914b0bc4885416b8a9e05aa450c161232d227629e91b6912705848e5488f82c246ea440c157116908160ad820490ff)) (q (ReplayFast.packedGroup 6 0x83c3438689024a082a6abc4d1099e0b4c66782c11a93085c66fc2f905ee275a667c2f9199d31fe0aa84870912122c23c816b23461ce46a4803d1aae1e4463f4cdb83fe1dc2667c2f113b1324e0aa816b234605a4019803d0a8615342a48ccf17fa06ec6178bdb181633446204bfd97fa324c6e98daf19a31184a544ccf9b8606ec61b4c99819631d2625c57502f5303e277864b0c49240e4818302938f16844e384ed181e054c64c4c0f9932335c1848ccf09de032c625808d19b6334460781cf052e0b2415c818e99b70cbc66f4c0f89de032c6258cd1039e336c14d8c0f19b1336e27780bd1525332e31594b2981f0c9c66f49c78b42303c4e394cd1896330c0d68cd119b60774a684cc389de329a4e3c1ad09de271c6658cd103aa5342653c5d5194d326e27785d50af218a24e3c0cb189516862d081b1138e0a5c64d84870912122c23c82f11852482c1814c9f813a189a4e3c5a1193e06c40d98c9b138e133c2688cc3058230ec61392b105f6536427784890916536c50b89db1442030c39d8c071882533411b827aa9b713b41888c4518460a3c3ba52b1860a482e1938c44998730ec61384cf04620ac410b8c410e9e30ac39d82f713fd271e4e38bdb09de035c60bc0cb180d271e2778cc30e7b301c04e938a8b43134426785a1182e1cf403b8c27241603f411782c5183e271c14f84a3023a4944437810d21e62822905c5a129b5329627784ed147a104c51a473d8b42482c60d8c1719361344267848908f2309c6528c410e7a5374611831129b608bc1628c1f138e0a7c3428a110596280440592b10fea283ca0f8210a9bb16846208c27182e05c40b784d1099e11e41148235058a307c6059229053e282422b9199185d1cf6268873d046a050a39ecc27194a310439e8c23062231146138c1709a2133c244848b29b608bc1628c1f138e0a7c50084a3064e4d9c13c89eca9b713440a14ca597b608dc11d8ca4a417168460b84d1099e06e461d8c2724160b1460f829f29b6284439d94b91881536e26884cf29b31d3ca5cc23b0285482e5ed822f0452329660581171845271e6138c1709a2133c27682c5183e0a7c50545a1837a06dc2d08d511a86329427784cf138e482c118874f1aae1ceca01c0bd1485482e6a184d1099e0b1469e829f1985271e0db85a1138d240e26884cf29b522960658c668b43536465281bd1936057427784cf099a13b4a01812905e21c8c0a587c711ce52e44818a3d05d627e445286cf149e0a3c3ab86090c1e176c52685a10ed6054a2d0c48908f21c5c38985a1241552e609482f10296453c43584ef114a11b4a5c84fb085228c29e6c4972799500e0de84d1099e13b4a018a0b058a085c11889f90e9e4cbc5285403837a1344267940305a6073416189d8a80713bc26884cf28061b640a6914f10d652e450389f529b7085c16254b988da107427d540389de536c503841d29722844272871d280613e2a5cc4ef140e1074267874f0d721b145078a0909421384a5c84c92859536e27784d1099e11e41628217045e08c43a7922929b6290c525841d092e4f348fb814ca9b71c744ea8497262627daa6ccca5039e53462778d2d817a2782661c4ef017a281a653c5850c51329665281bd1a5a05bc0578ca71a4a330c5f391c301ae31428e1c4ef0195330e27684ef087a0ddc220862b00fa52ec1d4805700ce018c6908d2919c631442a3856f03aa05ec2cc8cbf90ce1f72653c4ef01b6038c628938b17cd329664f8d11036e305a64fc1ab0362306a64dcc0d036206f40db8c9f197e32b465194d1194e0c446528cc1194632b46538311193532962e081d10c6207f43f587ed22f621e40c8829f194a08c466185452385326e2e084ef1936535c0fe87eb22f6064c04680cb1891535e27794d58c56189264dc1cf0396312464d94d38b0a45c2a68ccad197e327c26884cf045208dc65282c519861d3c14f873b1421533e8eb8192a99b13bc04e94cb80da033aa64c23f08c208f2a63c03321c95316039806d080546862e781af2341530e2a494bd298345942f654bf8ad2150ca2e94bca45b17242c2864f245952f601c90e4a9770e7427952b18ec24ac2a5cc0bd083a46ec0a554b78c2e1d5aa5ac365082a0faaa58d4b11766109c2118b9ca96717242ff54b1884e10b45c354af895e1adc91154ad8c3a0dc420054ab8c121022a54c3a30aaa01241af539f88264e7aa53c5510ab21c3aa3bc49f28ed529624f84faa77f1c8c9df41a3834606a404b81c8a94701242aa83a306b952862e7855d03661802a4fc595145152767df8f630c763ee242dc6cf10b5526e4558870a933156c2af8750a92f091407b822683bf077c0c854958c9605fa04dc09b0189524e4d98595130d52462ae8382a91f202ca46d16321c9522e14f900ca5ab125c96a54898f5221daa43c4ab238d52162bd86e4a907128427b548187da12e427a547f89c613d2a3ec4e3084e13d2a3dc0d71d7d51e633e83f70ce9507e36984a105ee507c9b3d36709ed1eae0188149029a130c093812500b220b4081833d0f554ab641e9251255951de27284f4a8eb1f0c42594750f81215e254859500f6048442b838ea8eb02f41b2882d097e0faaa39c4a9023d51c62548256a8df04bc0a052ad895243e4956811ea8db43ec3a6546b8e3a216e378885b0ea551a61e2802aa8cf) (q (ReplayFast.packedGroup 6 0x36ea0edc06701020ea406d8dba82f313bc60781791a52076c0658c6883b7303c27787e1227633fa0bcc4ef02f21224065854302d21f2c3f68bdf03b607f2244c4ef09da193c22041db8c7e349463387e119f505e6277913a8123001434389c7012206d461e8bdb181e30dc2a181690f92462c0bc81db1986304a0edc4ef0ade05ec02b805f180e076604e80ce82f313bc89d8c1303aa1cf2048c0050d0e07cc4e385a10392025c24587c90f9e1f4c3e58797101a226c43387ed012205e40ec8bff03b602ec63741d9812e13bc66181d917c607540658bdc83b3189c14b85d509de18a42b386250c56330c64d81db0912313468181d90a9233cc1588ceb0a2208141088c770a361a142f68d090f22343467b8659079a33ea288c247060a0c24164448983aa31b463485490b32110e1bb808283b713bc9c5417989de36545f98cc319e207549c58c5e812313bc276809103fa18aca6b8bff1b9e18ec31e8dc51b760ea4221409183b613bc065830909161f24048918b06060c140cd82470912330c314856702f22e92244c4ed02a633020edc30909da0c340ed400589de032c00241db82a632b2048c4ed02a632ca002c5a1138e1a1c2448bfd000a06d404881db09da240c288866b03fa0c2424587c92316270c5f3448b82aa05ac8d181690e7200f42a1854909152f7e18484ed17be036c5f3c15318912f7e2768153197519ae34389c7091200140da80910b42076c3358902974b53446264903a9a22f72335c5a1138e1a1c2448bfd000a06d404881db0a2219ac0fe451189de13b431586310c6a144422183a91b8519ae2d089c70d0e122400281b50122076ca688c5f061a240a0edc09702c207cc26881d703ba076c48191c317ba31b462f8c4d18c2010c2a4806702d21f3c4068c7505920a5c0d183030a660c9c0158105027d0246277809103ba032c27784ed18ea229421e844106ee19ac6118c6892070c248e18c5f189a3184188830504be316a452c4ef11490246277809101ae229607188a48a2318dc3188db881232ff45ef8377184613bc27684410c5607f406b830909da023c33581531979023e2778c98800b271c343848903e616840e080050f921f448c5917b23a614440478091181a13bc5ef80d701c6319c04980c700ae01b46258cfa8a27170c0c9409180ee13bc24384ed08f20ebc1d986610881023e28980410a9e177404883771846023a048c903069e240c60684ef09da2f7c0488419085e2e925efc4ef09da10f2048c4ef0121240e60684ef09da10f404884ef09da10a42098425171502466928bf90b8605b40c98c67010e4e2a047c51306ee0d441a7844909ce30345ef85c30322064c048808f12060f7c41d872310212f7e5f38d2907523494481c4291949144e60185c31a411446002804f0ab646641ae83770a22308c2894005a34600140b44513981a156c027835d0a26170c8cc87c90f9e45ec3d681930006240c0868bde8a230ddc61185130b8600cc28891d72345144e6948c0b0a25308e2a186350ad251740b4451186ee303401991a30f9e1f4c3d688670a22150c60fc635182f15a42cc4c0d89de07440eb81dd19c6314403693ee8a2314446948c0b8736038c692451188a61444071810d191e0e6c6454c0389de34840e8816d0326319404380071896532c67b4903809e46641ae84530a260744288451397ce0e8c69445118326002c08140058a9a150c2a785130a2214ec0168003000a00cc01e890303a2064c3f187f51806361c6438db30466358414f821498070d745ef87911b92528c6014bdf97be0e8c6474bfd82aa1fbc3f5916322f605ac8d18169000600cc01e853b0a22150c2a68549091606d448181d10325240e6908c7b1a6a1184a1f448b97fa370a244c68703e6271c2d081c9037e30ac244862b09161fbc8b191a3181605a2245c4ed03fa0c240a98c0c8913309c243848909da122c23c8c1f02d2240c3e587ed188a305c184830d06221de46148c23051e0ac41804c1789de13b460b8637088230ca615c1d703ba304ca668c06983f13b42a1854d186e310462287010e921dc2605c54d1882150c61b854f185e00cc01e8bdb19a2302a60bc4ef182e07f2481c1690f9e1f4c40691a510ce240c6224c1783ba305a481cc1f184e13b44818c41047e1a1461d87350d461b9c3bc830906424fac6154c3b89da1dc41498776920713b43a487710dce1c0428a8c368d0f271c2d08487091213b424584791aae1a1c64987c90fa6462c44d8903035e06b461d8c290a9231546098cc3187a16f46228325060a09a412f823d047e31fc3bb86b90ef131fe61d862b0ce217b461983cd0f2230ba62ac1ad09de470c603805f138630f464d8625186e07fc8c991b89387017c0f78c4a9207271c3438c930f9245ec6ab84ef120634744e18da102da306e0658c60938713bc312865b1b4d240e4e38c930f9245ec277890303fe0c8c19280cb243634e40b68c749207240c1824687938e16842778c1b0d0e07046888c7f0f92462c8bd89c31aa605b462a8093019e01b402b8ce703c6312a4e1c4ef2276339c3f089c28d0f355c60d89c7036a1a1a344c06700551a1e6a8854902d21f243cb8d450d120c241828303048e1a1a344cd510a9205a43e7880d1a8a34f414b86889a7b0b246a146898606328c1938d5a8d0f0a5c1588d3d0422) (ReplayFast.packedGroup 6 0xbdc1299265041a03f416282c12506050c1938c8aaa2b1b3c874941f10d647aca8782f9150d54363c7950d09c643a443591eb0d9e230ca8782f915314e8607e81172741118e2568462aa2702ec0a54ae595ca2d045ef8b0c95cb138c461941f15c9544608686c525a5543e91b8754aa1b476c5a0550b823e542692991dcaa0f0be405d942d0992052a9b5d49326d552469bc949106b5205609482c7102954163a79503a94208fa649c1f70d9e18441728c92aa03184ca27436386c60c5aa7fc01100260312a7ec6970d3a4bbc54a54fb896210d48e050859f0a140c8424a6d81760b8c536814c913f3dd4281906690bf217c44f54f9877602f40a3933107d553de34b869d25de2822454c8a90de953b6a76904aa9eb537c7aa54b5a96a3dcaa75d14f23d653aa8fac28905ce236c97288e111ca494470c91f50f5d2fd61738bf509924752a79d04f1eca140c81f54f18d2e1a749778ae0a9df04a416c8e50a9db3d84281903aa9c353847c6537d89764df246dc6cf05ce0c6472888130992236aa75c2e729d34c3ca73c4c9029117962f285df10bd53967ab94e3a056140c81254e1a146140c84a54dfa036140c81054dd85b2467488687aea9b703a43d1914f23d6052c264930ea9b312ac6dd54d189520a2437a54cd87ae40ca959c4a9256552d682f850320c909de13b873ea92b41847ff829f20a5524e058949182120512a35c12d015e0502a34c343089a124a839c12d012e0502745d07320fe0f5c745545d8a4214a42da544982c6057c13d542589ba0502841cf1b2122115c8534f17a1063c5c22b9072a80f0ed41d793ff8aaa46629f8c063008602029f5c12b02c6089c29b912098b7316c62c8492a7bf1124273882e8a3b1a7c34c82150fee14728cdc4230b2a466a9c6c6cf0c1e4a063ac9281289d4e2e094938c99f7126c67d5375848a08f434782269ad346f441c869d19e603f46b45351825e4ce6086813ea61312c421a8506a48313ac1a49240a60b11ec28352ef89564b860869228a5af139ca1552d58d9e51aa958c49f2611466e24c919a8de7126437946f7893e1bda40ac2e3102934262e78d0894fb0be453e45a185f216828c3c553230d460e36c9182a543138496a523b8a8605a25e4c4a91791489614993dea437125c977520b89524a821e0c4a926090cfe19f83c086d30cf41b4435f8abe0d7a8e1c71d23cd46562bc94949c9f0a34727416b82aa05aa8c9c4ab08c9451e39182db261d448e396927a900b1c741739202855b0ab44028e1927314336203840506e651a2865c44b2329374e26f83fd813e0ff26e7c245047a1a3c3644dc980f64fc26e2c3411b7704342324db9877652d26d9c2c7289136be912830b061a3d526d0c767290d36563b08d878d721d426c1c4a3093a269a6b4c4eb0e7e13141ef80a70289358625592229aaf1ccc26f4cfb8d3a33ea6a9c10d0d8a4dc26a8d0cb207218c48664d458c42102269ec74b1a73137409f4d3589ba1d32698c60f0c2e24aa694d493135d0ad615a84de9a4b068c0e04d21868a113468ec12f0e5a137a4cac2f126e926062058d0d132a103c2108980932b265420a897e9a2317ec3a84d0d86820d0c9ff44af895e1192684c1af0c0134163cc82c49a0725bc1a48972911f025c4474cff851251ca67dc4e926a2117267bc42b25c1118621b912286bf11841af4a5d817a02ec52e4cf389424b5a675d1bb0299339e05e814c99c71f1c473875699b3013c668c55b2331330e50f8a190d3a2882660c4ef09da110265ec65b0c4924c649889330a7131be061861718dd32ee3cc82c29967058c0b082c48f33025c3cc4ca58bb614e264dc157228d17c634285f09933085c14a4c93863248cc3ac4c8fa4760c62645c0972849321e04b80b2834f05840d38533005531fe026949098f700140d04c778aae31b6026838284bf097c1824c698b860642632c57f03093186342821498bf0c1416047198e321f4a62ac55718a3011c1c14c4d842e0c12624c5290c0131162bf865f02fd31061d48080987b202c3fa821098770bdc1738c3785e22b6a619d1d721c930be2e0819298571f4c44d85ea98530ae41674c278c1e2b1260dc06700f9304e2e181e3280d303e0368182981b02f45514c0b8b7a17b253ec2e705ee29f2603c3e521fd300e11e81b102852ffe033928e97fb019c0c34bf980ce060a3f6c067011f15fc0c340058fda00142778be70196023a5f3c0bb29a12f8e308860f13c11cf64f38617147d023e04783271891001626784d117c60b0410b8cdf1b060a5c3f68309000a029c164880b22c646ac39e8cd897c7333c2778be3199e470c05d8c6097c7534460d4bdf8db24ce25eec7010d912e968e789c2938f46d48d548a589ca4ec23f6c8a50fd9240e30889e0914b13b40a947ed800a13443f0c0a702811cf611781428d0f060413d466b89c24ec22d0c2f11519144602d8c4a891714840d4448980ce02462c28186800b1a1c002809109de035c45280cb18de189432c8c7483b7016c0be4179870e1662048c0050d0e07cc4e385a1012207040df8179238613bc0ed913b091231440e58c4c8913073c0ea8ce283b734c40e78c6e82f305e46988d9517fe470c63787e11a0a010c27784ed03b637142a181690f921f2c8bd87ed23660a5c14f829b1ad236841348301061207f4315863f0882))))) (q (q (q (ReplayFast.packedGroup 6 0x53da52cc6d30de2296445e4591861218ac02e876f02a24a0c9a5840f01060a3470788c90b21103e19c81ff03410da6207947e80bb0da414384a900ba420e07e882985ee4992210c28711d10da602e8369105109de13b86f086d343a443591eb0842420c9aa86cf06d14d5609790e910d647ac17d82170f1e0b0438d86cf0eaa43c617c89eaa10743a4436859f0942138c07e87b5021a1b3c4ea82f913c52cee0cc82c290532b9402e8b3b025e12a407e810d105243c45888b0921061cb4273869704661174160884f150a0b4c8a793baa1e304bc10b878f05f60b0438d86cf23c22b4a414c05d15ca043459d829701fa1b3c38e90f10ae71c7436784eb0952112434e87b519f6213c2cf88530bd217848f587fb117e234c97287530ae61bbc41482f90592202c403888910ca16641b28618a1e347845634b3ba1e212a407e810d23b62d1459d86cf0eca139c5308a97017647840a6871b0f7e1d2c2cf935494c30bc417c8a9680bb298402e8ae5258a4d9c958883d21f21a5c8418a50a6cf0a1c36982f724d21c74470919124ae1a5c34e8253041a090c522933da2e65432969c5590d914b165ef8a0aa5631f049d94cbb850e1b4c41e925721f2094c34b820d04812b8e277836b2195298602e8ae519762b8c5305271a3b6282a571d1db2a3a282a530cb110d9e271457187650e5a1d342fd8a609977017465d90f191921b3c38e91e1152d32ee02e951d0d9e300e38e91e115092a4e41c83da80bb4d9c02e4a59a3d649a24a4c2ed2339203e03d8b968b2301ec56e44bfaa2e237c972400f816e003a14ec1ff06650176572805d053a12fc874886f107a128414692d30d2e1b3c377951d10d647aca8893d905f2138c9d88847229e21b421486cf237a280c50892c50b221c74414873f0ea60b242f0861910d2203a451c5f30a7112fe36784a109c610a427a886b23d60da6a8782f913ad0a7602e91730f760d1c14e84a109c613dc43591eb27b20be436784a10d2e138c27b886f107a1bbca8e84e309ee21ac8a793b106ee0da405381430246136c0a380b5017a4c3454941118256044214ec05d0f760d1c8b9869726160ddc25084e309ee21b443791bd107a1b3c9d886ef097e0a7438e873f0a7a300a25fc377025e050c05386cf09420da627184f710d647aca8782f910da20e48a7842921e2446c26384c5097e0ef40a387530ff602e42b483691146186202ec05d12921b3c25084e309ee4ec4435914f0852541a4a4c6cf094254743e28a8280bb0174210c4e3094213dc43591eb2679017602e89492a3a1284271842909ea21ac8f5812f0d9e543c16984210eca1cb40a18cbb0e9910862108afc92931b3c9589270884301ec210405d80ba0a34a8e894908521b3c25084e309ea21ac8f593b114b20b4ca874a5986620cd40ff86711f2e0be452c4949929210a4a8e84e3094213dc435914f0d9e4ec4a83d5071529547614682fb12960a3417d86989293138c25084f710d647ac1468949064607fc34c933d8d9e4ec4a8782f913b1252627184a109ee21ac8f5828d03424cf44a4833305a64f6691b930e9293128427b886b23d60a3419387651296252299ec4e3094213dc1bb869d243654741a58c0390de20f443691bd10d647ac367871d10521bbc3a982c90ad24f624a5c12f042e300c15e49498d9e4ec4a87894785f22a7234cc12f042e0af411e8143012e0134059405d80ba138c941869880bb1b3c21484e3094213dc43591eb00ba50a4a87405d80ba138c34cc8c313d90a764618ae680bb0a7422484e3094213dc4379251107a21b441c886b06ee251c37886f50d2e1a7c34c90831292252c08f8099105a115c08080ff00f215b42cc805d110a4cf41ed494789c6128427b886b229e0ddc4a386972106541c54550838eca48f24a3c29709c6128427b886f107a21b42cf86ef254211641a3834d0696251c1938449094220b42b68599110a221c3cb87cb1012081487282cd1fae420c1189054928f0a040d081ff06661d944ff429d8892138c25084f710da46f41bb869d24360d2c4a3871f0e82545c14e942ca4e30a5c271869d24360d2c2248947894213dc437883d0dde21b48de882d0ada16644438809059220a2210c4a109c6108427a886f24a220d488f92710dda02624a2c945128e00aa9b0c3b326c20ec29b3c4a109c64d9a578c3f308812b965728b732a522deca968af121d221ac8f584e30d9e230ca878b1f05a645e2a96cae516e643a4437925110d6453c250828726d2047c58f80fd2a57054c941552995ca2dcc874886b23d64b9417c8aa8aa4f156ca1f5525884a0d2485f551b80ce0202a8bd1bd0b3e13ac24d869d08b2546c9ef511f88420d2488f84f495cb545c57286cf0e3a47845675523880a10241b58444aa4347ac972551f80f628aaa8bd51715ca128427584f710d621b48f5859f2a3e03f408687b525ca0be4564551d89d6128427b844924361a74a8e551f89d61cd43738771274a4ec45065515aa2a48a29d2c28d05f6085c1998275274a08f2a8ec86d237a21ac27581290e3e2044a8dc3c90e7d545ea8b8ae4aa330a1c08f551789d6128427b886b23d649a44fd5515895a4b4a572cae517a643a443591eb17a61b3ca8782f915ad54362798468991710a4a3f4b0d82ba08f2572d50d15ca1cb409784a90d9e54545868287276a) (ReplayFast.packedGroup 6 0x1b9c0868421228a12fc0868421050203f41468a6294eb173c0d44421861201740a8876f26965084041842103fe032c52fce0f28f63d9a481c07b144d1086184805d02a21dbc08684bf0502108407e8fc9021208ac1468903025e050464382bd05a61a74254926514bd240e34e947324a2476c9588ae0897f0434184805d02a212fc78384a9084203f47848a7512061a7477f8829161529d67848297021a0c2402e8151097e3c1c21080fd1dfe29d2784c4bf061201740a88f1f1e0f1dbc52ec1ff067112fe07e830900ba10840868a5d0952054425f82971e0e1a7477f8b0b14ea20a2783c0fd021a2974184805d02a2108425f82971e123bfe17d9277042e4e9a52ec421061201740a8876f2842142c19c86690cde3c1c52e86ed213e29a639d90da94bb032c52e8efe92070c2402e81511f01108608682390466042434b830900ba054407e890308423c7c14b812f028229a4784ca6314eb0a1c2b98b0a94d30bec93b81ad0579298e367941b27ca2c2a210c30900ba054425f812f0282321c15e82fb0d9e108453144bf8e3a29a409484be92071b9c39a810d04720424481830900ba054407e876f2842142c8e3833908ee07fc3348a75052e393c78382870ae627da783c0cb14ba3b7253ac0cb0f221cd47838a7514ba3be473383d71ddd3c1e346873294eb13b4994488f817a0faa3c6c6cf11d1103e27680a7027246341ef40058f1a00144478151027e103c27585e7024622d414681512506232492694f0916b0a04784484380c601f2207c151028a179c122804d0e6a103c4218241027e135c94188b5036e0cc42768f7d1e0e020c03e80691f5212c413548b5848a179c45a8f7d0dda3c1c62a8fb6916b179c7e0488f916a1e3225fc2f1097e29d2421c1bd0c0500163c68151000a103c2758697027e048c4218281051a223c2f38f098d9e1c7425482769207148429886c8911f0a04254871d0d9e1bc445f951723222c2a421c78d02a21b9c0028735028a416c207826d0d2e3c2495f8c6d1b9e22d429085250a4e14ec2f38843064a3f0a421c151028a4a0c44785e703e6029c1848f1503424dac2f384eb1e0e020c03484b126120eb4205930711ae235442188ab07be19141dd89029e2b41a478a906120e23ffc7e8803f053646d48724c6d8ac206dc6364f079e0e045c7044f0982a21b9c39a813f025a136c26b8145081e09b49418309067222d42f392bf1e1205741188561009a0e0c36481b10a5614c429b867f0d1644847908f4f1f530a1c46489ec9e9f13b4467862104f645c40398493081212c427e914b21a2354431a903a9e433c548309053292a03c453b82149e131cd43738dcf0a42068e0d18ea18382068245ac151081e4a0c78f478d800a103c2758735061201742f3878d1e9e3ea4140832d063e0ca478490e3214e413c85e8603051a3c840de81b31d4222d48084f21a14e3c847f0803d201e0a5c9aa500f93f21b4c96c4fa99e9e0c2402e85e7000a103c275873527663ea4122900f204306e43014fa9866609147d4900f9e12438a7d4c7350dce180c0d9855d0bfe52cc294817f2042543434e86ed22922b1c82381d1201d3d3e3c6830900ba179c00284a9081e1cd4373869704da3d3c140832d06524afc82590db0c6a4b527a7c6e7000a1cd4207826d0d2e1e34184805d0bce13ac9d9907f1e9e0c8c85c8fa92a3a54ba7d4c6e70e6a09b434b95209e9f5434199478d861201742f38005081e541c95a8f091f923c2495a8fc1028a0c841958f09256a1cd43018cd9036a06f43c64f098d3a29123c6cf911f3e3ccc7848fa91eca3d3c01e854f291e1e3295ac7350dce09b49b38fc2a207010c840c1ad190d416e2af8fdf809e4662136c59125a50016002815109561f3491491932506102c34b834704da05140538fdf081e0a344fd8bdf141909b625592292326157c1a3869702a21f3420587351b8a4a0c276844b081e09b40a2813f014e51849a9812309b61374095812d26120e4405986b32102416c7efc5e70e3a3f7a840c331036e06b4312823d0bb6058c8ad8226a0b702cc169905b02921f0465d89faa0b712ac91486b32326157c276844b0c4a09ac11e815d0362233c2ed9103225d3f7e27583e1256a1cfa78fc8c9141909b62af86030b2217fc29a8145027e4dac9ec81bd26a604ac198823d06de089c135c26d04d6124a002c40f061201742f393b32102001478f90a320b60a5c99e8fdf007a4d56164880b22c6468a82dc30900ba179c9d9840f2102001485186e71f860c7c85c905b22e6527c2db90daa0b708b49aa905a800b1cd452c85ff0b96173c2e685292966180c22586e7000a05fc26f933d2a5a0ca409b81beaa5b05149ec952ca67b08dc99e552d9f8e3d9c31a8fbca1034ecc184805d0bce103c27595150d2e1b1ca83908120fe54849d2952d064642e4a97c28705f22a12a96d07f20960a1ca94c1f9150954862f384eb2a1a298485c550d85a641ea840c44b0e6a180c2ff80050b9a172c26f812f14c241eea9088cd260d408681090810c6a41eaa83d3b3061201742f3840f0e6a0ce40a28fc327b306ec301447988f2137a9d9c40f26cf1cd43738770a6ab0a6450552d9895209dc38f8a0a94b315642ad84688b23148c29885fe881f0c24315805d02a21dbc254840f0b22054409f828102464a0c52c86d325b2)) (q (ReplayFast.packedGroup 6 0x494167880b0fea4964369825318c243e292cca6d150947963d590bd051212a40029259025e45e4169815320da479292cc901217946464f281f71499240614491db12011fce10a87f319351b1e08686c6a31b0a245364dcf848a15646e751458d3a1d023d5c7ab217924065368a968f57294448087aaa1874cc4a2750bd800a286a83dc799189b0b1462682c2a0ef136c0a146c78d8e48a23edc2e305be2a123c5c78b0fb51eae14484a90d9e0b9c38e875520da238447288bd0f62386437887af023e1a743d54a6d83ea29b2839c6cf095241b445e87b10de2047c34b80fd14b21d3a836d14f23d653a282ed1d306a13ffe3138fd1025a137a7e7c4dd028512fe28f84be9aaf14dc29983451aad351629683430a660d146a2452f8a4e14bc2d84fa5836e31da6c0c4090cb2100a589c09304ad0b360d7860284af018c0624005800a095c1668b1302a236043ca876709623e946b78fce9f4b18ac0a8879509621d9c37385b71f7a16547c1828713e21e3c8ed8a029b032c4c0a88d8109624c24283840b148602f4878938c9b0318ac37385b72922292c6c08a2e9b4f16548614d818b2a0d247d24b13962605446c087950ece12c40418da72a3e383a6d3c50b0cd21d343968da6962705445898d810f2a1d9c6b784b11f9f020c6d3c6cf138a383c03d8a029b0329540a8876f2696020c5178d7f80f6383a6b8c0831c1d2d26a4c8358962712a40a88b09169249dc9418331067203f4169876f24e62c4a5a4cb0902a22d243b78338961305443b38338859b0b340028b091ade2942584c309161201726b7c12f0e5a35bc196831f275a48f26b7c12f250651bc1158ffe8a53148429485b0859b35bc166907b061201743159271025e1cb46b88da7058636046bf81af065e1d326d3c72d025e0c8c19292831afe48f411982c49b031cb409782c31afe0cbc6d38da5265935fe941946f009642026b8c78f2a5d35be166907b061201743158b09025e1cb46b88d6f06460c94a378d811afe1d340dd932c9adf1cb409782c320de0cbc839946f035a35ba6b8c78f1f4d2c263678a6123b62c2454b4d6f825e35bc6b89076859b0c2402e918d0d9e0b341438a851f4e2c2605d861125f50b3683d90bd231a4514097800504ae0c2402e84a905992bc69da82f704a50b363678fa7059a0c9c91e869713a31bc445e914f23d62742166c6cf0e5a0a5c315830906660b0c1608d6f20ba08345788b090e921e64a50906d1d0e3f3c166869f0072523a8c6d07b0f1e42f2817c62b017607e430882f9205d451685e830900ba0cc493b928328de0b4c07e80a7228a0a1c542842b229302ec0fc94daa28b0cc416984a924ca54a47aa50bda17a0c2402e862b0d9e27142159145064e2a5c05d81f90c223b5c820945120994516184805d085618ac5308a97017607e4308902f9d9e40b4a28902ea2470ea42db50bd8612017431591db152e02ec0fc861108563aa47b194511eb92c265638b0924b2460a83fc12b044d41c60fc8ad2a0d7525c11f44218126031212bc4210d2e4bbc12b440f8a42148c399425788421a5c207906b2226103c002830900ba108434b84a9021a54748b98b1104ae2e72835c40f025e108434b90bc881f41fc2108697081e0ca4834440fa0fe108434b840f20d61d441969068a0d70014184805d20fe10845a2906b065a0c7c9fd8ad2881f001483f84210d2e41c4196840f0e96137485ec10d14b311a48b98a59270541fe83d8d5308421a5c086907d88d245cc0a28a5926a541ee0028a50a0ef0afc1615071884241ae34b9069821a5452210c005084205449a890688307060c0c280710b1141a625581510f2a1b3c4e28a10a0a712ac91492df232540760c3807104f140660868144a0230e7446e835ca01f04e426f4b49a3b62d22210c10d08413ffe39682c505821e64190874c9fc318c483b4fd1814606a2585c15d02c206fa210c00516164a0ca8e8fd108420cb48914fd1a52e2c427d3c2f905ee2a121eec3dd09720f82585cb0b050200147d38fd10d8a354c19687509fa32d1425486cf0e460bc49614fa7800a2c2c184805d0c561b9c52c840f0d8a4c2c234949f0b6e4d4c86f832d02893e06a0b90f89e43233c13c4b0b800a10842074af18c5641a46b8901909be18f4318906715e241aa45ac595219d10863629514881f476c5a24005800a22d45858f21081e0a0434e80fd051a50a47c0440f82a23e9c34e86970842103c77f92cb050e27da207c1511f4e04bc0a082970d3a1a5c210862b0e6a0c2430193d9037a49dc19882d3047e0acc20786ed050e2a0c2158cd383f24a2a207c5e709d61c7497288df107246f43a182c91016458c39c8cd30856103a7d3cfa705e20be4a7e4fa7a5ca239470c939929ed3e06972942711c13d3e784855b09be1cc42ff4cfb87364a8a45ac00516163c8427584210bce22d467d81510842179c7e084eb084218ac2f3815101fa1cd47a7812f02824f647c04f4f8bce13ac83d82f11e9d33ee0a884210c561cd4373879104da4afc11d85e701fa3e9c7978fb70b2a2b8438e8cfa9f53126c3da4f81aa1a0cc27a7c7f120f60be454a4f219616001421080fd0bce1c7467d8a449e3f407483e863720e93c5605d81f901d13c262ad85cd0bfd2c2e086800495c301042a7939706a1298e2e785fe897f14a42ff44218e6a) (q (ReplayFast.packedGroup 6 0x48e487b48c790d21f4a18dc31b118d30de17b8c369aeb0d246ba4859a3fe21626bac49b09ce116262ccd751a7e036c62c4da79d06388c0688ed687d702f41dd83ea9a2306c46434cd383ea2792630c79124792bc62ad835895df13ac90347ab825e050a002c00503a61eaa532c6cf26b525a63b184392649259e25884350a0924d60e081bf0bba4a721f5c14d26620faa474d1350de1234e16188bf8bb20f1a454c1f501d1215e8f5885585ce4b92429c4eb02521c7c92b43eb88260faa428c42507764e3a422c12f2595096e12d8492906f12ac91447af89620dac21a83ae8f4b12f428eca930f49074e0e982891a2214741bb81d30512299414b86cf05ce236c8fa89d125aa53ac16788bd0f62202ca6887af111214fc06b8599029a15a49e34833868646fa28ec1d305123444532851d0e5a074c144812f05ce236c4e894eb20e61a5c3d8883b247a1d3c3d78cff0ec6177403d80e301ba0f7422b8b928f1b109407647858ec651322d3c7db256114760e9828914da47d4a7587b10f5e01ec55a4367907246f49a2427781fa4db20e9c36714ca14740e982770b4e10ac2ef878505020a1c31589ef0e5a1b3c09784a9042e45e416282d32a0a41b434b86c3117a1bbc2c692b48b4f18ac25886e70ee6141420584350bbe1e122b9c7a301d509de993857283a714741b38a65025e12a42d386cf04ee10ac2ef81d30f0b18ac55186250196184405d86f59dfa1bce77885031d75074e21584b1025e12a41b58435227e074c41f86972226177495192b50b1a4acc37988a884ef1b3c31584b10dce1dcc282840b086a177c5b2827716d51bce03b80dd075e0d1c1ee41d3895223a437880fd118a050c0e9812100ee501c02783ae8bbf10ac96145a78a3a18ac1b384b114ca04bc25486e726164bbca6c810d0ee61a5c1a381430a0a029c20584350d9e1bc445f883907ba179c9618b6a8a3b0d9c28e857394421b3c38e91e113b514769468a1c871f06640e2427789ce179c34e93590de209dc07e88bf028620e4053937c86cf299409792cb06ce10ac2b9851d050e169c1c780a7028603f43c28a12871f0a1c215838f0f1a2ba21c7c4e7095216541a48785022e0e3c10c88330d2e20e488985dd07b9169e5a88aef0b2a45e41698cd3154914762b9842b0952147407e92d90b4e51cc3d892511089169e273859528561bcc2cf8473117e169a28ec42b025e0a5c2548143014e4b6442b896912ce1b3c3c68ae905ee4ac457893b524ca41b441e80f104aa20ec87c86f50ade115c28e85df07b91e368bc82d322922a7a3a0c0bb03f21e8c07445738ae603f43c687410fe22d5a3a0c07b233515ce373862b0ee604bc0a193790f1a284c31586e70b6e369a1f0c72d025e085c682436794ca04bc96584a907c20a1c1b3857301fa1d043c28b5315d21d8c8bc923d05a61a5c836884f28711e1627384a90f091d062548b5115de01ec8bc811d05a641b43d845738e5a04bc0a18a1d0ec61d342fd8573022e325c63045738e5a1d8c3a685fb26223014630436786ce48345ab436794ca04bc96583e105020a1c2b980fd0286029c3c680ff02022884367834909ce112414b84a90d3a1c7422c884f10aa167c429906d0ff6210445f88d305a60cf41b386ef0e820dec0d082c907b6252c40583bf126a1e0a2b9c297095215cc3c684e70f0b50ac42c878524cd1e3698a8b7087c3299409792cb095220dc3c680fd0286029c42883e116a61d8c367923d0d2e1bc445e883d108b41b495882d322f22ba21f0c4e709520d2488a869722261774212807b07c2211409051158952116442c878524f92146254885116d91e3641b8a65025e4b2c3c684e7222a2d4c920911ca22b139c254911528551e365b6878d24831d8c9b7483794ca04bc9658297095220dc07e857328e61ecc2cf930725ba4c5241bc12f259612a40a180a7106e2d5c5b883490d9e109403d84e702424acc3d887b30f6e164c83688390f4e0be41f083db01da0ef48c44837a62a20dc906c6cf0e3a478454f48378d3a13ac2548349248211642398855106e109490653158d9e1c748f08aa4a59704349655307a5ae2dc22b9cb570ae62d42630c12f09da318462652d98f722d42428cb510ec601ec367923d02421a5c42847b98b2a01ec3dc52cb82862ce6255946120a5299659c92cb23b62994939c2891a2307ec46d4a6585122994946927294cb0b9c4e8906d0d2e1ec43d7807b165229943b18d10a5ab1b3c5fa52cba3b62802961c0bd0c1e513c426884b0f8e238c0a384c926294ad621a836b09624f3ca7d52a38ab615441d6513f895220f492886f50242163403b94fa90af10ac1a48856a23707ec52a4b39a54644fc14484a923b61b3c17388db20da274445e87b110761a5c37a87af28e64bbc2c68077167e139c22b80dd00f6038c88d8b2d29f62ce2951d1f5227d4a5e40b831893a30a2425486cf05ce2742945c0af119d21163c28844a4e729b454c513fa27e476c5915259a2a203a289fc71d0d9e476c89f5257877602f420994f9028e11bc8f2c82f0f7d44fe8f08a8ca17b17ec8894c61a27e0afa480c6d3050a1bc23f9c3bb27bd1f6e144883d24a2495c90590f919fe1ebc12982550d0a03c43f947aba3ca1eac39a90bd051200143ed8901052e54ac07e94730f6249443c2914f0ff2205c4638149062a) (ReplayFast.packedGroup 6 0x27129abc129229e4d5aa15c0bd01762b0aa14d0b3216218b485753db8b0a0aaa447c0bd083a4f6c27d84bd097211ac0a59331111d506e04e9160a81712f427c4613817a184c1f653dd83f64e1a9edc41d09f23c5c43553c1a74221aa9dbd14f23d6539c3ab53a585021c529d0d14f27a9494e929811ca6cb1c743a14e659cca037476852f785f24bda9aad25d16294c5603d8a2ca5ef1c74965d2cb296d4bc6251828328154b2e47280c325ed491e3d89251229e21bc9234bcf89ca13845e7524985f2184491b92490ead4b0e9108e19248d48c62a5803525a1481e2519314a39703f405387aaa26b0be4a5b50698042009c1a1902f818a100a78bd14f19cd393e25192cc9adf1dac1498332917b128445e4bada46e1284367906d22692c362c086e4915302ec4544ad788ae40ca4a3c949123d16a62d48946957303447224a9588fe09fa543c4e325e225224a5c2f925c9251e2d1853891e71a5c78b4873889a4f7242bc4331e29209e14494ee8c474f6c11e45838b06188a3e2c16316191ed621984fa8f5b003c93a44598f5a209a1bcc4e108b1017625092cd10ae21aa007c6cf09e20c24007862b00ba12848ed87c50942003c27883090c560174367941f06f21e3c3da4379a3b61b3c27883090c56017425083790f8b1f14548437989e20c24315805d0d9e12843e2887309e20c2402e8ab906f22afa439c87305f60a34086869992961a62439d41f0d9e12843dac7c515010de625092cd10de20f4436859f10d61a741bc86ee801f003c25087b50d9e507c3e28a868f6b13c400784a10dce21cc39a84e5259a1dc4435886d23d6167c464935515324e9407e87b5021a2b22439c00f101e1b3c25087c523b61e3c54c480f8d9e12843e28ad68fab10bc03d91ca8bbf02f49b241f183f202ec17c861103e1163e25092c3085a21bc9038388801f23cc09784a1101e003c27292cd10d621b443791eb237a20f44a3810d10e61b9c27887350ee21a5c52c9173088a10cc54a400f901e003c2c786970d8a43b4437883d21f22eb22c7c00f021a23cc09786e709e241a452c9173065a444c22294b10b6e22d4517400f901e12846b7843321da21ac436886f10ee167c41e88350f5243e43ea86cf0f8a1bc4377858f0d9e453c5408a83122e24642ef94390892040407f93a1001e1fea5d6c4a10d9e2eb26b7c80f11e604bc2508697086643b4435886d10de21c48a7883924a222ac727872d1ade48f488983270bba0b0ca50824501fa047c08e82870dda19240fc80d701ba051c25e84c707be2a02727c4a10d9e507c5d6c7c515152a5684c873b21a5251e25092cd10de20f443691bd10d647ac272887309424b3443591eb0d3a50a4972480f91e604bc25086e709e20bec3c782171c9e0a343b882c1057a09d491893a506661cbc43a80fd021a08fc34b86c90abe154c40784e527824b32407c4f1175a21bc928811d00ee0ecca5892a1101d23ce25088f3259a21ac8a78a95128d3c5e1a392ca952b128447992cd10de20f443691bd10d647ac2728a9528361a5c4394a9589424b34435886f107a21b48de91eb229e13949db8a9491e743b4435914f11e6251ea0f944e91e743b4435894711e61b14a0d48f39e2e43b4435886d0b3e47ac8a7843309422a5422484e12542116408080ff067623ca78bc28d21da21c4455886f24a221ac8f5914f0866128434b941b152a40bc0f9832f0ea21d2c2ee84dd0c921bb408f80fd0286336478b502fa1da21ac8a791eb0d2e506c54a84e1285610cc278902f1bc34ec44ec48f3894243b44378835086620f43ea88770f5221ac8a786cf27621fec6f086ef11e628149d0858f0bbe003e05c800e928f453c9cc894720d9513e9cc89eca8570b4c8364a95a6aa4e6454a437989ca128422487b524361fec01f85410ada0de42cc834f1046221aa13c8090fad4d8e05e936282230414088541b851a41a23eac07b0fa9505e05d8dc8a80313bca56924b8a720edc92553fb8f86453c425886b29014f9e08687aaa4f71b14086927b0ea2137452c53e5850e27ca5d6c4fb084e43cc5d653cf86e2124a9d9d4350b614eb60978cb2a74f4acc7c1538f8a9205a21afc05306bd4b0e21684faa5674acc7b348bd917a4b0c462538da43a047c25e9508912f0b3c4068896a70b21a43ee538388ca4b7c914537d800a28d29b9d38510354b0e8f5922125854dbe3628836861f0c2c1878f56a6db043c8b9536b9b5e3e129b3c16302c20af283ed4992331354e08686c520fa354a9adc55b0ab2488a309c84d0f8e051a20bc41706ca030c309535985f22a7a9aac6cf05f2543a9a2c2e924694d0e470883d0ddd44ce97291331f5129be26d81408c270bb430993e680df01bc537532d8d66086a91ac4e524694c56272950aa60f476c58c52d980c600aa96ac49b28014b2e2759342a58750f498751f58512476c8fa84a929d628443d8925f023d4ace1888f92a53b48ec8e791b8915f218c4575265809a344292cd15101d5270614489c0a48349640a549c185b212848ce94dd29de453c43589c0a4730b1c7c9520d83ea03aa903c0fd284d47fe2c48186a37f06641624995825226528cdc54f21c9025604a83c6a29310349b9513f89420b9c36794eb246e44d643592390415447625092cc9f5313a47d45115946e165451150f7885e5292839d14f2442)))) (q (q (ReplayFast.packedGroup 6 0x1de2af3c53f070a46baaf2c1ab18a1578e0698ee4abc335c44ee4dd981a637626fdcdf71bf60a7c6ff413da6f256dc09e55df80f62772a41c723261e47b4a41530385a64c0aaeed2cd08da4b8a0b9d29b02e5576e0ab85751105576630783e8a293238c4259148abaf494493345a78da60b7c5ef85a6a4ff0c6493f927ca52f01ec2538283252e0482ae5c3771ae156263de82832b951ac63589588abab0d2481b55d38a0640b2ae8d5391f8d324e1448c92ab9f03f467f51e3ab32478aae6c4f10009572e3d8927ca76b4ed412a55c9825e313290ac2e10f7a0a0c90a55c3883e570aae3c6bf106d571625991c687db0fb467355c3817a0b9c1f6814ca21311cc8844eff851a3bfaa3ad475105a130c9ce5267894e499aae0c4a7269d56e61b2956ca69b02f420c8365269a49f20a7c0bb2b72053a9a3c4a700f64d1a23ac44908e956fe1d48444ab7b4dfc04f8256ab771b7436d867d275619eaadcd15108dd084e01a8212a8d30084014811528d14876094921cab6f014c1ad55b5886e4dfaad9c5530d9214ae29585b48433139c10c4d05825e34143d555b1a962032aad7c4030c51454e2aa93528efb15bc3be4cbf8ad21664442918b03c6326a3bec599197e454a02cc159011a01643be55ad90ca18628d7c03f235d56ae2768778ab531554ad3c04f06ba45cc8cc40ef8cc603baad2c0492721568e246870eab4308ec0a2559f9f7a1bb47c1559d86ee01faacdc457007e17c607885f0a10b4214844559985ce4eda105c47104150fb63e388e70f86212c05e860f07d955eeabd910724f1565e3df814cab2b4e540b5559388da0482ac8c4ad010551363b2944ca3f30b9c8fc53c3a7421e8c9e152e98c2e4ba2ac7c7230ead0c5e0fa831699cb34fc69d824b19c956366a0873b1aa9562e3678dc8ab131ca410d558780b204728e8c69d23a1561693f811aab0712ac21a9309065a1412ac0c1f3066155fe39d83dcaafb0ddc1a484251ce64de47d1557b817655e617c814a8b6750d42d95489a91213e2abbd51322a222a2a89c2e32a2555d614488daaae7029c07245d38ab217fa1e3c5d3078d4a5e9289296aae34a0c183556f896a4ae2a9cc3f70c494ece2ab93b2a93f058c0af827484271504a4f40078016001c12582130a3314640be48818aea170c0f195388a2f462c8bd91530a2e2202ab6c2e707d555ae3d68004aad315442ff52a5a14a40240f18feea3b34a9427b516b96be00145bc4e6b9cd603446fc50f5a2d602b22c1c5d10b05437e2e883f3078d42762d985b10dbe476284bd09721ea424c3169094a12f425c84e8639214129a653490de967700ac0988b3a843310941a48218aacf186c9bf41db8066076c8e790e4aacb011442154bd8a9252f298dc617017e4c6c3a955638c1e107c38e8cf7114e0fa642391eb07d211cc3a9556189462752aafc1990055557621384f88a1b1dbc28642ad8e4604a417882aca03b1a3c80e52058e3a48129b9c5fb0eba361a981c4a1260522be9b983168d4b22bc352555b8ebe4a4a8f4c6df23d1556603981868fbf12843ef9146939711b44e555578eba4a4aaaac4b32aa71d7c90f47138e961c44389857b25514756367828923a94aae17393b725554e8e35e85510e214dae19d93a29b5f4dac6d7830f1ee522de45b8880aaa30ea40414ca5889a113c26984d51949469e2a591a6aa9f0f341c0834ea0bb152401e905d10f5469e22b91af234e1aa2aa6d54b1f0a0a641538f46aa970a6414f8f48aa9317040ca41898afe06240c58071092541763e8845720b9551e8b290e4974b2e9487253f980364fe2aa2c0d51cd5550e7b38ebf01a639daaa0c01b002601f2a9fc62f1815116634586910485040e22c8102aa7b153401e90e4aa771f743f3953982f6001c0c955378506047aa9ac4b10a0949f6253927c9ae301ec6b855338ede5082a98c86b23d64efaa97c06327dd54b622983492922380aa95c1090162050a22cc45906a554a6a849521a6c21112a8ece3d070a4242a86c027003202caa85c025002e02caa84c4b509661112a83c6350c7643820bfc4bf02fd54160e0874f22261cac0d45501a1d25226a4480e8a9fb53f48238633208153f631b8635219d53de29e856f070e18e42cc54f18f964392a75c09d035153a60978d0528dd539ea6d94dda3da451aa6dc4a109f5534634e89d0a96712cc28254b1880210141b980c4a94b017c0ea817a84ab1b6412a532b8e5a1d326e4c2e527ed11be2188dc887cf11bc1f3882e87db0fbc1f684732655502ea05875511c223944168e190986053aa05c4c9098203340a747db90d647ac8a38877103a1fe443782890d9e0b8412a87590632075c3ed44b9883a184c435940b097111ae235814ca94305448e3402f805e14f41eb949f870a0d3aa4bc297060d188e3118240853b1d9414e501d84ea14ac370901ca6c70b9c9b153fba6ae21aa9b1d14f0299184e423914f26c511ae3e193fb109611ac1f744b989f212e43094f1789ca13e2447cf1710d6223aa4ac01f004a03128ddd1bb233952062089500a7d704bc9f543fd89b60ff21bcc49706f14b5e24c92d68b430b9c2d051878ca6461a7e8c5d91fa14ab614392ac871312941c4480589ca2012a3ac41928e9086624c8218919705644654db389d636caa3dc5a50e1d51ce239875aa89f3f3c3a5543988da) (q (ReplayFast.packedGroup 6 0x105430f820b0a6e1b9c29286c9001e3bfc34e941f1275187e30f86c5019d187e06784f1000a033c373820b0a6e14b420a8525223e1b240a88eff0dca13b4a3484b1092a4a0c07e88fd12fe184e20c934e88d7033c2358613000a25ba309c46b019e1b1410588730e36033c20a911f11fa184c8c689328c270b9ca6892cb124d11ae06786e7082a13c447e802700421eb406380bd0eea3afa20dc72d0f09105620b820b8416184c20a88fd0c3e1d9c3b2895b12ba106c235461f841623f44b292f71239184e105894f019e23f4309895b111e0b8c48e461389e2184a20ac20b082a033c309c00512ad105606787ad082911d625894a0882b23f4013802129f10fb68c982391ac10b7e4d08939245e265a067c0cf08ea105447e8533004e14b401082df07da1da44bc861f0c1e031c05e841f0de50fb616f8475082a12cc282840b0c2623f406780bd0042009c0638475082a0d041f688fb12d6340c7774613819e105423a88fd0682009c010919301fa031c05e83ed11f657044b543ed91fa14cc29689790c3e183c77e42df882a1db423a40cf882a11d427680cf041623f416f83ed0c2618a469089ba8c5323ecaf689a12b72264a309c4b32aa625921f6c71d05ce23f405e92cb029a1f1c47392e308e60fac49242dfab8623f2067c41508ea23f400c8029004e008406782df2b86251217ac41f07d90b7e49c88fb2b7224da067c2df08ea13b410588fd019e247469089332386239470c8ce6819f23f40618309004214b401380cf11fa14cc314830505e911d64aa861308ea25d4105895b108e1c7447e899105a60bec494894301861b6497c875a9323184c4aa88fd0a66009c2968021018e02f4494862905f23ba24aac61311fa185c49448478c2611d44ba84150c2626d43b0820b2526256a23ac6130416256c47e8533004e14b40108475136a211c690447585ce1c7423a48479252033c3148c6e88d711ac48e4613882a23f44c88613083a14cc29b852d0a4a211c2358930908f02f420e871d111e3c5c989846b05ce21ac423895510a2247c48d94051245255620e846b1249184e4c88021004e031c278820b11fa0d041a18955087a12d42d683b300ee02f4309491190ee1ea407346138eba0d04a5786130eba31d46904613883a25649e6886b10ee184c3d4860901d607ccaa5891092ab0d04a57841d1a1a02f47768c671a42255c4ac834912a9264627884410042009c06388fd0a6614b430f80bd083a34c47784963896a0eca16ec1f505ba485a235c0c30c2e0be423544b9818655e220bcc7b1a41105620a841702a223f429980270a5a008449780c90c5202fca254417882a13b410589631a4214dc292911f0d9226f447e8533004e14b4010897b125e032431480bf0c2e07d47718efd1df63b543b9873b0cce3bda17ac61705ea3ba220ac8fd136612e430b892e8417082c532899f1372537420a88fd1b0626cc0a887672832264420b892e9b07082c532899f137223f420d82f107d9267e532820b11fa360c4d984a32732453c4358369133d537653294dc9b071054532820b11fa1dbc4458d83132157de34e89a6aa9717ec33a54f9818e02f475f4db9817a3af220ac41529f236e447e49ab83f60c6220ac20b29f2552c4d988fd082a51cc4d590f310d647ac39182db296e24baaa5d4f904161054a6e928d11fa570c4dc54dd8416537447e46c5800a2662234c10d06821b142344db9a28e239470c8994882b53e46dc8414a9bb267c42989bc9b73082c47e8d8305124d326c1c365133e10346c14415882a082c4c884f1000a25fa20ad4f9041623f420a8991130e12848a388e524420da44bf4415aa96105447e94f9041636e249dc3412bee24ea6dcc49f06d221ac4238db929ba02fc49754dd893e53741b4441591fa552c20a94f90416539c4cf55f7821a11a2aa5c999041600144d954f9841625ec532ca6511f951ce2568dc4882f04a420b511f895637126c1c12929f1082e47e820b083a251e25193fb09f5243e24b911e841723f44a3820b2bee1c8ca3989988417251c6c1820a87cf3e14aa58f6a8417251c105897511fa00640138021018e02f44ca83e70f8e250c47395f907de26bca02807f121e261a1f7c0bd0e460fba6c1c4e908ce269a23ad2cb12510f9e36c82f102521c8c9cc87bf0f8e239c3ad83e708ce360c23a89a6abf30bc43b593b1122a26ba6abcf931ea20a7c7b843ef883e0fba4a3c20b11fa355c4a3876d068252bc4b984e702521c8c92b54738252139c92b49478eda25f409483bb28e61efc4a354738e3e0d049ef94d912e5355e105876d12dd243e03d8dee87df1f1c47387c31096183c178947307dd23ee21d8d0c841723f448782db0e3e082c09492cb246a24a2105c44d121e1cd414b84ed11fa355c091871f11f60eec27582db2256082c41754158d9627124c0d4151f79243e47e82d9235a1f1c473890f122b1c8c3078756921f46b48a7886b08ce243c6c1891521e613ec4c089a8922b26d44d793731229243e25984ed235a1f1c47387232bf251a4aa9890eabef0d04afb55f98d960b6c3aa55f7936a52bc4d3487389da04bc43955f580f60d2472455f391ca38649ea55f18c624d92af7c73b07b157b62768d20a3a312848e855eb8e9217fa267c4d5099e124a8b2c5bd0a9217ac8b294c6914717e445155e98dbe) (ReplayFast.packedGroup 6 0x348c69584d7028241a4873c1bf034141a619186690411143e3e988670012143c60a90691ffe113c22594a91a4e15bc8738d23225a0ddc2cc859b0c721b9c3768d371a5634cc3a492d2a25b112c1ad50e788960e741ad5069801201247ffcbe50a33034406e8c4f193a0094687450f8fa6219c2258fff1a46146469394a917ca045c2874fff809e112c67d8d2720b60d6c2b78d3306ee1bb42cd451988963364695804f0ade18e42cc859706ee1bb49bb8d328a1f016c63c424d849a112c28c4009889600243eb87cb0a1e14662a785491a3e34ac66c91ab1829143e00487d70f960936872803d007231e40bacc1500b704ec64e40099a36093422580090f2e1f2402d91b902fa349c28790e5008200cc68f94a917c9016e225800100b6439445c8be50a9e349ca548d1e8013345c68d824d09060a04242817504fa135c26a844f08a20b0c1138d130532083c10880090a313c1e1978d369dfb010c226845101264b6277dc43f2296348a74cc2810f8936a6642811717e135d663e811717d111e623b84789adf15d44e18b5ba70a1862494c56900660e1ca2f48e9870e52fa42cc171047d0096065802510b253fc1918153108653ea075c4d3225903961eb8da8804b0c8c18280e51a620c8c0658b5b1ade140c2808efb1252199c32d80eb09b20adca5694b1004a024c1db8e99040103ae072812f1252196c10b8d3129fe032c277832303e60b4c05a8d7519663134200809d277206ac26988cf09261b2c131823f0d2e23a40a687c30f4e28b40758a3891d312a477e828911d13bf6ab58a149df70394191876904113bde28f85210c413bb61e88dac9dd3024c8b04ed5885e10cc5c14e9982e2071a6dcc44b09bd039606580e50646082421c815296b70c8c181449989324a12498d36310d5039619181f305a602d44988153296614142588b5b16aa01ec0a687c10f8649443d3926701ca03f405387ab06052d6e1918303060a2d6c191830302a61414258893103e602d46dc8aad16ae01ec9ea87c10f8649443d39267239603926dcc2d3016a4be49724b5b842e2d6a6c1c3c504ad2e062158433170124c619180cb06060c1449881530a0a11ec23e847f042e09ec8b0809f29a61002690cd211d2e42fc1e890c49aeb13bc24083fb09bd348669090d3079e3a72690c3cd07ae3a62498c3231262054a5cac09d01892d6e097872d26564684162493186460824191850508f611dc181812f0502216406584ef03e60b4c49886091ba61c6c5ad49318ce610048d0893096b70c64919875690b3032c19189290cc619bc33686571a42244c2c684ef03e60b4c6b7932512ce52cc18183050a0a04bc23b847b08fa11fc24a840109b20f1410b8c4d04f60afc0d68281028603f442c8b9516de55ac5ad4b95a26e49fc5ca48599aea360c89b885914da2aca42cc85925ad03ae212807b01d5360e50f9133144135d66ba8b6122662d8a6bad13724fe2e126b7c32302a53486995830294e70074873493189b23132497c5030889079631082ab03c924a61918208924b006c0128027012645ba0edc57503b5248e1bb9390923f0ad464f491d82ee29cc43f48c38b86078c461491b8dbe0c12461c51114e6064a15ac2b7056915ce0fa93a1017615ca377c91b125e1bbc494800f12ba251449284e3086e248c27783450a6614dc1a180270a5a149401080c508124864304886b23d6230c98b891d1a4224c248dc6ef1252003c4ae8945124a138c21b8923093e102c1a28343004e0084a3f886b1aea247c06287bd2762102448d891d0cba0bec6b74d758dde24a44ae800f128a10dc491849f08162494a3f886b001e0d141a180270042566406294aa92d31394250943b262d1bbe4ae86ef1267003c493c43925e91bbe007895d08720d0437789690ec64a3449289272a4a248a377c00f12ba24bc3678343068a10e420086090a4a24cc98b88df11c2167c41e8d83124e1a7424d86ef124a16346ba92b51245360e007895d125e0d0c1a2843908021824499931711c249441a0932523261dbc07e8cff123d35d634e8d749a8b1654703495d92ba34c60138021018924ae495897903f2247a495c1fb03ea24aa2ebc5d721c9343604983f72995339e29e8569113a4c742cc4c7f8cba5142637c03f234d1f5625387d491fb010447e4c6789525462617c09d04ad29960a88f06937b152cacd4613894e184a4dcc5472a9d267e9859510921f138c48743538a9e0d4a4cbc3c32acd26462a591ae928b0d144a249658e6a47d24aecd45001d0ff626983fc92b706f463f48bf814622fa4abd49f22b510b62ea8ffe871310b41c445df883e177a4aac4a324a92536251938c919717044654945a0d2003a49dc4a3023d24e6086933c86a701041a949378852540247ec54f28a605aa47dc425086217b2439c04f19b251949c84847839e0234617475b80064392379d393209d18a67d783d71f45187e2a494c688d7527423586310c6a3eda235cf610c5a3d7a20acfc71f6a18bc7e143698a464af20c8c1d10b860a7c0c842df85ca4812105c2f92595033eafb89b4801f11ac10580cf0c3e003c9a884150a6e033c37385250d92187c00788fd004e00840638db90042009c06384150a6e033c37385250d92187c00784a1041623f41a08eff05be0da443792510c5226b44a680bd2a32115c7594629819e))) (q (ReplayFast.packedGroup 6 0x344c1628a110532146468d4175800e33340ba817884a3001c6668179036e135ca5c4179800e333426b8179047631b40a1417982ca34cc0bc8007199a01446998be50902120c23b915f046a0e0c68f8d150aae349c38a83b30dda143a0bcc007199a135c0bc8d2718ee050a0bccc79000e33348af8d1f08ae05945f2844b090211dc2c68385076629aa0b2c165000e33340bc815d1dfa00220bcd56502cb05e468a8007199a1354241847702ca08ec699825118a231542ae8d270e2a345c3a78d2b0dda1cec52b4251800e33340b2823b1a6605e4023815d09ae1354269844d089611440db81b9014a345c3a78d2b00561cec0338a7119c234ac60a8d15000e333424184851a3e0f5c117827b1a26092c5814165800e333426b816518f205e468a8007199a112c241847718a231548af85611a4e347c699871508ae1bb45244179800e333411b8d33046a31e40bc8c5122be15741148d1f1a56345c689873b137905e60038ccd046a05d626b8165836e050a003c4d709aa001c68a817902ea349c77d8c79008a08ac68982c502ca559460d8c4f19c2017c91d87c9231646e412382511a360c7417f41659df631e40d0816500b606fa8d3c6650bfd3bee64e803d02ea349c2a18179000e345477d832901060ddc8d38ce10ade468c3e988670e7a16628d3c179000e3454041832902ea120423b8c1b00920eb499f82089df705e477d8c4f007a05d469381a102ca343c0df804323461f248c591371836338289bc56f29493bee0bc81a102ca018c77d8c9d226e4b040df5137800e34540bc806302ea11dc1949541010603242308208a0d301246684efb82f20124421424d8a8615bc2cc417582ea093463c417582f2112ca548d1f0a9e010404183770752439469187d123a60d3c1e78174849b05e412695511a4509360d08165049a343c0df8efb01b6313a77dcb1302f109360d08179089652a468f80410a9e43943e9889b0fa2474c07e84d7049a2c4c0a1424d8816347c2698481189e100c06a8c15037634ac1e6834f2a7e0ddc69786571df508061bb905c82f308046878179000e345464e832902a508065f2820117ca093406b8c4e849b2f940f9913720d2349c126865506ee05e49f6424d97ca07cc89b906901ae0934627513797ca44dc06e8c14a26f2f9406b8c4f02f244dc693824d231f1954a28424d9a4e2f9401991a30f92462c697915b049944de01991a301ae313c3e988670f92462c2a18c1f1a5e3434670856f193607e42cc5069834205945d29137038505e60bc8be51a1e41a4100515b83ae1442126c91319c105e65f280071a2a05e41268208a0d341a469b513788960ddc1c28af11a3d093623b83290656471a0bcc0330c5609346958549226e349c8d187d310ce34dc32d86711a5e348c2b48178a26f11dc336866f0a093c1e2bc8f06a0d3140c64e4fff8aaa0eba5d2c44b20d1093623b866727d1002626b8142800f001c670824d174a0022783c44f089a15449d44c23864e34da5d2cd0f174a244c6274ba581a6035c06d8c1517ca348c56dc04300ce3102004c24d02ca3a8464e8adb17ca0934687844b00122e941ce8cd91a46038460a400995b62f941268d2702ca347c873800719c2057c77e813b18f2308c1bb837f1a46002469b4c23849a343c2a181690fa2474c0038ce102be113c2268c23132234bc699858527552b6e693824d1a1e059422581a11ffe06fc1c28cd91a3d0936783824d1a5e34dc32d82088e7b18ac104424d8c12345c26b84d5089e1144783824d1a360b0c1858adb044e34dc123873d226e276a39ec00719c2134c24084090802244c3388d270a8605a43e7880105161b9c64e85030ef1093630484d30902093469b800719c20a040b2873d1a4e15a489b89e10c1e456c0338bf904d24a3c11e515b8a86112c5f2803311721f4c43385970b321bb41bb83851a664e2468f51378e7a349c2b486170c2a18442a18a3f0ce2199c6918d2b02d21f4c44d886711f6166239ec66d17c61cf2126c24d081144b633787169e0f3c1c64e4adb9a360c2c1408483090a344c13c829904922b6a834c377070a4de468f4fff800e338461180d71a5e534c6274ba588964bf2353cd0f182a03745f2450f870a28b2004c4d30902140c21e8d810889001e004844b000e153c2a485431a3e34ac6938cd929523ffc60a40078012143c003824d804a3272003c24d000e092c689844f048e11441138d17052e1f3c40686a68a1f0934003824b1a26113c1238451044e345c14b87cf101a143c353d18f1a1d143e126850f1a3e01046278ba51a5e00243538d369d332f94100c0e31a45001e0038c9c82ef154c9734007800e3054126850f1a3e01043e4918b001204ec63c8e99022e2f9477e8c4f00be2e948dc81771a5e349c0ea8d0f064605f632b8208800f09342878d1f00821f3c40087c9231600240b280a71a2e08046998007048e32740be828b0dda349c69b81a1064e06fc0e386630411001e004824d0fa21f248c587970f9e143c68f80411a2e05941008451089e1e7c0038d13044e0a5c699880d05920b3c18483110e76343c69b8d2b0cce0822100c165001209343e4918b0f2e1f443cf850f1a3e01040038d13014e135c119814282fb0c241888d0f004a313c02f8ba5040205f469781c70ace19448b64007800e029c05683cf07ae) (q (ReplayFast.packedGroup 6 0xc740ff82b91cea39a42a481690f9e07841238cde857300546678015064a0c7415c91b719bd0ae60cc81ad035606bc00a831d03fe305466f82471b4245840f087cf23563cbc7518f3101aa03443168f2b1be6554479641e186122004406828b05961cd477f4015864a07fc1848f85002a0a5c0f081af035606b47cd8f291a5639c20f0c2971f0a3d2415e8217057239c42988e0117f23cec2c888431d6207843414591808a0512298c08b01a2037c7588f97181e54e479d88c31f390ae60db81bb1e523e6c2a491b502d10056192831d03fe16447cd82b91ce206dc0d68f290a9205a43e7880d10020c947ba8f85061250c416487350e760f9c77f8f9f04661a3c1458f03048e045c1138e01003a005403e42b9864a16447cd8f850612029c29881c71e92022cad08f9f0e760ae40a24531861207fc19285911f360c747ba8f8503563ca42a494bd0072175c3e487cf0e6a462c4008f6b0c4e06a47ce85311dfe0a2c1238d711142089c79d8a7313863ac27b5d541013a3ac40688e0085733e6c7c281c71e9208bc1f382cb057255222c8c325063a07fc0dc81bb035e3ca473891ab0f9e20044068145064a3dd47c2830905920b441f3873501ee1644113824705163bfe37385df0ee1368617c89e69ae3091c7b5824b1e7631944508f9907ce18b45064d49abe6460a6a2c4330c912f8e5728a36920710ac51a485b9a920af22efcda11ae2216c258879517c6177c77b91a91a89177e2ef8fc71efe3e3c0bf92bf064a3efc7e28f9d12061cec77f89eb05de28425f1d30917c535163128ef72569177e7e38f7f1f720c943768f9d1f8a09b47df86391f6243c498b85e711c623944258e190bbd240e14393e50bce27fa42dcda1010616dc6a2861110b6383c6fe8e071c160c943b382870dda165477b89f11c1a4074364485b8c2212a4481807b222a1d9c517871d0fe21a7408b885aa22b1b3c19a8f8305a60a1c9fb89f111ca0bec70c8949140535c688a8325283235c451551158d9e279c19a876714aa1c7488a84b122ee141a88ad1af13cd36860f994870f9a3684192911513ce2954367871d22ee46be041951f05f238028bbc40b086a28dc51f83bb263544566d087cd222a27ac8bb8be3086a020c2db8d4593ba577c6a25177a62e238c4558cf713bd44563678611222a0be43ac51158c221f342058da111c6239442588ab1c324fd42ca85df19ee28bc21a8a43017e52022efd115086a177c518515f847a4dd409f801d27d534be3088d2ea0ab04a46f24fffa742184445386449e8b04bc39681411df706b41614eed85f2279274cc433085228da60ac58503c90f9e1f3954d182a0a6c7a24de58e4655ea6e7c18d03e1052e05d8129029647dca6d4d3793f627e421986111a6757447da4d2fa51233da195d46f03764caa18ec31d06560a3466f8fa09a5746d4a5e4d27817e4ba2691c5070a1612cc3b94d1f89ca36cc213937a9a3721ac874491192224f3268bd2ed21d132ee8f592212bb9319e9288cbb01fa319a68ac62f0c6e3d820ecc06307ee0762605c62d1815344e2a3803b069d343e316931e99c3338406d80e31bc933866fc80d91d51333664e89ef050e287a64ec283051227f263cc6570cba0ed2624c51f18911aae04588c28d2b1aac34a422184421a52130c261092531de2ab85b08c5318a47394bc9893a2f22627c56f116d308e7ff85b6982b55347b442a7a1124154153900897cb04a49a2444d8aaa154c91140e5889a03946db4bdd8a92551c2f64ba58a92530443d4a77848a1d246e74a67889e112c5ee4a4b852e44f24dec39d25f9146628c8dc08d4f32446e884571b5914666e886ed1af1144e39d8dc68a1f112c240847719a22bc402483b4889b0f3c77642ff8a061dea124c54d21c905e60708d8882cb0744289405b808e01f2003c00700b61462003c5191a2e05946878007199a135c26a844b18f2143c0bc8311058e34541148237058a34cc39d8d2b037a336453384571a3d05e628787350492001c6668519009a345c0b28d0f02ba134c227844d08961144240895b1a561cec0d08d331a6e05c411b82310d920bfc3808d270c7628743b480af0056019c0368e9902f2360421e450f8492146468b81651a1e001c666815d09aa143c69586a71a2a0c440d0817114421d3c3a6823105fe26f4693863b143a292c0bc8be5174a284a525c1651a1e349c31d8007199a0134225848108ee019c040837720b60eb467386591a5d26f68c3857f19491a9e63c8007199a08a468982371a66001c3538ccc8a1f1464003895b1999092663c8007199a092411889bd0a1e292a535c44b14e1292e68a851902ca343c0038ccd02ba112c08b8be51dfa313c5258d1f22ee0e7406d8d22949734cc26a844b08ae29ac3a78a4a94d7001c6668519022e2f940de8c552622349c1bb86ed18dd143e6998519000e333468b873b12b634aa124cd1718f20c244de8d151a26143c124829914ee08124dec007199a08a411b8d131a66345c28c8007199a256c695873b0d4f112c4de8a711a3d14660038ccd0a32011c60a81651a1e210c0698c4e8a330594353450f993a308c68d42ff9a2a344c241848519c209ec128c24b13dd05e6225848108ee29c41d94175814e00220b2c007199a05e40dc8d2b1a2e06dc60a816517ca135c26a82511a661d3c39d8175045e) (ReplayFast.packedGroup 6 0x4b2c38e84eb0e8623348a78c3b05e22c8406984b30dbe051ca53812322f94c062759364a5fb037471e52f9879220ba96cc3bb25b14bde97b92ed25d14bde181908921be179c96552ed85ce0bc458f52e986064222965c2f105ce2c8a86fc2e705e22c62838c1c1168305447c941c1a52e07042ee8f93259640ac5a090711f723a42838c0e101a6037484c8ee51c7a1114a2883a9214a18d484f4fb98c06366c6ce80af026e45f4207855109be427c31a863f214a437c84c4b41975e2d045e984eb26ae3ee20e0d2971b32428c0d092ed1f264b2c81592e920e204dc0e08a7121224bdc2f38a34a5ef2ebc5a0871d273213ac1e491e5825247920e0cd9b1b3a0704692824f9fa2093a976cf9321464b2c815907108ce4bb459788c9176141c68388bd2a5db179c0028bd0a59707cc96552e99d22071481580d301ba3b946178e3ca5cf054c7c9529786064a5a48ac7230fe6237c48a52d9905e1efc9ce52d385f212e430b93c6a597298419352ab83f20bcc95552bd93ca4abe0fc8a4c99b7336c19a52ab864e3d5a921c2f724854a5e5309088a52b01ec509528f80f6392a940c6110c1e2a8a92ac3b724a947ee21b91fb15c502fe30b8413017e4a02946c1ff0ed60cca942c5b50ced49fe70d80d11d99498e9c881c8889b11342d846f183ea279a18dc503075d0a16369828506361bc2206c40d0f8542de85b90af0a063e6292ad41d0585339e3168ce6a4770bdc9da50df89a6437a866c85b2199302e29e8c0a924b004c4924c078c66301a919c0331171344e1eb8d1294cf154c53349b9806a26e24cbc04f19f5133621b899687fb13341fe522f88a655f2912c3772a59486639694e8a42f10c4a0b4c0783d2301a687c5691a1d39ae20c93469bb3503c73580d71bb1481637191faa40320cc1da51fd8e5e4cb28fdc48d0dc24c8a206c84b081947de0698deea3eb40c40698eea9f3f186c0cd8f9ea3e713bc37193ce881b0eec20651ed913217b273ac343068a39d2206c40d2601479e18091d985ce4222613c2e1184d47560fa89eaa293185c8a494b6a3971b7c1478714a37f112c9ad917ca35f100c00750078bce401a11ec23d047d1a1e0cd81990a7200ac371868690b31b0c42c50f1855e07443ab489585ce22523aec6dd0db6228a2fbd0f104f905ce3ae86b926e6085c2fb8172862f0b9418b51ab8b5a12d423051838d2e4e928bbcbdf168129f61848a7ca2ab43c413d46958e5a1b6c10f86949fb33ca42818fd8a22b3fe42818ff6847b4a5411e50f189261624aac50298226233c09891be903f207c22e502383f6294a80ecf011f0e115c7c84ff59d9a40a47fa5007884e191220dc41b03413ffe17092969f7323349b24f9f8786176a7cecfc3037639da7b8c851266226525dec1f91ffd2b067b88bbd0c222b027b8c6170c1e2b227b5c4d909b60b027a4c4d90e953cee883894a9e2f308c1da4327864e40ac1919088864f0c9c78b4d33894234ca3dad2010f693cc69ab886b28721ed2797c2db058e1a92796c0dd1ea90bbe17794829e2f0cbc8114f03a3da3c5a77fd3bd23ee1ed2762c5570ac21c5273ac409001d39be3c187e32a9139a6add87109aaf0a343b086b924c6355a6f2c0fd24cd3686a9890ec9ae3128c8f38283184e23844729251244247ea6abc28d0ec21b7c90f92250d723654388827d096a4e8c8fe4d3785f218449db4d338f6a47cc4d54d2b8c2207dc95546a58e3a475427284a322aa4b344ea886b10da1b5436b91eb237a1d5c9b285450b7a1a92613d1e705064aba48ac2f1122930563088c2686a756541a94a73894647624e3c68b0dc914ae291852a918711ec23e858a914b401c0ee8ec491431cb4162411581f2045242dc343068a1004007480188f6568a38cc293266d126627384988d0719e42bc867c8bdf1ca4357874a8bbf155c2ae94788b23128427a45318e321aa2192d4350b690c760f980e301ae399215cc015066109a600a81a083c304bc161414b85da052a00ac31d002a0cd40ff82b905f60c940f0853104d204a4391957b13ca22944f5453193b2282c05d8611086634cc75f4269864a07840948269086637944f242698e6a0c7400a8335057207fc1848f931f6a09a47e187510a623cd40d582311aad14c62a4943084d306e40dd81af1e6a39dc7a88d570072468c13487c91e82462c8bd85171102574475f41e1864a0c7400a833505720bec0ff81e10b2227620f0c325002a04a4391957b03c10c960ff831d002a0cd415c82fb141a07fc4f389490f8e239c8a7886b063a28dc19290e914990c964f383250eda29544a58a52864b38542ef8a5285730c7400a8f8305720cd40ff8531064a27ea298c0150a620ae40ff85918c223f1c28595390b2114c615c801503fe14c469b859181763afa298c31d002a3e0c15c8335064b1b6416980bb277a0c1c75f87c7181e239c7a087590496078c7b882b11ea10ae64eb87bd10d60ae44f290e913bd0ae600a81e1a832578200ac1e1002a0c9442d8ccf0029078600a82b903c20b2e14b8cce8573005466f81ad1cde06ac79391ab0fa6226c3e78801035e3e342a4831d1ee6005419281ff0612091c6d0828b0dce3bfc39a82b91f1e30548db8cce857316f4316862f0bde3e2c7c483d70b6e0e6c7c341e1835a06ac18e830903c23c944e38e6c83c306b40d581af002a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32fc7f7806d021a45ba139c1ab013a0afa0f6c5df1d21077e71e87a11fae38f41bb81bf09e2177c84c839b213e03447728c7f214a18b4a5f41d9805e07b41bb827310563a4481581d92146077c1d4909f0a8206fc27888cb2012022c0698ee5059a42944a5c1650fc6222460f48cb8aba011c0d9838283bf3e9c81541d986ee077c2a38d1323a603841e880d3113242640458ee503b24022415c27303da20ac851855d112b06e4628482b84e607b401783771d22077c41590990752427c68991d31132151c0df84f107a2302c04490a518fe3b92415cd1323a622642a383d12a7e022c04490a520123b940d5915884e707b4748802f06ee06fc2788fd70a9e20ac85182732056038484c83a9213e44943e9886701a6224e60f8ee5214a0b36327945084e73a4401781ed1056428c3418fd70a9e0ddc0df84f11b3636741e883cf213219a41d382cd201221d485288930b86366c6ce816b0f92462c8bd888103263fbc0f39171181e42241398588912742942a78e9100763b94619816c90eb31fc2448ee51fde0fde28b87c902d50b360d783f705990f4601d83d090573f5c2a7803b06ee4e5c68941d98752076484f8c0b214907b67488e3d03da1e8606e902a83db38f47488d9b1b3a224c0f681b90aba21d433490210c0222542e591750e9604d411b8f1b022e41920f6c8931c7a3a4401d802f06ee428c1eb8d1310561e840f64875919638f20f6c1bf09e203440568ee501be022c84c8f93201231fc0128875035642948448fef03da296a449ce3d1d2200bc1bb8fd71296428c0e0c0df038242621fbd33b1125070634181bf09e2070484f92330f9245ec0688ee518fe46847c990a5201200942e1908903ce064a0e0c669037e13c42a88d09201203442208ee507ee244c0e0494b9fae0f5c47e479f92263b92017ce91005e40ac4a5879f2122012406993351dc91e7e4a5802f20563a448cb90f521be3a444a5802f205646cc3e487d122f61e7c07090990c9e42940698ee523ce02a40b291d8a3cf00ec0698ee5015a022c8eccc2f201146ce7eb854f0076439286fce91129600bc86f902b232f578c8c8c0472669437e87a90df1d2200bc0df8fd721460f5c815862b213213c421e80d31dca0fdc85285bd298543d686f9099037e13c422250df9d2200bc776c0e1205534ae2e09008929700bc81592fd1d210f4687a834e805f020c7488e3d07a200bc8518669119500be3158e3d037e13c406f90990cde1974852802f07c610f2017c5bd213e15a429e8e3d037e00bc84884f31fae187c8b294bf0f921f4ca3b886510ce21ac30c8597111b47ac4a5402f8ad214f41c2802f23a622342cc4895828a408411d925b02811a0e0458089112a40222efc0df1c790f4671e8e91037e13c422288ca8523156c9a941df87a20f5c84c839d2121070685286ab1fdd06fe0d08291038234ac44580831c7a0a5c0ef902b0bbe17e434181bf12b6437a341c88b010638f40da90de8bbf07041488d2b03be40ac44580831c7a3bb406b8ee50196222c21c94790bbe52cc34185b49ddb428c815888b010638f47eb81c90c3e1f448e98f931116020c71e813b16724de484889b9213210e406588e981ae3b920efc88b010638f431581df0cd2194433181bb03724264852909f1d2223a47eb48cb81be42620efd0a31116020c71e862b052e3bb480481df036e13cc74888cb2121077e85190090b82222c0418e3d052e3f5c0e3861f015e1f248bd9549011a3b940ef94210195077e01291612112077c7f74eeda146222c09781ab035a3f5c74881430a92187c3e887d323a6226c776909f005e424442295b69ddb428c33786571dda4264690953f2149408e78d813b1f2534ae0d09023205643c469580831c7a577c7c981f902a22872878c1f503f6279a695c4751a55437e06e8e90a04708240a88014837f4024815888b1fae06fc0589353212250cc3e4917b23663b940659335087238f47dcc0e321313e9e74880e1213135be7f785bd1add3bb62aa9153232e050a695c967019630347724c3786ee10f25b9c0d11d2122568d08ee4852307045b9829125cd0c9e55d800515a10a461938bf5112a16b425a82911dca53fc065884328190c9e19392e696e7070461b8d2b205646445b981f9154d34ae1048c37864e30dc7769088986f0bec52689e5255627e2148d02b186e422419982911f4d30de6cd8d9d05f6060c7f781d513c90c9e7c981f31dda0c9a567d51d213d07060e08acf252e30dc18191d8986f222c61b4c0d8176303261bc083252a38f25fad37d149d2d0657f8005161d2b3e0e08acf0eda29848448307280a2252567cb4114c22cbc0948f93064e3ee48ce8ad10f7e1f1c391880311ce43c244ac0831c7a0c0603d8a288383070456792e7112a2fd4aaa8301186e42225fad55523cd22560e08acf25ce437c5fa8d2b168e408c44a4d2b83f622546958a9a97eb1b3c1448bf4a1bf45ac86f8b6116424d5c17889c5085620c43d882f508da11cc5b4896716aa01ec933838b01fa0d249b78b6ea1bf00149834b2f965e00145a14acf96822b3a838c2f705e92b3e7c98a61064e41c49578acea0e3282c8ce87c711ce4efc4f24fb9aad6476c59740a18b9e3f4405081a8838341c40e08f93041240ac97492ed03f6082481592f721464ba49768fb91d22366c6ce90df000a) (ReplayFast.packedGroup 6 0x21ea9f8041033e0d3a040c0472a3501661cd84f2805f06fc0178059010e06ec040804303b1021e4ad8081010e42648158043015a02cc04985de815b020404390991fae40ac02181b5015e4024056909f0c7e0afc2e482cd06ee03bc848834119b2156c21e8fef02be019c2c2817b26da14e435785fe887b072c000417b9b363674033843d0bbd00062a1856f049a2214443918b0f9605ec00090e4887b057c2c2912111464db43468dd2859b5694848837f01dd0afe84f854320564264852867b0b2e0ddc60f8885110e45ec3e582138eb60592056c1b52012528c84880ad214a192c2cb8377294603bc84840ad815a0ddc077c42911f902b6a1987c922f605b49f88ee4810f3f5c81580430bba029c278840b0426321c0599009010e024c0568ee5214a073c327935f088a180ca4c837701dd084e278840b0bba029c0da9009015a42943279451088a3b941bb839d039e0234077d09128662b8447e87c909c24f348bd886d032620e42e383de815b02b484f854301de0ddc1ce8c1f2122221c3e5943281df0744056909f0c6a10f4ad283e3212243fc4639432815b1984adf408192b63f5c077909f0a8602b484c8e3d010206ec6cd8d9d2a1a542c10983b1009e156c439932906da172c954860484270e1c278859705222e043289091214a15a42cc8887104610a410940ef81de0202056cfd7010206ec2788669088231248b680ac83cf526ca3e40ad9c7a4f64077909f037602b42ac9499214e1d2c84884d92a46024c059804b1e3654f49ca95e6815b06ec6cd8d9d015a1802077c1bb1b36367407780ada2ea04dc7c94081810201340de902b1c7a02cc04988e8810338f48158fb91c7a40ac7eb84f10102427c05683772466150c3e9886701ae224a056cfd70a8640ac222864f214a0a44848951d183e221c3e5816a81033f5c81589972122153c2788661088a0ddc20585dd014e531c57088fd0f9213849e6917b10da035c41c8ee507be0b341df90a502ca1e648044059805e06fc02c8043015a02040db81d9aa8202ca040c0811fad06c613384928103428c2a484f10102426428b909f0c7206c41bb8e990ce612247f7824d110e1f2c0b441b1a13e42648518043210240242e085970ce64fc424481d91dc902060219081201215242e081b1213e02041bb839d212221d40b590a50fa6219c07440818362427c02190812012111432e90a50ad24fc40408ee500ce22dc7f741b18cde56fa056c02f00b206fc056856a80b7019c02d40ad89e202b484c80431a2240240d8867d1d3106c684c902b2146528c8488e99079a19e415f89de815b40ac02190a3297642442a38d11201202b41bb83a903ce427c772863b108e1df43f18fef111216642b38bfc815b010c68890092056428c222843d07c6464477281b1108e427c33a87e30c3a1f6405641b18c56315430386550362019c85292a51add181e0218c408ad7428c8158fd700b200bc0df80830ad640ac84c8b130bbf036c772456d879a23f22b5c3770a923664205839d0752424484f816b15c218ec3e98497279a219c43585990ad615b43fd459788523b5228bd4a321220f3421788fc815b44dc5fe8fee80b300bc02c80ad093f06dc0d041d9989e3fba056c02f00b206fc8158e3d09e202b47dc902b1c7a07641bb88e903cf428c84f853d205618ec0268093016606c480485c103be3fbc68690a50cea307c2b481d1088222141f195ac83bf072c2b7859910ce54ea0ecd02b03be38f2056d02b1c7a428c7dc902b1c7a23a42788e3d132e42442a3833b009a024c8c780b3214a06c480480ad03a205642de863122b615d43eb87dd2316220c43c86070fd61b542f5887f03fa0b6cab040ad92263fba02cce3d214600bc0df8fd70a920164815861f0fa6219c056837701ae3b940ec909f0c76307c12690a51fde34347dc41d99f72035c772809309e2463c852861f01ae3b943e4918b22b645847f740ad9c7a06fc017805909e202b40ec902b03bf111421e947911d107660df8fd72056428c30f80ad0f92462c27884450caa42948ad8fef01ae1e7a056cfb9205501668518fd70a9238f42788d9b015a426430f80590f921f4c4cb804f10ca226c433909f210240240ec8377072203a4852865d18fe110477285171fde16147c98137115a18820ecd09909e24b7c222843d214e18ac32e83e32202429427287370ad203a487f8597093e079c374942c80b301640e0c0b1034103a63168c1680b3424484c84f11c7a15240b587d310ce0704222837715c21f2419d8033210240249e688770f5207cc05380e900b203fc81141c18c5619bc32e909f214a0e1460b40ad9fae02b4848804f0a9238f430f87d3113610a421990811a5617b2056cfd70a9238f40199397137100be748802f03b242440ef855b03820e7484c80ad112a3bb215fc1cf03963b94a698fee815b3f5c0ec90910382528c84f8e91005e0e7484c81df037e3bb42a18e9100721a0c056948d0f3902b621480ac838338f474887a103b242440e0805503be156c0dc838283833a4471e81df0f423f5c74881c11c79077e0ec9091005e077c1ce804921323a4406a88431dc907b6126945b2979077e8518e911c7a1e840ec90911d2200bc0ef805514e2057471e834106ee06fc2788d9b1b3a07b484c839b213e14f45b98ee518fe429431682732012)) (q (ReplayFast.packedGroup 6 0x11d666d833086430c1c198428d8d9e1a749a192e48297405c14f8ff880f3052c146944d0eca1cac0ff80790bf60c843a8429389c61384519428d85260a3219bc5f521f64914a3d428d829601e414681510f2a1d9c2588475066e476c36643378502283450787b914050a3603c828d17ea0cdc7988a52866f0c247988be2851b2cbc14685e282970a4c0a58079066e0a0452b8a1105e22eb452881512a661dbca0c8ed4866f052c0ff807905020a3436881512a6614343b79487066e0b4c2c746d18da24b144fc46d189ca4ec42f1d25d13d9163e2c781290e3e207c8ce87c124a249f451192571449163e503934d1405052e149828d02950cb65728bb685d300145d9414b829627f40a582e900f20cb45ef8281168e0bdc3de82f50f622cdc93e958316550cb603c814b065a2f545a59369229e21ac8748bb8865b01e40a582e905020cb45f28a4e865b2d0c5a385e3094610cc07e92cd0faa21b45958839237a2ccc3dd88f322e5052e03c832d029613c400291db15bd052e03c832d13f6163c5888ae70866052c545458f80f20cb44f68b41025248d417689d6865b0ba4196807909e2001497786971f022812196cbf505d201e418484a905022f8c74c858f09f621ac437914f255a4da42568a0285d30ba419689fc8d9b4c54707432d80f20ba45ef8a0e85d30cb4174800513e50cb6174832d000a28cc51d869d1f010cb603c800514090ba603c82e90659178e9038b4a865b2f3c2788bc909ee21ac8a78a0f26d227f2174c079050213c45e482e913f627b44ff81290e3e4b34436886f107a27dc8de84e50d3a4b5496e921b2a2e178c686873f0dee1b3436881010b7e23b49b542e98da60cb45f2812905d21ed49e48bcc865b2844966886f107a4b545044321846e349218fd48b20b106d60298d9c80f301e40da832d05f60c8418f9571265608cc90c432d836a4ebc03c41b5825e01e43969113247a0c8419682c3036a51ba766c36d06e210fa03cc07909e21db47668a57000a28ea76aca2f269a290a766c151025e04fc07e876d050213c476689e927aa1f043e3925111ce046c8c093152696294a766c71d0d9e00148f089de9d2300145194d1b8962501a68bc71d0d9e478222ec49d08b901e61468079052627945288a4f13f23cec9de48f1976600145ea4079851a01e492e89fe80f30a4c03c48e9a742346a03cd25d09ca0a5c140830913ae23c447689fd017644743d689f3240e1e2443693511a2e00c403c91bd13ee13240938125268223a259dc2f7282649a2011c0270036004c0118b3a9cff4e845444e6d95b22f5c58a86d927f9024632c8ca7298a0242734c33105a648d2730cdff1c1a1cec7044b3ba6ce2cea3c4c4a30f113976251925323b92a1e5818a87151538e69d08a9c9c6b4e8456a4e31a7422a6a6f4c4371bd1386e0238045048937a63b593d70b5a39a234fc16302ba08f21a5c34b0d3e0de22f1c6a10bc5378e0fc89da9bbb058c94d4a5d8eca29726ebc62d2079374e14a82409b530a041224d9d89e6498a6cdc4112bb135c61708d709b3340444de40e98a7a03a26b7c7311f3d05ce14781728e331d8438c468782c21a1a695d28322bd34461ef89de99772f7c58746ad8b0a19ea16bc8cd1976235a16ac2d505ae2a1210dc6ad0435343622484e9105d3426246847d1e2d32fe9c4915d0e2108662c686970431326e8fb8de2990f39246f183d71cad1e3603d878c98ab129c03d8425259131469a692131cd521267298de301c2388a375c365083212a405e934d1cd621243759474989701ec70f4c4980f610c4729491596c62c8c5bd8b71122a2daa40fc4e9103d31064ca915118811a26a2486890dd10abe39182ae9883107c718491582522452619c42b08622d3260bcf591ce203747004c0b9bfa3cb473643ef87de4e62130c26304c12e060028bb696e70d548fd4b5b8db24ccc8e1481f89d628ca24dc49b0d3a13a440f4b3981b603846eb4a5b81be3972474c4e922890c5e9d08813062d2346982840691972d542128b60905720ac4654265815e448409d9462836309940d847eb836a1faa465d0931c6e0e14845406981064b0425a80690759224e1a18345235d1fbe1fa88be8fd7025c88247dd82a605123d0c1cb1935084e2148a1483fb07440fe87ef0fd6458c8bd821280e7155c0398c64839f073c7fa408f83b21e8470d408187520202039c57f011e01cc44946058c0a1f723d0c7a12049145e28b8f568c3f187ca2d94f6918f0ddc22248ada10e00947c648a580ca234244ac0d51db1224e038909c911336a46b6488386de4fba43cc431170121d603d8a22905720ac84683871c6920ae1bf83811c71208e04293ee8ff70f5c1e847dda4fe39fa3d0c0d91d991bc63788a1c8f3f155c8d4479d88ce29c204ac095033d1e4e2bc85570b691d6e64f85d51fa256ba0ecc1d91c6e036c6f445178a2e3aba39bc13b16711ba6467827a8d5f031c30187928d073fb47f384571e1918163028ddd01a637a2302c0d701ba398223ac4750105180e03580c68bbf038c7c4456d9b2e361422b8c848ad745ec440451781ae37fa0e7c8a503a2073c771451187c60d761bb843e86530dfc2b642cd83ae312a15fc37706b909a6a2d8c1e83b3038c06b8ede837f15d45ad8510833f04dc26f417b84120ca413440ef886628f2056c1ad27c5) (q (ReplayFast.packedGroup 6 0xbdc180801517a21d9ca0c95cb173d0056018807914ba0bb419082b905ee0054196d05516850bde17b8ad511d22ed217bcf31153623a459942b980620bb415c86cf06420bdc4e28b2e857300c4176832100f2297415c832b23b62a62195c2f917590c8603c946f05f604bc93b872d1df50c0656887672832572c55942f78ece1e52176c03100f20bb45848767066a0cac18342ed97ea0bb436882ed00621ef45ef87a310d643a4599807914ba51bc0538abd10ae2ed2176c03100f20bb400ac01516110bb61768b4100f200c452e82ed13f60ae621984a109f621ac8f586cf2a1e0b4c15c42ed806201e452e830905da507c19042eda83e00146a48aba829f165c1964031806201e40a7815114ca1db427882ed15b22f5c17c93a105ea1e8c5e3921726122e8a176cb81000a1b3c55f828ba3c213249fe4253a4b20532018c14f02a200540a78151292600c4088807914ca2574a35876d24ee0cc4169828b0e3a094c4db8b4715aa2ed471a802b119e271410588310d9611b42398bc526120dcc5cf912f00f610949648bca84a71c7417a82ed2612094c09489c526ae55ec236847310621ec455e8ab324ce10ac03d80fd0716414c1a48aca85db2cdc5d482f715850a2e27880050e3a1b3c46491e11521094e5a38b2b1c622a6c3d19216836f0c9c1c788ce829f094c18081b717aa00c403c8ad30176119c1458b4502520bb40a68339173a01ec0a78bd30ed632fc1974339a80a2f4c3e388e70f861fa49df927903e22d1438d818d05f60782196c879173210945d740b1816204ec9c1432781624a2a180c32704a600c403c8467065a1daca028cbf06020cbe0418e49148a28d41a48a28865b094c4f2832704a60a2c530850d0f8e239c8c08a4c864f094c0db8ad101760c9c5a1871f02520bb44a487c10f861f1c41a87a711ce4784105957b0eae11b4239847117822f443048bb109d6132c1dc95b5173601ec212838b0796039a193c253036e2b444d989b1006201e417d812f0e3a47843659209042e54ac0cc8f2085ef11d49df4253836e00c412984a3064e0a2c17b83391e624d5c271886b176e43dca028b86864f2ee44748ad885ef2cd44748a9c84a7094c14584e523ba21ac9d08de0851700c403c82fb293e00c4088807905f604bc94691e924122574089952b2abd094e27281b705d213940db8031048e01e4184829705f61a648db920904a603f409d941b240e397403b828b0ffe2024164802f065e1812174d1dd10d64ec471841b785ee06dc17442f7836e1b9c367871d23c20c9a0dbc7ad00f20c240db82f705d21ed4196433989ee21ac9d88e3885ef06dc01880790dce0c2417b832103fe49dc4648b2e86432b945d742f78dce4c0c12941b78c5601e43738771067100c603c803114ca06dc4fd876d02a20c8458a82f715f601ec21893c315110bde9848b01160e558c17b82f4864300c40db84f1064200145814321806201e453281b713f613c4190815125060e320dbc1b700f200c4532876d07821b6456c8e6d099247821e0c1b700f200c453284f107822e040029471170d0f0603c8a6502a213c49848b81000a41c45d541b780621db40a881b707821d0c934924d11c22f7c09192511656379409f47438eda054494180fd0e3a1b6493491e111c2575c55943c1806205443a183c1027d1d0e2548287210506de018876d02a24c240db871d28564c4a0dbc2870952420c03c803102a24c240db828700f229940a892830c4a03f4a22810d15823dfa0dbc13f028a04ac0db45f1a21a499a190c0fd0fe2043474841b7a6ea06dc190438d80f2005419042f785a65602018c5f100621dbc58840318be200c417b871d150a0be405d814d0f8e239c8c089fb03fe02ec17c814d0f8e239c3e08835127a25044a1893f0dce01e489a91e10eae2c1423684730dae1b5430a8de915fe2be4212807b071a0e2c2a092fe85ef13942f8803100f20c2425184f710de20d492882f713f61dac94682d313aa1b2c23991f10e8629fc217807b24ce2a041c580fd068e0d242578a828e87128c366d3c109ed0bde3668919122e2a042338a8319be0bda37bc10101fe1e0a17bc71d09ca128c27b93b110da46f441c886b229e48d40a684c7024a049c05c82f68d9b10cc38e8f0324f117c692e8a5124ba1c7436c91e113c911d60fc8d2e8783048c92642f789c2109c2f3874307b20b241a68786857301e415c42c19b4e326c06b80dd1ccd00c601882c111d90bce65d8b42858300c49aa84a3259a21ac73f84a327a500c601886cf0d9a01e417b82c0806300c437b425380f211d2018c2f308a60a1c36980790f5a3e0c3b881ff06620b4c92392c3129a0f0446287fd01fa00c490590f904a604fc29f8123246a17c237bc4a105e601e43d6810d26a2524c0a2813f1a561bdc09181b71cd10bce3dc82f311db2c3c5ea871d0db2478456842f38f721b3c17986cd98062c42179c0790f720bca286d19d0a1a0532179c00515760bcc36693bc8f731ee45e78bc909ee21ac92e8e7e8f731eb403c87950ee21ed60ff833105a62eb23cac0790673005419c476f960623a454546f7950e2b9a368cb0111d22a22160cc672561093e12781a8844b47948ce4131876e04c401582c1044a4952366cc670f81178e1a18345001e34c46c040f7848a03dc11f458fa1de499a286c0bb152d) (ReplayFast.packedGroup 6 0x3c3ae4597801e40a22bbc00f248914e600788a28a6f003c2d44533801e492a296c00f2801149600788ce8a1b003c954410f801e043a27cc00f12ad13d6007916e8997003c89043b7801e0eda234c00f224d105e00790fa87c3003c29c402b801e00aa1c1cd47256e31f21a2c2e726b103be0778345082610745d740ef883e03ba1a2cbbf08522e9a1a1c5fb03410d06a2081a083cf19a40e341a78e061dd20d2cb0b0341047e39693ac819f51ac0d040b3902e494440991eb229e05244e5811e804301ec2b94019801e05849f94015801e1d449d184b30e25003e00a81a5001e0e3c00c897d1b8a447c25689b505121f544c94019801e00640108dc5095a01fc88f80b3071e054c0d380cf12d5069e1c7800f223e06940a98964819f178c6bf40b3801e447c292838f034a003c27c852d0ef602cc6e284ad019e053c2d78445132622d44dd40cf801e13e41a080190a5a14940108495095a01fc0a785af088a433c85f8e5310b634a41c2860912fe263c0fd81a6816713e41c7877b0a4a14cc2ff800f12fa25d44b78979258e51cc2224027871e1dd200ac469001f25740078027002a13e40078345071e02cc067897d12f625cc4b7869d121e25ac1a181e72b690d0e00a838f019e25f427c897b12e61a744b785370a4a1b2429985ff0ef6493c4bc40cf8dde00540078341068a0d0c0678383135a26840fa8d310812224c6c0930d0cba57544c94383834a02cc25092cd10d647ac17292e483cf18240598969085202ca0d3c1e7200d033e299852d0c4202cc0d284a1019e005442d840b09ea21ac8f581a72b1626ea0d3c4f9002a0e3c05980cf034a128442d840b09ea21ac8f5877b0a4a14cc2ff85370d9224ac0d382df1351069e250885b081613d443591eb06821a7486490e3034e0b7c4cd41a79cea02d442d840b07ae52220d2c4f91215033e00a84e109ca26b2059c4f9002a0e3c4d389b3019e25d429b85250d92266405986ef03ea069c0d28775001e0d0486483cd0692435c21b8986834f13e400a838f0a6e149436481a707c2413a0d3c4f90ee9069627c8015071e14dc29286c90eea438a059c99909f226cc00a80cf136a0e3c29b85250d9214cc4d785ff0ef6493a014c65b03890056007801512ba009e21c8944802b009c00a850c804f102c4a240158526005420b93b1129e25641e091e310d618242659362802b105c00c8029004e008400a81a7002a006429980270a4a02cc0d283830c01069600a81a48a1b13e436289b28707003c1a28343070513e627c850d1332143427c838f12ba15dc4c38019004201fc2cb81531afd165e4ba807b084a165c33886ef03ea054c6fc459790b6394c32d86ef03ea387a286c93312b913e64ae8577071e13e44b5807b0a1a13942788019004201fc1a081531c06397407e84af1a0515de007834123551436251838f09f225f44b78c8b10d6453c9cc8417129d13e625182e7258648dc47287570c12216c73a840b016a24c427d44cb816a39d223ad373034111c638e8ce288bb0dfc7214383928a34c41c1840887c319a4328885a8707193c32e81c4834b0e0c2998027034a071a1c1c52500320e0a0e2c1c503410f0614984f8871f00540d041c7838e06821c6c0d701c633aa1c5cd710fb650f219cc0fd1cba561c45d923108b5095624b84e109ee21dc40e886f24a221ac8f587f905c21b6412a875880c31c7424e8449050648ec5ad8829249a4c4c030857701fe0404093878b29490cd62cf869708b90bae83687b119fd0956251945505064bc412a82eb06320484167942722b50cce42a89d111c21a5c92895cf106d0cc63de886b21d228ca0b9c12f0e5a05cc10b828f0d723134a819112865f1ae41f0911285ef07cc17b82fa865b0e541d0849286470584a0e4321a9fa413486e863f21a90c061809039208618bc8224301860218e431990488603375c81d42fb9aa218dc31e90d885ef18d431f90d085e70bcc06980db1d110bce76d80e11cbd0bb688591ca85af139438e82d70e7d04ce099819911410ae62088d9b0c1e229c320429d8e1216ca0ffcb4b16662a6c5958b370e3a45220dec24502a31d440de944e80f3151c3fd40318ea2496c0dd8140802b00c40a88761002a01e40ff829d06461ae46ab8d9503720ae214ec1510eda00c43b0807906660a7435c93731b2a1c6490f8f492a1229e423d84b5010610040a78e530196577c05d8ef2853b0c1c0ffc031278a054600a815103fd0a2e954946c83ff0bb41798ad105da0bcc018828b05f24e849ea88310f8e239c17b832d16862f444e2872303fe1d942fd944d08da11cc105875709b22f0430486750cf256d414e8b9a85ef00c49ea87c30fd21cb417d812f289a0b0c6e78bd085e70bb414580310f1e01e4174899f05250bb6018828b05da1e3c93842ed8f5a005215cd1df20d50a762c6840b24d90a2e17b82b905da00540188079060e0a744fd8151150a0bcc367828a85ef0ae4176801505ee054458742f7802a054436782f685730bb400a82b906020544179430185720bb400a815100621cb456886d923c2513426493fd17a10ae61768015006201e41808307053a054415c8d4922ed0c06369801502a20bde018872d000a51345d7828b15750bb600a87ad24ba1b4215ccbdf152d005601880150ec21e5200ac0790062297417683210572)))) (q (q (ReplayFast.packedGroup 6 0x35c70240978eca00dc18e80968123024404e843902c2249c05984d309b217641fe83fb1fa21adc062825729fe01ac10781b70f3219e433b825f04e61404941852b0cee05dc27888291bf239848ea4273887213b4048809d036e02cc26983fb1fa2031403583fd041e1e6433b9265124e141c6f894350276116419194850aa6085c121425f887212c49849407257214dc09d868b106d06de0488439013a02cc7e894ff04ae0fec0db84b127ce501a0dbc0b31fa210e4048809d041e095c4938161036e13c44148848836f29bc062806b04ae0fec1fe84d3124e0c2421c84ed0a0237c40db830523e616cc370853906f20722107c091087202740598fd104ae249c0d68a6f004a06de7b583091932085c64e8a7d0ac902ce27684390122027449381b72b62327c059841b025e0ad41399161035a196c26f814304ae53fc99289670a0a0aec1ad88790f72083c11c8c9d05c61592059c25f087202440b085d5193e04bc29685ef0165097e0db84ed0872024404e892706121e64589941b2962327c20d812f056a137c15d825f264a259ca10850528f204ec3dc95b31ba5097e49384390ca653ec12f8329895602c43e6425f89e253ec414937904be07d470f88091c420dfc70e41b7887252b4048809d124e13c423b848109aa135c282932108021adc12b865b0ca653ac3c294fb03ea20a43f840b382e2072204bc7871bcd0246059837308f610e40b085050122196c0d68096812310e4059847b0a0a0dcc0b080910f32193404bc40509b60f1442d814281231d6c059809106d610e423d85050ca6249c1b88481091e0c2427681610f2a21540e481c1219a215c07b4091887211ec282892706e21204246848f061213b433b83f90122025c09782b50f0a137c15d827f193a0a5466f90fc812f0dac04185d509021234247830909da189c181842d0e66025c13f8c3b193a0a542b240b38eb610e420184070c3a02cc282865b0c9a10e426d8fd125ea1e1428384d302c21b441948a6d087213b41408c9d042e06dc8aa85b30dc205c4311813b03911e1612f8329a5de1b1c359832284bf1e144f440b38872100c97a8fd10eb612c425580b30a02097ca3780a70f0a2af4559922f1595097e21c84070166194c326865b0a0212ac25884031fa251bc93282e529220c2444988a306523d747c48eb5062207547bc825f1e7d228e1848f5b1f0e3acc18881d51eee097c79e432983ea3c8c7b083291ebd224e7cd8f991e523e5c1948f94816710e497a875b10f202cc17290b51dd607d406a9031035a3a5243cc4ab09621e1455e8ab3159601ec21283492632394a3c2c30903a62afca688a3281670b4c21c8403080e4bd425884ab09b61e140f98651035a050c07e95b71a4202cc43ac289147102ce05983188f0b07d49c3475b88721d8c282851b08f6187420d875a8ecb1d943c2485b8212041401548599c5a52d406c8ed890af044414a485586f206cc942482990ea001498a4809aaea28b23ffca13084a28523fec105021200622b2ce871c5e037c83343798aba0de228dd409080d083e21c816103363dac29685ef0aca0724336865727961412005d17b0f2e083c108800b0a3606523dac09300da00aa18ec7b5063a00da3fdcbd917b6137a3fccdc31b82137a3f8cbeb17d2137a3dcc47d15291ed618e8b38864f15e419343c787e60f1a3cac553064918de3ca86370c7a43823cad0d30c6243523c7c25701960f14ada93f88e671a4c399478b946610a42098bba8f0f036c06a8dda8ecb03643b247859cca038c52d47718ad61f223b7cf5d1ce6034c75a476d885210ac526476b894646ea3b3c72d03c11d9618e8e6501a23a02180c54723890bee324949b09f50bde18082f70c760bea1bcc5570ced0ade8b3837884f304bc296421b8dbe0a3c13c8217056e086c2cb85ae8ec33b1435e823e84f3085c13c9209033214923aec6b922251b7693d84670ef11b6e36d86dd0eb3143420b874e88c7256c0a143378ebe0cda0d0c463034105460a881a0826704cc0d04031806206823a1cf450341003e00781a0837b06f40d04323864606820dbc1b7034102c605881a0836b06d40d0413182620682395d4430341008e01181a084cb09940d047199ade06822f1c5e303411c4e85e81a08b5f16bc0d045a98b5206822cbc59703411bbe42c81a08dd33e740d046d1aa5606820f2c1e5034114e629c81a08d8b24d40d046c1aa0a068235bc78503411a26a4981a08bfb450c0d04417882e06822fac5f5034106e60dc81a082df05bc0d041bb837606820d9c1b3034106ae0d581a0835f06bc0d041ad835a06820cdc19b034102be05781a08be717cc0d041c9839206820e1c1c3034117e62fe81a08bdf17e40d0417182e206820ccc1990341118e39487470d110cde25592270d6e52bc2f786c10e961d44029872b27220cdc231428b85160682360d4990d82358234cc3b909b24a7c1ef40618e3a018461346898bfa0cda0a8c151048505ce1c781728d0f2b244748a32817f104c05f84731a4d18fe2bb871485d32fd414982e88c67085c11f456ba31615aa193c5d507c109f636f852504f9003e00783268517003c1454323801e0c8a0dbc00f036d0cde00783368263003c0984605801e1a22300c00f16e5099600782648bf7003c37445e3801e49522d9c00f240916be00786868b53) (ReplayFast.packedGroup 6 0x45c3fd416f800e05bc1c784d509ae0bcc11882c5046e11dc24083af076615840ae84510906256c32a82ff01260fe401585fb00ae0c0418e8379022e324218ec38f063a35721bcc311199a287450a86b90bce115a180cbed17f62fbc5f0829f0396092c48e42ff85e611dc24083b3075e05742b0895b0caa05bc05783790afe31dc3808c0501ae31ca179c2ff05e600249328d5512b605c464a815d090211dc18083b3075e300432a83830452045c6be4383800e365c1c784d709aa0b146b5831d853e28040fd8a0c86030bfc1798db1001249940038d5512b637442a38c95007e0ddc0ae8efd18e2211c3f19169069e0f346de83a91b8e016c18e42ff893e0022179c00924ca001c1bb844b05e60e0c6a38a33071e31f44c891d31132152c6a084d709aa256c3a78d4f0e7617041e68c6f0bd63534373862b1ab20bfc09f42f380124994003815d09aa120423b82f31b0a0e3c4ad81710e9e36b42a2873b08ae4404448917b108e318c77e8301075d115e0fd8a208603120423b8efd0bb60eca179c00906ee0bcc642856d132220848bd815d090211dc18083af1b123bf406d8c5c86034994003815d0896120423b838f12b605c46c88765108e195462e8efd07650bce2a5800924ca001c0ae84d5071e256c0b882f30e9e1a9c22b873b0b821dbc77e8c47108e1f9c44d83010bd60f3431d8c89075232323b7c48108ee0ecc1d785db8caa446c51042f3801201341bb815d09a6112c228838f12b649940b8876f1dfa1d9498685db07520bcc3bec0670b1702bc01542f3800e120424182f30b163292179c62b0cb237541798c728bb71354269844f0896120423b83ad0a6e176c32985050f1636fa3b7c38f0896120423b83b3075e19543b2ca1903f6291a3adc73307ae36c439d8d848e67309439d8c3e8cab19542d18ca480f3022c03c431d9b6237442a38dd10c7631c4179c5c109ae211c3f3889b0bd60c743be82f28e5f10a45284621880610141b8865b0c411c6674c890314991b76452807c8d6f0144026814486f31214240845106f1079e0f390e68d1f385c06c8ec68c7f0c2c81642e185c20c6440990731035189e45f94671d4118062f385bd0bd2217c30c4461899a112c2568ae323e61b84300853708c1178e271955c8b3b561418c452d85ce0c647288813102e13248f592512b261d52261d3270db909f6a4f827c8983377431f40158ebe0052206c38f06090fe60af87b4864f058419343eb8be61c6219ec1630d1e0f82132c1c104c90ab69b385e282b70d2441d884f2bde1262030c49d055a0a0c59d833d02b60182199c40d02990abe15784c30982490a157c6d9105a4ac20ffc2e706660abc010813d111613c41f584b303fe11d451743eb817a0b9c4149111145a56e451c4333827a222c04184f10872249c282849505ce20a471e8e5306660c4406d910e866755d4404842514710abe27882af14820c260028a30855f04f4445802109660abc4fa958914490abe90f8a42855b49342618b5a83ff129c6288365017a1b2ca054021804204f444586e70c4e4bd42598927019607fc1568ab72b12314436f8a80855b07d41728309017629b47758ed70502246c89641ff80424bd4205813d11161b9c313892700f656e42b989e0804304f444582ad0c4e1cd418482e7147200849928845087207fc18182c721110086212813d11160ccc157834900422b2a199caf114e256dc1ad937906b2071c00987ab09150abe85f8439019650ac77742ad8e6a13c40028332827b04f404887690d6e13c40028a410ed204f404884f10d6e0014a1582e7055e04f404887690ec61adc27882e7000a500c5e38ad907d611cc1fc413d86120ab40978c4d09e21adc002813d0ed214b421c85030876032ca158ea91d5e07d41888ac3269a2aca296c769055a1adc399813d0e3614b4a15859d03ea2b0c0a6910907d51676065942b0e5e1cc414b83090c563b447678ec3084a104c1598305134a2e3c76482470a6e002c76988850b3914b6156813d0e5e1cc426c812f295a1d6c202864d1d420574296475ba95a5254296c52d0a7205c4750462382e214b209ec4d90ed20ab409786b709e2199c32d86710e66188c23d84b109561404200813d01960014a158eb51d660f3475c473385a6482453e46238d6e13c400286710cb6199c3b482ad0d6e188c39982bd09b252c4202801b124a108411781c68e67032ca158ee708262902311c6710a0e196c26c8769004a1014a158a410ce2196c3b486b708263bc430b89e8855b1adc3b495cd055a283a157c6232ad90ab635b82e72b9a1c8c9ab912b02522334401873309d60b1c8fc8aef260226fc15682af03e61a5c2ee8281041a063497782411d420714538813b1f0e32a497c47338ec61da452b442d885a439a35bc7630ed21adc199d18d06651ade3b48a3886672af455f94d1066628ca356c6b307c1189e51689270e3a27741058a248c4711cc0a6910725c515969d08ab2893744cc24d830b25b9144e14d829f202510b633381c687f30be430b92fa86f301d401543238afe1ab218ecd011a0e1cec67742f389aa134c3fc85131b190aee71e8e590e76395a139ca33084a2d4212fcb63084a2d5a107c2f31cfa3b2c06a901a836f10941a4957f09310066031801882ef1dbc0bb8e5b01c23aa20bbc0db2a8902ce6708f5d1d6a)) (q (ReplayFast.packedGroup 6 0x18dc825904d0c5e410213fc52504fd06863a881a10e95028687380a103910bce2a6854f218109460ae81611d41092e46984de821700440858210842b12cc93542138d62105a108c145027e518426541dd8ec61d420e6c1ff252902568ba8094832b2d342098b4e83233afc06a8e7682f31b7c259871682eb417c44a8e8482df013c840415982763cd2079c213143503962f8814c8117022c0d140a590960fc2045c5d50b923a82044d4fb2b7a445a03cc063005501460728c2d18720f34618400b889629c426b84d502de08ec1178079001601440448d471a8234ecac68a3b07ae3064932808b000d0226079800b00a20e3c0b7822f047608d426b84d50896120c0448a150bce1d6c50e9265259e001c1628cc31402365c14f8d6a811303cc1bb816f046a08ec117800b00a202941888d850a8e05643ad873307a2038404481fb1b1231740658437146d03ce0b78235047608bc0058051014a0e3c0798a2102b30c4409d8caa81e728841888d8501e63092052cd6d1ae635f46ae873b014a001c9328c2101e70f5c51d40a589ae13540c6808b853e0b14508400b80f205bc117823b046a0ddc0ae84d5089e111c39a874f082e06cc4ad8567000e05640528d6d1a7e35cc6be8d5d18420cec2a58685053e022c01d82cf1016201c3fa9169116621f48bd800b042a0d4435185c70b8a063c07984550da621740e681cb2531029626a816f045e08ec3a7815d089e105c11a80a50906121413d838f02ea16946664175871e120c23b87151999029626a816f04761d3c0ae844f082e120423b857f02f1014603c838f02de08ec11a844b0906014400381b31b2237446a78d79062202949678cc2814b01e402880070366353c0b782351af23644188823b1ba2120c242822f02ea09ec1c7844b27b63734661807900a2001c0d98d4f02de08d46bc8d91062208bc0ba8483090a09ec1c7823b08ee1c544898c6b03ba276a028c483090a05bc11a822f02ea09ec123807902e208ec1bb815d014a01446b68d7d1af23574342829f05fe084478387f71af61f940c840a59aaa351c6a08d3b1a9e1a142a5829f12b6002c1088c1910421fdc045803b069e1f941e781951ab235342dd91a680a305bc1178483090a08d40ba827b04760144240847704a236444ad8179031a120c242827b09ae134c228857f22e20294302824a84a3120c123838f00a2112c23b831104a235ac6b3895b05e61c5466142f3831a120c242827b09ae134c228857f22e2029430282f284a30c4414f800b116105d603c838f02de08bc11a84d709aa094400382c502ea256c6c88d4f1af20e0c6b3425180f20e3c0b7822f046a06cc6c88d4f1af2359c188830104a23402180c48108ee31945fc83b285ff120423b8bff076505d60ae816f046a08ec117807902ea120423b8c6502f10bce5f680d718ad092e5f880d718b905e602d83b282eb0e3c241847702ea1c54666848308ee1c5426a84d7031a0b142258d6d1afa357414f8a0914221a745074175831a07141c78f0702ea0ea40bc8c211a7e35cc6be8d5d19da35ec045833b0a961a142e195db0fce05920bcc17905fe092c1798c1085ff135426b818d058a34ec672829f13d90bce26a84d7031a0b14188824b19d233d467c829f079e2c62125c3110396276a0bccd4102f230920bac24b02ea30946778bf10d56364a125cc2119da2fbc3558d7a82eb0e3c12581751839092e26a84d7031a0b1414f8a01062233944f641759a7603745f6407982e20e3c0b7822f047608d41bb815d09ae13542418485093e06ac0dc8007058a1d3c0ba82f304f601e46c88d791ace340414f824b13d90bce2bf817d194901e61798d8500f23092179c483090a09ec17982ff0e760de403c8c1d060230421bccd5f19ea0c0614f824b15cd0bfe6d88079187d0bce61080791ae505d60b7823b09aa06e43a784d7045e06ac1628007093e08d41bb82ff05e605d217fc48108ee0ecc5ff816e85e7120c23b871505e60bfc03c8c3f183a308461a8733053e1bb45a542ff8906121413d84770e2a36c46b98d5f19ea36ac39d824b0dda2c52179c48308ee1c546c28d971ada363461283d70dda28e20bac16f046a35e41178d671a02092c241848504f608ec23b87150a3227f20b7c2f3046e05d40b7800918da35d469f417589ae118c26b82ff02ea001a17fc37705e615840b782ff008e08c40ae845102b200246368efd18fa351c69d8d4f18a603c401f833b053e0234aa487e30f06015c2c542ff871e36146a08d91093e57942a38c25000e0f5c68985c123a6226439e85ec82df0bcc11b823106ee057426b84d502de0bfc00382c500123bf44ad830107520de46428d8518ba36446c4803f0a8e211c1e6939b0fc50de6003823106f20a7c62b80db1ac50de60f9838f09aa135c11882c5046e28041888c588603256c1c7830106f2320c6408383853e0c721bcc15d1dfa0de41c18d5f1aca359c67485410b8218ec0ef4383871e1204241848508ee0a7c1c1831d18b50e0e14f838f28461f8c3fa87d9040a0e0c18e913719d90e0e6bb824b19f90de60ae804708a21df218ec31114010c066c68d910c7614f42e081df00b633ba17fc4d702eb49940a1416f82ea0bcc11b84d709aa134c0b7926505fd05be179816f046e22220b7c4d509ae0bcc11b817509a605bc17fcc211812) (q (ReplayFast.packedGroup 6 0x5635c8ddd0029181e1c792748c0b0e3c08e81ff02a514669248a8e89d3047451485f10a324ec42718b8488e30474040847103fe2e7c8c68ab088e304740fd8808868b2cac09487232af62aca198c14103763d9a166c48109a632e46cf82cd1a9906560698cf6823b0e3c08e8a29169a23a454f411d871e2d3408e84e9032a2a7c0e9c0bd27aa185c861411d871e2d3408e838f03a62d5c5a6892716a6179c6198bbd153d074e1c781d306621b64aaa8ae886630e3c19889c5162d0cc6aad81d3871e2d3408ec1d316a904069cc82f108e103fe21984451f6903066498a8e806b17fc5148467066200d45cb90f310d6453c9ea8ab4806b289c1c78e4f10de4944436859f10d647ac27284a3051e085c07f86970d421a6c120834501fa27543c0845b023a1b5c19d803513ba201430a8125018103fe1c78e4f10da46f443591eb0e3a139425188bb056e1cfc07f81010676151c1a289d50f021b5c36a85bd0183393c435880526c6049c4ee88f901824b42198ca2908ce0cc4879886b229e47ac93093a114fd0cc61988af68bff17c4aab85648be344fc5144565945217c42b2886a8be343a45c245db9a6e1d022c5c1c10b150bae17382ea827b04f43b944e9871e2d3c2ed8b8b03fe2e342748b9116fe452c2f38bbd155d13a61c785db17162d3c2f88b8f05ce13a4aad8b248be30e3c5a7918d155d176e5bf88e9155d13a61c78b4f235a1efc3e391bd11ce176c5c581ff171a2f7cac78af508ce55545c48b9109d20b1caf891f88bb70e3c5a791ad229e21ac87984671711068625992f30d7211d40d0843e8b87197c33085c28b8f010c02381c8852b0e3c14a45c58d261a341214515825e41fa0b2d0931fa600047f440038a861454442888722f61f2c0b280031171170e8488e3d07024262250c12f08d10f3e1e789ff094211d44fd89d70b8649244fc44a1871e170c4fc89ef079e27fc4fe84a10b8a27ec2e385db13da1c4c34b89d7139a0b9445e45db871e0f3c4ff89fd0b8627e44f787df29ce138421789f7261627c22e3c38f193a27ba2e2c38f13de32741c785c313f227f44f78a7d1a65170e4f984f10b8600144fe45c3871e27cc1e789ff13de23bc3af81ff13f60cdcae189f713ea259c4f88083169257d21e7c3cf13f627cc2e1861113ad170e1c789ef079e27ec0fd8cf72b32229a1e7c38f079e27e40ff89ee8a9b128c1c68789062237fa1f2c5632b4d0f3e4f988e913ad0eae1c7825f11961a7413942fd871e0bf2166c025080508261d586dc840f0274ad841e99d3a3be40688e5683af058c12141bf85a60af461d417b999a38ca070c5432391023661e82c880b73e3402d8081871e054a02dc3e500b6409c84a80e11d1e036c77080e30119016e1c7805b2142082432d90a280b7016c84a817b01023a3c0df80df03d238ea0dfc0811d1e016c84a80d51dc1020602d909502f6127c813808101b63b82040c081011b2c4c71d408182f6127c81382cd00b7171c813805b1c7602047f581d701ae3b8406e8e8f071e05ec4ed926503f640142e181bf07c6032a040c17b00b638ec2e3902701ba3a3c02680d71dc20fe40888c0e80b7016c7f5808100c6171c8138207200a170c0e2817b008e182499a860706ee0e7484d83cf211e15040ef405b80b605ea040c5c7040e40140bd8047204e3b84046854d1fd6546c0408377073a426c84785411295153677090050b8615d445b420782f6499474785c7204e30bc0698ee083d3011c421417b8a9a3fac10381c903d22c4c0bd8e3a8a9b07a41038ee9039105ee10381c9204e05ec7ea915b239e176a1f2c40b29c1081e2e3817b840e05ec71d8c2f03d1081e7ea854d1e3200f40f4817b1c7618240e38043040e426c84b85430ad222e43e988670b320ddc99a420787ca1f24103454d82f638ec022884303d10f968bd918b03d2401448988811fd5081e8d18fd482f707a47ea8033059a409c1f2891302f63fac83091a31faa07a43e4918b040e22b21f2d0950c12426c84b8543125105ee16690270a9a05ea166c0e3212907a677081e9204e0b3406b8e3a859b07a48138ee1059a036c84a42cd83d2409c7708fd507ca3fac02f82cd0fae1f2c0b5908f073a020a1f2c5c5008607a48138fd515b6546c84d8377073a150c60f908f110e0104a7841e98b8a3b847ea85f11c76010c0d6900502da1f8c8b187d903d242544e18feb15b6546c84d839d0a86423c02090e483d33b842e281ad200a05b43f3886903d2170c2f88e3b07ca301c84d85ed0c5618643f685751fd517c603b8ee10b8a3f5471d80d9212a06b4802816d0fc6458c2edd2332136265c0b5908e8b8b176c2e245ed871e08222edc1c90b8f0e3c89890a286bf0ddc1af45c59dc23a3c06a90948ac313cc53884512195153633690a28a3344fc59544858ea24aec15d8a3b084a28ba03cc043012601e2241c46321ba436c318904688c7541c825862d0c76413222ec5270a6a17fc1284457a65606bc3b3445188fa4e02108c0cf021e0842223c44708a2390222ac447006e11468548385215d111e2238e3f070e42aa223c38108b9105e579925d16ed0fc650d925d13dd0f4604986ae879f409c84d863521410c1e097830687070f3451943798e3a1c8c591434f8526520a180c38f13b509eeaf4827a85731c742f382b88387027404981c285ff) (ReplayFast.packedGroup 6 0x222c32984b102861e3ca7f823b25de501a023c38f09da04ec6f886e10d221a2c6e9402186860e3c49380470872008432f864b0a360c1418182d312ce00d405a9325042e023420084d909b60b140d995b3048603f4072408d8872008432f9408808f008432f896701060e3c010864b0872197c282847b0802136c26c932125ea259c28d80470f3253ac0a1879b042e08ac0e6817a808f008432584390cbe141423d840109b207844b3803500f60e3c2d08e44804303ec26d84d90872008402394fb264a2bc401a80b1196602340f08f6b035e19ec30e821f0a7102361c78439008e53ec01a8021264a2bc4058829701f6136c26c882b060a091c110867f020a088c048808d252a389c715837f1c51088607d84d909b610e402394fb006a00849928af1016232cc28282070a7206bc30e83231185081e1c78c4c81630e3c0584105871e0b141618223060903ee21c80210a0a11ec99084770a16011ca7d932515e200d4a56840108061944a4a80fb020a157413c838f0606168422a410589da439c09d819f0b8a14e207dcc9f0bde09e2010c0470872199c326802101f6439c2f78105036b081c2024105a9f600d40d2843909da134c26d83c514de050c28081b50da2216c0828373219a37c42d9834481f7011c1c794fb006f10e40e6803703fe1ffa010c38f008e53ec148864d006a10e4010840109b2136c83d80b1999e0c0c223409b801e16cc24940218ec6256c01080b106e60dc429c809b07f6120423d843909da137c283813b0b8900861c7890d004223da058c38f0872011ca7d8035052220ac3b1864d080e1014468837306e2136426d80b1196623d448682c711ed02c6246848f08f6256c2f785f30ed214e4058813b0b1629dc110823900ff0cf407d40478872011c021843f0c9a01fc023843f0c9a2c4c4e9443f808e17bc21f4047887217bc0239325256a020a023c5ef0872199c32681a508d2011c03f89d3256a56d403183c5021e13d203fc07f266a0dcc20344698cce439c32685f308d2004c02287ab035111a6617843913a6101c1b9807e887f1fac2f981bb087219ec30e8043264a4ad499a807f003e0f8421f821f094110fe1c783030b4210e48188eeb01b642d20e6c38f03990f8e73086651c090d161c7830519be111a0a9c38f02a60502105c3b10069030e26c874c814b082c26480c3041612e496984c50f8611cc0524339aba63d6209ec38f02790cbe9bf803483e32b3c332882a83035174295857f0aae0f820a7c38f1555047617193ba81ff179c02d40c185b21daa01ac03503e2053c5148e1501fe06041a2818101fe0474060811d228e239c40e82db03020a244d54181823a0604197814f145207fc2388826865f053c51480ff023a07fc5944181806a07c40a78a291c2a04740ff8b9e829f0e3c0c0862b006a130c19790f3029d0cbe1c78181006a18ac26193fb0302128c08e80ff03e225444a98b2709c243cc1739247258648dc8f1920310d621b447287550c1618340918125024e4d8c2cf86d5067204fa0c0c18109e203fc2744181871e00d40c080ff1652130c3358b92830311d401a414f8c0a03fe01a83e303e24a0c07e935128de047417580ff17262e7c70a832f145209544fd40ff823a07c401a928301fa0bac0c083e328de03fc5c28e150eba07ec0a781bb1eb903fe1c7811d006a07c40c083e328de07ec07f842b1eba3ed40dd875d0ef1060601a83e303e206042228b8309e238540028b9e87c7047420d85fe830318ac22280ff823a07ec01a81f11c2a202201ac49b0a321b7c21f84b307c6085c147876103e204bc0a08035025e04fc082804b019e060201ac03501fe262c32a892083030a3c10b86df025e162c10d85fb030211a228cc38f0a3200d421f81f107c604bc691840b0282029c4fd85db14fd14661c7803501fe07c41f19351025e04fc07e871d023a470c61388e10eca494424e9536893714641c781f1087e00d43b9948707c604bc09f80fd01fe04745cf849b1725146607f81f10caa04744b28ab2887f03fc5148e4f10d647ac01a8a2b01fe047416f89dc806b0f8c01a811c81ff0f8c08e80ff006b07fc2f880350ac903fe1c7843f145207c43bb80ff174110fe1c781f107c604bc691840b0282029c5d085db15690f8e1c7851903e2181c691811d0c3210fc1f18637131226345948b8326ae0b1c08089c5102a180646686d70daa18049804637823a07ec30a91f9151d18665968519023a2e848d687c711ce4efc55a4607823a28a42f886370cc2186423386068c3304742f886370cc2146451482c71652119c59390f310d647ac30c4661823a2e8c1638b2a8c6f0e3c28c877703e23e4a28cc519071e07c408e81ff0be21dd45d192391655146608e81ff1452119c28c8a03023a07fc3358a288a330474593898513063cbc5cb41f183e204740fa89dc81bb0374746447183ea2ac20f8c9dd0a3204bc238811d0c6e28a40ff955b145607c430a8d4915f907c608e82e5042e02ec0a687c30f8e1fa447381f124f2063438d82c48cab185408e463788e2047428c84f1006a4924515461985be2a3a303cb2d0cd62e5a302cf31164d146630286071652186428c8a288c3311c408e8b29242a2b74aaa8b2d151e1856af982de8c0f04a408e91f90e460b9c238935710260c641408607145200545d0957b1569))))) (q (q (q (ReplayFast.packedGroup 6 0x6d60e48a6321cd04c6a7d803481f7044410b821b094103960218144819b06a40e3402f864a00ba061d28721d502c61b58034815b0a543508f72813755bc01a40918bda3502046c4b10069011ea9a80348053151439d88970bd5008625883ac801b00340148021008e00d40468ea1038e2c4c072408d808e00d4445934b124e12c41b5800d0052008421c84ed02c230bc98680e522321dfc2698fd10392171c30e865302760eb40468065114a024412186930489024682d8461138d02362c5808d0abe026c2068130811b0874121404786ee020c006403784f2345c242400d8052008421c84ed008e0244046800d0c3602b44938037016200d42c984a500f6030c139842506f6112413c86cf019a4f52061ce111c6e05a43e7880d1ca60b2432d8297034502c601a8685029e01ec05d82f917ee37b472083fd123d00de0238927015a00d40468091087200dc30286850a3601ec1a48e4b22ba391a01bc0ad006a02340108439018600dc3b1932b169202c201bc0c3015a00d40468047012210e401b825f251d00de01a84a500f6392c1398425006e09e2061c927015a00d4006861b011a011c04880290042194c32b81a30836115403d95b3057502b6006808d0052008421c836b09621ebca038c79009e0722006c927011a011c0488021087206d426c80fb001a259c33981cd2b660aec22a400d804210e402381b509b203ec7e883c309b6249c0468091005200349a58141027e00d405680fd00f619dc06189c91cc21152061c58d2b66115495d8633103e09cc1d586850d421b3c1be400d804210e402381b509b23f441e183c509b6134c493809102c200a42768501018606b4336814329f607340ee8407004a1e6c353800c83bb0f141b9885a8187072433b813b0186123c1b9858b043a0992061c4071be215ec06185230aa6070e372824304ba0912061c45907c1023602381610052008421c84ed08961f34255932525ea02341b587af23820d54329866d0b46274c0e481c3027637c404d89c72b4d023621c9325008e00a4010808d0392196c0da93e71fa1023621c8328808f00a401084391d42071c02387cd264a19b4a7d8736808f00a401081c70872011c9bc804f06d6346a023c02900423a84023866d0cb61ebc01a80290042071c21c80af296202c426c84db040d011e3d78021039a023415d81dd008d023601480211d421ebc21c81c70a1604dca59803501861cd4ad980b1040e023401292090689030e21c850508f652cc3d7803500520084750828d0162195cad980c308010a3620d804783fe115201bc2f9051900a60ae8021087213b402380370052127c33b861b07fa0ffc2108b1300d653ec2b08035016204bc31140298042011c01b867d071e53ec031878f172a00a21c7c03729fe4cd42798035006e011c21c815d004213b4058812f28de1eac1f5838f0cee18741fe81710a650e3e0d58025071d19f601b804708720084992850b12ce19f453894ff004a00d499a81ab01621eac1c7c22f057905f61c7817c8dc30e3c83d41bf871e06fa1bcc38f06f109ee1c7827a882f0e3c20b43f1871e0fc236cc38f1bc50c761c7831c8da70e3c3b240f3871e03ca356c38f22d5069e1c781a68d4f0e3c3ff425f871e097a350c38f199909ce1c782728d370e3c42b4693871e3262261c38f09851a461c787dc8d1b0e3c48a4685871e232a33fc38f250119e61c792ec8cd70e3c6064661871e1bc232ac38f1a4519461c795aa8c970e3c4b84637871e25da310c38f143518661c788f68c1b0e3c50a4607871e2d62302c38f16c117fe1c78aea8be30e3c5af45db871e2d722ecc38f12d917161c78b688b6b0e3c5b245b3871e2d9a2d0c38f154515fe1c78a168acb0e3c58d4537871e2bb2295c38f1639146e1c78b6e8a330e3c3bd44e9871e2daa266c38f16f513161c78b7689730e3c5b8449b871e2df2242c38f16c511f61c78a1c88e30e3c50c4469871e287a22ac38f144110fe1c78b20880b0e3c50043fb871e2c621b8c38f0ee50c961c7877686470e3c3bc4303871e0c0a182c38f15590b0e1c78a8c84f30e3c5504223871e2a92110c38f154d087e1c78aa883c30e3c5bc4181871e2dd20bdc38f16d904161c78b22809b0e3c58f4037871e011c0108439020a19dc30e861b009a057401b836b09624c341d68a710ac60f848fe821f060a3daa01bc083071e00da082c04d087202340d5838f2b9103ee3b1874c811b136439884030c425022026c04d01ca13cc023843901ca023401a40e59116196c88c404d808e008421c86770c3a186c02684f3006a10e4046c083016101360ae836b09620eb453885630d5a4b82023c43925ea011c02685570b6a1e4c2be8406809b013421c92f5008e1e4a026c439009a0234283847b14de1002046c38f011a02742ab815d004210e427680c52b6206ac1b9806b09a6136426d85d91fa219e42808493286a16cc1f0869118bd0236026804700420714336808308724bd499280470042155c2da94ad018656cc26d8143039a08d4242404d88724bd40238557004213b402692651f4a024c33c878f018a56c403584d309b2136c0468501064902361c7815d08724bd402381810a0e04fc23e8c4d046a08bc18185a1039a17ec6668e2e808f222c329843906d6100497a800b099a057429b84b12612101c1e2804709b6) (ReplayFast.packedGroup 6 0x18c0338145046a04bc1178083086a01a61818daf04ea19ac53d8eb08097051435b8141034a132c0978dd900da0c0c1a28c16805715bca2b4021804232ac09d8c850896001c02d81c127fe361401587011b2e15b43698a331a820f347d28d8919aa140c10084448057112c9ff8d850a8e16dc1bb800b19aa41746cb918714ce364c39a85bd02d61f4c44d85eb0c620242010c021005616dc02583a509621c647c4404b805614bc0108cad00961134056800f2869012e01585b706ee00840e08cad000e016c9ff8f870a8e01a49d9943500fe3c9c0b3848d0646012c98481390a0e02b489182471bfe0dc489491131f1e076c79c8587036208fa034c52f00d101fe2db94370a0e0c8a034c00f0159012e7808f871f22407482e86d31e4e3e947ab402b8042070465687090e161bf47b9802b1e021b7408b8dfe8057001c01087090e161c0437e8ddd015e32b402d804b02721b746ff806927fe00ac283807f00f600d203fccad0b4a1ebca1b91290312180c7c78f390a2e3abc2de8575210222dc7a34069a446265c1e291528057008437e8709195a012c36e93ff0bda37fc3848f570a2e1b4c2ef8445072e0212010c13b00421c04ad4870b0dfa1c2405781c100d23e942ab8c7b04821b74040870b0f8a1bf43848503011e1abc3d7829d01f201ac01540698e161c041224021827602bc0e0852f0b6e0da432880210a3e154c2aa8557064614042818da900d2308c68487af10661abc34d885880d3140409d81c30db9008632885b70a5e04ec0e0800700b616c48d4857b004201a4ad4839f0d2e003c04084f10d420a547899063296a38b431780e30d5a27ec08c828514a501a62be83230a020c6a010c57b0411001e07a81370276001c010806900fe154432f81bb12b602bc3cc917d0e921d7c13995a7232a16dc3d78b13223101fe32f81bb0896350466c86d30ada1d2438092be80d3020407a402189da0202003c07f000e1e6468c400780fe03d409d80690042022400387eb0e32400a003c445074e1fac00381ce81130084034807f01ea07c40448093096a0c8a044c7190f32400a010c06901ea04ec09b81bb0a02140c01081f1011e1144a7d815f07a10086960808306de057c01092a3052101a60dd895b0cca19340b280692582550404187eb00ce02220b2c66501ea06ec0f88373011e1144439850f08f60dac411406981ea01a4041415f8902112c66c83ac80d301a4021866502764b04aa0836f00ca50bc1d692a30a1e0cb40e595a680d3010c332959119b25504034816480ff03d40af804300fe1404aa08083096a0c8c0b2d42f004d01fe0af808302be01dc0dd895b00fe03d409d80a702ca102c3328503073a33043dd81cf1a8233bc6c28cd5257a1b4c1fb8910839f010c4ad86dd064a1d240eb85f90db60c8a0b2c0f5027604dc0b281cf03b20dac95183ad0a1e0a46ad3874922f907660dd895b02ca073c0af818d01ea04dc0ec92c12a820dbc01092a30a1e09cc8be41d98376256c0e7818d01ea04dc07780af1b1209cc19241cf89da13bc0778d8a82cb0ddc03f81bb12b618ac0b28cd71a86363c21e8cf082cb057c0218165075a123424086dc82cb19340af80430376256c03f818d01ea04ec09b850f20d229643a480af0dba1be401380898c560ddc0448257039e277c0b2841313c1072e37c802682bf03d40f8815f0396024c0ec83b52382220a049c6651982024a0e5c15f01ea07c403f813b0a0212b466c832908161994148837d0da6072c3a4868282bf03d40f881bb1a8635040af81f10126023c22891c11045024e09d81370cca140c9b0837b19b101fe07a813b026e06ec03f8d431a8245d49f081f10782024c2479459076a33642ad86652bd629621e0c1f102bf140425a84ad19b20ca43328322812703d40f8813722ea057c8ff8011003600741b792010766124c33285030ab615dc191407fa7c2057c07a813b026e07c4049840b01c607641948bf117e601fa049c0f503e204ec09b80930cca0a440fc86608127057c0ec83291b16362403fc09300da07044398cd90ab645d4015848f06da01fc52c4291827604dc332850319824af41488cd907320dee8df874914b10a463328503198204ec2ee80a70f760df4a9083c105261d1423b886d033e20e41dc8d1083e300d414881f1125e0ca207ac1bb12b63d5c79383c30a2e37fc2ef80330cca1e647a380f51f16150c45c87c90fa6462c43288670f423ce49168f8f0c6a074460f851121fd03d60dd8f57078637fc2ef87991e8e070428b895b1e4e33ec7c3816b0f920dec1bb83a5072e2b840429195188a3e3c2b58f38810b32b4655870b0e021bf480e8ddd010a124c07a858a86f71994915837b0b710f0e0dd8f5707862c4c75780db2aa23e221e1c08307863e1c4ad8f271f16150c0dd8f5706ee02bc570816b0fa6219c60f8f8f0b9219341e3901d0e92174a1e3c64d195a32ac09c83c5078e403c3a284bf064a4c2489443c59f124d2438c43c3808606ec7ab8291073a3e2406d88431d5d062623f852503110eae329879e871f151c1e6882513710df6a94851886f711143af84be86e7082c0f8c5c303e10d16117823504ea06fa194c3b1105600d217cc7cd14e10aee31585ec851b47340b542739d42189c3a284de84bf0e1401a421d8b4a258a0eed23d0e260c8a0e6d30b0069)) (q (ReplayFast.packedGroup 6 0x5cc24e82e702421ec48a7814d01b6034c88d82e7093a04843d8914f0292049426484c7097a053405c80bd016e02d492888170f66167c41c91eb2b321d5418a86090ae21b5451b83df07b606dc2f485e106760d3401a92d12232268a0b9c52d08f903e6147817904320852060d24d0f7a048c263883b230a050a041c08302f6013427884670d59020e523804d09e200c4041846725de1a5c06091ad0f7e46f40d08bb515de2f5a041c031009a0b9c23394d925de4f9c4228371068e1a5c053932512ce27442058bc5229a2ed45eb9597077613ac549404d81f205cc0418a4d09464b34435804d03c205ec83687ad26a219e20b9c083149a128c966886d0b3e21ac02680f903c241b47d487ad24be19e207cc083149a013402e8a52810701340188a4d101e2f5a026ca4d08ce1a1c0268a4d21e621ac8a7811d13cd01362338a4d006213340bd8497259a020c435403183ae00c431b808310d605cc10f871b0e5a013433c8129233a1efc113875f066e05ec2f887f30b66259c01a927d050203e2113c21f0e5a19e4018804d233a1f1c473871b261e078210fc031010621ac0b984f10d5a1d7c94840f9802a03e20ebc0310f62020e8a7808282e7293487485f081f300c4526808121e6354c0bd4083a7aa087a018c083006203e4526875f02e627ec1438a6d0b4e2b520b9c083006203e4526875f025e1b4439693ad042e0444103859702a20a04536866111b62b520a8c6b1042e1bbc2d740f989e24974191817313f5020e04184f1034200c4041875f14a503064e88b46810729345068719018100c619487510bf248f43a58729006229340418fcf12b605440eb828b0342294caaa94b309661b6c1138ecd01f2133a0d0c00523b62cc2041c031149a03f417584c301060a0400a8a5281070ca401882eb149a48f433c832d2aaa068417e8967006a020c03d8e44865b2d1c5e5849d2439068648381a080630ca491e867909e2020469e803101fa4acc4a643298652128c2788081065a0cfc941813f0cf234d492381bb1ece4acc1c68120867f0cb419484f101021a5c07e879111763eac19f932b0cf2491c4a6926725662b8424f8f34867f256c0dd8f35256625541a9432d865213c40408697284a0514a37874d01fa1e4433c88bb1f56491c4a6926725662b840dc8f348653293419486b9176a0cb425889670a0a2f1420581d315a90cb65da8035084a01ec2b98ad486531a5c4e8421d86da0872155c3291ca509ae19f91ec84bb10ec01a40a58c2e029206cce9515723baa06ac0d91bbe03546f540d981b2037c731425b9dce3a4c0688e4081df124423f87150e921c5a066c113001e13d203cc63d0c5e407a00cc083072a0e841ce8c7b068a03d4a518049068e4c2c8cc907d0d861d3c26a801900f20a5437f86dc80f30d1c02494a301ea0d141ce83a1072a4c2c8cc907d00320a04361874f09aa444c2908c7b239601e41219541019a03f403b813b0a0e2fd41498a7280f3097412d40198d8608fc1228c7b0e9e1354291911320d609ac8e580f709b2149c28f837700321d8c5e480fd09b20204a1280790806333c5fa8f9703121e2a00cc0770646141c09d81c9038e07cc00c82ab080603bc1968ccf28510cb633c836881df03bc18d832d08262f121b4c735216242dc67390b2868b41a498595a4841f083c37186a0820700fc081428793f60a0c14381e082cb0ec401a834506d2059470f436986fe0e1c70e4345876200d481c8e21070240d2196cb33176a31045d44329a19e0e1485f431da1b6395c1c290c481df03bc278831b2aea1ab218dc42b083e2ea4aba860684bf0ec412f429d881a085c1814291886a00d2142c339206109f6253858f08b509ee7918df301ae3a8a120ce0d288e3d92104c61911ea0b1c48642019302383a001cf5d1f623eb47a580031e5507c636f837083bf28fc52a8a3710a628320ecc57d0af2101a0e7cfaf1f6218c47ae41c3825e0b120dfc447041506961db82068337258c01a418989c24baa0b8cdef1dde0e1477a416790b613d20b2d033070a40e20afc4670a3104661d98034821337fc0718f5681eb13cc9858a7081bb259c01a40ad83f61b62044c53d03bd01fe07180dc80d301a46ff40658b820a7c03240699bee37ec7038e0d1c121704032c63b0051012e0e485590369002e0a28089008a210c032804b2a8605dc056814514de012c032807f0112020caa18177074e0424022807d00ce06940e481c5045e002c0b880f500d215dc0134069833601a2084d30d064901fe0a2823500fd03d636e84d102a502260448c0b1bb2051411a81c921ce51bc89e40ad8cca0c92049d1d508a90226a37828106060222048c027274d02260d281450122439c1178089019e216a048c145021204346d78dd900ca012c07e809d0ffa01b422a862108e24744234827d07e102266ec806d28de0222032c04b034a0514a37814109ba01fc35b823b045e132c3a5874f03660d0c11a80651bb201b4035827b05fa06fc60b4065828a01fc35b814109ba08ec3a78235068606cc3a581a5099651bc117804b00ce019413d82fd037e0f9c7ba8f85063a3d6203fc14109ba134426b946f0141012e0a084d7025e13b426e80a1028204bc0a2822f046a01fc0258dd928360c0c044cc1704ea29ea03fc07f010b12c4041407f8a0e05040d286b70996) (q (ReplayFast.packedGroup 6 0x3e5c7bc82b11eda4e3c9a887c90f9e278c3cb880d092e0b3c39d8fb325421c0c102890113d1016e0148007001603c405386210c1a03cc8748f2b1f5e21dc2a487a900b60a5c18080690176039a034c0f101e63e248da94c680b703c4310860d21d221ac8a780bd12920c02003c00b005203c405385dd0f32001c01081fb03f2188430680f30bc6138c7958f4b10da20e436283dd077a0efca67816a800f002c0038799038200a41a0805b19b2112c0309351041208440268c7b08ce043497086b30a7206dc43988a50dc60a54695405b80b601a2044c72f147501a67958fb51f46197c326816b0a9e3eb41348fb080b703c407981f519a610a44ef40298016256c014806900b63ebc7be8311011203c4079408992b63ebc212860c80d301a40448093888623aa044c63d084a10bc20c8021146a00345184069805201a404980f101123dec7d6831101e50226078800b012600a404480db196e3de4188860d0c42138c874886b018602cc75a94a3108e3e8c3f283c9101a0b249c582d08187002c049802902ba03c406d8f790622183431090e910ee1ea4436859f1f6a02242e080af12b61adc05380b51626039c061870900c20eac2348471039e3ec41a5811703a247448c440c39ef2045c782885b021a030a06dc0e301b603cc1888dfd16263ab2078c08d0a0d024e0058f890212036c5898eae80d301a40058089a4ca3d2c07180db1bee2c4c75340698016256c2c6819500d2022479f80e301b637d45898ea48113534c2c281fe805308a401440698b820222014c00b12b600a411a8d3924ca3dbc02d8f4d00cb070c14f80bc8053024c11b800b01e249940148fad1e963ecc0328f6c805349944ad863d01c6036c0348b131d563a9c0148ebc81e3024c0058f8b1ed23e2429e8237046a3c0407883e51e023e1c80e83cd0205024e11b800b12b6155c11a89392b4e024c02d8f87203a0e0c7c440938016499411a8d39038602f411b895b05ea038c06d8dfb16263af475c800b046a08dc4ad93710e76024a17acf4b053e3db216ed2830179073e0e78d151ec618f47df42c38606056a12ac8a52b3907fe5fe80b280530a7c2e0802883ef475c634419585ee19dc010415b87ce03b615e80bc818701341964007800e3e4a05ec1951416128c06180ed00f600c405e83cf080a056c0108475038a284466784e5259a0e34647886d05ba472c08b833482b70654505840502b643b20cac0c301da01ec20281ff0042570c503829125e60652076c40501da030c0ff8021017a0f3caaa8195942218544ec40ed880a030c50584a301da008423a8a11259a056e435914f023a2762076c40503f6282c21990ed10ee1ea407680a710de49442518081139e0512082c4430162210c03e840309a6229205ec24714f602f492e8a0a817b056c08280c30ed2003402383fb0aca02f4199415b820a07fc12a410580420414505825509463bfc16141058042091c0618a7b067e1ef417a883b114e15940ad829101624bcc0828379249a4c4c25e84c7016a101c1fd8609032a21820adc33f048e030c53d87bd0f620bf4218927d24ce421414080fd002a571c082852b249a131c0ad83fa818707dc50580c3087e333c5d641f7818610fc278800507f5011e12e80468187030c1ab895f12c2282c0ff8021166610ac54d93a1023a02ec3d188a70f8e11bc47381f686af030c50581ff24e60082172c21f003200d2061c4f1227e030c59e90f310d621dc8a787a9166610a404083571535030e172913f16962a6c17381f5166610a40618281133d0b961b382e506d6283a1b6c10d02850dae02e8a0a85cb0d9c172836983fe0082172c2e506cf1c7421f86cf23c20b0a172d2730c2a2a6a0fbc1f70c220b943ab87211926372432386450dae14f42f2920e86b701ec14843598cda17b21abd5131152048c3f043558ce217b21a9c021038a0d4a170c081027d0b762338a0884ef0e1408c425584aa282c7278877103a0b744ec425584ee282c2518d71097613dc12a87db167e119c5a5427794160b8423a8a0b05061f540e682551416128c1c58b3c8237205c40c92510f4e046c13b80ec86a708641a6c0b1043d0d162c6821e867f07ec90a43378162101a170c02103f60a0c25182e0865b00d49ff821c865302c420142f389d60d9a0e9c41303a50bae2438582812b04dc04a415b89d6056a044c63b0111052e0a5902a8313125c0c4413d827a009a085c54305e5005e00b810a85170ddc25b428786ee0d62113c37706b500d61da8034843f0eb401a421d875e00d210dc3570069086621b8034842b0e6c01a41e1873a00d20efc3930069075e1c88034838b16b401a41b78b4600d20d0c355006905ee2d2803482e716ac01a4149874600d2080c3a9006903ee1cc803481070e9c01a407f874200d2030c4ad006901361b78034806312d401a402188fa00c4041802100c227ea018c03114a90086026810100f600d4258807708fa020c2298031120e2954a688a5301f628340ef82c723f253ec4b38435004201fa07dc6df051e04bc10b86d10ec2466410e80fa820300c452a804d08fa052414189fb05120a040188a37120a242452984b302e628349ab8101138a0b1c40a88530c0105ce36f8907022204bc10b86d10ec2279c33085ed01f6086c9d080bb097e07143d19572829311f402680830062) (ReplayFast.packedGroup 6 0x3adc75d8ce71d7101be1f1873b01ae3ae202cc0d71ca9015601084090906140c220403584320082006c79d14e2158c02a82bf00c203d453581cb001a0164a5d829104ba075c01a8371238d00d6205810d25c21acc118893918f6140c01a85ed01960b0201ac07902ba256c24f813700b6073c249806f019a00d203cc15d09ea127c0578265001e031c01ac6a102ee537a006c1cb14e2158c02a82bf00c24b841188939021a03d4535815d05f2003403c8035091e013413284f480f3141497086b3046231ec0ae8c1b00fa210c4528371012e01e424f81ab27ce0c0c66782750d4206340ba407980f219da04bcb0d039e09d4047c12f060501e60ae895b041e14e2006c1cb0ac6015453882bf00c214149708939021a03d4535814903be01e41ac800c80f3197c0bf400d8a0a0eac1188c7b02ba038c24980cd0d4201e4010815d001a06dc0658097011e499400784a10d4229ec206818c81c708c463d84910af64ecc00689c7038a04440ae926509420c0c05e926504ea0fe4667808f01c61a3c80540e3853e144c71280e320ad06360c68ffc839f17442c083e0839729c42b18055057e01849708231010240649a89265058507160658096833317b4160418d831a0af405e829f053641420c8c6710041062668e80bc82fb097401041779dba035c7194163817a037e06f82a6827b066405e40eda3ea3a5206fc0df01d9042e80a8299205903de385870d02ca231c08c406980d2082a079c0f3049e0a9a079c0bd049e037e06f831e81b7058c0b09367017a0a9c06d80df85360a647fd40db82c605849b380bd063e0a9a06ad06f0536400203ccf1f00f23f8480d40478ec6011a061d55b017902ce04680b10659024e006802081230114ace4075809a01d2044c50518920232043c507000610c4046401b8036567203fc0d504b501ae667830301b101a621882aa80c70a5c395405b890619d4010401f946a007c33880030cb619b40dd841d00b6018c5188b13080d018e00f867100061074031405b80061074105805b006a018e0588a3080b70d1c01880611466416c0c480fd1a721d3c013401f814e00a4374865d0cde3f1c6878fbc803b042c0b4400781e2000c0798007050229b406d4007803a03c4001800701e63d5400f8a35086600840e28874803f000c214876d038a2fd200ec1c1000e3d5400e92c10416007c0b1852702ba53248cc401f8b16007c01881110d41007e2c5820b0422416c53880f6803b001c7aa80f1000603cc0e0804d003a007c10f803117ea10a443a401f803e000c079800719423d5c6518029003201fc04481d103963d9419280910e7616a47b0401d809a00747af8ca3000602cc1058df907f201ac4398f370ac23d8430f8f22805300a40038f668067109421785da8053000c02d800300c6142c7e180691f26000c24f81ad1e6a3d442e080291c1e00cc1c780931f563f243c8905b1e162e9435f842917e900a60148b131d7d00a67e181ad1ea2170424f8f350a9201a40108003010e3f1c339816d29461f9c7d5889b11f600a2043c65709123ef46278f4080d3000c03484151f8618e40be8fbc80d3000c02dc5dd0376016c37440639cee016e0c880cf01be095c70740298a920f3404340039f6a00a47ae80030bd900a6001802900c64b6c02d832480c700a4001837100b705dc79580631f46153c0208f890e6a175a014d0f1000705dc79580631f46153c02d8f4b0c5601a47ae8ea1068200a47da864d1f62000c0fe86e7027900a60bb805b00d200a47504069839e3ed4031806902ee18ac33380c30cb63ec49f08fad02ee3cac0318fa30082016c7a58f3f0ad61f2445c406380c6016c0bb81e51d420d647da41e580c60794014c6630051079603194a31c0a016c0bb8f4b005206ec73980d11d6a244c79f86ab1f6215e40f24063805205dc02d8063038e07e62ad9019287e05120e8c04d114a00d2031c06303763ebc0108fad0c5a3ec47da8ef7009e07448cc87cd00c232f419280b105c907460bb8f2b0a863e242ca81d1009e06ec7d782bf044e157c2298fb30e7614c439c41d180b605dc0e3855b057e0124475406380b605dc031842d1f69018e02d862b1f5a3d2c02781bb1f5e17040e881f92b3a018c0338eb5189e3cfa0fcc1bb1f5e3eb40bb8f2b1f6a196c7d880e9110e1f2c9c741d180b63d2c2e0804f02ee3cac7d685431f123814019923301261f4c7d9889b20b61e442af910108be4a0c09f82bf0e6a0824265804d0069073e3368fb482ef00a424f805b1f12051411782f5020751bc05e40699f5a381412f8fa280b7016c0d7802880b701a4081805b02130aec0e44103835600a2034c05b00d205dc0d5805b00d205dc0d78fb501873ebc0108e731e5600e47c4865b1f6216f40498fb317ba18a43c881448127152439d8c2b049101a6010805b1ce63e240348f5d23423ebc0d58f2b01263ec42de8fb50cda3eb4a5e94c3028a1f4c314889b0f22227439d8fb28127196c7da406983e6001a02dc1ad00533d74003c0070016029c014842f012500a601481f519a6277c3e6922f13c500a6310860d0f9a48bc2384007805203c40038ea1015a016c0fa80690186036e4ef842913c9030e05e8f891e563ebc1638549271e1f4c44d85eb0b76068a034c1f5052e277c4f2842921d23e247958faf1f6a21bc1868311107a)))) (q (q (ReplayFast.packedGroup 6 0x2f20f4c3430041079e05e841b004107963158528823f047c05e4133826602f20efc7430179008e01180bc83b718ac14b868c83af18ac9ed40738c5601ca0e8c6950179073e31591be8397165c05e41c7914202f20e2c62b0ca906ee31591a8836f18ac77b41b5852e29ea0d8c62b184506ae14b8c9e835318ac8be41a3856a02f20d0cd05017906763159568833311d4010418d8c5642720c3d1130179061699580bc82ff18ac0bf4183840e02f20bbcd81004105d631584be82df1eac05e41698c563c220b1c0bd0c563d3a0afc62b04d9057631593d882b318ac95f4153a6a202f20a4d179017904be97a8020822b4a4c05e4113852e067207fc72d017903ee3b4802081eb04bc05e40f3842e02f2074c62b06e1038e315832281bf310c63980d31ab1036681b8e23070a411a06bd209017903362bb857b0b61031e0408002812f19ec04b409589560202038c2bd02c501ae2ad844b19b2033200bc07104de0452000c06b0002031c28180170522097410a80d080d7036400b80010522031c065850304ba13b40f080fb01ae025406f806b0605037e2ad808f22f9036600b80010522031c065850304ba13b410a81e101f6034406b809501b20b046678457025e3d3a04accd9027604dc04a92290e8e46fa06bc44b19b203d2068c6250bda016a063c0c7002e03ec00091c7019e097414884ed03ae0784006946701a229d406b90e70286112c06f813924521d2422e821101d2333c07140e9822607c424940e381960bf40a440df889609cc8df40d7837607e2068c12f28de33642258d1d237d031e00b800104ba00841488215018e189423540c7802e000412e85ec80f30b1c07f400181c6005c0eb80fb0002112c0d0821b18f6142497084670d6600b403c822d01be0a5413080c704a20d5406d40c7815e31ec225827f018e1b8c0378137055a03cc05e406fa6a201ba03cc001002e03ec10d810d0a1231ec225800d0f8a020410893511a56044c18185f7018e01be6678fa0805b020480c4001800202bc0ac80e3001a0204016806f06aa1b02037c081005a00047ef815901c6005c10a81e1001a01e4730806f1f763f0479992330fa6219c0748fc50cb23bda037c01703c208540718159010200b403c840b01a2008410c86710196145c39d806f1ec10346040802d019318ac192407981020c9410c8659019601e2016c0011fbe14ec29080af02b2038c0068fc31e6a3f247c981690e761f3c40682cf052e06a47a8829b06063e82000c02d001a038c0e48159002e08540eb81e101f6147c0a9862b0432035c32e86710192032c0bb80d103d203d4000818706c2037c0c2807104e217da0a9c00d01c6054a016c00d01c600b20acc00d01c6157c7ef802d805a054e2f681c8820f0a5c18140d781c6005c10a81e1001a086401680cb0a4214ec2af8243020e035c0a9867102b203420a9c1c9027609ea06bc24302a6035c32e867102d21f4c040886701d23f1a0a9c0d70ce207a409d8fc281af18ac0e4813b14be090432c87390fa6219c2cc856901ad041e06481c9034604ec14b8517048209ec39c87cf101a0b3c39d8fb6819318ac32e86711fba427c53490db1caa459486e4001819239ec74f8e6703de0002064c1ed297e3fca016c017043218ac071821503c200347ef919903920044009802d0cba19c4064815d01a222e43e98867049a041c2a185990ad24382083c53d0b3203a42b381871fe503467608e1301a239e2071c55b020e3f7c086815301c6156c7ef80170432569c3a4815e820f02040fc40e3802e054c10c81e101c633646688011002603140cc40e381c6005c0a982190bd9038e00b821b0896054c10c802109de156c10a81e101f600340b7879902ea0fd4071818307f204ac083917d1b721d1c9144183815a3fe48238e231f9a3f948268771246505d622584ef14be04dc284917c82df005c0a982190ab6078400682c10e5601ac0da4153802e078422086690cca032c0408a5e81af3aec70580d71ec505267ac8e0101ae3ac20a1cea119b2439a071d45118fe193c75040df8362060a066c44b287e0022035cc610f55005e00b817500d603340c680de819b003406682870bde072206fc06b02ea003406f81490a4217bc0d140df80d605d400681c903ce156c2f98665057e0124a7582c080d705d4334867102a6038c06f855f08be052415f8d990022004c03540e3801a033407181c681bf054c0ba80170cd2003406f81c702860afc0298690828714840d48081019d037e0ba844302a602f4338801702861974006816f0292037c291853b021a020409f8515199e091c12c8fdb21763fc40ed8e4482a7005c0a980cd031b02049a84153802e04bc0a941438606023c0a1801702ea30dc338818d09b2023c0b780cd02920b142af810d08ce1a4ca8a418d811e13bc0068143019a05246dc855f2932103c159810d0485050e0a18053021a089a0bbcbe718e905d600b88c681eb310c60280d118e5005e07a855b02920afc14380110026012402984ab002e1eac281806a82bb3a6c77a80d11ca903d607a855f06be05243d580f506be157c0a481450a06050c096815d00220124035c0c500d505762af82be8293013c15f40f5801a4bbc06681c701c64bbc09786d1044d038e11382870026122a066c04f044d031e36f8026812f0c840104079a806) (q (ReplayFast.packedGroup 6 0x7ee305800683cb18d400341dd83f6001a0ecc611000d071e3078006837718ec00341b18bce001a0ccd1b1000d0646208800682ef108c0034153884e001a0a3c42b000d04762198006820b190400340eb8c86001a074c645000d039e218800681c703a400340c98192001a066c0e3000d031e32480068183001c55f93bf11ca38648d640bf817e555455f40bf800e07ec00f811d01760b8c3e182530f4e01ec78a8291014e032c05f8503020502fe00382bb27b9024e0038033003e02fc0498abd2b864f0c1ad8ba8817f02fc254801f0102030427d886f24a20a244e0893b01fa0b72060d18d157502fe00f8bb1094613ec435914f023a2af2019c0070066007c03780931772570c5d480bf27864e8403d88a7011a02c49fa858d05c902fe55e8093a4e6001a037c01f018d00d6003861103f6007c57f84a309f6368443888ab0c8a17740fc4033803e000c04092f31475007e003842b0c1a001c00f842b147618544ef401f800e10c4215840b003e4bcc01980b1006a1764939899c806b00d400f4037a2fe001a01ac007081610c404682e525e600cc27681e5006a06c48cf81bb019a0764075832e806b001c218840b006a07040229077065e15e48bf4035800e10c420581051086033419485530aa24d72019c007083e10ac30381fb0635007e003842b086628d2003c037017e07740408093005a00d420580330852007c0034035812600dc04081dd0182128c0a3933909b600b405392cd10ee1ea40018001032236ec01a847b00f6039c05a8177020e01ba0a3c093006e02040a9409383ba128c06092cd10d6453c05f8199025226544a4871f028e02dc11180930d2e077406084e509464b3443691bd0e7e0adc68685470b7e0f24135419983ba128c06092cd10d6453c0498697017e0664169888f246a48dc0a68127040602ec05c81c704f207740498697056e0cec45d8037010202fc214890f00060b2401a880b0c961bda0e3c1dd09460304966886b229e0664169814d017602fc111419983ba02fc0cc8a3311d2088a0ccc1dd018200dc04080930d2e02fc45d80fd1a7207fc079819923de17fa0ccc1dd01261a5c01b8081117603f469c81ff045a05140538429121e000c01a80cb038e244408b8eac8183077406084e3276200dc0ee8081018208140498697017e0b7407e88bb08e103060ee80bf090a06640608604840b07742718037010207749d8815283eb01842324191806e0642049c037012602fc31041c7817e19aa049c0bf0602128c05f81c701261b320f8c8e9029d07a624288e90609077605f80370c41071e0f48187006e066405f84690c42183427182ef060104be11582e0817f00dc0408037017e06640f487351aa604bc07a82dd03ba040c07e86970466272411d81c7035a07c4167880b22c607d41448f7d271e3c920fac037017e066452488bb149d07c605f81991ee63d5c14481f513d104be05f8d53006e02fc0cc812f03e20b2c1a7412f817e00dc0cc8a4f19a6209a05fc037017e119c01382050052572c000812e840b00dc0404191800230dc097c0611b7502fe09784a3052613dc435914f017e04744f5412f817e00dc52840bf817e48fc097417981023d9a097c179017f0f3c0c882c7040a00dc1148a4f01e6207c01b828f05ce04bc5228a35093a1c7405f93a123c228f4418884f08e6092c11e422983220b1c079881f1c9e21ac436886f0b3e20d4120828f05ce09348f584a313c6277c11e93632a1e1e74114847304690936727886b229e0472125c79d046b315411a42419c9e21ac8a78205023a27a20c8c037032202040138f928323207c0c88241093a0a3c727886d0b3e1a7c125828f0dbe00dc0408f731eae36bc005830f053a070405785fb18361532125c49d03e60b9c4574241806e0c5c4f24191806e064418b8ac6832300dc0408f93051e3dcc5198429000600040c88f87061e0cec47f86a4840b0814120424385aa0c52120c6e7006e44fc4784205806e02044b241e79e22081480b417d890230146da82771b9505e699780bb025f00dc4f240c1865609e2049c4e509c61212023c0a7001500de04984f1006e030400286eb008e0da424240c1806e0304097809306d2181424d81e71ee2011a01bc369018204bc2788093006e001407dc0a5029d00de39a80c1025e0da401b860481270304097809301f60da42e240fb812613c418440c186d205f404980c10c0e0d94253934d0dd639ac14086050b1a03ec0bc82af0bfd03060be840b012613c4120800500f6171407d82430b6a139c1a4827d01fa066407c84e9018214da121c093048213c400284670b8909060be885102fa21343d487c700f64e64309939f01fa029c0b7404f809e089c15f855f106d06060c085da846b00c41a94181800a0602026c44300fa013410f4229817634b20eacfab1ece3d0479a8fbd1d7e0754020802a819b18ac06640d18c56034202ac62b00a9086e31588c6834b18ac1ae40f78c5603da010c62b0881007e00f8020817b069405e415182a202f2023c0470041070e0e180bc809718ac02541dd83ba02f210cc29714e900be315802e842f0a5c12742158dc202f2108c4570179083e315845c841718ac36940a1852e0282045c2970115082612580bc840f18ac17541ff8f3602f20fec62b098507e63ae80bc83e30a5c17441ed8ece) (ReplayFast.packedGroup 6 0x4d8c97181fb05ae131c093812501721a0429f83d907be0cec01d892d25a10026004873500e9002639a8061004e06c40c08153001201540a78079044501560c0815309d601542c8888d10d501e627581530b2221b40d8869d19e60bcc07e80a70f5a051202ac1b10e6a009c030818102a6002428d93c12799002639a80f500120152030c73509d601e4030818102a62302030c73500f2002403e80610d3a053a030c735001201e40a7822309d60a04970810d00c205dc0c08591040a21ba03ec71f09d606c439f88d7244208840a98c8b279a164424a92e10a3501e6140807880eb042403a4055821a015452c90d280eb0a0403a80798e3e0b1c03c823b04a6233446c91eb103a090c0648281051e05fc84f82db0eae0794189407593ca032427581b1050207748ee887710e220744558319047a09ac169860904c229f4138803901ad01b603d80e7049901a6065866b04be080c778405f844601ec126405b914a095404880e480b3488c6b0821b00c1012e09a81a8805b2b5c787400984c200b42a9800918f608e411b822d0096016c013805f0d6601a43cc8059009901a67508055064e09da02fc02d0012056202dc02d0012056411b804b005a00241f6899701c64c9202cc08f00e1015610d800103e901362ac815f089606a2016c00901c60024026869b052a08e41168237005a0154036809700b209840a58ea1038615642e5819880b3091c0d68e23208e3f3402c9233032e079a02cc1ad02c2044c02d858b001e075c0d5807b00e901560a291c7290e023482d8200809b00241308027007b02040568f66805b002411680e300120a5411b8009009a00f413180710dc6099c3458443005a14148e38291012e01b4a97910300bd00b606d802d04c24f440af804b0b8e2c4c03e805701020752016c6c71b7600b41f08d99220617542e78194809b00240269591010a057c1458083003e433c86981bb04c24102026c085034d00f663d803d0086002458986dd04721204225844f09a6135c0af93d10d92013409f8261036e015201ec237012d002635e86bf046e1c0c3828c7b0e0e002401e82610096416c034808b2b8a04dc0d4805b198a016201ec00918f61bec3838237007a025e130804a807b010c36e40098d7e08dc381870504721c1c3738cdd1b96325c01e809727a236d48cd80090fa64f844338d0b0886038204bc17d20b60022045c03500d101660be805b14be04dc02c81190162081a02cc0d9063a05c40dd8058806b086c01a406d83ba11a4ab5860c80bf078481b8fcd1dae01b47f2805f07ee3fe202fced70202411c7e681e1206e0a4402f879911fa016c82581b101160614a01405f9dae3f34815805f039101b676b8fcd03c240dc0208101208e1504148902b00da329c02f805a80db3f347508ff921ca1f248bd816d2276413201cc1af0b1a025c000903703663f342a1904d0ad21e647418039205635646ad80a300da3f9489287c90f9e1f443e9918b101a474c43389c31dae1fbc04e8a4b0312012c82782cf016a095c06c40b586a21a742cd40a3835e40ac0d98fcd0b1a025c6ac8d5b0f3202d4009809d01463b5c16080d3081211ec2468255016102d60d7902b03663f342c680970f3202d453787ef1dae0b04040844300bd02d60d7904d0432091c0d98fcd0f323a0c01c8d591ab60624025904f04921f248c580b51fca270c94e82a91dad02d60d78799043235646ad818902ea506c5fe82c080db16340d780971ab2356c05a87ef00da292c0c5818902e9034e0d2805f004102d60d7879917f20b0202fc0d30f3206bc05a8fe500be3a0c826803903de00aa05ac4ed016a00043cc81b3035e007c06f82c11d0600e4076804b0e8e1cd48a08543291e05a2076d0370a8653cc12487d123a60d445ff86f281a70004069817901da06bc0eb8fe481db00e405a85430f3206bc02f90e500561f240f5918b2372091c06f80ed04b2080ca4b83f3034505e600080d30f3206bc74140d38f32034c74b816b0f92462c89b81d71cf505a610c82ce808b13b4452807d038201140b7410983ba076408440b3852202ca084c23d2512094205fc55b02d208d41974093a03618fc812403580420004058819a806700cc0ee9214806700cc04980bf006a0774064826102f100d610d8035018300c414786b91bba455c0bd81730a1a084c3a74035806a2a0205fc09300660f3c05f95550181001e084800681a30344003407980f2001a13bc2ff000d015602a800684eb2184003421b8436001a0d2c1a5000d03de07b80068043008400340898112001a043c087000d01a603480068097012c003402f805e001a139c615000d09c62318006841f083c00340ad815a001a105c20b000d09be15c8006840f081c003426d85f6001a0fec1fd000d09ae6a2800684d30fbc00342659b36001a0edc1db000d075e0eb800680e701cc00342618576001a12fc67f000d073e0e7800684bb2ef4003425b982a001a0e2c1c5000d06de0db800684b3535c00342539a3e001a0d4c1a9000d094616f8006849f570c003424da786001a0cec19d000d092eabd80068483558c003418d831a001a0bfc17f000d05d60ba800682d305a4003416382c6001a0afc15f000d05760ae800682b30564003423d99ee001a11dcdb3000d08d666580068453460400342058712001a101d4d5000d))) (q (ReplayFast.packedGroup 6 0x2401981090066051c0048033005e06c401581dd04c253b2003c00d000d00ae39a8175006e09840048033005e01140ee80470aa2156c2ae852729c60b1c07a86d1009a1f248bd804f18d201243cc80390a063a0481c8fcb02ca02ac015813d02cd00ae02b806700563f8a01cc039208d013e017904d0a0640f2026c02f009a140c819816b1f95013681b816b1f99012688a802e808b002401780470ab6157439a81dd008a05743cc94e51eb63d0c7b18f23058e07dc0b54045808a040a023c0450e6a066407a81750a6a173c05e4045806600240ee82c704760bc41b1402f808a1cd401740458e6a03240198009058e03d40ee81b101020cc47e140378b9200da01dc0c9208100d601994cd2075009e2fc86b50e9d003e10d809b0041002600780810011003e0138443006a003c0ba85dd007612cc0138077001213b402285030522078489c8055008e012402685a0809300cc38e84eb004e01dc0a381c704820fa4863820b0f62233424e926f0e7d011e02d8032808b00cc01a8147001e00ec023804502e608d40ce85cd065e01a2023c033028e02fc0344045807612cc0078049008e1774013821f069a123402280330e3a13ac01d84b304d24d5c5ef88cd05da14da024c48100d6087a023c035001e00ec259802709da011c24686cb043e271407a8162801f003c01a802700ee0134182404789da1b7402288dd00920d340ed400f806600240238503007612cc013814709da06c46db800f0e161bf43808e1b0db9003e0198009028e011c2818069006600240a380470a0600ec259802700ee02c41a6834700920164304804f00661c7427581b107b2003c41f88410ea6494446a86cb08da04848c1873e80b302c42008d83066d013e1dc88430805011e013803b2966040414880d0807700cc01a8009028e00ec01981b12ad6126a01dc02904ba053a013c033006a0024013807b0076038c044804f09fe00041a48046807700cc004802700f6013401a81470076140c18281b108ce393402f83491c8e156c143403b806612cc004802700f600d40a384ed0a0a0004724803b069206c472b805f00ab12bc09a81ce807700cc6028e49069212e425780590d7604ec0258c86804f00a402e803b029e00cc02a80090a0601741488147004e15fa02ec03300aa0a4402dc03509d2074c1824055806a115401980350112038c0a381b100d200cc0468147016204c410e870b02e602fc7269075022e3c74233943e809f140c0008e48808f36ec03a403580660154004803503fa013cab580790162011c059801100261b4426d902e808f00cc004956b00ee011a027c033001255ac0274055806600d400481fd00ea140c000956b00f20a4403d834908863922027c06d029d011e026814e806b4bcc00094af0ebe12cc276921f022a1ae46c381b5292e1d2c92d85f90da211c430c803309aa143436d870f0dba50440bd400f8066237c471883911560f640828347068900260198055001e1b9c014800903d20602014d5cd0065003e019800f028e00a40d8803504ba168201ac0330e3a13ac1dd824104ca07cc41d804704e900a602a84e9014a0c12013c0330e3a13ac0d88031077609bc132858d107623341ec873f068e1a5c4008118801f13bc02a804f00c202c40648029081600d4018800f00ee040402d871d0c4200cc27581b1094651fc04c886d050246f4885802680b700cc06484c5082e138c04c86df242100d601980090935003e01980c90052102c66380350b1a05ec0b984550c3218841f8818d0362128c136800f03e6002a027c04f006605dc10d8002809f00cc2778055038a01ec021804f01fa499c3d887b726ae1e9c07a8103014e1e340f9820f019e000402d844b0956521c02c810f039e038c37c8701114a381c0dd8e0880b700cc0bb805e809f00cc0bb8145009e464c02f4043806601ec22984e70692489413e89bd01fa32d47d5813f028a13f407a8043282a095202ac03303fa015402e805b0282040c0a2807502461c8c07e844909ce4b6403e85c500c24b5c9ab884e80fb00ccae6805c80b700cc02e805500b60184ae6807981f6171202dc03303fa015402e807509ce0704276807b044e0d240438fab244a09f465a84fd00b603f436589c505b901d601995cd0a35018614880f080bb01540c0803300aa07f45e480cd09c6054ca3f886d1072017405386991992331c0c4803302a6251a02ec03309c64ec408140558d7207f402a805d02824a9c2fc81452a4e17d409580cf0d120184358828f020e13e2030c0330e460c1c0da8caf1f2a39c41ea83cb0449017635c8e1500ba04e4953895b048a0a3c1f8405d8066051c001800118f63854067873505c2041c1788f851f2a32c416882171016056c8b1822f02d63ca202ac0f501fe040c10a81f8806700cc306404d803e0932019c033009a09cc4ef404d84f200ee9ea91070451009e0648710801300ec013800902122b4201dc0090009009e0c080098076094c01d800921d221ac8a78949029d002601d871f02a6002439a802709d606c42c8886d237a1cfcab581b10e6a3f0c0bf959e80771cd4013803b00aa06c439a80f52ad6017466480291f860004238804d00b1017627581530b2221b40d88d6880ab07c401dc8e900ba0b9c8748871115621b441c886b23d6054c27581b103ba03a40638569100a) (q (ReplayFast.packedGroup 6 0x369400084ff027642b40088e9500a6012402585f9035e06e40278071201a3f6c01d82331fe21d2c00b85890a19003617880148007005400181b905e2001400787490bba1d7c00a800901fa02b400f91db273201543e087c30502494445585fd264e499c06380e919a200342c6853f0ad2166c44387cb003a3f62001c005001e005400480030002140c00981ad02b608cc3a7871b05e232bc7ca8f9b007e01341124013801e000c2818001002a0bc401c4003801e001400a80090006021c09d801300320bc4065807e8027003c00f8009002a021c09d82f100250056007800518f6002407f80f5004607b400a81df042206bc0d68503030e000c3c8805104110056002801b0292337a004c0050012005407f81ed02de07fc3cc822d030d005613082f10035002600780ad003e002400a94f5296a008483c80d5000206bc0d680628043003c00f82f1113d0026002800f015a007c0f6816f05ba1e640d681850a06002200ac00f000a005402280ad003e4c9c0068697037a0b2c13083388037003c056801f05090036006800f15964d5c02b884f158601640054015800a0054007c01f001e251c010800f003601040068a848037003c17880ad006e4d5c409400f800a009407f8027023e03d405686b903fa07e408a81d10da21d64668800f038604cc0ff81a1035e06cc16980fd10b608fc1ba828101ee01dc030400f800a047c012811503a203fc01386b90eb2006c07a820d025e003a00dc0ad003e00941ac817b0886086c625400f800a00940fc85f5023e03fc01386b90db603d4368801f01de130423b803108f2003c03d80031c52006ca334025804202b4012802b00ca1c8c02d8b0e8057007c4a38025815a0334040802480430014056806f0102086c010802501820332012c00501ea0cc40c24021810202b408382f104c23d62006c1290e46092a005c29100050016005800d004201ec05684ed09e20014033802f006a000c000805f004a536401680430a0600ca010c06d0017008400f800b00ba080c065802b0de900ee15282a3102205ac45387c9182603a2010c261004100e67cd8e7100a63e52010c00b007202b4010803a8073047401e80388013024c004403381f200ca033c0092b7200ca032c8270011018e745803280a30144019402b8056500a030c59d0011017e7ff800880bb00ac12d405b984e002202cc4990065015e1278008800b00140194055a9de0022029c3d70065013e0548032809b0f24019404b879600ca024c3d50065011e1858008808b0a2400440418506002201fc3d3006500f60c88032807300ac5e140378632002201ac02b158900be0158ad8805b00ac566402580562a2a008c03321723a541eb90ac801b0984064803c801700340088261001500460018291010100360018291001a0024019802b03ba029c49b80bb13d500360158a50800f044407a80ff01e6060c36881cb02a1000e0018011000e09840064013806642a485883d71d25003600480330056051c0ee90251a9640ec006803520663a041e483d324ca3fdc0098c2910fd004e0178008800700240198011000e051c00181dd0372256c0d9800d204a352c8198e811fee02a41ea83cb004a3f3c009802d005f0b641528224805b00cc015800d2066063c11887e32ad640fc459854b005a1aa2012c033001207740a38011037235342ae800309de012c01280ff05b2041c8164025837206cc1178013801200cc0a381dd1fee4094032901480230984019802b0012004c0a3800303ba13bc8128d4d1f9600440048033028e07746a684ef004a1e64017813506da549a017cfcf014205ba012c0090066156c0a381dd09de050c8738095027604dcad381cf0e924102009c02b001200cc003814703ba098481290331f96153c0208013004a3fdc87380a702d61f243e787d122f620348e982cf05b204a41529241016e064c1de91ad0f7e1f0c9ef87a70f1a0d42012c009006600ac0a381dd1f9640941468009006600ac0ee81470f323a041e583d50b9e3f2c0aa854f0676352c812812902d61f243e791a5235a1efc8a7882f10d60a84392872723ba405443180050ace1a8c81f85590679004e019802b0012051c0ee82611f963534812800309de00460e4903b1d4202bc09d81371e1e21ec3e7880d042e0b3a003c0330012051c0ee84ef05c60b340038011002600941308033001200ac0a381dd204a40cc1468fca804b098401980090026051c00181dd20660cec0128e812aee02bc09d895b1dd249940938125018a3c3c81d8fe31fee015c01f81571cdd009600480bb05c600943e1814c804b00cc004814703ba00d40d98ff720660f5c3d388ab241a01dc0b2858d00e603ac0f18fe28027002401980bb05c6051c00181dd02522524abb87c3014e1e9c455920d00ee004c0b28063206600d42c6807303660f5c0758fe303c63fda009c0330012051c0ee8025037e42a42c683d7018d004605d802e800f02ec017800900660d1c00980a703ba051c17182cd000613bc00884dd000e3f3c2ad81a900a60afc3a280dd0101004e0048033028e55dc45484bd098e1472008c00900660d1c0ee814705c60b3400184ef0022001c053819f2aee22a41dc87a4802313bc00980110189004e009812d013e36e466840118022334449181cd017d00be019800903ba051c1308ed08057) (ReplayFast.packedGroup 2 0x2800f0006030c01480f500020b4c056801f000e00dc409811b229e01ec0a6800b2855001e140840d000a047c0034003820e000600780ad003e002400a800129ca006c023829929ea08ac80b810b0a063d4a000c00f18f6001400a8009015a007c00180db001a421485a8fa11b46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37891 : (runProg 6 (evenMask 217) (s37891,get4 s37891 0) p37891).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h16 h20 h22 h63 h64 h76 h78 h79 h84 h87 h90 h94 h102 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u15 (R u12 Z519 12) 15) 43)
  have good : Claims4 f s37891 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3585,(R Z7596 u64 64),(R u1 Z3 1)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R Z5363 u20 20) u84 84),(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨Z2043,Z6022,Z2043,Z2043⟩,⟨(R Z2783 u102 102),(R Z6771 u16 16),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3773,(R Z7767 u64 64),(R (R Z190 u72 72) u84 84)⟩,⟨Z1413,(R (R Z5524 u87 87) u102 102),Z1413,Z1413⟩,⟨(R u107 Z2232 107),Z6190,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u49 Z2895 49),Z6976,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z474 12),(R (R Z4293 u20 20) u84 84),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R (R Z1621 u79 79) u127 127),(R Z5684 u102 102),(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨Z2480,Z6386,Z2480,Z2480⟩,⟨Z3089,(R (R Z7179 u16 16) u94 94),Z3089,Z3089⟩⟩,⟨⟨Z982,Z4596,Z982,Z982⟩,⟨Z1850,(R Z5791 u102 102),Z1850,Z1850⟩,⟨(R u113 Z2612 113),(R Z6568 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3320,(R Z7360 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3632,(R Z7651 u64 64),(R u65 Z27 65)⟩,⟨(R u90 Z1290 90),(R (R Z5380 u20 20) u84 84),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2060,Z6062,Z2060,Z2060⟩,⟨(R (R Z2835 u87 87) u127 127),Z6824,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,(R Z7791 u94 94),(R u65 Z237 65)⟩,⟨Z1473,(R (R Z5543 u87 87) u102 102),Z1473,Z1473⟩,⟨(R u43 Z2248 43),(R Z6246 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2963,(R Z7036 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R (R u12 (R Z590 u11 11) 12) u16 16),(R Z4386 u87 87),(R (R u12 (R Z590 u11 11) 12) u16 16),(R (R u12 (R Z590 u11 11) 12) u16 16)⟩,⟨Z1658,Z5714,Z1658,Z1658⟩,⟨(R u113 Z2507 113),Z6424,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R Z7292 u64 64),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R Z1089 u87 87),(R Z4644 u102 102),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1878,Z5812,Z1878,Z1878⟩,⟨Z2659,Z6620,Z2659,Z2659⟩,⟨Z3380,(R (R Z7376 u16 16) u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R Z7677 u64 64),(R u1 Z45 1)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z5400 u20 20) u84 84),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R (R Z2099 u72 72) u102 102),Z6096,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨(R Z2861 u64 64),Z6857,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u15 Z317 15),Z3860,Z7825,(R u15 Z317 15)⟩,⟨(R Z1515 u94 94),(R Z5566 u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2307 45),(R Z6284 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2989,(R Z7081 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),Z4495,(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5743,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6458 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3181 u64 64),(R (R Z7319 u16 16) u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z1143 u94 94),(R (R (R Z5315 u20 20) u22 22) u84 84),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1913,Z5844,Z1913,Z1913⟩,⟨(R u49 Z2688 49),Z6674,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3463,(R Z7393 u16 16),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R Z7737 u94 94),(R u1 Z104 1)⟩,⟨Z1392,(R Z5449 u22 22),Z1392,Z1392⟩,⟨Z2201,Z6140,Z2201,Z2201⟩,⟨Z2878,(R Z6892 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u8 Z369 8),Z3883,(R Z7850 u64 64),(R u8 Z369 8)⟩,⟨(R u63 Z1579 63),Z5657,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u45 Z2330 45),Z6350,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3041 107),(R Z7141 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4543,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1782 u102 102),(R Z5765 u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2557 113),Z6508,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3303,(R Z7339 u16 16),Z3303,Z3303⟩⟩,⟨⟨Z1160,(R (R (R Z5333 u20 20) u84 84) u87 87),Z1160,Z1160⟩,⟨Z1969,Z5974,Z1969,Z1969⟩,⟨Z2742,Z6725,Z2742,Z2742⟩,⟨Z3519,(R Z7488 u64 64),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3599,(R (R Z7604 u64 64) u94 94),(R u1 Z9 1)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R Z5367 u20 20) u84 84),(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨Z2048,Z6034,Z2048,Z2048⟩,⟨Z2787,(R Z6775 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z195 1),Z3795,(R (R Z7775 u64 64) u94 94),(R u1 Z195 1)⟩,⟨(R u12 Z1432 12),(R Z5529 u87 87),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u107 Z2236 107),Z6210,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u49 Z2911 49),Z6995,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4299 u20 20) u84 84),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1625,Z5693,Z1625,Z1625⟩,⟨(R Z2484 u110 110),Z6396,(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3095,(R Z7186 u16 16),Z3095,Z3095⟩⟩,⟨⟨(R Z986 u84 84),Z4605,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1858,Z5796,Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R Z6578 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3324,(R (R Z7364 u16 16) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R Z7657 u94 94),(R u65 Z32 65)⟩,⟨(R u90 Z1335 90),(R (R Z5385 u20 20) u84 84),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u8 Z2064 8),Z6070,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R (R Z2839 u87 87) u127 127),Z6833,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u8 Z251 8),Z3828,Z7797,(R u8 Z251 8)⟩,⟨Z1480,(R Z5547 u87 87),Z1480,Z1480⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R Z6257 u16 16) u94 94),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R Z2972 u26 26),(R Z7056 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u45 (R u15 Z634 15) 45),(R Z4404 u87 87),(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨Z1668,Z5721,Z1668,Z1668⟩,⟨(R u113 Z2511 113),Z6432,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 Z3137 109),(R Z7299 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z1094 u87 87),Z4680,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1882,(R Z5820 u102 102),Z1882,Z1882⟩,⟨Z2666,Z6630,Z2666,Z2666⟩,⟨Z3399,(R Z7381 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3683,Z7682,(R u65 Z65 65)⟩,⟨Z1361,(R (R Z5405 u20 20) u84 84),Z1361,Z1361⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6108 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2866 u64 64),(R Z6868 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3866,(R Z7832 u64 64),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5573 u87 87),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2311 45),(R (R Z6292 u16 16) u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2993,Z7107,Z2993,Z2993⟩⟩,⟨⟨(R (R (R u15 (R Z747 u11 11) 15) u16 16) u47 47),Z4505,(R (R (R u15 (R Z747 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u11 11) 15) u16 16) u47 47)⟩,⟨Z1742,Z5748,Z1742,Z1742⟩,⟨(R u49 Z2529 49),Z6468,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3195,(R Z7324 u16 16),Z3195,Z3195⟩⟩,⟨⟨(R Z1147 u94 94),(R (R (R (R Z5319 u20 20) u22 22) u84 84) u102 102),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1949,Z5854,Z1949,Z1949⟩,⟨(R u113 Z2708 113),Z6684,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3488,(R (R Z7397 u16 16) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,Z7744,(R u65 Z118 65)⟩,⟨Z1397,(R Z5460 u22 22),Z1397,Z1397⟩,⟨(R Z2206 u110 110),Z6152,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2882,(R Z6917 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R (R Z4254 u20 20) u22 22) u84 84),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u15 Z1584 15),Z5663,(R u15 Z1584 15),(R u15 Z1584 15)⟩,⟨(R u45 Z2335 45),Z6358,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3054,Z7149,Z3054,Z3054⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z4555,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1807,Z5771,Z1807,Z1807⟩,⟨(R u49 Z2576 49),Z6524,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3307,(R (R Z7344 u16 16) u94 94),Z3307,Z3307⟩⟩,⟨⟨Z1164,(R (R (R Z5337 u20 20) u84 84) u87 87),Z1164,Z1164⟩,⟨(R Z2017 u47 47),Z5982,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2751,(R Z6739 u94 94),Z2751,Z2751⟩,⟨Z3540,(R Z7533 u94 94),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R Z7632 u64 64),(R u65 Z19 65)⟩,⟨(R Z1276 u26 26),(R (R Z5371 u20 20) u84 84),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2052,Z6046,Z2052,Z2052⟩,⟨(R u63 Z2796 63),Z6787,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3810,(R (R Z7781 u64 64) u94 94),(R u1 Z213 1)⟩,⟨Z1446,(R (R Z5534 u87 87) u102 102),Z1446,Z1446⟩,⟨(R u107 Z2240 107),Z6218,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2934 113),(R (R Z7008 u64 64) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4328 u22 22),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1636,Z5700,Z1636,Z1636⟩,⟨(R u49 Z2491 49),Z6404,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3100,(R Z7237 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R Z1064 u22 22),Z4612,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1864,Z5800,Z1864,Z1864⟩,⟨Z2636,(R Z6586 u94 94),Z2636,Z2636⟩,⟨Z3328,(R (R Z7368 u16 16) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3652,(R Z7666 u64 64),(R u1 Z37 1)⟩,⟨(R u90 Z1342 90),(R (R (R Z5390 u20 20) u84 84) u102 102),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u8 Z2068 8),Z6078,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2844,Z6842,Z2844,Z2844⟩⟩,⟨⟨(R u78 Z290 78),Z3843,Z7804,(R u78 Z290 78)⟩,⟨Z1503,(R Z5555 u87 87),Z1503,Z1503⟩,⟨(R u107 Z2273 107),(R Z6262 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2979 90),(R Z7060 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4414 u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1672 u94 94),(R Z5728 u102 102),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2515 113),Z6440,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 Z3151 109),(R Z7304 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1127,Z4698,Z1127,Z1127⟩,⟨Z1886,(R Z5829 u102 102),Z1886,Z1886⟩,⟨(R Z2676 u84 84),Z6646,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3432,(R Z7385 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,Z7689,(R u65 Z69 65)⟩,⟨Z1371,(R (R Z5410 u20 20) u84 84),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6120,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2870,Z6872,Z2870,Z2870⟩⟩,⟨⟨(R u8 Z354 8),Z3875,Z7837,(R u8 Z354 8)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5578 u87 87),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2321 109),Z6304,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u43 Z3007 43),Z7112,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u78 Z819 78),Z4517,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1755,Z5755,Z1755,Z1755⟩,⟨(R u113 Z2549 113),Z6480,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R (R Z3210 u94 94) u110 110),(R (R Z7331 u16 16) u64 64),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨Z1152,(R (R (R Z5323 u20 20) u22 22) u84 84),Z1152,Z1152⟩,⟨Z1959,Z5863,Z1959,Z1959⟩,⟨(R u113 Z2718 113),Z6694,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3495,Z7449,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,Z7750,(R u65 Z128 65)⟩,⟨Z1401,(R (R Z5486 u22 22) u102 102),Z1401,Z1401⟩,⟨(R u43 Z2217 43),Z6162,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2886,(R Z6924 u16 16),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4267 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1588 15) 63),Z5668,(R u63 (R u15 Z1588 15) 63),(R u63 (R u15 Z1588 15) 63)⟩,⟨Z2435,(R Z6368 u94 94),Z2435,Z2435⟩,⟨(R Z3075 u64 64),Z7160,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u90 Z927 90),Z4561,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u107 Z1827 107),Z5777,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2586 49),Z6540,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R Z3311 u127 127),(R (R Z7352 u16 16) u64 64),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩,⟨⟨Z1172,(R (R Z5354 u20 20) u84 84),Z1172,Z1172⟩,⟨(R Z2022 u47 47),(R Z5994 u94 94),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R Z2760 u22 22),Z6758,(R Z2760 u22 22),(R Z2760 u22 22)⟩,⟨Z3553,(R Z7545 u64 64),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,Z7644,(R u65 Z23 65)⟩,⟨(R u90 Z1283 90),(R (R Z5376 u20 20) u84 84),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u8 Z2056 8),Z6054,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2810,Z6812,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z227 65),Z3816,(R (R Z7786 u64 64) u94 94),(R u65 Z227 65)⟩,⟨Z1467,(R Z5538 u87 87),Z1467,Z1467⟩,⟨(R u43 Z2244 43),(R Z6236 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2949,(R Z7026 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R u12 Z580 12),(R Z4375 u87 87),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5709 u102 102),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),(R Z6416 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3104,(R Z7261 u94 94),Z3104,Z3104⟩⟩,⟨⟨Z1076,(R Z4632 u102 102),Z1076,Z1076⟩,⟨Z1874,Z5807,Z1874,Z1874⟩,⟨(R Z2651 u20 20),(R (R Z6597 u64 64) u94 94),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3341,(R Z7372 u16 16),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,Z7673,(R u1 Z41 1)⟩,⟨(R u90 Z1349 90),(R (R (R Z5394 u20 20) u84 84) u102 102),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2083,Z6086,Z2083,Z2083⟩,⟨Z2852,(R Z6851 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z3849,(R Z7814 u64 64),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1509,(R (R Z5560 u87 87) u102 102),Z1509,Z1509⟩,⟨(R u45 Z2299 45),(R Z6270 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2985 90),(R Z7064 u16 16),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4484 u102 102),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1677 u94 94),Z5736,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2521 113),(R Z6448 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3165,(R (R Z7311 u16 16) u94 94),Z3165,Z3165⟩⟩,⟨⟨Z1134,Z4712,Z1134,Z1134⟩,⟨Z1890,(R Z5835 u102 102),Z1890,Z1890⟩,⟨(R Z2680 u84 84),Z6660,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3437,(R Z7389 u16 16),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3715,(R Z7711 u64 64),(R u1 Z89 1)⟩,⟨Z1388,(R (R Z5420 u22 22) u87 87),Z1388,Z1388⟩,⟨Z2176,Z6130,Z2176,Z2176⟩,⟨Z2874,(R Z6883 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u8 Z360 8),Z3879,Z7843,(R u8 Z360 8)⟩,⟨(R u15 Z1575 15),(R Z5584 u87 87),(R u15 Z1575 15),(R u15 Z1575 15)⟩,⟨(R u109 Z2325 109),Z6320,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7128 u94 94),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4532,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1778 u102 102),(R Z5761 u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2553 113),(R Z6490 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z7335 u16 16),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨Z1156,(R (R (R Z5329 u20 20) u84 84) u87 87),Z1156,Z1156⟩,⟨Z1964,Z5954,Z1964,Z1964⟩,⟨(R u113 Z2726 113),(R Z6715 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3501,Z7462,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3765,(R Z7758 u64 64),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1409,(R Z5497 u22 22),Z1409,Z1409⟩,⟨(R u107 Z2227 107),Z6182,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2890,(R Z6945 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4277 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1592 15) 63),Z5675,(R u63 (R u15 Z1592 15) 63),(R u63 (R u15 Z1592 15) 63)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6378,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3079,(R Z7169 u64 64),Z3079,Z3079⟩⟩,⟨⟨(R Z958 u20 20),Z4576,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1840,Z5783,Z1840,Z1840⟩,⟨(R u113 Z2602 113),Z6554,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R Z3315 u127 127),(R Z7356 u16 16),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u8 Z1211 8),(R (R Z5358 u20 20) u84 84),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2034,Z6008,Z2034,Z2034⟩,⟨Z2773,(R Z6767 u16 16),Z2773,Z2773⟩,⟨Z3572,(R Z7577 u64 64),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R Z7599 u94 94),(R u1 Z4 1)⟩,⟨(R (R Z1249 u84 84) u87 87),(R (R Z5364 u20 20) u84 84),(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨Z2044,Z6024,Z2044,Z2044⟩,⟨(R Z2784 u102 102),(R Z6772 u16 16),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3774,(R Z7768 u64 64),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u12 Z1419 12),(R Z5526 u87 87),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u107 Z2233 107),Z6194,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u49 Z2898 49),(R Z6981 u64 64),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4296 u20 20) u84 84),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),(R Z5685 u102 102),(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,⟨Z2481,Z6388,Z2481,Z2481⟩,⟨Z3091,(R Z7180 u16 16),Z3091,Z3091⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z4597,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1851,(R Z5792 u102 102),Z1851,Z1851⟩,⟨(R u113 Z2613 113),(R Z6572 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3321,(R (R Z7361 u16 16) u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R Z7652 u94 94),(R u65 Z28 65)⟩,⟨Z1293,(R (R (R Z5382 u20 20) u84 84) u102 102),Z1293,Z1293⟩,⟨Z2061,Z6064,Z2061,Z2061⟩,⟨(R Z2836 u87 87),(R Z6828 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z239 65),Z3824,(R (R Z7793 u64 64) u94 94),(R u65 Z239 65)⟩,⟨Z1474,(R Z5544 u87 87),Z1474,Z1474⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6248 u16 16),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R Z2968 u26 26),(R Z7053 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z618,(R Z4388 u87 87),Z618,Z618⟩,⟨Z1659,Z5715,Z1659,Z1659⟩,⟨(R u113 Z2508 113),Z6426,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z7295 u16 16),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R Z1090 u87 87),Z4657,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1879,Z5814,Z1879,Z1879⟩,⟨Z2660,(R Z6625 u64 64),Z2660,Z2660⟩,⟨Z3392,(R Z7377 u16 16),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,Z7678,(R u65 Z62 65)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5401 u20 20) u84 84),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R Z2100 u72 72),(R Z6098 u64 64),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2863,Z6858,Z2863,Z2863⟩⟩,⟨⟨(R u15 Z320 15),Z3861,(R Z7826 u64 64),(R u15 Z320 15)⟩,⟨(R Z1516 u94 94),(R Z5569 u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2308 45),(R Z6288 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u90 Z2990 90),Z7095,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z4496,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5744,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6460 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3182 u64 64),(R Z7320 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1144,(R (R (R Z5316 u20 20) u22 22) u84 84),Z1144,Z1144⟩,⟨(R u109 Z1930 109),Z5845,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2694 49),Z6676,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3464,(R (R Z7394 u16 16) u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R Z7738 u94 94),(R u65 Z115 65)⟩,⟨Z1393,(R Z5450 u22 22),Z1393,Z1393⟩,⟨(R Z2202 u110 110),Z6142,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2879,Z6893,Z2879,Z2879⟩⟩,⟨⟨(R u8 Z372 8),Z3884,(R Z7851 u64 64),(R u8 Z372 8)⟩,⟨(R u15 Z1580 15),Z5658,(R u15 Z1580 15),(R u15 Z1580 15)⟩,⟨(R u45 Z2331 45),Z6352,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3045 107),(R Z7142 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4544,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1784,(R Z5766 u102 102),Z1784,Z1784⟩,⟨(R u113 Z2558 113),Z6510,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3304,(R Z7340 u16 16),Z3304,Z3304⟩⟩,⟨⟨Z1161,(R (R (R Z5334 u20 20) u84 84) u87 87),Z1161,Z1161⟩,⟨Z1996,Z5976,Z1996,Z1996⟩,⟨Z2745,(R Z6730 u64 64),Z2745,Z2745⟩,⟨Z3521,Z7506,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3601,Z7606,(R u1 Z12 1)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5368 u20 20) u84 84),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2049,Z6036,Z2049,Z2049⟩,⟨(R u63 Z2789 63),(R Z6776 u16 16),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3797,(R Z7776 u94 94),(R u1 Z200 1)⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z5530 u87 87),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u107 Z2237 107),Z6212,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2921 113),(R Z7000 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4304 u20 20) u84 84),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1626,Z5694,Z1626,Z1626⟩,⟨(R Z2485 u110 110),(R Z6398 u64 64),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3096,(R (R Z7187 u16 16) u64 64),Z3096,Z3096⟩⟩,⟨⟨(R Z988 u87 87),Z4606,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1859,Z5797,Z1859,Z1859⟩,⟨Z2626,(R Z6580 u94 94),Z2626,Z2626⟩,⟨Z3325,(R (R Z7365 u16 16) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R (R Z7659 u64 64) u94 94),(R u65 Z34 65)⟩,⟨(R u90 Z1336 90),(R (R Z5386 u20 20) u84 84),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u8 Z2065 8),Z6072,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2840,Z6834,Z2840,Z2840⟩⟩,⟨⟨(R u8 Z260 8),Z3829,Z7798,(R u8 Z260 8)⟩,⟨Z1481,(R Z5548 u87 87),Z1481,Z1481⟩,⟨(R u107 Z2269 107),(R (R Z6258 u16 16) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2973,(R Z7057 u16 16),Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4408 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1669,Z5722,Z1669,Z1669⟩,⟨(R u113 Z2512 113),Z6434,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 Z3139 109),(R Z7301 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1122,Z4684,Z1122,Z1122⟩,⟨Z1883,(R Z5821 u102 102),Z1883,Z1883⟩,⟨Z2668,Z6634,Z2668,Z2668⟩,⟨Z3412,(R (R Z7382 u16 16) u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R Z7684 u64 64),(R u65 Z66 65)⟩,⟨Z1362,(R (R Z5406 u20 20) u84 84),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6112,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,Z6869,Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z3868,Z7833,(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5574 u87 87),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R (R u45 Z2312 45) u47 47),Z6296,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z2999,Z7108,Z2999,Z2999⟩⟩,⟨⟨(R (R (R u15 Z748 15) u16 16) u47 47),Z4507,(R (R (R u15 Z748 15) u16 16) u47 47),(R (R (R u15 Z748 15) u16 16) u47 47)⟩,⟨Z1748,Z5750,Z1748,Z1748⟩,⟨(R u49 Z2530 49),Z6469,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7326 u16 16),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨Z1149,(R (R (R Z5320 u20 20) u22 22) u84 84),Z1149,Z1149⟩,⟨Z1950,Z5857,Z1950,Z1950⟩,⟨(R u113 Z2712 113),(R Z6686 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3489,Z7428,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,Z7745,(R u65 Z125 65)⟩,⟨Z1398,(R Z5475 u22 22),Z1398,Z1398⟩,⟨(R u43 Z2212 43),Z6154,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2883,(R Z6920 u16 16),Z2883,Z2883⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R (R Z4256 u20 20) u22 22) u84 84),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u63 Z1585 63),(R Z5664 u102 102),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u45 Z2337 45),Z6360,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3061,(R Z7151 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z4556,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u107 Z1815 107),Z5772,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2577 49),Z6526,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3308,(R Z7345 u16 16),Z3308,Z3308⟩⟩,⟨⟨Z1165,(R (R (R Z5338 u20 20) u84 84) u87 87),Z1165,Z1165⟩,⟨(R Z2018 u47 47),Z5984,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R Z2756 u22 22),Z6740,(R Z2756 u22 22),(R Z2756 u22 22)⟩,⟨Z3545,(R Z7535 u94 94),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,Z7635,(R u65 Z20 65)⟩,⟨(R Z1278 u26 26),(R (R Z5373 u20 20) u84 84),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u8 Z2053 8),Z6048,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2797,(R Z6792 u64 64),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z221 65),Z3811,(R Z7782 u94 94),(R u65 Z221 65)⟩,⟨(R u90 Z1452 90),(R Z5535 u87 87),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2241 107),Z6220,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2937 113),Z7010,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4338 u22 22) u102 102),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1647 u64 64),Z5703,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2492 49),Z6406,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3101,(R Z7248 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R Z1065 u22 22),Z4616,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1866,Z5803,Z1866,Z1866⟩,⟨Z2642,(R Z6590 u94 94),Z2642,Z2642⟩,⟨Z3331,(R (R (R Z7369 u16 16) u64 64) u94 94),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,Z7667,(R u1 Z38 1)⟩,⟨(R u90 Z1343 90),(R (R (R Z5391 u20 20) u84 84) u102 102),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u8 Z2069 8),Z6080,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2846,(R Z6847 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3845,Z7805,(R (R Z296 u72 72) u102 102)⟩,⟨Z1505,(R Z5556 u87 87),Z1505,Z1505⟩,⟨(R u107 Z2274 107),(R Z6264 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2982 90),(R Z7061 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4416 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1673 u94 94),(R Z5729 u102 102),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2516 113),Z6442,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3153 u127 127),(R Z7305 u16 16),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z1128,Z4700,Z1128,Z1128⟩,⟨Z1887,(R Z5830 u102 102),Z1887,Z1887⟩,⟨(R Z2677 u84 84),Z6648,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3433,(R Z7386 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,Z7693,(R u65 Z70 65)⟩,⟨(R Z1383 u11 11),(R (R Z5412 u20 20) u84 84),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2155,Z6122,Z2155,Z2155⟩,⟨Z2871,(R Z6873 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u8 Z356 8),Z3876,(R Z7839 u64 64),(R u8 Z356 8)⟩,⟨Z1572,(R Z5579 u87 87),Z1572,Z1572⟩,⟨(R u109 Z2322 109),Z6310,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3009 43),Z7113,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u79 79),Z4519,(R (R (R Z828 u72 72) u76 76) u79 79),(R (R (R Z828 u72 72) u76 76) u79 79)⟩,⟨Z1756,Z5757,Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z6484,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z7332 u16 16),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨Z1153,(R (R (R Z5324 u20 20) u22 22) u84 84),Z1153,Z1153⟩,⟨Z1960,Z5864,Z1960,Z1960⟩,⟨(R u113 Z2719 113),Z6696,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3496,(R Z7455 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R Z7753 u64 64),(R u65 Z130 65)⟩,⟨Z1403,(R Z5494 u22 22),Z1403,Z1403⟩,⟨(R u43 Z2222 43),(R Z6166 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2887,(R Z6926 u16 16),Z2887,Z2887⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4269 u20 20) u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u15 Z1589 15),Z5670,(R u15 Z1589 15),(R u15 Z1589 15)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6372,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3076,(R Z7162 u64 64),Z3076,Z3076⟩⟩,⟨⟨(R Z932 u84 84),Z4568,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u107 Z1828 107),Z5779,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2587 49),Z6542,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R Z3312 u127 127),(R (R Z7353 u16 16) u94 94),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩,⟨⟨Z1201,(R (R (R Z5355 u20 20) u84 84) u102 102),Z1201,Z1201⟩,⟨Z2025,(R Z5996 u94 94),Z2025,Z2025⟩,⟨Z2764,(R Z6764 u16 16),Z2764,Z2764⟩,⟨Z3555,(R Z7565 u64 64),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,Z7646,(R u65 Z24 65)⟩,⟨(R u90 Z1284 90),(R (R Z5377 u20 20) u84 84),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2057,Z6056,Z2057,Z2057⟩,⟨Z2816,(R Z6820 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z231 65),Z3817,(R Z7787 u94 94),(R u65 Z231 65)⟩,⟨Z1468,(R Z5539 u87 87),Z1468,Z1468⟩,⟨(R u43 Z2245 43),(R Z6240 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2952,(R Z7030 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R (R u12 (R Z586 u11 11) 12) u16 16),(R Z4376 u87 87),(R (R u12 (R Z586 u11 11) 12) u16 16),(R (R u12 (R Z586 u11 11) 12) u16 16)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5710,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2499 49),Z6418,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3105,(R (R Z7264 u64 64) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z1077,(R Z4636 u102 102),Z1077,Z1077⟩,⟨Z1875,Z5808,Z1875,Z1875⟩,⟨(R Z2652 u20 20),(R (R Z6598 u64 64) u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3372,(R Z7373 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,Z7674,(R u1 Z42 1)⟩,⟨(R u90 Z1353 90),(R (R (R Z5395 u20 20) u84 84) u102 102),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2092,Z6088,Z2092,Z2092⟩,⟨Z2853,(R Z6852 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3854,(R Z7816 u64 64),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1510,(R (R Z5561 u87 87) u102 102),Z1510,Z1510⟩,⟨(R u45 Z2300 45),(R Z6272 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2986,(R Z7065 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u78 Z708 78),Z4492,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5738,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2522,Z6450,Z2522,Z2522⟩,⟨Z3176,(R Z7312 u16 16),Z3176,Z3176⟩⟩,⟨⟨Z1137,Z4716,Z1137,Z1137⟩,⟨(R u45 Z1892 45),Z5838,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,Z6664,Z2681,Z2681⟩,⟨Z3439,(R Z7390 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R Z7729 u64 64),(R u1 Z91 1)⟩,⟨Z1389,(R (R (R Z5423 u22 22) u87 87) u102 102),Z1389,Z1389⟩,⟨Z2177,Z6132,Z2177,Z2177⟩,⟨Z2875,(R Z6885 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u8 Z363 8),Z3880,(R Z7845 u64 64),(R u8 Z363 8)⟩,⟨(R u63 Z1576 63),Z5653,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 Z2326 109),Z6340,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3028 107),Z7131,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4536,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1779 u102 102),(R Z5762 u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2554 113),(R Z6492 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R Z7336 u16 16),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨Z1157,(R (R (R Z5330 u20 20) u84 84) u87 87),Z1157,Z1157⟩,⟨Z1965,Z5956,Z1965,Z1965⟩,⟨Z2731,Z6719,Z2731,Z2731⟩,⟨Z3505,(R Z7467 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3767,(R Z7762 u64 64),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1410,(R Z5521 u87 87),Z1410,Z1410⟩,⟨(R u107 Z2228 107),Z6184,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2891,(R Z6958 u64 64),Z2891,Z2891⟩⟩,⟨⟨Z455,(R (R (R Z4284 u20 20) u84 84) u102 102),Z455,Z455⟩,⟨Z1599,Z5677,Z1599,Z1599⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6380,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3082,Z7170,Z3082,Z3082⟩⟩,⟨⟨(R Z959 u20 20),Z4580,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1843,Z5784,Z1843,Z1843⟩,⟨(R u113 Z2603 113),Z6558,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3316,(R Z7357 u16 16),Z3316,Z3316⟩⟩,⟨⟨(R u8 Z1221 8),(R (R Z5359 u20 20) u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2035,Z6014,Z2035,Z2035⟩,⟨Z2775,(R Z6768 u16 16),Z2775,Z2775⟩,⟨Z3575,(R Z7587 u64 64),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R Z7601 u94 94),(R u1 Z5 1)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z5365 u20 20) u84 84) u102 102),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z2046,(R Z6026 u64 64),Z2046,Z2046⟩,⟨(R Z2785 u102 102),(R Z6773 u16 16),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3793,(R Z7770 u94 94),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1420,(R Z5527 u87 87),Z1420,Z1420⟩,⟨(R u107 Z2234 107),(R Z6198 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u49 Z2902 49),(R Z6992 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4297 u20 20) u84 84),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),Z5688,(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R Z2482 u110 110),Z6392,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3093,(R Z7182 u16 16),Z3093,Z3093⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z4599,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1853,(R Z5793 u102 102),Z1853,Z1853⟩,⟨(R u113 Z2614 113),(R Z6574 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3322,(R (R Z7362 u16 16) u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R Z7654 u94 94),(R u65 Z29 65)⟩,⟨Z1299,(R (R Z5383 u20 20) u84 84),Z1299,Z1299⟩,⟨(R u8 Z2062 8),(R Z6066 u94 94),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R (R Z2837 u87 87) u127 127),Z6831,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z244,Z3825,(R (R Z7795 u64 64) u94 94),Z244⟩,⟨Z1475,(R Z5545 u87 87),Z1475,Z1475⟩,⟨(R u43 Z2250 43),(R Z6252 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2970 u26 26),(R Z7054 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u45 (R u15 Z631 15) 45),(R (R Z4392 u87 87) u102 102),(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨Z1660,Z5718,Z1660,Z1660⟩,⟨(R u113 Z2509 113),Z6428,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u45 Z3124 45),(R Z7297 u16 16),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R Z1091 u87 87),Z4662,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1880,(R Z5818 u102 102),Z1880,Z1880⟩,⟨Z2662,(R Z6626 u64 64),Z2662,Z2662⟩,⟨Z3393,(R Z7378 u16 16),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3679,Z7679,(R u65 Z63 65)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z5403 u20 20) u84 84),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z6100 u64 64),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨(R Z2864 u64 64),(R Z6862 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3863,(R Z7829 u64 64),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R Z1517 u94 94),(R Z5570 u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2309 45),(R (R Z6289 u16 16) u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2991 90),(R Z7098 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4498,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5745,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2527 49),Z6464,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3186,(R Z7321 u16 16),Z3186,Z3186⟩⟩,⟨⟨(R Z1145 u94 94),(R (R (R Z5317 u20 20) u22 22) u84 84),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 Z1931 109),Z5847,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2699 49),Z6680,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3465,(R Z7395 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3737,(R (R Z7740 u64 64) u94 94),(R u65 Z116 65)⟩,⟨Z1394,(R Z5455 u22 22),Z1394,Z1394⟩,⟨(R Z2203 u110 110),Z6144,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2880,Z6895,Z2880,Z2880⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3885,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u63 Z1581 63),Z5659,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u45 Z2332 45),Z6354,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3047 u127 127),(R (R Z7144 u64 64) u94 94),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z883,Z4548,Z883,Z883⟩,⟨(R u43 Z1789 43),Z5768,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2574,Z6514,Z2574,Z2574⟩,⟨Z3305,(R Z7341 u16 16),Z3305,Z3305⟩⟩,⟨⟨Z1162,(R (R (R Z5335 u20 20) u84 84) u87 87),Z1162,Z1162⟩,⟨Z2006,Z5978,Z2006,Z2006⟩,⟨Z2746,(R Z6732 u16 16),Z2746,Z2746⟩,⟨Z3522,(R Z7511 u64 64),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3602,(R Z7611 u64 64),(R u1 Z14 1)⟩,⟨Z1254,(R (R Z5369 u20 20) u84 84),Z1254,Z1254⟩,⟨Z2050,(R Z6040 u16 16),Z2050,Z2050⟩,⟨(R u63 Z2792 63),(R Z6777 u16 16),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3799,(R Z7777 u94 94),(R u1 Z206 1)⟩,⟨(R u90 Z1440 90),(R Z5532 u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2238 107),Z6214,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2924 113),(R Z7003 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4306 u20 20) u84 84),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1627,Z5698,Z1627,Z1627⟩,⟨Z2486,(R Z6400 u64 64),Z2486,Z2486⟩,⟨Z3097,(R Z7206 u94 94),Z3097,Z3097⟩⟩,⟨⟨Z1042,Z4607,Z1042,Z1042⟩,⟨Z1862,Z5798,Z1862,Z1862⟩,⟨Z2628,(R Z6582 u94 94),Z2628,Z2628⟩,⟨Z3326,(R (R Z7366 u16 16) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z7661,Z35⟩,⟨(R u90 Z1337 90),(R (R Z5387 u20 20) u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2066,Z6074,Z2066,Z2066⟩,⟨Z2841,(R Z6839 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3830,(R Z7802 u64 64),(R (R Z272 u14 14) u22 22)⟩,⟨Z1489,(R Z5549 u87 87),Z1489,Z1489⟩,⟨(R u107 Z2270 107),(R (R Z6260 u16 16) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2976 90),(R Z7058 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4409 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1670,Z5723,Z1670,Z1670⟩,⟨(R u113 Z2513 113),Z6436,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 Z3141 109),(R Z7302 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z1124,Z4688,Z1124,Z1124⟩,⟨Z1884,(R Z5826 u102 102),Z1884,Z1884⟩,⟨Z2671,Z6638,Z2671,Z2671⟩,⟨Z3417,(R Z7383 u16 16),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3688,(R Z7686 u64 64),(R u65 Z67 65)⟩,⟨Z1365,(R (R Z5408 u20 20) u84 84),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6116,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2868,Z6870,Z2868,Z2868⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z3873,Z7834,(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5575 u87 87),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2319 109),Z6298,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u43 Z3002 43),(R Z7109 u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R (R (R u15 (R Z749 u11 11) 15) u16 16) u47 47),Z4508,(R (R (R u15 (R Z749 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z749 u11 11) 15) u16 16) u47 47)⟩,⟨Z1749,(R Z5753 u102 102),Z1749,Z1749⟩,⟨(R u49 Z2531 49),Z6470,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R (R Z3208 u94 94) u110 110),(R Z7328 u16 16),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨Z1150,(R (R (R Z5321 u20 20) u22 22) u84 84),Z1150,Z1150⟩,⟨Z1955,Z5858,Z1955,Z1955⟩,⟨(R u113 Z2713 113),Z6690,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3491,(R Z7433 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,Z7746,(R u65 Z126 65)⟩,⟨Z1399,(R (R Z5481 u22 22) u102 102),Z1399,Z1399⟩,⟨(R u43 Z2213 43),Z6156,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2884,(R Z6922 u16 16),Z2884,Z2884⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z4265 u20 20) u84 84),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u15 Z1586 15),Z5665,(R u15 Z1586 15),(R u15 Z1586 15)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6362,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3067,Z7152,Z3067,Z3067⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4558 u102 102),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u107 Z1818 107),Z5775,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2578 49),(R Z6534 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3309,(R Z7347 u16 16),Z3309,Z3309⟩⟩,⟨⟨Z1166,(R (R Z5352 u20 20) u84 84),Z1166,Z1166⟩,⟨(R Z2020 u47 47),Z5986,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R Z2757 u22 22),Z6742,(R Z2757 u22 22),(R Z2757 u22 22)⟩,⟨Z3546,(R Z7537 u94 94),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z7637,(R u65 Z21 65)⟩,⟨(R Z1279 u26 26),(R (R (R Z5374 u20 20) u84 84) u102 102),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2054,Z6050,Z2054,Z2054⟩,⟨(R u63 Z2802 63),Z6800,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3813,(R Z7783 u94 94),(R u65 Z225 65)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5536 u87 87),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2242,Z6226,Z2242,Z2242⟩,⟨Z2942,(R Z7015 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4352 u22 22),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5705,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2494 49),Z6410,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3102,Z7253,Z3102,Z3102⟩⟩,⟨⟨(R Z1067 u22 22),(R Z4624 u102 102),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1867,Z5804,Z1867,Z1867⟩,⟨Z2645,(R Z6592 u94 94),Z2645,Z2645⟩,⟨Z3333,(R Z7370 u16 16),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,Z7668,(R u1 Z39 1)⟩,⟨(R u90 Z1347 90),(R (R (R Z5392 u20 20) u84 84) u102 102),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2080,Z6082,Z2080,Z2080⟩,⟨Z2847,(R Z6849 u94 94),Z2847,Z2847⟩⟩,⟨⟨Z300,Z3847,(R Z7807 u64 64),Z300⟩,⟨Z1506,(R Z5557 u87 87),Z1506,Z1506⟩,⟨(R u107 Z2276 107),(R Z6266 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2983,(R Z7062 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R u78 Z698 78),Z4473,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1674 u94 94),(R Z5730 u102 102),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2517 113),Z6444,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3158,(R (R Z7306 u16 16) u64 64),Z3158,Z3158⟩⟩,⟨⟨Z1131,Z4704,Z1131,Z1131⟩,⟨Z1888,(R Z5832 u102 102),Z1888,Z1888⟩,⟨(R Z2678 u84 84),(R Z6650 u64 64),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3434,(R (R Z7387 u16 16) u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3712,(R (R Z7704 u64 64) u94 94),(R u65 Z71 65)⟩,⟨(R Z1385 u11 11),(R (R Z5413 u20 20) u84 84),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2172,Z6124,Z2172,Z2172⟩,⟨Z2872,(R Z6877 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u8 Z357 8),Z3877,(R Z7841 u64 64),(R u8 Z357 8)⟩,⟨Z1573,(R Z5581 u87 87),Z1573,Z1573⟩,⟨(R u109 Z2323 109),(R Z6314 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u63 (R u43 Z3011 43) 63),Z7115,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4520,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1771,Z5758,Z1771,Z1771⟩,⟨(R u113 Z2551 113),Z6486,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z7333 u16 16),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨Z1154,(R (R (R Z5325 u20 20) u22 22) u84 84),Z1154,Z1154⟩,⟨Z1961,Z5866,Z1961,Z1961⟩,⟨(R u113 Z2720 113),(R Z6698 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3498,(R Z7457 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3763,Z7755,Z139⟩,⟨Z1407,(R Z5495 u22 22),Z1407,Z1407⟩,⟨(R (R u43 (R Z2225 u11 11) 43) u47 47),(R Z6168 u64 64),(R (R u43 (R Z2225 u11 11) 43) u47 47),(R (R u43 (R Z2225 u11 11) 43) u47 47)⟩,⟨Z2888,(R Z6928 u16 16),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4270 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 Z1590 63),Z5673,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6374,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨(R Z3077 u64 64),(R Z7166 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z936,Z4572,Z936,Z936⟩,⟨(R u107 Z1830 107),Z5780,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2588 49),Z6546,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3313 u127 127),(R Z7354 u16 16),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩,⟨⟨(R u8 Z1209 8),(R (R Z5356 u20 20) u84 84),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2026,Z6005,Z2026,Z2026⟩,⟨Z2769,(R Z6765 u16 16),Z2769,Z2769⟩,⟨Z3557,(R Z7569 u94 94),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,Z7648,(R u65 Z25 65)⟩,⟨(R u90 Z1286 90),(R (R Z5378 u20 20) u84 84),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u8 Z2058 8),Z6058,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2819,Z6822,Z2819,Z2819⟩⟩,⟨⟨(R u65 Z232 65),Z3818,(R Z7788 u94 94),(R u65 Z232 65)⟩,⟨Z1469,(R Z5540 u87 87),Z1469,Z1469⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6242 u16 16),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2958,(R Z7033 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),(R Z4380 u87 87),(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨Z1656,Z5711,Z1656,Z1656⟩,⟨(R u49 Z2505 49),Z6420,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u63 (R u45 Z3108 45) 63),Z7279,(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨Z1078,(R Z4638 u102 102),Z1078,Z1078⟩,⟨Z1876,Z5809,Z1876,Z1876⟩,⟨(R Z2653 u20 20),(R (R Z6600 u64 64) u94 94),(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3375,(R Z7374 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,Z7675,(R u1 Z43 1)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z5398 u20 20) u84 84),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R (R Z2097 u72 72) u102 102),Z6092,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2856,(R (R Z6855 u64 64) u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3858,(R Z7817 u64 64),(R u15 (R u8 Z309 8) 15)⟩,⟨(R Z1513 u94 94),(R (R Z5563 u87 87) u102 102),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2301 45),(R Z6276 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u90 Z2987 90),(R Z7066 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z4493,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5740,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2523 49),Z6452,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3177,(R Z7313 u16 16),Z3177,Z3177⟩⟩,⟨⟨Z1140,Z4724,Z1140,Z1140⟩,⟨(R u45 Z1898 45),Z5839,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2682 49),Z6666,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3460,(R (R Z7391 u16 16) u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R Z7733 u94 94),(R u1 Z92 1)⟩,⟨Z1390,(R (R Z5424 u22 22) u87 87),Z1390,Z1390⟩,⟨Z2178,(R Z6134 u94 94),Z2178,Z2178⟩,⟨Z2876,Z6889,Z2876,Z2876⟩⟩,⟨⟨(R u8 Z365 8),Z3881,(R Z7847 u64 64),(R u8 Z365 8)⟩,⟨Z1577,Z5654,Z1577,Z1577⟩,⟨(R u109 Z2327 109),(R Z6346 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3033 107),(R Z7136 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4540,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1780 u102 102),(R Z5763 u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2555 113),Z6494,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3301,(R Z7337 u16 16),Z3301,Z3301⟩⟩,⟨⟨Z1158,(R (R (R Z5331 u20 20) u84 84) u87 87),Z1158,Z1158⟩,⟨Z1966,Z5960,Z1966,Z1966⟩,⟨Z2734,(R Z6722 u94 94),Z2734,Z2734⟩,⟨Z3506,(R Z7482 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3769,Z7763,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1411,(R Z5522 u87 87),Z1411,Z1411⟩,⟨(R u107 Z2229 107),Z6186,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2892,Z6972,Z2892,Z2892⟩⟩,⟨⟨Z459,(R (R Z4288 u20 20) u84 84),Z459,Z459⟩,⟨(R (R Z1619 u79 79) u87 87),Z5678,(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨Z2478,Z6382,Z2478,Z2478⟩,⟨Z3083,(R Z7171 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R Z960 u20 20),Z4584,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1847,Z5786,Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z6562,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3317,(R Z7358 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R (R Z1223 u20 20) u22 22),(R (R Z5360 u20 20) u84 84),(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨Z2038,Z6016,Z2038,Z2038⟩,⟨Z2778,(R Z6769 u16 16),Z2778,Z2778⟩,⟨Z3578,Z7589,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3598,(R Z7602 u94 94),(R u1 Z8 1)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5366 u20 20) u84 84),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2047,Z6032,Z2047,Z2047⟩,⟨(R Z2786 u102 102),(R Z6774 u16 16),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z194,Z3794,(R Z7772 u94 94),Z194⟩,⟨(R u12 Z1423 12),(R Z5528 u87 87),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u107 Z2235 107),Z6208,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u49 Z2908 49),Z6993,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4298 u20 20) u84 84),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),Z5690,(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨(R Z2483 u110 110),Z6394,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3094,(R Z7184 u16 16),Z3094,Z3094⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z4604,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1856,(R Z5794 u102 102),Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R Z6576 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3323,(R (R Z7363 u16 16) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R Z7656 u94 94),(R u65 Z30 65)⟩,⟨Z1306,(R (R Z5384 u20 20) u84 84),Z1306,Z1306⟩,⟨Z2063,(R Z6068 u94 94),Z2063,Z2063⟩,⟨(R (R Z2838 u87 87) u127 127),Z6832,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z247,Z3826,(R (R Z7796 u64 64) u94 94),Z247⟩,⟨Z1477,(R Z5546 u87 87),Z1477,Z1477⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6256 u16 16),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R Z2971 u26 26),(R Z7055 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u45 (R u15 Z633 15) 45),(R Z4400 u87 87),(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨Z1661,Z5719,Z1661,Z1661⟩,⟨(R u113 Z2510 113),Z6430,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 Z3125 45),(R (R Z7298 u16 16) u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z1093,Z4676,Z1093,Z1093⟩,⟨Z1881,(R Z5819 u102 102),Z1881,Z1881⟩,⟨Z2665,(R Z6628 u64 64),Z2665,Z2665⟩,⟨Z3395,(R Z7379 u16 16),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R Z7681 u64 64),(R u65 Z64 65)⟩,⟨Z1360,(R (R Z5404 u20 20) u84 84),Z1360,Z1360⟩,⟨Z2102,Z6102,Z2102,Z2102⟩,⟨(R Z2865 u64 64),Z6863,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3864,(R Z7831 u64 64),(R (R Z348 u72 72) u79 79)⟩,⟨Z1523,(R Z5572 u87 87),Z1523,Z1523⟩,⟨(R u45 Z2310 45),(R (R Z6290 u16 16) u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u90 Z2992 90),Z7099,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),Z4500,(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47)⟩,⟨Z1731,Z5747,Z1731,Z1731⟩,⟨(R u49 Z2528 49),Z6466,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3189,(R (R Z7323 u16 16) u94 94),Z3189,Z3189⟩⟩,⟨⟨(R Z1146 u94 94),(R (R (R Z5318 u20 20) u22 22) u84 84),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z1939 u102 102),Z5850,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u49 Z2700 49),Z6682,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3467,(R (R Z7396 u16 16) u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,Z7742,(R u65 Z117 65)⟩,⟨Z1395,(R Z5458 u22 22),Z1395,Z1395⟩,⟨(R Z2204 u110 110),Z6148,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2881,(R Z6900 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3886,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u63 (R u15 Z1582 15) 63),Z5661,(R u63 (R u15 Z1582 15) 63),(R u63 (R u15 Z1582 15) 63)⟩,⟨(R u45 Z2334 45),Z6356,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3052,Z7146,Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z4553,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨(R u43 Z1793 43),Z5770,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2575,Z6518,Z2575,Z2575⟩,⟨Z3306,(R (R Z7342 u16 16) u64 64),Z3306,Z3306⟩⟩,⟨⟨Z1163,(R (R (R Z5336 u20 20) u84 84) u87 87),Z1163,Z1163⟩,⟨Z2008,Z5980,Z2008,Z2008⟩,⟨Z2748,Z6736,Z2748,Z2748⟩,⟨Z3525,(R Z7532 u94 94),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3604,(R Z7626 u64 64),(R u1 Z18 1)⟩,⟨(R Z1275 u26 26),(R (R Z5370 u20 20) u84 84),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2051,Z6044,Z2051,Z2051⟩,⟨(R u63 Z2795 63),(R (R Z6778 u16 16) u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3800,(R Z7778 u94 94),(R u1 Z211 1)⟩,⟨(R u90 Z1443 90),(R Z5533 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2239 107),Z6216,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2928 113),(R Z7005 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4308 u20 20) u84 84),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1630,Z5699,Z1630,Z1630⟩,⟨(R u49 Z2490 49),Z6402,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3099,Z7232,Z3099,Z3099⟩⟩,⟨⟨(R Z1063 u22 22),Z4608,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1863,Z5799,Z1863,Z1863⟩,⟨Z2633,(R Z6584 u94 94),Z2633,Z2633⟩,⟨Z3327,(R (R Z7367 u16 16) u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z7664,(R u1 Z36 1)⟩,⟨(R u90 Z1341 90),(R (R Z5388 u20 20) u84 84),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u8 Z2067 8),Z6076,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2843,Z6840,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z281 78),Z3842,Z7803,(R u78 Z281 78)⟩,⟨Z1490,(R Z5552 u87 87),Z1490,Z1490⟩,⟨(R u107 Z2271 107),(R Z6261 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2978,(R (R Z7059 u16 16) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4412 u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1671,(R Z5727 u102 102),Z1671,Z1671⟩,⟨(R u113 Z2514 113),Z6438,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 Z3150 109),(R Z7303 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1125,Z4696,Z1125,Z1125⟩,⟨Z1885,(R Z5828 u102 102),Z1885,Z1885⟩,⟨Z2675,Z6640,Z2675,Z2675⟩,⟨Z3418,(R Z7384 u16 16),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,(R Z7687 u64 64),(R u65 Z68 65)⟩,⟨Z1369,(R (R Z5409 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6118,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2869,Z6871,Z2869,Z2869⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3874,(R Z7836 u64 64),(R (R Z352 u79 79) u87 87)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z5577 u87 87),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2320 109),Z6300,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z7110,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R (R u15 (R Z750 u11 11) 15) u47 47),Z4516,(R (R u15 (R Z750 u11 11) 15) u47 47),(R (R u15 (R Z750 u11 11) 15) u47 47)⟩,⟨Z1754,Z5754,Z1754,Z1754⟩,⟨(R u49 Z2532 49),Z6478,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7330 u16 16),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z1151,(R (R (R Z5322 u20 20) u22 22) u84 84),Z1151,Z1151⟩,⟨Z1956,Z5860,Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z6692,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3493,Z7445,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R Z7747 u64 64),(R u65 Z127 65)⟩,⟨Z1400,(R (R Z5482 u22 22) u102 102),Z1400,Z1400⟩,⟨(R u43 Z2216 43),Z6160,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2885,(R (R Z6923 u16 16) u94 94),Z2885,Z2885⟩⟩,⟨⟨Z406,(R (R Z4266 u20 20) u84 84),Z406,Z406⟩,⟨(R u63 Z1587 63),Z5666,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6366 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3073 u64 64),(R Z7157 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u90 Z926 90),(R Z4560 u102 102),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u107 Z1819 107),Z5776,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),Z6538,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3310,(R Z7349 u16 16),Z3310,Z3310⟩⟩,⟨⟨Z1167,(R (R Z5353 u20 20) u84 84),Z1167,Z1167⟩,⟨(R Z2021 u47 47),Z5990,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R Z2759 u22 22),(R Z6747 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩,⟨Z3547,(R (R Z7538 u64 64) u94 94),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R Z7642 u64 64),(R u65 Z22 65)⟩,⟨(R u90 Z1281 90),(R (R Z5375 u20 20) u84 84),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2055,Z6052,Z2055,Z2055⟩,⟨(R u63 Z2807 63),Z6810,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3814,(R Z7784 u94 94),(R u65 Z226 65)⟩,⟨Z1466,(R Z5537 u87 87),Z1466,Z1466⟩,⟨(R u43 Z2243 43),(R Z6230 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2946,(R Z7021 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z579 12),(R Z4373 u87 87),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5708,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2495 49),(R Z6414 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3103,(R Z7256 u64 64),Z3103,Z3103⟩⟩,⟨⟨Z1068,(R Z4628 u102 102),Z1068,Z1068⟩,⟨Z1869,Z5805,Z1869,Z1869⟩,⟨(R Z2650 u20 20),(R Z6594 u94 94),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3339,(R Z7371 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,(R Z7672 u64 64),(R u1 Z40 1)⟩,⟨(R u90 Z1348 90),(R (R (R Z5393 u20 20) u84 84) u102 102),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2081,Z6084,Z2081,Z2081⟩,⟨Z2850,(R Z6850 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z3848,(R Z7811 u64 64),(R u15 (R u8 Z302 8) 15)⟩,⟨Z1507,(R (R Z5559 u87 87) u102 102),Z1507,Z1507⟩,⟨(R Z2294 u76 76),(R Z6269 u16 16),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2984,(R Z7063 u16 16),Z2984,Z2984⟩⟩,⟨⟨(R u78 Z699 78),Z4480,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1675 u94 94),Z5735,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2518 113),(R Z6446 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3163,(R Z7308 u16 16),Z3163,Z3163⟩⟩,⟨⟨Z1133,Z4710,Z1133,Z1133⟩,⟨Z1889,(R Z5833 u102 102),Z1889,Z1889⟩,⟨(R Z2679 u84 84),Z6658,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3436,(R Z7388 u16 16),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z88,Z3713,Z7706,Z88⟩,⟨Z1387,(R (R Z5415 u20 20) u84 84),Z1387,Z1387⟩,⟨Z2175,Z6126,Z2175,Z2175⟩,⟨Z2873,(R Z6880 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u8 Z359 8),Z3878,(R Z7842 u64 64),(R u8 Z359 8)⟩,⟨Z1574,(R Z5582 u87 87),Z1574,Z1574⟩,⟨(R u109 Z2324 109),(R Z6316 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7117 u64 64),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4524 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1772,Z5759,Z1772,Z1772⟩,⟨(R u113 Z2552 113),Z6488,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R Z7334 u16 16) u94 94),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨Z1155,(R (R (R Z5328 u20 20) u84 84) u87 87),Z1155,Z1155⟩,⟨Z1962,Z5869,Z1962,Z1962⟩,⟨(R u113 Z2725 113),Z6713,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3500,(R (R Z7460 u64 64) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3764,Z7756,Z141⟩,⟨Z1408,(R Z5496 u22 22),Z1408,Z1408⟩,⟨(R u107 Z2226 107),Z6180,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2889,(R (R Z6931 u16 16) u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4274 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1591 15) 63),Z5674,(R u63 (R u15 Z1591 15) 63),(R u63 (R u15 Z1591 15) 63)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6376,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R Z3078 u64 64),Z7167,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z957 u20 20),Z4574,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1837,Z5781,Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z6550,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R Z3314 u127 127),(R Z7355 u16 16),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z1210,(R (R Z5357 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2032,Z6006,Z2032,Z2032⟩,⟨Z2771,(R Z6766 u16 16),Z2771,Z2771⟩,⟨Z3559,Z7572,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,Z7649,(R u65 Z26 65)⟩,⟨(R u90 Z1287 90),(R (R Z5379 u20 20) u84 84),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u8 Z2059 8),Z6060,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2834 u127 127),Z6823,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3820,(R (R Z7790 u64 64) u94 94),(R u65 Z233 65)⟩,⟨Z1471,(R Z5542 u87 87),Z1471,Z1471⟩,⟨(R u43 Z2247 43),(R Z6244 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2960,(R Z7035 u64 64),Z2960,Z2960⟩⟩,⟨⟨(R (R u12 (R Z588 u11 11) 12) u16 16),(R Z4384 u87 87),(R (R u12 (R Z588 u11 11) 12) u16 16),(R (R u12 (R Z588 u11 11) 12) u16 16)⟩,⟨Z1657,Z5713,Z1657,Z1657⟩,⟨(R u113 Z2506 113),Z6422,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 Z3115 45),(R Z7289 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1088,(R Z4640 u102 102),Z1088,Z1088⟩,⟨Z1877,Z5811,Z1877,Z1877⟩,⟨(R Z2654 u20 20),Z6606,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3378,(R Z7375 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3674,Z7676,(R u1 Z44 1)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z5399 u20 20) u84 84),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R (R Z2098 u72 72) u102 102),Z6094,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2859,Z6856,Z2859,Z2859⟩⟩,⟨⟨(R u8 Z310 8),Z3859,(R Z7822 u64 64),(R u8 Z310 8)⟩,⟨(R Z1514 u94 94),(R (R Z5564 u87 87) u102 102),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2306 45),(R Z6280 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u90 Z2988 90),(R (R Z7067 u16 16) u64 64),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4494,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5741,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2524 49),Z6454,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3179 u64 64),(R Z7314 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z1142 u94 94),(R (R (R (R Z5313 u20 20) u22 22) u84 84) u87 87),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u45 Z1899 45),Z5843,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2687 49),(R Z6670 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3462,(R Z7392 u16 16),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3724,(R Z7735 u94 94),(R u1 Z100 1)⟩,⟨Z1391,(R Z5448 u22 22),Z1391,Z1391⟩,⟨Z2195,(R Z6136 u94 94),Z2195,Z2195⟩,⟨Z2877,Z6891,Z2877,Z2877⟩⟩,⟨⟨(R u8 Z366 8),Z3882,(R Z7848 u64 64),(R u8 Z366 8)⟩,⟨(R u15 Z1578 15),(R Z5655 u102 102),(R u15 Z1578 15),(R u15 Z1578 15)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6348 u64 64),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u107 Z3035 107),(R Z7139 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4541,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1781,(R Z5764 u102 102),Z1781,Z1781⟩,⟨(R u113 Z2556 113),Z6506,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3302,(R Z7338 u16 16),Z3302,Z3302⟩⟩,⟨⟨Z1159,(R (R (R (R Z5332 u20 20) u84 84) u87 87) u102 102),Z1159,Z1159⟩,⟨Z1967,Z5964,Z1967,Z1967⟩,⟨Z2737,Z6723,Z2737,Z2737⟩,⟨Z3517,(R Z7485 u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3771,(R Z7765 u64 64),(R (R Z189 u72 72) u76 76)⟩,⟨Z1412,(R Z5523 u87 87),Z1412,Z1412⟩,⟨(R u107 Z2230 107),Z6188,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2893,(R Z6973 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z4289 u20 20) u84 84),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5682 u102 102),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨Z2479,Z6384,Z2479,Z2479⟩,⟨Z3085,(R Z7172 u64 64),Z3085,Z3085⟩⟩,⟨⟨Z962,(R Z4592 u102 102),Z962,Z962⟩,⟨Z1849,(R Z5789 u102 102),Z1849,Z1849⟩,⟨(R u113 Z2605 113),(R Z6566 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3318,(R Z7359 u16 16),Z3318,Z3318⟩⟩,⟨⟨Z1242,(R (R Z5361 u20 20) u84 84),Z1242,Z1242⟩,⟨Z2041,Z6020,Z2041,Z2041⟩,⟨(R Z2781 u102 102),(R (R Z6770 u16 16) u94 94),(R Z2781 u102 102),(R Z2781 u102 102)⟩,⟨Z3582,Z7593,Z3582,Z3582⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37891 ok37891)
