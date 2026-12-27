import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s35314 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 79169333723152) (lf 57349) (lf 57349)) (node (lf 88521357615247) (lf 927825091357048856) (lf 88521357615247) (lf 88521357615247)) (node (lf 125907840311429) (lf 954876379022393422) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315742763) (lf 936836693356052500) (lf 7315742763) (lf 7315742763))) (node (node (lf 9740205143287027277830) (lf 94562295316515) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 837764100167843978) (lf 6442975260) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082885) (lf 1071972721200316458) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443662517) (lf 130852622024760) (lf 16443662517) (lf 16443662517))) (node (node (lf 2080497675) (lf 116559172304980) (lf 2080497675) (lf 2080497675)) (node (lf 1482805) (lf 954849988864278558) (lf 1482805) (lf 1482805)) (node (lf 114912791199888) (lf 8781397851398063046664) (lf 114912791199888) (lf 114912791199888)) (node (lf 3424537) (lf 1062940778772758566) (lf 3424537) (lf 3424537))) (node (node (lf 83418980840616371454885892) (lf 7822320286348798918672) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 94905178124557991190806554) (lf 900819985864589366) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778271) (lf 8560054939110678544396) (lf 778271) (lf 778271)) (node (lf 3244363) (lf 1098992670905106512) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204363) (lf 878304192119652376) (lf 1204363) (lf 1204363)) (node (lf 352291) (lf 810734797835190300) (lf 352291) (lf 352291)) (node (lf 13893165191) (lf 116007872430092) (lf 13893165191) (lf 13893165191)) (node (lf 7315693645) (lf 855787293226024980) (lf 7315693645) (lf 7315693645))) (node (node (lf 13490069641) (lf 100059853537315) (lf 13490069641) (lf 13490069641)) (node (lf 130303739125925) (lf 8322285596) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707800064226900869260) (lf 129756533588076) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056427) (lf 1044949473497514064) (lf 2056427) (lf 2056427))) (node (node (lf 1187857) (lf 810727101253779472) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 900814488306450476) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308436063486623764) (lf 1071960074534895624) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3227941) (lf 1044928579018096682) (lf 3227941) (lf 3227941))) (node (node (lf 1677910023) (lf 837753097467166744) (lf 1677910023) (lf 1677910023)) (node (lf 9224218816401005428890) (lf 100063880413238) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1925283) (lf 1071960074803331084) (lf 1925283) (lf 1925283)) (lf 3359063))) (node (node (node (lf 4630814725) (lf 4496818204) (lf 4630814725) (lf 4630814725)) (node (lf 15369412773) (lf 927836086473162780) (lf 15369412773) (lf 15369412773)) (node (lf 128107132035271) (lf 1062965520469164052) (lf 128107132035271) (lf 128107132035271)) (node (lf 909415) (lf 765703206855852070) (lf 909415) (lf 909415))) (node (node (lf 13624500363) (lf 954870335869190202) (lf 13624500363) (lf 13624500363)) (node (lf 7449600039) (lf 6863008537417445982238) (lf 7449600039) (lf 7449600039)) (node (lf 131405532684431) (lf 846753704886501384) (lf 131405532684431) (lf 131405532684431)) (node (lf 3227907) (lf 801730897383931940) (lf 3227907) (lf 3227907))) (node (node (lf 114909770817679) (lf 7526983229984559317008) (lf 114909770817679) (lf 114909770817679)) (node (lf 31339772796951) (lf 7527091336166825705524) (lf 31339772796951) (lf 31339772796951)) (node (lf 974919) (lf 8707502790911056789516) (lf 974919) (lf 974919)) (node (lf 3227955) (lf 855787295239290930) (lf 3227955) (lf 3227955))) (node (node (lf 10330573028832560971784) (lf 7822131139562495524888) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4228309023) (lf 927843784262795322) (lf 4228309023) (lf 4228309023)) (node (lf 15638241445) (lf 846766899428884494) (lf 15638241445) (lf 15638241445)) (lf 3228003))) (node (node (node (lf 79187223900077411688054791) (lf 837756396002107422) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1908903) (lf 918834384642424860) (lf 1908903) (lf 1908903)) (node (lf 13893214411) (lf 116011094540324) (lf 13893214411) (lf 13893214411)) (node (lf 111830139851395719213236274) (lf 1044928582776586282) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 112711552835723) (lf 116561319460928) (lf 112711552835723) (lf 112711552835723)) (node (lf 92487031319406406334308386) (lf 918821190502973470) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5436465169) (lf 747685508200841224) (lf 5436465169) (lf 5436465169)) (node (lf 3195149) (lf 936852087592583204) (lf 3195149) (lf 3195149))) (node (node (lf 12013756563) (lf 7822239221555506102288) (lf 12013756563) (lf 12013756563)) (node (lf 104465887019174) (lf 98964368523316) (lf 104465887019174) (lf 104465887019174)) (node (lf 12765696389844098957338) (lf 6567779557548658819084) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 3408193) (lf 1062957271447273528) (lf 3408193) (lf 3408193))) (node (node (lf 10671579275) (lf 819738699360550936) (lf 10671579275) (lf 10671579275)) (node (lf 1663171) (lf 113258019799104) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 1062952875682791438) (lf 16040911047) (lf 16040911047)) (lf 3277173)))) (node (node (node (node (lf 155655) (lf 79169334018064) (lf 155655) (lf 155655)) (node (lf 87971601793166) (lf 7527172385566955733016) (lf 87971601793166) (lf 87971601793166)) (node (lf 8412670170696942895236) (lf 950340894362599432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16846266603) (lf 6567779561946705330196) (lf 16846266603) (lf 16846266603))) (node (node (lf 110510650499207) (lf 94568939749420) (lf 110510650499207) (lf 110510650499207)) (node (lf 1417261) (lf 954873077803057180) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1044951123972915250) (lf 112713566560397) (lf 112713566560397)) (node (lf 1103514964915290292) (lf 114361827065936) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 87420906365067) (lf 8322285635) (lf 87420906365067) (lf 87420906365067)) (node (lf 29140480991253) (lf 7527082324569524437036) (lf 29140480991253) (lf 29140480991253)) (node (lf 696403) (lf 8560054936911655288840) (lf 696403) (lf 696403)) (node (lf 3391773) (lf 1062952877293404198) (lf 3391773) (lf 3391773))) (node (node (lf 117110136283283) (lf 918813495263854608) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916399648939) (lf 100062001102902) (lf 103916399648939) (lf 103916399648939)) (node (lf 193520556818512) (lf 9002812825677532119052) (lf 193520556818512) (lf 193520556818512)) (node (lf 3457357) (lf 1099008064067895404) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 918841536568459288) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 900806791724777500) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 1062965519932293132) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792233005) (lf 7674701299961603538964) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1006739467) (lf 918834390481076278) (lf 1006739467) (lf 1006739467)) (node (lf 15906218149) (lf 7822194193255813709854) (lf 15906218149) (lf 15906218149)) (node (lf 1695823) (lf 134154580099188) (lf 1695823) (lf 1695823)) (node (lf 208915598884980) (lf 1062977066146562152) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 44531361882121) (lf 900799095143366672) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702859460773) (lf 94564442964012) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206549) (lf 7674728314962298044424) (lf 134705007206549) (lf 134705007206549)) (node (lf 3162407) (lf 882808892466692138) (lf 3162407) (lf 3162407))) (node (node (lf 2080563207) (lf 927825091356753944) (lf 2080563207) (lf 2080563207)) (node (lf 12685099180) (lf 954865381221597242) (lf 12685099180) (lf 12685099180)) (node (lf 7852597349) (lf 8781695091172493295628) (lf 7852597349) (lf 7852597349)) (lf 3359067))) (node (node (node (lf 13221568645) (lf 113260637044764) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 819754091852234780) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 116009618112550) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407344877774) (lf 882796797167697958) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 42333143932939) (lf 107214866743354) (lf 42333143932939) (lf 42333143932939)) (node (lf 1360147563424301070) (lf 7600878300367170224158) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 1071971074416623758) (lf 8707493781512778776584) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 3318163) (lf 7674647265562168016932) (lf 3318163) (lf 3318163))) (node (node (lf 10805715085) (lf 711647914283483152) (lf 10805715085) (lf 10805715085)) (node (lf 65425170178103) (lf 819754096549871668) (lf 65425170178103) (lf 65425170178103)) (node (lf 1728711) (lf 738678309214519308) (lf 1728711) (lf 1728711)) (node (lf 3359031) (lf 1071960077353467954) (lf 3359031) (lf 3359031))) (node (node (lf 10268868744) (lf 6862963498122637312024) (lf 10268868744) (lf 10268868744)) (node (lf 12819292319) (lf 102262903668794) (lf 12819292319) (lf 12819292319)) (node (lf 16443547845) (lf 8560036925811680657422) (lf 16443547845) (lf 16443547845)) (lf 3342697))) (node (node (node (lf 11208351879) (lf 89620801388574) (lf 11208351879) (lf 11208351879)) (node (lf 15637717129) (lf 100063880069148) (lf 15637717129) (lf 15637717129)) (node (lf 13893197963) (lf 116011094556710) (lf 13893197963) (lf 13893197963)) (node (lf 1126034063570387122) (lf 97867272749106) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 774698310208405636) (lf 10939760704) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 100617462112403) (lf 86869740617758) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510223437) (lf 103364831543304) (lf 6510223437) (lf 6510223437)) (node (lf 3408145) (lf 1098981674178215972) (lf 3408145) (lf 3408145))) (node (node (lf 46730922074131) (lf 7379535378184181071888) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737953542169) (lf 918833288352202804) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810587) (lf 7231862344203410636812) (lf 1810587) (lf 1810587)) (node (lf 3522881) (lf 936853188714823742) (lf 3522881) (lf 3522881))) (node (node (lf 837756402512576650) (lf 7822239225953552613400) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 46734143692805) (lf 7600977402648716738632) (lf 46734143692805) (lf 46734143692805)) (node (lf 1908841) (lf 8560226076996030562318) (lf 1908841) (lf 1908841)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 89619862126608) (lf 1138821) (lf 1138821)) (node (lf 104464276209806) (lf 918817893310365720) (lf 104464276209806) (lf 104464276209806)) (node (lf 4899528711) (lf 950357387037261832) (lf 4899528711) (lf 4899528711)) (node (lf 16040943819) (lf 846767999343181844) (lf 16040943819) (lf 16040943819))) (node (node (lf 84122371432581) (lf 98960543318068) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403915789) (lf 954875276826345500) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960662733) (lf 116011630624824) (lf 130306960662733) (lf 130306960662733)) (node (lf 1999080) (lf 134153036365940) (lf 1999080) (lf 1999080))) (node (node (lf 113810124972175) (lf 6641512492847125954576) (lf 113810124972175) (lf 113810124972175)) (node (lf 64325255864357) (lf 7527091331768779194412) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728707) (lf 9002812823478508863496) (lf 1728707) (lf 1728707)) (node (lf 3522845) (lf 8707908129171172032550) (lf 3522845) (lf 3522845))) (node (node (lf 117110136283269) (lf 927820696397660176) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911211163) (lf 900819987475267638) (lf 105015911211163) (lf 105015911211163)) (node (lf 106994141370981130044981282) (lf 1044912086343680012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457359) (lf 8707800059272789360708) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1409359877) (lf 107212585041944) (lf 1409359877) (lf 1409359877)) (node (lf 10773348927599370608674) (lf 86867861291036) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57729259970569) (lf 950349691261059092) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307833233612) (lf 90170691354660) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 9597722763) (lf 107214598307894) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 6862999530218191224862) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 1062965523690389572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056383) (lf 747687701855387684) (lf 2056383) (lf 2056383))) (node (node (lf 79724190736521) (lf 79171279880208) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098981675319574692) (lf 918828888426643500) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1098999269653364884) (lf 8781587002582412951560) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3391789) (lf 1071960076816597034) (lf 3391789) (lf 3391789))) (node (node (lf 31337759301653) (lf 6346391613663047041048) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362592315) (lf 7822320309438543102010) (lf 4362592315) (lf 4362592315)) (node (lf 7315693637) (lf 765699907113009166) (lf 7315693637) (lf 7315693637)) (lf 3375457))) (node (node (node (lf 11074183301) (lf 116561319460892) (lf 11074183301) (lf 11074183301)) (node (lf 12282290311) (lf 918833285130780700) (lf 12282290311) (lf 12282290311)) (node (lf 1044945627757707400) (lf 116011228725310) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315726417) (lf 1071947981517602854) (lf 7315726417) (lf 7315726417))) (node (node (lf 42334217707533) (lf 109955995164736) (lf 42334217707533) (lf 42334217707533)) (node (lf 1409168) (lf 837756396404949022) (lf 1409168) (lf 1409168)) (node (lf 53331750412365) (lf 6272532570977943535624) (lf 53331750412365) (lf 53331750412365)) (node (lf 3547567) (lf 9002812838871671652388) (lf 3547567) (lf 3547567))) (node (node (lf 14026940553) (lf 6715425569931664982032) (lf 14026940553) (lf 14026940553)) (node (lf 93696104730989123407855654) (lf 7822257255745224917044) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385241) (lf 87970325921804) (lf 5973385241) (lf 5973385241)) (node (lf 3359035) (lf 9003083062545895768114) (lf 3359035) (lf 3359035))) (node (node (lf 2080612379) (lf 6715425574329711493144) (lf 2080612379) (lf 2080612379)) (node (lf 175926223028280) (lf 109957605818432) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892455) (lf 8707628892800135020558) (lf 1892455) (lf 1892455)) (lf 3408241))) (node (node (node (lf 1122313) (lf 954852741804097566) (lf 1122313) (lf 1122313)) (node (lf 3959791659) (lf 927843783054671900) (lf 3959791659) (lf 3959791659)) (node (lf 59928551710733) (lf 950357389318963242) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727329300565) (lf 1044932980823097394) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 918828891447050372) (lf 109957605818435) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 102816619585683) (lf 900806793335734302) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750363153) (lf 1062937482117349384) (lf 53331750363153) (lf 53331750363153)) (node (lf 3391763) (lf 8707800041680603316260) (lf 3391763) (lf 3391763))) (node (node (lf 29139004497941) (lf 837748701971038224) (lf 29139004497941) (lf 29139004497941)) (node (lf 1405158271937314840) (lf 98964368785460) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 2056395) (lf 7674593209172499939340) (lf 2056395) (lf 2056395)) (node (lf 3227973) (lf 1098982775300456510) (lf 3227973) (lf 3227973))) (node (node (lf 156132597514252) (lf 7379535382582227583000) (lf 156132597514252) (lf 156132597514252)) (node (lf 117111747322053) (lf 927851480844189768) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257865) (lf 8781713106670514438158) (lf 15638257865) (lf 15638257865)) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 734173610880778264) (lf 1138823) (lf 1138823)) (node (lf 10805821584) (lf 954846690329395224) (lf 10805821584) (lf 10805821584)) (node (lf 13893181639) (lf 950340894631034892) (lf 13893181639) (lf 13893181639)) (node (lf 9224444023324234301610) (lf 9002812830075578630164) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110511187370117) (lf 837769590141796387) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611234469) (lf 113256140750876) (lf 11611234469) (lf 11611234469)) (node (lf 121509793800333) (lf 104466221883454) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389615675) (lf 936856485370658884) (lf 8389615675) (lf 8389615675))) (node (node (lf 927820697673220230) (lf 7526956208386795044880) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11363716797751741415444) (lf 837764092986343468) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 64327403610133) (lf 882808890184990728) (lf 64327403610133) (lf 64327403610133)) (node (lf 3490079) (lf 846774597889441834) (lf 3490079) (lf 3490079))) (node (node (lf 954862087049461892) (lf 711652306021744664) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7010609527555859234970) (lf 7822347328837284118582) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 882808890453426188) (lf 1876131) (lf 1876131)) (lf 3424597))) (node (node (node (lf 2483134469) (lf 107214597963804) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 837764092583575580) (lf 12148121765) (lf 12148121765)) (node (lf 99135754527527676485877768) (lf 116011094409236) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 130307430383788) (lf 936838893184614436) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10403045515) (lf 107214866481210) (lf 10403045515) (lf 10403045515)) (node (lf 4228210703) (lf 7600869293167915466782) (lf 4228210703) (lf 4228210703)) (node (lf 131405666967695) (lf 720652915320127496) (lf 131405666967695) (lf 131405666967695)) (node (lf 3162371) (lf 765702100364902436) (lf 3162371) (lf 3162371))) (node (node (lf 88520417992841) (lf 6715326490739862650896) (lf 88520417992841) (lf 88520417992841)) (node (lf 1098981675319459988) (lf 954857687324721196) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 974937) (lf 6124958620587021942796) (lf 974937) (lf 974937)) (node (lf 3457327) (lf 8781695107665167712298) (lf 3457327) (lf 3457327))) (node (node (lf 10330428896601853558792) (lf 711652308303462424) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592287) (lf 7822338323837052616762) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 1044923084010487822) (lf 6778560549) (lf 6778560549)) (lf 3490145))) (node (node (node (lf 1105927) (lf 810737553727979550) (lf 1105927) (lf 1105927)) (node (lf 1035927981061849222) (lf 98964368424988) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302231115) (lf 127557510103144) (lf 5302231115) (lf 5302231115)) (node (lf 202317522337872) (lf 103365502828586) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 81000834017453136398098442) (lf 113254932701248) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 63225610018867) (lf 7822257243650597011486) (lf 63225610018867) (lf 63225610018867)) (node (lf 5436465225) (lf 8781289765007005958152) (lf 5436465225) (lf 5436465225)) (node (lf 3227913) (lf 1062939679261130788) (lf 3227913) (lf 3227913))) (node (node (lf 3422724115) (lf 810727104206766096) (lf 3422724115) (lf 3422724115)) (node (lf 104465887019174) (lf 918833285130879028) (lf 104465887019174) (lf 104465887019174)) (node (lf 1007699) (lf 936836692819181580) (lf 1007699) (lf 1007699)) (node (lf 3506491) (lf 129754989428792) (lf 3506491) (lf 3506491))) (node (node (lf 2080595987) (lf 7822230218754297856024) (lf 2080595987) (lf 2080595987)) (node (lf 565315) (lf 112156629106752) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 855787292823371790) (lf 7986798631) (lf 7986798631)) (lf 3539313))) (node (node (node (lf 40133852274697) (lf 86867861594142) (lf 40133852274697) (lf 40133852274697)) (node (lf 90068884532266470469812234) (lf 109955995140124) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928551661581) (lf 950367284923760682) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724904574675183108148) (lf 107762877497400) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1140973575) (lf 112156629106755) (lf 1140973575) (lf 1140973575)) (node (lf 8929061901273753084066) (lf 918821193724297246) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 114912858316945) (lf 7231862342004387381256) (lf 114912858316945) (lf 114912858316945)) (node (lf 3277077) (lf 846774597621006374) (lf 3277077) (lf 3277077))) (node (node (lf 29139004465157) (lf 927820693310537744) (lf 29139004465157) (lf 29139004465157)) (node (lf 11585104751532957909034) (lf 7600896327959819272246) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832804045) (lf 765688906225369100) (lf 14832804045) (lf 14832804045)) (node (lf 3408201) (lf 1071964476071067716) (lf 3408201) (lf 3408201))) (node (node (lf 10551960982613777399830) (lf 837753100017549336) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111478853765) (lf 954875277631717452) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241481) (lf 801728704534691860) (lf 15638241481) (lf 15638241481)) (lf 3506557))))) (node (node (node (node (node (lf 90117) (lf 734173610343907344) (lf 90117) (lf 90117)) (node (lf 105014166282395) (lf 954846689523925016) (lf 105014166282395) (lf 105014166282395)) (node (lf 8412670172896167502018) (lf 113258019946574) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449960491) (lf 1044923084413141012) (lf 7449960491) (lf 7449960491))) (node (node (lf 9740205143287027277828) (lf 94568939257900) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1053944578930204834) (lf 8322023452) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130306155323595) (lf 1098994318964588586) (lf 130306155323595) (lf 130306155323595)) (node (lf 16443547861) (lf 134151156957240) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080497671) (lf 116561319788628) (lf 2080497671) (lf 2080497671)) (node (lf 31339638579237) (lf 954849990743326750) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912791167120) (lf 765686707202113544) (lf 114912791167120) (lf 114912791167120)) (node (lf 3490073) (lf 855787294433984550) (lf 3490073) (lf 3490073))) (node (node (lf 83418980840616371656237060) (lf 900799096754339856) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105016045559987) (lf 918834384642506806) (lf 105016045559987) (lf 105016045559987)) (node (lf 1585320401457315920) (lf 8707628891700623392780) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293515) (lf 1062977068025610344) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335435) (lf 83567178965016) (lf 1335435) (lf 1335435)) (node (lf 417827) (lf 819741997224149020) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 116011094343692) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389501005) (lf 936852086518841364) (lf 8389501005) (lf 8389501005))) (node (node (lf 13490135177) (lf 100066497396790) (lf 13490135177) (lf 13490135177)) (node (lf 130303739125901) (lf 6715389548831227346974) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 130854501072979) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056379) (lf 1062963872007028816) (lf 2056379) (lf 2056379))) (node (node (lf 9346855575561) (lf 819734300642738192) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573477) (lf 918828887084367916) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308434414017740820) (lf 7231979435594699227144) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260709) (lf 1062942977796014122) (lf 3260709) (lf 3260709))) (node (node (lf 3691192343) (lf 83567178907672) (lf 3691192343) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 900822184887844922) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 8707718963693170966540) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424599))) (node (node (node (lf 9463472261) (lf 13086752796) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 954857684640038940) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614601) (lf 1098994317488193556) (lf 114912455614601) (lf 114912455614601)) (node (lf 909391) (lf 801732003874881574) (lf 909391) (lf 909391))) (node (node (lf 7453250302387237781643) (lf 102261024309283) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449403407) (lf 819741997895434270) (lf 7449403407) (lf 7449403407)) (node (lf 1071971074416656582) (lf 7231754255613330292744) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 3252619) (lf 846774597486788644) (lf 3252619) (lf 3252619))) (node (node (lf 14026940559) (lf 7600770206279531741200) (lf 14026940559) (lf 14026940559)) (node (lf 65424767508531) (lf 7600878312461798129716) (lf 65424767508531) (lf 65424767508531)) (node (lf 581655) (lf 8781289767206029213708) (lf 581655) (lf 581655)) (node (lf 3309875) (lf 936852088532107314) (lf 3309875) (lf 3309875))) (node (node (lf 88520954912905) (lf 711652310450946072) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911309471) (lf 927843786141843514) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443613413) (lf 8781388847497343172622) (lf 16443613413) (lf 16443613413)) (lf 3309923))) (node (node (node (lf 9597689991) (lf 837759151492251678) (lf 9597689991) (lf 9597689991)) (node (lf 15637733513) (lf 927841584031383580) (lf 15637733513) (lf 15637733513)) (node (lf 15772262603) (lf 950373881590972452) (lf 15772262603) (lf 15772262603)) (node (lf 16846332147) (lf 1062942981286101034) (lf 16846332147) (lf 16846332147))) (node (node (lf 112709673787525) (lf 10939531328) (lf 112709673787525) (lf 112709673787525)) (node (lf 92487031301390908245950482) (lf 927828389891932190) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750395977) (lf 765699906710355976) (lf 53331750395977) (lf 53331750395977)) (node (lf 3244301) (lf 1044938478649671716) (lf 3244301) (lf 3244301))) (node (node (lf 945853788618653843) (lf 819734303461523472) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 35737953558581) (lf 900818887963639860) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 738667308461096972) (lf 1810643) (lf 1810643)) (node (lf 3440961) (lf 1062963868517138488) (lf 3440961) (lf 3440961))) (node (node (lf 12550660251) (lf 7379517368183718068248) (lf 12550660251) (lf 12550660251)) (node (lf 1613893) (lf 116554675683392) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1071960074937548814) (lf 16040911015) (lf 16040911015)) (lf 3309941)))) (node (node (node (node (lf 155659) (lf 954852740864573456) (lf 155659) (lf 155659)) (node (lf 104464343359642) (lf 7822320290746845429784) (lf 104464343359642) (lf 104464343359642)) (node (lf 8412670172895966150788) (lf 116009215262728) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906726091) (lf 738671706507608084) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268778631) (lf 107213927448620) (lf 10268778631) (lf 10268778631)) (node (lf 24741897609229) (lf 109957605818396) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 1062965522482430002) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986896951) (lf 127555966599272) (lf 7986896951) (lf 7986896951))) (node (node (lf 113809185431691) (lf 13087244384) (lf 113809185431691) (lf 113809185431691)) (node (lf 64324987412517) (lf 810742499248603180) (lf 64324987412517) (lf 64324987412517)) (node (lf 942163) (lf 8707628889501600137224) (lf 942163) (lf 942163)) (node (lf 3440925) (lf 1071960076548161574) (lf 3440925) (lf 3440925))) (node (node (lf 99516071190661) (lf 918813497142902800) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916399648923) (lf 100063880151094) (lf 103916399648923) (lf 103916399648923)) (node (lf 843877) (lf 103363488710668) (lf 843877) (lf 843877)) (node (lf 3490125) (lf 7674728344649111994430) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7158066364012550996100) (lf 83569326448664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 918821190502694940) (lf 1466531) (lf 1466531)) (node (lf 57729259986953) (lf 950352989393338382) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016824868412175078228012) (lf 747687708834709540) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 2885787659) (lf 918841538581725238) (lf 2885787659) (lf 2885787659)) (node (lf 12684992653) (lf 774706003769131038) (lf 12684992653) (lf 12684992653)) (node (lf 61028331806735) (lf 936853181668393022) (lf 61028331806735) (lf 61028331806735)) (node (lf 208915598884972) (lf 1099005863165591656) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1225023080250851340) (lf 918813493921284112) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702859460757) (lf 94566322012204) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470204565) (lf 8560172030501967134728) (lf 134704470204565) (lf 134704470204565)) (node (lf 3211559) (lf 936852087995236394) (lf 3211559) (lf 3211559))) (node (node (lf 3691241495) (lf 954846689523630104) (lf 3691241495) (lf 3691241495)) (node (lf 12685050028) (lf 102261024358458) (lf 12685050028) (lf 12685050028)) (node (lf 7047258181) (lf 8781713105571002810380) (lf 7047258181) (lf 7047258181)) (lf 3391835))) (node (node (node (lf 10000375941) (lf 116553869975580) (lf 10000375941) (lf 10000375941)) (node (lf 3691307015) (lf 837768490630152220) (lf 3691307015) (lf 3691307015)) (node (lf 128106595131529) (lf 116009886548010) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976937) (lf 936839992696242214) (lf 7449976937) (lf 7449976937))) (node (node (lf 15944059559941) (lf 107214866972730) (lf 15944059559941) (lf 15944059559941)) (node (lf 1360147564766511118) (lf 7822239229252087496734) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 1071970524325265550) (lf 8781280757807751200776) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 3326211) (lf 8560090981101837107236) (lf 3326211) (lf 3326211))) (node (node (lf 14026940557) (lf 6715389541134645952528) (lf 14026940557) (lf 14026940557)) (node (lf 31339772698647) (lf 837768491032854580) (lf 31339772698647) (lf 31339772698647)) (node (lf 1720518) (lf 747685508469276684) (lf 1720518) (lf 1720518)) (node (lf 3178809) (lf 1098981675117740082) (lf 3178809) (lf 3178809))) (node (node (lf 10738671752) (lf 774702703086764056) (lf 10738671752) (lf 10738671752)) (node (lf 105015844192414) (lf 918844280247222336) (lf 105015844192414) (lf 105015844192414)) (node (lf 16443547813) (lf 846770197963816974) (lf 16443547813) (lf 16443547813)) (lf 3244397))) (node (node (node (lf 13355835527) (lf 86865915412510) (lf 13355835527) (lf 13355835527)) (node (lf 1908873) (lf 102258876825628) (lf 1908873) (lf 1908873)) (node (lf 15772246155) (lf 855775195041349670) (lf 15772246155) (lf 15772246155)) (node (lf 2007157) (lf 103366039699506) (lf 2007157) (lf 2007157))) (node (node (lf 918813498284261508) (lf 8322048064) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133602945179827) (lf 7527172388865490616350) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750395921) (lf 882793497022201864) (lf 53331750395921) (lf 53331750395921)) (node (lf 3457297) (lf 7674701308757696561188) (lf 3457297) (lf 3457297))) (node (node (lf 29139004465171) (lf 7527109330774125920272) (lf 29139004465171) (lf 29139004465171)) (node (lf 11511056563710617616408) (lf 7822347327737772490804) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1728715) (lf 9002749775282748817420) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 1044939579771912254) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 819738701508034584) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 7822338331533634011208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274569) (lf 8781587005880947834894) (lf 7047274569) (lf 7047274569)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 79171280199696) (lf 1204357) (lf 1204357)) (node (lf 88521357598865) (lf 918817895189413912) (lf 88521357598865) (lf 88521357598865)) (node (lf 6912860231) (lf 116007603994632) (lf 6912860231) (lf 6912860231)) (node (lf 16040943787) (lf 846770198366470164) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731907717) (lf 107214463828020) (lf 9731907717) (lf 9731907717)) (node (lf 1351139264859291684) (lf 112156629106716) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 121510062301325) (lf 127557509644344) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056315) (lf 882809991307231294) (lf 2056315) (lf 2056315))) (node (node (lf 113810124955787) (lf 6715299469142098378768) (lf 113810124955787) (lf 113810124955787)) (node (lf 64325255864341) (lf 7822239236948668891180) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990867) (lf 103363220275208) (lf 1990867) (lf 1990867)) (node (lf 3359007) (lf 8781695105466144456742) (lf 3359007) (lf 3359007))) (node (node (lf 810731505810817156) (lf 954842292282884112) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 138001528610987) (lf 7822338321638029361206) (lf 138001528610987) (lf 138001528610987)) (node (lf 1892581) (lf 1062926485121597452) (lf 1892581) (lf 1892581)) (node (lf 3490127) (lf 8781713156148537688168) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2483101701) (lf 89620801110044) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 86869740339228) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874249) (lf 950350790772703252) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307833233580) (lf 103365100175396) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10403029131) (lf 102258876825635) (lf 10403029131) (lf 10403029131)) (node (lf 4228210727) (lf 810734798640676894) (lf 4228210727) (lf 4228210727)) (node (lf 100949364644900102929432590) (lf 1062963868517163088) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958079) (lf 846768000416923684) (lf 1958079) (lf 1958079))) (node (node (lf 88520417992845) (lf 79173158928400) (lf 88520417992845) (lf 88520417992845)) (node (lf 1098981675319574676) (lf 918828890305691692) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1098995421161226388) (lf 9002947931467330224136) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3457325) (lf 1098981674580869162) (lf 3457325) (lf 3457325))) (node (node (lf 31337759301641) (lf 6641539518842936737816) (lf 31337759301641) (lf 31337759301641)) (node (lf 35738356244511) (lf 900822186498523194) (lf 35738356244511) (lf 35738356244511)) (node (lf 7315693605) (lf 103364831592462) (lf 7315693605) (lf 7315693605)) (lf 3408225))) (node (node (node (lf 13221666949) (lf 10939531292) (lf 13221666949) (lf 13221666949)) (node (lf 15503646887) (lf 927840484519739420) (lf 15503646887) (lf 15503646887)) (node (lf 1044949476249747592) (lf 116011631378500) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1657385143260479568) (lf 1098969579281874982) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 42333143932933) (lf 112161125400640) (lf 42333143932933) (lf 42333143932933)) (node (lf 1466419) (lf 7379535385880762466334) (lf 1466419) (lf 1466419)) (node (lf 5436465229) (lf 7674485120582419595272) (lf 5436465229) (lf 5436465229)) (node (lf 3490055) (lf 103365099323428) (lf 3490055) (lf 3490055))) (node (node (lf 14027071633) (lf 6862999522521609830416) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730989123407855638) (lf 837768493180338228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288969) (lf 103364831576076) (lf 6510288969) (lf 6510288969)) (node (lf 3391803) (lf 104466221613112) (lf 3391803) (lf 3391803))) (node (node (lf 1946378259) (lf 810731500105793560) (lf 1946378259) (lf 1946378259)) (node (lf 21475369022) (lf 109959484866624) (lf 21475369022) (lf 21475369022)) (node (lf 7449944167) (lf 8781415869095107444750) (lf 7449944167) (lf 7449944167)) (lf 3457393))) (node (node (node (lf 40133315338247) (lf 954870333990141982) (lf 40133315338247) (lf 40133315338247)) (node (lf 3020251147) (lf 954865381221548060) (lf 3020251147) (lf 3020251147)) (node (lf 59928820162629) (lf 116009885696042) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727329300533) (lf 1062947379332612146) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 918828891648401540) (lf 954875282128011340) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133603213631667) (lf 900806795214782494) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436416017) (lf 1098966279136378888) (lf 5436416017) (lf 5436416017)) (node (lf 3522835) (lf 9002947946860493013028) (lf 3522835) (lf 3522835))) (node (node (lf 46731190542357) (lf 837748703850086416) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 837769590544482358) (lf 1531963) (lf 1531963)) (node (lf 1663131) (lf 8560036924712169029644) (lf 1663131) (lf 1663131)) (node (lf 3260741) (lf 936856487249707076) (lf 3260741) (lf 3260741))) (node (node (lf 156132597465100) (lf 7527109335172172431384) (lf 156132597465100) (lf 156132597465100)) (node (lf 125907840344261) (lf 954873080487510088) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908967) (lf 738678309751390228) (lf 1908967) (lf 1908967)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 878288798956634136) (lf 1204359) (lf 1204359)) (node (lf 10805772432) (lf 954846692208443416) (lf 10805772432) (lf 10805772432)) (node (lf 15503794375) (lf 116009215295500) (lf 15503794375) (lf 15503794375)) (node (lf 1941613) (lf 103364025581588) (lf 1941613) (lf 1941613))) (node (node (lf 13490004101) (lf 837769597188259894) (lf 13490004101) (lf 13490004101)) (node (lf 12684992683) (lf 113258019799068) (lf 12684992683) (lf 12684992683)) (node (lf 130305886822541) (lf 116011631607876) (lf 130305886822541) (lf 130305886822541)) (node (lf 8255332411) (lf 1044942876427747396) (lf 8255332411) (lf 8255332411))) (node (node (lf 927828394321764490) (lf 7822104113566684741648) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 103915996995749) (lf 7822257251347178405932) (lf 103915996995749) (lf 103915996995749)) (node (lf 64327135043605) (lf 936852085713534984) (lf 64327135043605) (lf 64327135043605)) (node (lf 3522847) (lf 9002812842170206535722) (lf 3522847) (lf 3522847))) (node (node (lf 954862087250813060) (lf 774702701744455704) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9224227824150620029098) (lf 927841585239539766) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 936852085981970444) (lf 1925351) (lf 1925351)) (lf 3473749))) (node (node (node (lf 4630618117) (lf 102265520603164) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 94562295316508) (lf 11611185285) (lf 11611185285)) (node (lf 99135754527527676485861384) (lf 950367283447365652) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1957999) (lf 1044925284241702948) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 918836589504331834) (lf 11476787339) (lf 11476787339)) (node (lf 7449600043) (lf 7822230222052832739358) (lf 7449600043) (lf 7449600043)) (node (lf 131405532717255) (lf 6124949611188743929864) (lf 131405532717255) (lf 131405532717255)) (node (lf 3187075) (lf 846770199440212004) (lf 3187075) (lf 3187075))) (node (node (lf 9731956873) (lf 6862900443329807499280) (lf 9731956873) (lf 9731956873)) (node (lf 1499191) (lf 94566322274348) (lf 1499191) (lf 1499191)) (node (lf 729111) (lf 6272532573176966791180) (lf 729111) (lf 729111)) (node (lf 3522863) (lf 8781713122063677227050) (lf 3522863) (lf 3522863))) (node (node (lf 10330573011789929414664) (lf 7379409281792660979736) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4228341815) (lf 918836585008037946) (lf 4228341815) (lf 4228341815)) (node (lf 15906709733) (lf 1062937482520002574) (lf 15906709733) (lf 15906709733)) (lf 3514795))) (node (node (node (lf 1006706695) (lf 878300893987373086) (lf 1006706695) (lf 1006706695)) (node (lf 1368229) (lf 837769590141796380) (lf 1368229) (lf 1368229)) (node (lf 7181295691) (lf 129756533358700) (lf 7181295691) (lf 7181295691)) (node (lf 202317388120144) (lf 855777398426681386) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 81000834017453136196747268) (lf 116553870213155) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 32439284424723) (lf 837756398552432670) (lf 32439284424723) (lf 32439284424723)) (node (lf 44535523123217) (lf 720657313366704136) (lf 44535523123217) (lf 44535523123217)) (node (lf 3293449) (lf 1098968476816965668) (lf 3293449) (lf 3293449))) (node (node (lf 82814444134824463330082835) (lf 810727106085814288) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12752183474) (lf 927840484519837748) (lf 12752183474) (lf 12752183474)) (node (lf 1007691) (lf 1044923083876270092) (lf 1007691) (lf 1007691)) (node (lf 3522875) (lf 130854501072952) (lf 3522875) (lf 3522875))) (node (node (lf 2080595979) (lf 810731502253277208) (lf 2080595979) (lf 2080595979)) (node (lf 614467) (lf 112158508154944) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 882808890587643918) (lf 6912794663) (lf 6912794663)) (lf 3424627))) (node (node (node (lf 9739988966106397196292) (lf 107212987695134) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102815948431499) (lf 112155286831132) (lf 102815948431499) (lf 102815948431499)) (node (lf 12249124497688531386436) (lf 950373881993625642) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 112434676543674628493180980) (lf 114359947362360) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 2080514063) (lf 116554675683363) (lf 2080514063) (lf 2080514063)) (node (lf 8929043885775664726162) (lf 7822347315643144585246) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912858284177) (lf 7674584199774221926408) (lf 114912858284177) (lf 114912858284177)) (node (lf 3293461) (lf 9002812839971183280166) (lf 3293461) (lf 3293461))) (node (node (lf 46731190509573) (lf 954842291477413904) (lf 46731190509573) (lf 46731190509573)) (node (lf 11585104751532957909018) (lf 7822257256844736544822) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832795852) (lf 846770197829599244) (lf 14832795852) (lf 14832795852)) (node (lf 3424585) (lf 1044949475376562256) (lf 3424585) (lf 3424585))) (node (node (lf 10551960982613777399822) (lf 837753101896597528) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907571875973) (lf 954875279510765644) (lf 125907571875973) (lf 125907571875973)) (node (lf 1908937) (lf 87970862792724) (lf 1908937) (lf 1908937)) (lf 3539325))))) (node (node (node (node (node (lf 155653) (lf 878288798419763216) (lf 155653) (lf 155653)) (node (lf 105014166282383) (lf 83569326686232) (lf 105014166282383) (lf 105014166282383)) (node (lf 7822338331541218279556) (lf 116556554829908) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181262891) (lf 1062937482922655764) (lf 7181262891) (lf 7181262891))) (node (node (lf 84122371432583) (lf 94562496806956) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053936882281627786) (lf 918844280247222300) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912724082829) (lf 116011094655026) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443547829) (lf 104466222415934) (lf 16443547829) (lf 16443547829))) (node (node (lf 43432789794823) (lf 8322285603) (lf 43432789794823) (lf 43432789794823)) (node (lf 31339638579221) (lf 86869740879902) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912656949392) (lf 846770197561163784) (lf 114912656949392) (lf 114912656949392)) (node (lf 3522841) (lf 882808892198256678) (lf 3522841) (lf 3522841))) (node (node (lf 99516071190675) (lf 7600977371862391160848) (lf 99516071190675) (lf 99516071190675)) (node (lf 105016045559979) (lf 927841584031465526) (lf 105016045559979) (lf 105016045559979)) (node (lf 1585320401457315920) (lf 8781415867995595816972) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3342667) (lf 1071984267280367720) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597579) (lf 89620398735384) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 837756396002066460) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 950367282910494732) (lf 1646665) (lf 1646665)) (node (lf 8389500973) (lf 1062952876085444628) (lf 8389500973) (lf 8389500973))) (node (node (lf 7379382255801213173892) (lf 100060054945846) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12684992677) (lf 6862963501421172195358) (lf 12684992677) (lf 12684992677)) (node (lf 8707854107422429315212) (lf 130856045215854) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846315707) (lf 1071971071261786192) (lf 16846315707) (lf 16846315707))) (node (node (lf 44531361898509) (lf 837748699420655632) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573461) (lf 927836086473326636) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007206597) (lf 7674701293364533772296) (lf 134705007206597) (lf 134705007206597)) (node (lf 3309861) (lf 1098971775351849002) (lf 3309861) (lf 3309861))) (node (node (lf 2080563219) (lf 900803493189877784) (lf 2080563219) (lf 2080563219)) (node (lf 103916399665325) (lf 918836583665762362) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876069) (lf 8781587004781436207116) (lf 1876069) (lf 1876069)) (lf 3473751))) (node (node (node (lf 10000343173) (lf 109962102112284) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565637) (lf 94564442800156) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147913) (lf 116009483894820) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943823) (lf 91270202982438) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155085) (lf 102265520914490) (lf 1155085) (lf 1155085)) (node (lf 7449600015) (lf 7379517371482252951582) (lf 7449600015) (lf 7449600015)) (node (lf 936862535504150670) (lf 7674476113383164837896) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 3285391) (lf 7010564478907416199204) (lf 3285391) (lf 3285391))) (node (node (lf 9731940489) (lf 7822131135164449013776) (lf 9731940489) (lf 9731940489)) (node (lf 34638441930791) (lf 7822239241346715402292) (lf 34638441930791) (lf 34638441930791)) (node (lf 974871) (lf 720657313635139596) (lf 974871) (lf 974871)) (node (lf 3391797) (lf 1044938479589195826) (lf 3391797) (lf 3391797))) (node (node (lf 87971199090824) (lf 711652312329994264) (lf 87971199090824) (lf 87971199090824)) (node (lf 12819325111) (lf 954865382027067450) (lf 12819325111) (lf 12819325111)) (node (lf 15906676933) (lf 846767998940528654) (lf 15906676933) (lf 15906676933)) (lf 3211625))) (node (node (node (lf 11208302727) (lf 878304192522305566) (lf 11208302727) (lf 11208302727)) (node (lf 1351817) (lf 954863182198259740) (lf 1351817) (lf 1351817)) (node (lf 13758980235) (lf 950352991003951142) (lf 13758980235) (lf 13758980235)) (node (lf 16443662515) (lf 1071950180540858410) (lf 16443662515) (lf 16443662515))) (node (node (lf 112711552868493) (lf 13087014976) (lf 112711552868493) (lf 112711552868493)) (node (lf 92487031319405306755432466) (lf 954849988058808350) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5436448841) (lf 801728703729385480) (lf 5436448841) (lf 5436448841)) (node (lf 3293453) (lf 1062952877159186468) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 819734305340571664) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 7822338320538517733428) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810635) (lf 846766899294666764) (lf 1810635) (lf 1810635)) (node (lf 3473729) (lf 1062977062656868408) (lf 3473729) (lf 3473729))) (node (node (lf 12550627475) (lf 7527091320773662916632) (lf 12550627475) (lf 12550627475)) (node (lf 46734412161093) (lf 116556554731584) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 7674728318260832927758) (lf 15503777959) (lf 15503777959)) (lf 3342709)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954870333050617872) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 855771900802187406) (lf 7600977376260437671960) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1630279) (lf 950350789967396872) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 846766899831537684) (lf 15906726059) (lf 15906726059))) (node (node (lf 110511187370119) (lf 98960341893155) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403964965) (lf 109959484866588) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323589) (lf 14161510456) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798647) (lf 129754989854828) (lf 7986798647) (lf 7986798647))) (node (node (lf 87420906365063) (lf 684626310076760080) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987412501) (lf 6863008545114027376684) (lf 64324987412501) (lf 64324987412501)) (node (lf 679955) (lf 8781415865796572561416) (lf 679955) (lf 679955)) (node (lf 3473693) (lf 7674701309857208188966) (lf 3473693) (lf 3473693))) (node (node (lf 117108257235077) (lf 7822347307946563190800) (lf 117108257235077) (lf 117108257235077)) (node (lf 138001394393267) (lf 7527172402059630149686) (lf 138001394393267) (lf 138001394393267)) (node (lf 942181) (lf 855760899175546892) (lf 942181) (lf 942181)) (node (lf 3359055) (lf 8560172060188781084734) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1089541) (lf 89620398997528) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 927828389891653660) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 936826793389326350) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307900154029) (lf 765702107344224292) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5033271307) (lf 954863187500105782) (lf 5033271307) (lf 5033271307)) (node (lf 15906349229) (lf 774706005648179230) (lf 15906349229) (lf 15906349229)) (node (lf 100949364644900102929465414) (lf 950373883335802942) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 208915598835820) (lf 1099008062188847212) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1225023080250851336) (lf 927820693310242832) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134702322458773) (lf 900814491796176940) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364932) (lf 8560226073697495678984) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162411) (lf 1044938479052324906) (lf 3162411) (lf 3162411))) (node (node (lf 3691175943) (lf 83569326391320) (lf 3691175943) (lf 3691175943)) (node (lf 1564735) (lf 102262903406650) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 738678309348737038) (lf 7047258149) (lf 7047258149)) (lf 3490139))) (node (node (node (lf 11074117765) (lf 116559171977244) (lf 11074117765) (lf 11074117765)) (node (lf 6912663591) (lf 98960341893148) (lf 6912663591) (lf 6912663591)) (node (lf 1044949476249747652) (lf 12617777235) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976913) (lf 1044926383753330726) (lf 7449976913) (lf 7449976913))) (node (node (lf 24740957921293) (lf 109955995140131) (lf 24740957921293) (lf 24740957921293)) (node (lf 1360147564766478350) (lf 819742000042917918) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 1712209) (lf 720654014831771656) (lf 1712209) (lf 1712209)) (node (lf 3350935) (lf 8707664933691781955620) (lf 3350935) (lf 3350935))) (node (node (lf 10805715081) (lf 774698305040252944) (lf 10805715081) (lf 10805715081)) (node (lf 65424767508519) (lf 7527109350565335220276) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288981) (lf 765699906978791436) (lf 6510288981) (lf 6510288981)) (node (lf 3211577) (lf 9002866889763781591090) (lf 3211577) (lf 3211577))) (node (node (lf 87971199090824) (lf 774702705234247704) (lf 87971199090824) (lf 87971199090824)) (node (lf 175926223028280) (lf 927851479636181056) (lf 175926223028280) (lf 175926223028280)) (node (lf 15369543845) (lf 7674611224670521081870) (lf 15369543845) (lf 15369543845)) (lf 3285391))) (node (node (node (lf 13356032135) (lf 107212987432990) (lf 13356032135) (lf 13356032135)) (node (lf 127554490237064) (lf 900822184887795740) (lf 127554490237064) (lf 127554490237064)) (node (lf 8634004080183119200394) (lf 950373881725190182) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727329415253) (lf 882803394237464626) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7527046280383705464964) (lf 13087244352) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102816485367955) (lf 7600959365160463040542) (lf 102816485367955) (lf 102816485367955)) (node (lf 5436448785) (lf 936836692550746120) (lf 5436448785) (lf 5436448785)) (node (lf 3490065) (lf 8707718976887310499876) (lf 3490065) (lf 3490065))) (node (node (lf 46731190509587) (lf 7600896307069098344464) (lf 46731190509587) (lf 46731190509587)) (node (lf 1405158271937331252) (lf 954862083492184116) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 2056403) (lf 747674507715854348) (lf 2056403) (lf 2056403)) (node (lf 3178821) (lf 1062953978281427006) (lf 3178821) (lf 3178821))) (node (node (lf 1279038238836817932) (lf 819738703387082776) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681115941660810297348) (lf 918844281589432392) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258185) (lf 8707908115977032499214) (lf 7047258185) (lf 7047258185)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 107212048171024) (lf 1335429) (lf 1335429)) (node (lf 88521290481808) (lf 7822347312344609701912) (lf 88521290481808) (lf 88521290481808)) (node (lf 5302181895) (lf 116011094310920) (lf 5302181895) (lf 5302181895)) (node (lf 16846250155) (lf 801722101290909716) (lf 16846250155) (lf 16846250155))) (node (node (lf 110510650499205) (lf 98962489376803) (lf 110510650499205) (lf 110510650499205)) (node (lf 1351139264859291660) (lf 112158508154908) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 130306155323533) (lf 129756532932664) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389615731) (lf 936853186835775550) (lf 8389615731) (lf 8389615731))) (node (node (lf 113810124955783) (lf 6862873421732043227152) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987297813) (lf 819749696624312364) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728659) (lf 936823494652919816) (lf 1728659) (lf 1728659)) (node (lf 3408159) (lf 8781713119864653971494) (lf 3408159) (lf 3408159))) (node (node (lf 954846693886673028) (lf 954842294161932304) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 102816351084699) (lf 918834385984782390) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 1098955282677432332) (lf 1925349) (lf 1925349)) (lf 3539279))) (node (node (node (lf 4630585349) (lf 98966985670684) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 810742494416699420) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99135754527527676485877828) (lf 950352989795991572) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1067481769849749676) (lf 855774099891798052) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11476770955) (lf 102265520652346) (lf 11476770955) (lf 11476770955)) (node (lf 2886000655) (lf 7379508364282998194206) (lf 2886000655) (lf 2886000655)) (node (lf 131405666967751) (lf 1062965524495695952) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846282943) (lf 7674593222366639472676) (lf 16846282943) (lf 16846282943))) (node (node (lf 9731956877) (lf 6346391609265000529936) (lf 9731956877) (lf 9731956877)) (node (lf 1098977826827436180) (lf 927836089560449068) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729171) (lf 8781695088973470040072) (lf 729171) (lf 729171)) (node (lf 3359023) (lf 8707718980185845383210) (lf 3359023) (lf 3359023))) (node (node (lf 31337759285257) (lf 6715326495137909162008) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592311) (lf 900822188377571386) (lf 4362592311) (lf 4362592311)) (node (lf 7852564549) (lf 855771899660582926) (lf 7852564549) (lf 7852564549)) (lf 3440993))) (node (node (node (lf 13221798021) (lf 13087014940) (lf 13221798021) (lf 13221798021)) (node (lf 15503515783) (lf 954862082686615580) (lf 15503515783) (lf 15503515783)) (node (lf 1044949476249731208) (lf 114359947386960) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 202317522370664) (lf 801734202898137130) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 42334217805837) (lf 113254932676643) (lf 42334217805837) (lf 42334217805837)) (node (lf 32439284441139) (lf 7527109338470707314718) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523155985) (lf 8559928836122088685576) (lf 44535523155985) (lf 44535523155985)) (node (lf 3178761) (lf 882795691481956388) (lf 3178761) (lf 3178761))) (node (node (lf 7674566190327676371080) (lf 810727102059282448) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93696104730989123407757334) (lf 837768495059386420) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288921) (lf 855771899526365196) (lf 6510288921) (lf 6510288921)) (node (lf 3440955) (lf 114361826410552) (lf 3440955) (lf 3440955))) (node (node (lf 1946378251) (lf 7379508360984463310872) (lf 1946378251) (lf 1946378251)) (node (lf 175926223028280) (lf 927853678659469376) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047274535) (lf 846774596010393614) (lf 7047274535) (lf 7047274535)) (lf 3482023))) (node (node (node (lf 40133852209159) (lf 86867861331998) (lf 40133852209159) (lf 40133852209159)) (node (lf 3959775243) (lf 102261024309276) (lf 3959775243) (lf 3959775243)) (node (lf 44535388872717) (lf 116011094589482) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727329169461) (lf 12617777208) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1171471) (lf 954875284275494988) (lf 1171471) (lf 1171471)) (node (lf 133603213598867) (lf 7822338308443889827870) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510223377) (lf 6567779555349635563528) (lf 6510223377) (lf 6510223377)) (node (lf 3178773) (lf 765703199876530214) (lf 3178773) (lf 3178773))) (node (node (lf 46730922074117) (lf 900799095143661584) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638576115755) (lf 7379535399074901999670) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056347) (lf 8707610877302113878028) (lf 2056347) (lf 2056347)) (node (lf 3293509) (lf 1044942878306795588) (lf 3293509) (lf 3293509))) (node (node (lf 1302559) (lf 7600896311467144855576) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 109959485063240) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241481) (lf 747685509006147604) (lf 15638241481) (lf 15638241481)) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 837753097467224088) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 83571205996568) (lf 303139) (lf 303139)) (node (lf 13490512007) (lf 950352989259120652) (lf 13490512007) (lf 13490512007)) (node (lf 8389501035) (lf 855765297222058004) (lf 8389501035) (lf 8389501035))) (node (node (lf 10268844169) (lf 837769590745808950) (lf 10268844169) (lf 10268844169)) (node (lf 11611234445) (lf 116554675683356) (lf 11611234445) (lf 11611234445)) (node (lf 8707854109071898132676) (lf 116012436914256) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8255266875) (lf 1062957274937262148) (lf 8255266875) (lf 8255266875))) (node (node (lf 927828394321764486) (lf 684626314640162832) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 103915996995733) (lf 837764095133827116) (lf 103915996995733) (lf 103915996995733)) (node (lf 12544308436063486623812) (lf 1044938476770623496) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3178789) (lf 103365501976618) (lf 3178789) (lf 3178789))) (node (node (lf 1677910035) (lf 810731499300290584) (lf 1677910035) (lf 1677910035)) (node (lf 9224227824150620029082) (lf 954863183003811894) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 1044938477039058956) (lf 1990887) (lf 1990887)) (lf 3490133))) (node (node (node (lf 2483200005) (lf 4295254044) (lf 2483200005) (lf 2483200005)) (node (lf 15369347237) (lf 900814488306286620) (lf 15369347237) (lf 15369347237)) (node (lf 114912455614661) (lf 950373880517230612) (lf 114912455614661) (lf 114912455614661)) (node (lf 909419) (lf 1071946882005975076) (lf 909419) (lf 909419))) (node (node (lf 13624270987) (lf 918841538850160698) (lf 13624270987) (lf 13624270987)) (node (lf 7449436175) (lf 810734800788160542) (lf 7449436175) (lf 7449436175)) (node (lf 113813078204559) (lf 6272523563778688778248) (lf 113813078204559) (lf 113813078204559)) (node (lf 3195139) (lf 7010528450110397169700) (lf 3195139) (lf 3195139))) (node (node (lf 114908697059465) (lf 711647910256951312) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638441930803) (lf 6863008549512073887796) (lf 34638441930803) (lf 34638441930803)) (node (lf 680007) (lf 846754804666581004) (lf 680007) (lf 680007)) (node (lf 3162419) (lf 103366038847538) (lf 3162419) (lf 3162419))) (node (node (lf 10330573028832560988180) (lf 7526983234382605828120) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638576148511) (lf 918836586887086138) (lf 34638576148511) (lf 34638576148511)) (node (lf 16443580645) (lf 1071944681774759950) (lf 16443580645) (lf 16443580645)) (lf 3539297))) (node (node (node (lf 2617319431) (lf 819744752982736926) (lf 2617319431) (lf 2617319431)) (node (lf 15637733541) (lf 100059853537308) (lf 15637733541) (lf 15637733541)) (node (lf 5302214667) (lf 130856044986478) (lf 5302214667) (lf 5302214667)) (node (lf 1990771) (lf 882798996190953514) (lf 1990771) (lf 1990771))) (node (node (lf 81000834017453136398098436) (lf 116559171977280) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 63225878470707) (lf 837756400431480862) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510223439) (lf 7674512142180183867400) (lf 6510223439) (lf 6510223439)) (node (lf 3326217) (lf 855787294299766820) (lf 3326217) (lf 3326217))) (node (node (lf 10403094675) (lf 6863008529720864587792) (lf 10403094675) (lf 10403094675)) (node (lf 12282380454) (lf 954862082686713908) (lf 12282380454) (lf 12282380454)) (node (lf 614427) (lf 1062937482385784844) (lf 614427) (lf 614427)) (node (lf 3350935) (lf 134153036005432) (lf 3350935) (lf 3350935))) (node (node (lf 3959676955) (lf 810731504132325400) (lf 3959676955) (lf 3959676955)) (node (lf 1614019) (lf 954876376337989696) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 936852086116188174) (lf 16040927463) (lf 16040927463)) (lf 3178869))) (node (node (node (lf 9740205138888510980100) (lf 89620801880094) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129205167038635) (lf 113254932676636) (lf 129205167038635) (lf 129205167038635)) (node (lf 12249124497688531386380) (lf 1044951123436044330) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13724936101521842143284) (lf 127554087092280) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 43432789811215) (lf 116559172075604) (lf 43432789811215) (lf 43432789811215)) (node (lf 8929061900174174208146) (lf 927828391100006430) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 114912724066449) (lf 6272640657369000624136) (lf 114912724066449) (lf 114912724066449)) (node (lf 3326229) (lf 103365233541158) (lf 3326229) (lf 3326229))) (node (node (lf 46732801187861) (lf 79171280175120) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957843482) (lf 837769592691966006) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 794719) (lf 7010528436916257636364) (lf 794719) (lf 794719)) (node (lf 3457353) (lf 1062963873886077008) (lf 3457353) (lf 3457353))) (node (node (lf 10551960982613777367054) (lf 900803493190172696) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125908377247941) (lf 112158508318796) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925227) (lf 103364831641620) (lf 1925227) (lf 1925227)) (lf 3383707))))) (node (node (node (node (node (lf 90119) (lf 89619861864464) (lf 90119) (lf 90119)) (node (lf 105014032031887) (lf 83571205734424) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412634141899923931268) (lf 116009886015530) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040960235) (lf 1098966279941685268) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731907719) (lf 107213926957100) (lf 9731907719) (lf 9731907719)) (node (lf 1053944578863022218) (lf 927851479636181020) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130305886871749) (lf 950367285460631602) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443416757) (lf 107764757299268) (lf 16443416757) (lf 16443416757))) (node (node (lf 5301854223) (lf 10939760736) (lf 5301854223) (lf 5301854223)) (node (lf 64325255864371) (lf 810742495222071340) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728595) (lf 7674611221371986198536) (lf 1728595) (lf 1728595)) (node (lf 3375389) (lf 936852087726800934) (lf 3375389) (lf 3375389))) (node (node (lf 117108257235091) (lf 7822338300747308433424) (lf 117108257235091) (lf 117108257235091)) (node (lf 138001528627387) (lf 954863182198341686) (lf 138001528627387) (lf 138001528627387)) (node (lf 193520556818520) (lf 801717703244398604) (lf 193520556818520) (lf 193520556818520)) (node (lf 3391821) (lf 1071986466303623276) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335443) (lf 83567380529176) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 86865713807388) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 950373879980359692) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315497005) (lf 1098981673104474132) (lf 7315497005) (lf 7315497005))) (node (node (lf 1138699) (lf 107214598045750) (lf 1138699) (lf 1138699)) (node (lf 11611185293) (lf 774706001621647390) (lf 11611185293) (lf 11611185293)) (node (lf 8707854109071898083468) (lf 130854501072991) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846250171) (lf 1098992669026058320) (lf 16846250171) (lf 16846250171))) (node (node (lf 44531361898505) (lf 79169132396560) (lf 44531361898505) (lf 44531361898505)) (node (lf 103915996881045) (lf 954857684640202796) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330671253) (lf 8560145008904202862600) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326245) (lf 855787294702420010) (lf 3326245) (lf 3326245))) (node (node (lf 3691175955) (lf 918817891967795224) (lf 3691175955) (lf 3691175955)) (node (lf 12685099188) (lf 927843783054721082) (lf 12685099188) (lf 12685099188)) (node (lf 7315726437) (lf 8707908114877520871436) (lf 7315726437) (lf 7315726437)) (lf 3490135))) (node (node (node (lf 11074084997) (lf 112161125400604) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 94566321848348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035269) (lf 91270203203622) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911055) (lf 103365234393126) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944059559947) (lf 102261024383034) (lf 15944059559947) (lf 15944059559947)) (node (lf 1360147564766511142) (lf 7527091324072197799966) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 1071971074416656526) (lf 8559919828922833928200) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 3293443) (lf 7231925407792333471780) (lf 3293443) (lf 3293443))) (node (node (lf 114908697043081) (lf 711647912404434960) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638441930775) (lf 819754094670823476) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038938879508502) (lf 846758103201513484) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3424565) (lf 1062952878098710578) (lf 3424565) (lf 3424565))) (node (node (lf 10738671764) (lf 6715389545532692463640) (lf 10738671764) (lf 10738671764)) (node (lf 12819325087) (lf 954865383906115642) (lf 12819325087) (lf 12819325087)) (node (lf 15906676901) (lf 7674593210272011567118) (lf 15906676901) (lf 15906676901)) (lf 3309929))) (node (node (node (lf 13355786375) (lf 86865713848350) (lf 13355786375) (lf 13355786375)) (node (lf 1908901) (lf 100062001020956) (lf 1908901) (lf 1908901)) (node (lf 15772278987) (lf 950357389050527782) (lf 15772278987) (lf 15772278987)) (node (lf 16846315699) (lf 1098971778305130538) (lf 16846315699) (lf 16846315699))) (node (node (lf 112711552835717) (lf 8322023459) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816619602099) (lf 86867861569566) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535388905489) (lf 87970057486344) (lf 44535388905489) (lf 44535388905489)) (node (lf 3375377) (lf 1071960076413943844) (lf 3375377) (lf 3375377))) (node (node (lf 15944596496403) (lf 837748699823554576) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953558553) (lf 918833286473154612) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056413) (lf 7010501415318493364236) (lf 2056413) (lf 2056413)) (node (lf 3506497) (lf 882809993186279486) (lf 3506497) (lf 3506497))) (node (node (lf 12550627467) (lf 7600878297068635340824) (lf 12550627467) (lf 12550627467)) (node (lf 55531042054213) (lf 8322285632) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071984270166769830) (lf 8560172033800502018062) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 79171279937552) (lf 1106053) (lf 1106053)) (node (lf 104464343359630) (lf 7822338305145354944536) (lf 104464343359630) (lf 104464343359630)) (node (lf 5302198343) (lf 950352988990685192) (lf 5302198343) (lf 5302198343)) (node (lf 16846282987) (lf 9002749779680795328532) (lf 16846282987) (lf 16846282987))) (node (node (lf 13490004103) (lf 98966985769012) (lf 13490004103) (lf 13490004103)) (node (lf 59926403964941) (lf 927853678659469340) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724033677) (lf 116011227922488) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007273) (lf 130854501482606) (lf 2007273) (lf 2007273))) (node (node (lf 113809185431687) (lf 5829855753602429288464) (lf 113809185431687) (lf 113809185431687)) (node (lf 31339638464533) (lf 819749694476828716) (lf 31339638464533) (lf 31339638464533)) (node (lf 1745107) (lf 7674647250169005228040) (lf 1745107) (lf 1745107)) (node (lf 3490077) (lf 8707800042780114944038) (lf 3490077) (lf 3490077))) (node (node (lf 117110136316053) (lf 927820694518611984) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015911276715) (lf 7822320307239519846454) (lf 105015911276715) (lf 105015911276715)) (node (lf 942183) (lf 882782497342423052) (lf 942183) (lf 942183)) (node (lf 3408207) (lf 8560226103384309628990) (lf 3408207) (lf 3408207)))) (node (node (node (lf 872488965) (lf 83569326710808) (lf 872488965) (lf 872488965)) (node (lf 10773132750418740527108) (lf 954849988058529820) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120437257) (lf 1071972719321268238) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307497500845) (lf 801730904363253796) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2885804043) (lf 954870335600754742) (lf 2885804043) (lf 2885804043)) (node (lf 15906218125) (lf 6715425577628246376478) (lf 15906218125) (lf 15906218125)) (node (lf 100948774286038799349235726) (lf 950373883738456132) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2056431) (lf 6567788577942053109796) (lf 2056431) (lf 2056431))) (node (node (lf 1225023080250834952) (lf 954842291477118992) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 846776247694688404) (lf 7822338316140471222316) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 990909030104334484) (lf 8707800026287440527368) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3244331) (lf 1062952877561839658) (lf 3244331) (lf 3244331))) (node (node (lf 1253401) (lf 83571205439512) (lf 1253401) (lf 1253401)) (node (lf 35738356244535) (lf 7600959380553625829434) (lf 35738356244535) (lf 35738356244535)) (node (lf 7852630117) (lf 747685508603494414) (lf 7852630117) (lf 7852630117)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 116553870237724) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 900818886352863260) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 936859236700815496) (lf 14161510560) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449944145) (lf 1062940782262845478) (lf 7449944145) (lf 7449944145))) (node (node (lf 42333143965709) (lf 109962102112320) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417361) (lf 819742001921966110) (lf 1417361) (lf 1417361)) (node (lf 44535523156041) (lf 6124958618387998687240) (lf 44535523156041) (lf 44535523156041)) (node (lf 3514795) (lf 8781451909986754379812) (lf 3514795) (lf 3514795))) (node (node (lf 114909770817673) (lf 774698309066784784) (lf 114909770817673) (lf 114909770817673)) (node (lf 93694038668630720082395158) (lf 7600896326860307644468) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973385289) (lf 801728703997820940) (lf 5973385289) (lf 5973385289)) (node (lf 3277113) (lf 9003074055346641010738) (lf 3277113) (lf 3277113))) (node (node (lf 1269787) (lf 774702707113295896) (lf 1269787) (lf 1269787)) (node (lf 175926223028280) (lf 954873077803057216) (lf 175926223028280) (lf 175926223028280)) (node (lf 9003074085041038983332) (lf 8560054940210190172174) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375473))) (node (node (node (lf 891803995215036551) (lf 900809546275553310) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 1400875) (lf 918836583665713180) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1071947978162036774) (lf 1679437) (lf 1679437)) (node (lf 68727329415221) (lf 936846589766008882) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 918828891648401546) (lf 109957605818403) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 133603213615283) (lf 7822320294045380313118) (lf 133603213615283) (lf 133603213615283)) (node (lf 6510223433) (lf 1044923083607834632) (lf 6510223433) (lf 6510223433)) (node (lf 3522833) (lf 7674728330355460833316) (lf 3522833) (lf 3522833))) (node (node (lf 15944596496389) (lf 7822257235954015617040) (lf 15944596496389) (lf 15944596496389)) (node (lf 1405154423445291032) (lf 954862085371232308) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1728667) (lf 846767998806310924) (lf 1728667) (lf 1728667)) (node (lf 3195205) (lf 1071961177536184382) (lf 3195205) (lf 3195205))) (node (node (lf 156132597514260) (lf 837753097870065688) (lf 156132597514260) (lf 156132597514260)) (node (lf 97926681115943859833552900) (lf 7822347338732888768584) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1621353597059760200) (lf 8781695092272004923406) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 89620398440472) (lf 1597573) (lf 1597573)) (node (lf 10805821592) (lf 927825092565123096) (lf 10805821592) (lf 10805821592)) (node (lf 6912794631) (lf 1071972718918615048) (lf 6912794631) (lf 6912794631)) (node (lf 15772246187) (lf 846774596413046804) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268778629) (lf 98962489499700) (lf 10268778629) (lf 10268778629)) (node (lf 1351139264859242508) (lf 954876376337989660) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 130306960629957) (lf 116011228954686) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389615723) (lf 1062953976402378814) (lf 8389615723) (lf 8389615723))) (node (node (lf 711647915559436422) (lf 684626312492679184) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11363716797751741530132) (lf 819749698503360556) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1744981) (lf 1062924286098341896) (lf 1744981) (lf 1744981)) (node (lf 3473695) (lf 801734195918815274) (lf 3473695) (lf 3473695))) (node (node (lf 954862087250813074) (lf 79173159485456) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 138001260109995) (lf 918834387863830582) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 855787292689154060) (lf 1990885) (lf 1990885)) (lf 3391829))) (node (node (node (lf 1409392645) (lf 100066497314844) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 819749693805658140) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99135164195684672269221896) (lf 116008409301012) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 130307833036972) (lf 882795697656070180) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 13624254603) (lf 102259078201402) (lf 13624254603) (lf 13624254603)) (node (lf 7449436199) (lf 7527082316872943042590) (lf 7449436199) (lf 7449436199)) (node (lf 114912858267791) (lf 1099008065611399276) (lf 114912858267791) (lf 114912858267791)) (node (lf 16779165886) (lf 6567806592340562624548) (lf 16779165886) (lf 16779165886))) (node (node (lf 114908697059469) (lf 6641539514444890226704) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002857884217955877012) (lf 954857685445673004) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 729159) (lf 8781713103371979554824) (lf 729159) (lf 729159)) (node (lf 3408175) (lf 8707908131370195288106) (lf 3408175) (lf 3408175))) (node (node (lf 48932092846101) (lf 6862900447727854010392) (lf 48932092846101) (lf 48932092846101)) (node (lf 35738356211743) (lf 7600977394952135344186) (lf 35738356211743) (lf 35738356211743)) (node (lf 7852564517) (lf 882793497424855054) (lf 7852564517) (lf 7852564517)) (lf 3473761))) (node (node (node (lf 7231862348606289805445) (lf 10939760668) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875298439) (lf 98962489376796) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663051) (lf 116012436684880) (lf 1663051) (lf 1663051)) (node (lf 202317522370640) (lf 93469226237994) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 81000834017446539126980612) (lf 113260637044800) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 30240126951443) (lf 7600896314765679738910) (lf 30240126951443) (lf 30240126951443)) (node (lf 53331750412361) (lf 8707502788712033533960) (lf 53331750412361) (lf 53331750412361)) (node (lf 3211529) (lf 936838887815708708) (lf 3211529) (lf 3211529))) (node (node (lf 1204243) (lf 7822230214356251344912) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 900818886352961588) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973286937) (lf 882793497290637324) (lf 5973286937) (lf 5973286937)) (node (lf 3473723) (lf 127555966140472) (lf 3473723) (lf 3473723))) (node (node (lf 3959660571) (lf 7527082313574408159256) (lf 3959660571) (lf 3959660571)) (node (lf 21475369016) (lf 954875276826345536) (lf 21475369016) (lf 21475369016)) (node (lf 7449927719) (lf 103363622928398) (lf 7449927719) (lf 7449927719)) (lf 3506545))) (node (node (node (lf 40133852209157) (lf 89620801650718) (lf 40133852209157) (lf 40133852209157)) (node (lf 7181131819) (lf 102262903357468) (lf 7181131819) (lf 7181131819)) (node (lf 59928820162573) (lf 950363986388828202) (lf 59928820162573) (lf 59928820162573)) (node (lf 13724936101522781798452) (lf 104464342564920) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1140973579) (lf 112156629106723) (lf 1140973579) (lf 1140973579)) (node (lf 6863008549520194945170) (lf 918821191845249054) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912858317001) (lf 846766899026231304) (lf 114912858317001) (lf 114912858317001)) (node (lf 3227925) (lf 846770199574429734) (lf 3227925) (lf 3227925))) (node (node (lf 46732801155093) (lf 918813493921579024) (lf 46732801155093) (lf 46732801155093)) (node (lf 11584834533905444192282) (lf 7527109351664846848054) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1126020867216195738) (lf 8781397853597086302220) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 3342661) (lf 1062957276816310340) (lf 3342661) (lf 3342661))) (node (node (lf 10551960965571011592206) (lf 7822257240352062128152) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125908377215173) (lf 927853679867445324) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908965) (lf 765699907515662356) (lf 1908965) (lf 1908965)) (lf 3473789)))) (node (node (node (node (lf 1597575) (lf 837753098071392280) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 774706000279355420) (lf 319523) (lf 319523)) (node (lf 15503843527) (lf 950357387305697292) (lf 15503843527) (lf 15503843527)) (node (lf 8389501029) (lf 1098959680723943444) (lf 8389501029) (lf 8389501029))) (node (node (lf 110511187435657) (lf 878304194132918326) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906218155) (lf 116556554731548) (lf 15906218155) (lf 15906218155)) (node (lf 8117504253868195217548) (lf 127557510332520) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056435) (lf 1098986071956291652) (lf 2056435) (lf 2056435))) (node (node (lf 927828394254614662) (lf 711647907975233552) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702859460787) (lf 837764097012875308) (lf 134702859460787) (lf 134702859460787)) (node (lf 12544182333624451366932) (lf 1062952875280138248) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3195173) (lf 882798990016839722) (lf 3195173) (lf 3195173))) (node (node (lf 2080579607) (lf 819738698689249304) (lf 2080579607) (lf 2080579607)) (node (lf 9224227824150619963546) (lf 954863184882860086) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990891) (lf 1062952875548573708) (lf 1990891) (lf 1990891)) (lf 3539285))) (node (node (node (lf 4630683653) (lf 10939269148) (lf 4630683653) (lf 4630683653)) (node (lf 12148056197) (lf 918828887084204060) (lf 12148056197) (lf 12148056197)) (node (lf 128106595147973) (lf 1044951121959649300) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927759) (lf 1098968479770247204) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476885643) (lf 954865386523361338) (lf 11476885643) (lf 11476885643)) (node (lf 4228177935) (lf 810734802667208734) (lf 4228177935) (lf 4228177935)) (node (lf 131405532717199) (lf 630578718380752904) (lf 131405532717199) (lf 131405532717199)) (node (lf 3219847) (lf 9002776810074652622884) (lf 3219847) (lf 3219847))) (node (node (lf 10805715087) (lf 7379409277394614468624) (lf 10805715087) (lf 10805715087)) (node (lf 31339772796967) (lf 819754092523339828) (lf 31339772796967) (lf 31339772796967)) (node (lf 679959) (lf 8559928838321111941132) (lf 679959) (lf 679959)) (node (lf 3195187) (lf 1098976173398360114) (lf 3195187) (lf 3195187))) (node (node (lf 10330573028832560988168) (lf 7600770210677578252312) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228341791) (lf 7822347331036307374138) (lf 4228341791) (lf 4228341791)) (node (lf 15638241477) (lf 6567779558648170446862) (lf 15638241477) (lf 15638241477)) (lf 3162467))) (node (node (node (lf 2617368583) (lf 878301993499017246) (lf 2617368583) (lf 2617368583)) (node (lf 1368201) (lf 900819985864507420) (lf 1368201) (lf 1368201)) (node (lf 99740291179273090748661770) (lf 950352990869733412) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852679219) (lf 936842191719497770) (lf 7852679219) (lf 7852679219))) (node (node (lf 112709673787531) (lf 116553870237760) (lf 112709673787531) (lf 112709673787531)) (node (lf 92484965266054652776169490) (lf 900806791725056030) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750412305) (lf 738678308946083848) (lf 53331750412305) (lf 53331750412305)) (node (lf 3178765) (lf 882808892064038948) (lf 3178765) (lf 3178765))) (node (node (lf 12013707411) (lf 819734301314039824) (lf 12013707411) (lf 12013707411)) (node (lf 12752183462) (lf 98962489475124) (lf 12752183462) (lf 12752183462)) (node (lf 1007643) (lf 1098966279404814348) (lf 1007643) (lf 1007643)) (node (lf 3375425) (lf 1062953972912341048) (lf 3375425) (lf 3375425))) (node (node (lf 10671579283) (lf 6863008534118911098904) (lf 10671579283) (lf 10671579283)) (node (lf 1630403) (lf 113256140750912) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 1044938477173276686) (lf 15638257863) (lf 15638257863)) (lf 3195253))) (node (node (node (lf 9740205143286557491204) (lf 107212987924510) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 129204227498123) (lf 116553870213148) (lf 129204227498123) (lf 129204227498123)) (node (lf 12249124497688531337228) (lf 1062965521945559082) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16443662549) (lf 129753110380600) (lf 16443662549) (lf 16443662549))) (node (node (lf 5301739535) (lf 116554675683395) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 927828392979054622) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912791199944) (lf 7674593206973476683784) (lf 114912791199944) (lf 114912791199944)) (node (lf 3408153) (lf 936839987327336486) (lf 3408153) (lf 3408153))) (node (node (lf 83418980840614172431630340) (lf 79173159223312) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104749883086422042) (lf 837769594571014198) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 778319) (lf 7674611223571009454092) (lf 778319) (lf 778319)) (node (lf 3539273) (lf 1071971073140834384) (lf 3539273) (lf 3539273))) (node (node (lf 86441664369572064459407374) (lf 918817891968090136) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747289221) (lf 954876377143345230) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315742795) (lf 882793497827508244) (lf 7315742795) (lf 7315742795)) (lf 89619861569552))))))
set_option maxRecDepth 524288 in
private def p35314 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e6429050418f663e623cec79d0f761fe4354503f8c6e033c3118d5c8f2f1e5c3f98778a07b1aa47da8f988f331fa43cc503b8a12153429090399f7e3e6281bc521037a1e5c3f986fea06b14843cc87e90e1607ba819c6a90b0e3ed67da87f0a0630b9c1d5502f8a1e1a0c30785a2a05b1eec38c502b9f6e07ba384c7f30e1140a60e480f509ea407e038812ca02f0edc7ce900387a23fa638987fd0ebd3f9e0e88f9d1fbb07bc699c7130ffa1c1a698c46b0aed34b60f0820a846701041194d078af20fc4297472980fa1ca43f586d499bb167c2d0816105f9331602580f08e071eec381472d8e0a1c72301c21d05be001411b4215826a03a2079cd33042a03cc66e42158cfa33ec10a8cc5007234cc10e8d2d06e60e3c7f48d07045e02ac38e87eb0e5a09e430190028f8302fc2bb4215845608546998fdd202e341c7f38d310f8202c466982b519fe0d5c8044ffb826a0b427f3c6b31a651f0611582151fba405c68387c1042a04d47f3800f01d13f9e69981351ff53f7669980f38706346a077c0ef002203ca699cd331a0e349410a8ced05723f9a699cfdd1a5934be30682829a5b346c10a83a89a2b0dc41da836e99bb345433e8cdd19f5085668a867d19f608741448215035e346c14d82ad0556341c6978cc50b66180401c80ab04661c7438f87eb0fda1cb43a6827906e634b469283bb07620dac66ec30f062233748118d329a5b346c1568d2f203e34b43259002a03f346c10a901f07060e9c18e81c8a03f346c14d8d07203e098467f5023845640a23e0c2bd19a5085668d90231a0e0aac66280ab0cfa33ec01c82ad1a5e18042d982891a2a08ac10e82330e3a1c7c3f587ed0e5a1d3413c8373042a34941dd83b10f8240ac7ef8d3306220db2815cd1506020db23e0cd150cfa33ec0af8cdd061e0db210ac2ad1a5e085467f87c100d208ac1ab825904c2178c696864b1a611f068118d0719a60ae415e90031a4908568118d07203e1f0410a8ceca053057c1928fde842b04fc10a5027840a0f2a812c5fb0d21408e14d8d1aa04302ec142501f8566349280ec46f01ad3fee7fd81168eeb1ebc3ba4fe98cfa33ec1458fe8a0373fb438e50198836114a80bc0b50501405624c8576a02710942f75011883a00aa807c0ab01b540361ec851b07d9402e115859b0b3e096400d82fea01308ac00c802104b2167417f500780a614ac0cc47e58bca152a308c0530c211b3636687e4a00b181c31950038d6634c2800c1e703ca00aa370c7ed0dc11ae635c800c9fff07941ce42e1843e0cfc17046bd8d7a00327fec5c70c653fee1028cec9ff318542bb440b87ba126c2054ff787b216d428d83ee9feb08940288327048d1bde37b87e70dc51cf624b84870aed1c163f5873c8da306fc36887049fe715c425146c98d921f8a7f8c3dd08153fbe036854a8fc31f343f046c58cbe1dcc36287e10cf13f6e1128fda9fdb1fac3944feb87be01ac26085e108453fa67ee8d069fc718c47f0c6090c1615da12bc5a30056095c1af46bf844a172c332824700260bea33ec2251fc234547f18cdd0cfa0c0418283131a1e346c699825b0b9633fc12380131fbe0e0c35f467d84b619f27ecc60d05091afe35f8d249613056416f46bf85662c24683467d9fc233fc33e86bf1a0e08946928b0985820afc7ec46bf8cfa34941598cfe8cfb19f469986bf1a3634bc2e58fe1044a0ca41238011009a01546628d29094211e4584828f1a0e0e141404fe58e7a1fac3a546bf99fe19f469985cb1fc23f9233eccff1fc2345435f8d0f0cfa0cec1a28d251a3618e6112831b0c713f061ee80550b9a101a35dc3dd00aa1734204467d99fe1afc6878fe319ba3f84112867d0a361aea33eccff1fc21afc68782250cfa1aee69480550b9a3fa4123467d9fc6337401f82671a5a3f8410f867d0d761ca47e0467d87b216a43b687dd07de19f423786230c6e34ba37dc17f0d931b2437d4fe98636346a39fc7eb0e591afe7f08d15067e087c32f8fe319ba0564171873f0d7e1cac1338d2d1f833f0402f8ced1fcf334c09f82d09fcb18cc303860d1a620adc6834fe39fc60c9c68d4fe380a23f841128247094f17042e586908943129c2b284a09fc30a9468d4215840a0852372c7af0dc91dc637187e70ee13f7e33282fc8e431f9c3904fdd8712346a7edc5cb0cca0bf400982468f830ad466946c38d861f042c84fd999a634c47ebc0bb1fab184c142463987060bdc17c80130b2e091a31bc6370b2a18e27e9c6e7023b1ff4389411b8236006408e4fd1818215da7e7c0bb0c1a0a1a3bec7d50ef93f3605a829d01d13f2e30986489f931a9c35285a29f8f3e9c1088fc583c200aa7e1c41b083a09627e0c5d5049d18461ee852b0b92102a307c6110c1e15da7dfc7b31f7b1fcc3cb4fbb83c2030a7dcc1ed0b0a3ede3848fb58fe61eca7d9c62317411e4e112822704d91b3e36787929f63063c0e44faf8832118427b84c49f5b10642644fab8d46199c17e4fa98c260a1a1cdc1d706f50e661cd857507313e9e0ef82109f4b13b4067812a9f3b16040e88f9c9f47078c1054fa186c60ebc16a83529f3f0b5418b4f9d876e3e5a7cdc64f0c9a3e0a7ccc57d0a9a161a7cbc1ab03f13e562be84f50aaa160a05bc0b3016e15da6b4c15f05f533e610e8232998733e401c8033198533e66b4802f19f1) (ReplayFast.packedGroup 6 0x1dac0ad475b8ed61d6a2b0c7bb0ac11bce3dd86f280c31eec03046ed8f761bb2387c7bb0e1d1b063f386c08db31f9c36c46bd8fda1af23c4c7ed0fbd1dbe3f6876e8e3f1fb438f47878faa1e22399c7d50e651bae3ea86ea8cc31fa433047818fd21e023a3c7e90e8d1e0e3f987828d971fcc36547858fe61e1a3a2c7f30e891cc63f987308ebb1ff43c247518ffa1d4239ac7fd0e691b4e3ae86d28f4b1d743e447778eba1dda22fc7af08bd1b6e3d786da8e9f1f343a746f98f9a1be22c8c7eb0b211ae63f586b88cc31f6c33045918f7e16423d1c7c30b2115863d685608f0b1ea42b047838f5615822a3c7a50a8d1e063d185468de71e9c2a3445f8f06117a378c78108bd1b4e3c2845e82b71bcc0ad46cb8de2056a030c6d300c10036365800c8d831b04006517d8baa093e10f824e8b0715f42c1517b835607e62c081f8a2f315542c2c57d0b0914b62bc852c85ef08ac17b4ff7807e3fda810c22920413f3e1148fce9fbf08ac7ef4fdb86463f6a35fc3230d7d3f0e1138fc2a2ef178c7e54fab84563eaa7d4c2291f51091e112824688070f74201440987ba1022334c5130cd1058e28a816284b3089c12c428184520a02297c50f0a5d11b61f0846c880b0f74202440787ba101a211c3df08450a1e1148286850708a4141428584520a1267dc67d19f5343e0798d0e85fb08ac17e42ff84560bfa17dc22b05f50be611582f89ad308ac6b45175878643ea8b9c6370c4639fa8b8c41b0a9545be0fb855d095d45b620c84fb08a545ae5918b250c4645a622c847aa2cf118425146d18da21ef2873c3c921cd459620c854aa2c701c40e451618bd210ea8afc313062a3b4a8aec7530e29456e0e381cb030e43828acc3c306b5455e22b80c50945455630d84a0a08719d48215153878a0d6a8a8c66b0d21453e10c914d813e07228a5c1d103dd40d633a90348f171fe43dd878aa08714248215147a1a6451a819c57d20651fc63f987f10d51410e354817d20851e5e3cb8434a09b15f482651498212043401547138ffa1c4c7cb45878afa161a8a3caa7228b07447cb5143831e071a8a0c581033e07e289fc173212544f631d84ef0cb144ee0b290a28ef71fa43bd5111a22206fa380c7010fd21d8c1e8513982ca0cd289bc7bd21261c463b587108e831f9c3a051358ad6132a899c071039544c628a854a9f8b077c7e250ab883213ec855512f81c600aa28fc5090a3d44b606781f0a25705c4889d11307ad44a63848760a24f1e34373503582fa40d2892c17d03dd448e18681ee8d8f00343d786c6a243074438dc5810e353f561148fd4a23f067c0de511d83ce446e2328576a23314ac22a511782ca07ba7ecc50902ca14827cbc5811f2d1bbe3b586ee8f1b1ff43c641c184523f620dcc1c10a7606e288ac55f03dd444e0de9111a1821d8a887c53b0a720d52296c50f0a59135606784d50255341e2878d06a21b1ef43b483d6a21719643e9c7d50fa5442620080569faf3f5c8585107839e07ba80fd01f039143662a890d8a20b084c10481cb038e04240c290e08e771dac39d47398faa1ce2881c17303dd42ee2c090baa2030ecc0cf83d11fd2411284ec58101f642741e950ffa08e1d8287ec171219a42440de4fd78d460f140f18fd721f506260c88189005543ee0f18210a1f3075c86650f7819e07b287ac4610aed43ce1d887b8a0af15cc25247b9a0ae1ee2878c1b5025943be38787bb0ff143b62b38569073943ae2308504a1d312e408d50e78ad2082a872c3c520a9438e04f81caa1c30244042802a8ea71fcc3a950df8a120f9428e47498ffa1d223d0c7fd0f42151a3b4c76b0ed11e463ea8790a1bb01e40df50db876a0f4286cc17303793e5e1e08f969faf3f5c1cf50d7875e0f4286ac2d50735434e1e38fa28b07154c2778582a1a304447d750cf8a2615da866c17103dd432e03c81baa193154c2788584a18f0b4c1ad507b8ebe1d9c3fe87bb0e261ee483d81f88e3741340cf87bd03f21dac38d50c58aaa41340de90c38f6a43063f48700a17f1fcc3f886aaa17b1d9c3dd87b90b0d42ee80181f8a0c315f40ee85850f621ff40cf83bf20c1418e8318712a17312e432450b78d421a7c2d140f18096064c01080f0a16b144c34f86688a67143c29950b39f3a1c6638c9057a0ae0f4a858c6a3078e1ada857c4f9215b1184855c111098914c62878530a15304fc10850a7881a152a298c5790a6142967aa830f1dc1428e28785308a5b0fc429650a18356411284fc75f07a542763b3902d03f5426e2dd8632a133188c35650978a1e14b284ac7bb0f710bde0af82f6a127075c0f750918e121bfa847c1d1033e3f740fc508d833e4112845c63b21131964843c5e90d2142161d883d2a1070eb41e95081883a152a83fc58101f607f283ec63b0cb141ee29d8586a0f305340e4507781ea04b283ac6810d0a168a839c36707a941c60b990358a1240d2837c2e7073141b634c86a8a0d70b547a050698d52419e3f887f320cb1d841e9435386ca0d4a831c7fd0f61418638981f8a0bf07840848208a06f15442849036a0bb3e6482dc3d120b31ee482bc7bb0ecd4156173835aa0a705dc81d505182fa40ea827c3c31f4541362aa8586a097077434c858103560b541de837b0ea61fcc38a81f8a093106422950478fe61fc2822c581076607740fc50438fea)) (q (ReplayFast.packedGroup 6 0x272c8bc87b30e121f9c3f68b29028e1f6c5938a3b139615540aa91790f6a1dec3d990470e121f9c7508aa721b22c8c8b990931632078c27f8111078e08328b9d17f2049436686c866b165645ae88a86a8a1b313f459084f9164a103c856c57923053a8651d89cb02aa45e43db87d30f6204740e881f903ee0b140838b2509f22cac5918c558c46195a3edc9cb22f21ecc51d87090fce1f6c3f6c1a3033e2c3c553904f22d51f6e4e5855502aa45e43d98fbd14761484335851f204a2c841f28b2309f22c9420787090f621e3408e87db154e2c9420790d8828f05544e58883110e059451d817302e22c9c5838d2f0d0e15942b485790a661fb40438093014204f40a38fc106720cd41d4838905da030c01547ed939605cc5938d2f0af21fb40da87e716462cac31b862319e11fb64e587e7147605cc5938d2f0af22c8c8b98b2a88571fd435441558fda1f9c70091a1164e272c59485551106221c51d91790f661ed438490c102aa33b40dd80870346067c5878aa7209e417c58c818921f22c1a0aac7e71652272c2aa87ed233246845938e01147606cc8bc87b1023a01c40aa8aa70f6a1dec3d9870918aa15f48498b19209e2c3c1b28b070d0e4094590842b0a4e3a6421491a70f4110ae34390251642425c1f1918b16421a1c21590ad1d4217dc8c351a985d2058a3f6c7e7139646640da816519da028404991a1164e2cac51d8d2f02e215e45838b230d0e14cc20385c50fd9468659491a92342272c2aa87e71106221c67685851c02021c04987b5218206ec0d1819f161e2a9c82f802b02ba46ae1e4820aa35346845948509139615542be91990fce01c40d985850f621ecc08e87091f7a147c1f1908f164210a43d08a3b02aa2a9c8d3d0931632413c1e38b0f06923a520aac1d10f5e07dc06280f502a9469623084c2a347103c25951a1939605cc51d519f8b5a33e28cec58523373efc29051998fce39ea8cbc5e304b146561d68210a3271b1c3d1467d81e619f419851918b7e101a8c7c37307514636128835ea313188c32951858d721bd28c0c0550b9a091a862c45909593e7e190825d06b91f9e0a987e7165138a617383588fcf28ec3f389cb0aaa45e410b87b10f661ed43c68709218238a40dd8543218a3e7a714c9cb147638a48bc87b50ef615543f3816502e234bc58385650af21a1c29983e3204a2c847e08437066a103420780f3164a04e426247e7965228ec7149181042e1f9c4e591790f662c8c823917f0d2217a48bc87b316461edc3e987092309461e84b90a30322101a8bfc66b21322caa7cfd17f13951f9e51d8e290fce46044e5855522f21ed4860877b0f661c243d8878d042e05042bc84fd09f22c84592840f23122c3c0d181bd1f3e461a8c5d087086946268ba8b1921f2461e58386872307425c34883e30bd210d28c0c9cb02ca05c46978b070af21a1c594853322f20f8c3d98785208e2c8c59586230fe711ec3f4c55b0d551f9e4e58b290aaa1fcc4e587e7036646023f3ca3b1c521fcc10b89cb22f21ecc3c291830f6e1f4c3da90c1164601c40de87e7164204fc3f4840d0856103c592907d09911fa68bc87b70fa61ecc38487b10f1a3e7c58386870d2217a43f48b2aa30b2cac84986231632194c31d90b08fcf17ec3f38b2aa307272c0da918196562c8c31b86231ec51fce59480710fe545be83d80d68fe738a410b89cb22f21edc3e987f30f613e7e1b290f9161e2c6486291748fe73e7c59087f3215b103420790ad16491fce3c681490fe544ae34386908fe715e43f98b250c8612b432b84570c36128a7cfc3f1211d34be0b281711a5e428a714cb291c5228ec4e58b2702e615448bc82170f621ecc3da878d0e1243040dd854303462c3c862916e9c5328ec4e58b270aa238a47cf8b2313962c9c0b985510f663ef428f852107ca19ac8128b209c5328ec4e58b271c5213f427c8b29042e2c84592840f225545fe0d18b0f22df45d48b5d093163144ae0b991790f661c243d8878d21b1120e2418576a1b3424c58c90b10c7612b42ae81ee9c532ca40388a3b13962c9c0b985510a1215f48bc82170f621ecc3da8fbd2182147c1f1908f164210a489580c501c604cc3d781d7163245d458781a321b21e841a483c71f4e0654714512b9476272c0b9855122f21ecc7de851f00e20f8c8478b210862128430d89cb22f243263db87d30cb5431607a8111164a42f632184b2a11f17ec22a507b8d821b8a3edc1070fb5418620c844ca05f1a3c2264fb982ca14c27cfc585165134be3438b0696130114024852e8ffb019c2a543fd87fa425a3f9c57908c2052409f84a3093e131c1fe90048fdb188c75147eb82ca14ca3f4c6230cb51f9e22a916d07c60fc48b547df8cfe40ba3edc57f22dd1f561b4912a8f9b181c31a47c98afa43123e1c57d21791efe2c0908e8f7715f483d46c5860e1b123d7c57d1f711eb62aa90608f570d8c7cf47a98afa4322119c5b904651e9e1148d2e8ed7088c58441fb8b0207ea171c22305c50b9611182e485bf088c16f4279844209e21f5c3d907d50fb61ec83ec87df0f641f74231843a08c211bc21d046d12be2bf84ae8a431424290451d8a121472291c5090a4516262be858883ff16040ff41f78b0207da0fec58103f912ce2bf84b2895b15fc25644b18afe12c211ac21d046908be10e822e82b7) (ReplayFast.packedGroup 6 0x4a962818d070a014a8e1088fc70ae6108426252a188d200aa94fc57304214a76025804f0a5d45269469149041d4a6e0588118a533074494bd2431f314a562b8849ca527078c106529189fa1152917d22f22f5043e210810f09894a3e8ae837aa51b077c105528b8cea40ea944d21107d54a1e0ef81628f5f03543d752858f66413292bc1a324ad4a0e25c8500a503068c3e4527f89a249f622c84b0a06f05dc81b527b81f604aa93cc1d1228149de31186aaa477188c34c86aa83ff041c91d81fe8ac315843fc479d8f3a148293ac6a10d6d49ce39086e2a4e318a4355526f80a249b62e58246a4d7014c7f845df8bbe152a934c78508f906f60d181bca4cf0f9428f5265a12a1612151c2a30381498e13e85a2a4c3075c0f8525f89ea162292ec3b724b71f0c1e852598146072a92bc1710f9148e60b89238a45306ac91450418e1e1d620cdc7092081065e0cd8013032d49560b987c8a4a747ac25952518e12424a927d06d249b411c38a524b85e60b9c3445249817600aa923c4b90a05491621487a0a4871c4c3d84ffd8c1a3ff2920c17303a248fe815904ca47b3edc826523ba39612ca91cc365037948de05a8284a0ff067c83f43e187c215da91ac10703ed48ce84a8f98a4631ef4377812ca45f418c7cc522d81f604b2915c67520d948a61e0907ea44f185c0608284a44b0774911c3bf03f54886137863b0591487e0268246a43b181c2d1521b8f461dd41f5521985ce485e351839ca20f03f488384b0a42b03f40fb521383ba0efc8a052118eee1c9a907c6470c8a168a906c1e102260822905c1d103f1481e211854aa3d337f4719830f1ce945fe34c875ca2d7018c08c4b2ba3d207da594c0fb03f52c9608e81fa8eb70dec3ad87fa964711942524b21a2963edc2c34b19816203a2553c6a30d6d28ee0a984c6929b10642614887a0be456a441c7b311031c24823916a88d7156c23e41479652051c4408883110e25340c783ab08d62c842c187b30e1228ec0b2850f03de424c2a581cf03a22c6455386a3078e42c4108839f0bc213047e5446b831a061c28785fb0146409433f86830a5614a48478451083a106c0e5802b216e168c0a9846b043207842bb494d828e071c5948b2b1476481c59085830f6e1f4c3da877b0f66411c3c284ef0aa622049058b230c4645fc85185330d2215941f185e908fe11ec21a8653019e1164206863b129a2c9426581410985482e5948b2b240e2c842c187b3208e22042878883110e15e4298866b20da2c6490582192162078c2a585e10fbd482e0a39209813a0722903cb291102341c8128b2309d245fc902c7f9240742542c45201811607228ffc573094547f62e48408a3f7103c86251f78a9a138c1f287e6a3eb043c01550d9a1b214828f2c4090b8a128a8a3c06904b12c9e07f84ae8bff17fc3ae4b0fa0c61612583c09d0399220659491e51642160c3d987091102051c5838aa71476071c0b2909321a62c62583cb2923ca2c844408b2b164e160c3d887b30a9a1c2408e8a3b03a240d458391f502ca424c58c90e5228e2c3a8fac1c7028d41de04e81ca910b0bcc3344881964e2ca48f28b2109de15342c287b31f7a22040b2852114761edc3e9870922a2424c2f48b1922962a9c83e90b0910328ec59491e5164213bc593854d0b0a1ef437787b30e121ec42be8147110a220c4408887165647d4038809d012e022c4a6821923ee41dc7e383ad025a04bc07b80f901960f1c0678b190ea2142434c81d721260df43ae816d04ee47e6369800ca3ef2ca459591e5164213bc593854d0b0a1ed43bd87b3208e1ec43c68883110e103c21c85e922a241b458c83c721623f1c31d80f5096547d60e48146a3e7048410c51f18bee168a8f7c40f217947b62e68ff0a3d71e443db51e98a8612ba8f3c4d1218947965948b27028e028c2a685870f663ef40e481650a4247863359024a3730ef40ee917aa20f15740fb503f88321402697c659075a272e31d86b6828f272c0a3894d165213d4595903f23722c8403c9107164e15e48bc87b30aaa34bc8f083e3212d46e64e58b2922f21ecc8838b270a5a34be33590470e1228ec4e58d2f22d540fe5958147129a28ec8dc8b2301de40fa883ca3b139605cc5948147129a13d48bc87b30e12441c4e58b290aaa28ec0b98147129a13d48bc87b31f7a148433587bd0dde1ed486091b9204a2c8403c81bb033e2a9c83b8208a3c7013c20351e1965216143da86910ef645828efc3c906b547762a181bea3b715c425251d984a6179a1fbc68307ee425a8ebc0c5094947561e486b6a3a711f48e8c7870e19473e2fd9190a39b006c0c951cb8f221c5a7ecc66b1fb1472602480430941471e23185a2a38b0bac33446a785ce45d41ce83990d4e40828e1c3970aed470602280a4a37f00840c951bd8d4615da8ddc0bb1fa946e60a3821aa36f150c21b51b58c36195a8d9c3e3094144ee335913a88db183c25f846ca363106426251af88ca127a8d6c0490809469e2e18632a343118c2bb5199833e07440fb4fbf9f7e14728c5c58703a2461e3d8811d03ed051e594814709de13745908b25230702842fd916c9a5f05cc59385791a5d45ce28f90d99f7a3a863d985868fdb03d425847e78a3e3ef43d985848f2f0f943cb851e8fb712b432986cf8d9e1f5a0aac15d0411051e59481471476))) (q (q (ReplayFast.packedGroup 6 0x4fae1e993e9a25207c29f3c03304694e765da939d17794d360f2934ca3cb479424f53e581aa07c29f1cfd302594e669cc81fa8def1bdc06b46fb82b21bea9f0c45709ad4f7e23084f909454e869d087b2a7bb1da41e9511ba23600aa37dc6fb0e8545560629154a7b7190c36753d9819a07c29ebc55b0d514a7631286ac961301a408b43f987f22c2494e92b500ad4f5638c81f8a3f7188c06784ed03e211ae38687110f0e1fec23544cf899e47ea9e9c3b9020e4ce29e8c2e70a1a0e641149000a5230fc404f9290a79f136432c53cd8a9215da9e5c3f107be022422753c98f760f4a834c69920d1446e800911a964b2c943af46cf8cb21b3c25953c7954e4f1625a854aa7870ee41e953c1a1de07c29dfcfeb0a954ef60e8909ca7770ee41ea53b983a24ede1dc81f8a3a7033c8e9912c8f3f148409586ef0f3d4ed6289854aa76717a481f53b1878a2a9a9d7c5c508054eb605181c8a75743fc1e853a985ce4c829d3c26f06f94e9631d8aa6a7471d8c1eb5011833e400a1efc3df20214e8682386aca73f1b8436b539d87ca2f1a9cdc5e904d94e667e9812aa72f19ac199539587a242ec9c9c7610abe42fa7d6c4fb1f594e46269810724f94e3e05084528a7b11643c6875d0a7a43129c6ced31e7a0c2470d475b8eb641b29c5c259083e178c2655389816247b60318116870301548f642238442088c1c0538784720ce2961d2c306614e160588116a707057c17e53818c963d5a060c0c1050d4dfe20e933684af08ac1788256a323111c8c8537d82be0e72305c5c50c1618c29bdc4e517654de673f8e05036a33c29bbc2af0c6d315631d8c54a2ff16048bf5375883a114a9b9c66b23394dc62e38246a3eb042c8fa536f84f60e7a9b6c42109954dae20c9336a6d33ed4836503f88a240fc22a531f81ea132a935c5c524d53efe20c931e89c7138c1f28fbf0b094d9e2e19365a5c649d43184fd18d463f441cf5363844a0cba9b0c27106f94d7e861904c838b2c240e2535d8fa61d929adc1dd21394d661e790ff0d594d5e321927d0d9e195a9aac4ed0c8649f43678c54a4fb190c93e5353801e004408b500381f60ee480181fc88d711ac35553518c4e195a9a7c18703894d361768162a69708ac113835ca693144c17e835ca68f114c22788518b7e3fc241cc4ed09d2134c4c74837909a21440154083907220dc015408181020004041517f83ba45fa9a2c339065e199417f51b189f646c2972c459081e1f6a96cc693139540de33a9036a473068c91c47978a9e1e5a81ec675207942761dc909c8c6b183431a521989ba4b921a8c31306a11b2e1e292d88a1b0f1490c415b8a1a056a330c50d0d95142e285866088bf0f6c22f46f187b61bc2369c3db0da50de62e48378a68702ec1404233843a08ca9a0c29f0f4d4cfe2cf859d0c92199c35b47e78a9a1f9a937c32d24dd4cf617790b4a67705f499753398e3207ea950c4c9098e108495050c98b0613bc864532385ce090411f9322a66f143c2a544d789ae103c25644bb8976192229fc11d0b021a6482281dd0a7e1d72236c577017a11b299ac0a31f614cce81a855f20854cc60f18208a1c301e4096505f8426072c82f90e0a65f153459052659eb23e241888ee48f3b19d43ce4e1fa4ca1fe2707ce091c3e0c0c70752cfa59e3caa1c8c3910aed4cb696092f8a65714441ef854a8c6b0a7c31a532982fa3f9a993cf491eb60c0c77353259eb60cfc785532386b2094412990011f920e72990c3a504720cc298fc10b08d2131262ac4ed18a90de6295840886ef0de42af8376a3e317cc8f850718aa241c298ec6250cad4c6e2c4906303f54c662af871a8817013c2e2840a89cf25f45ec84e717a14c5e190839c8743096413642a3845608a41d040b5816a0a8a98ac6190b454c4e05a8280a62344347cc530f8e4a1b6c03d530d80fa4c2e36d87248e5b0b7c3968236a613048c02d807aa60f154c5e7401f803e168a982c05d049d4c0e090811a81d7048407553018c5a168a97fc0bb1f514bf60e881eca5f713d42c252d38d0e4b4a97cc54d0b09151601c822e86a30c3c774434f86a215141a752f7866214ac19752f5806633e2979c60d053e4082978c6070bc642e2977c03919f14bb603e92eb8eee1b72974c64309ba12c2973c66505f52fa62748be8a5cb134c26c8bec97d313742778be8a5c7181c318477f8efe1f6421c8659081a18ec26552e1889616fc0248408a5a7063c29892d30a654b7e0ae80b900554b762a98584a5b701a495852d9874a486296bc091031a071296ac5f70d214b4e34881c9009216fc2258406a5a31f4c3db52afa55e1eda967cee10516366a961c33902be0bfa6b2d2cf258635ec1468d64a5870a3c96152cf9b3e3b941458f2ea59b03ac15852cb826a052c26252c9801e006c0ca519d8a9a4672963c6ef0f794b16067812ea5870a4475d52c19f6e07c279fc61305053b461468e049c3348f487c471383a2452c38987069c2b00840cc4e099c2a386476883131c113866188830f1c31385679f8e15062a3b0295fc04b0331451e2f19146a57b13a42c252bb822a044c01552b9809e02c407552b78cd614b295ac05100aa14ba959c5950c914ac612c85e30d6d4abe3e98656a4d349a43d952aba12e4aac85152ada146425c0af92ab80a6064a954c4190972114a953c7e504b1) (ReplayFast.packedGroup 6 0x161a830c99320c24212a94d06d02ca0b4c3358334925f52f44975527a342168aa83c76921093fa61da83cd1fd2541285cc961075e264c1e990618ec21d9c823909520da161c3358553204a2602647c5550f86541a406c301101a202c4b0480d932625ec1b1880d130f1ef43b490da901b16244c6858309d226044c39165288a0ed43598c8e901725ec406880b20c21a444c992d5217216244c6858309d226044c39165288a144c90750b98bd2264c406880b0f7a1edc3b487d30be642dc1e98d2f204a13bc4c05061925e265433595270b2616542de85c30b92264c83087b30e12411c83686a90d5a25bc2af91150c464ec40f88165130e03140e384a1043242e48ba50618b1226342c184cd20c22602a93c66b12f62654344866506b60eb41e2906912dd1d6e34c875aaa4b1a6416a875aa8d31554a3483d0aa470384073802aaa43502c351839f231a400290dc3d924354c5628885130ad615b498a551f9bfa3a441898e74a95752ac35b551d8b7e1022a8dc473085e0faaa8ccdad1c6a0ae47165517829603ba1bace8506ea3962a8ac0ab2a27180413c46cd8d9a19e20bfc15902fd544632f82e2aa1f16dc18a803d046953ce01a94f300f954362d68234aa170cfca7455098d6e15d4108550786ce435a0dec3670379541608381ab03f943762ab90dcaa070f7c015808d089d54063119356a9ff077c10454438f1a04740e894428d93027c2bc83f11a0e13f41fc844f030e0f7c06f91ae8cf7056428d865f02fe1b2433d545382fe514c1f7503fa07e1412a7ec3251ad153ee23384caa9f3006c0108118a9ef05740f4518783a2461c2c454f583a248baa79d30b04654bf697e94f18e1253be3d98588a637074498d526988b2134431192690b1153b6a6694eba58e04aaa74cfed0e0a4c142c782e2a5d74bac1f554e78ff2425497c54e58396071c031804525bd538e28a850f033107160c681c4a9c3199417c54df80b600bc091807ca9bb02ec14354db89be1622a6cc0110231535e29d854308714c5e0f186a3216246ec1cf52db864e4c5a7a5d2db042106ce2ab8543036610e2774cf4b1dd20c0c7ae54d58f621d44863837aa06f0da481b4e0b9c160c3476d54d38fca481aa68c6150505533e0b887bea36b3ebc07a91b4a99b13ac2c45127a4061f5a26ad12709a9532e0ae8192a993143c2898688a1c313cc87054c789e24382a62c3b124b51e4626f87910f621622a61c02f0b4e11e4a60c43107d552fe090946109e62f42859c3b7216552f60e893d4a20b44140ef905ea977443492f54b9a00243d2a5bc097005552d60b987bea96707741d981faa9634d2c45154af8cea4672a56c363079952ae2fa85f1216d52a60fe91078a7616123c8c78d023a441a38bc717161e1e4429b84b2a94f1ecc823945087fb1a0c1fe510186d2440293ec4d324f9499e2a6852082c707940b1451d8a9a1472305c4870c15185e2a792668183185c060500986ae0e3c804900b050d4c8e1129322a94b1f7c29653ffa7fe127aa51c4630c314da69b48586a9430c8ca4fc6650d1146d609580c5236926362c48f9913195276970804908121724348549b8f860f4aa4cc5f108361132a4bc36324b9525626e8588a92719ac8435491a1760f44a47c55f0fe31fc43b0548d8b961a22a45c58313f91e762a6879ca91348a4a43d0630b11521686181baa9070e0c1af54818b861a22a3fc2f106b551f68f8869084af0bcc12b547b8a2a144c17d54798bd6464a867c6a307c2128c24f85c5219d51de2a69462a8eb19ac81d54738aaa0d9c92e536d88c24db2a31c4dd020e2c3c0fe543f89de50fa0bac62528c501de03b8175037551c620684caa8df41d496a47a38cda19c43d1546d833e07f2a35c66d0ce2464aa34d0590b09519e08e92229f7f13ec7df498d89ba2632a32c4650185518e26e865687c314441f0546189de13d44ba545f8bc21922a2ec4a509421184281545b8b9212920b1c2f102c54d8e1159362a8b313e4a2bc461098d51562c38fb59f6a1aaaa29c6f90ee54f3623093cd0995514634c944f8c4a1aaa9d0c62527412cae3c6811d0abe156c595544d87fe14baa25c76f0f89441e07e9106a8931a543d151b588c213dca2284a30c7646d2883d1070a8612caa23c0fb21c1488e0ee9222a88b118427b894ca19f168c7e490cea887116407e8b2aa44703ec91154418ab6135a921d2430b0950fe26e8bcca87b107c2a5543b9f6e452aa1cc1730a4150de1df8b72a86b0efc890543397520ef45c35431802a009c0c9542f85961cec3de542d88c2043aa15c4ef09d22f2a7f8c5c51fe150a61468e58a84f00cc2d98234a84b16cc118542388c21acc263437980a60de2a10c25100dd507e3b3909525b9507608e84ef0f624b729a6c1852699506e0d583b703f90fe60c683f8a833445c85154178456089c1b054158ec2504e3849114a8234b4432c540f8d663a52a06c0f51f5d502e115822907314ee60cf93b8a81301c40b281cca37b11940f391bca80f043c8005405878a2a9c1b091770745500e26c840f020e4f6aa00c04b03294f461e293d0a7ff171431953fda1de1aaa9fdc2cf07554fe61de871aa47b48f493053f78b3618ca5d7c4ef09ba2eba5f7c4ef09ba2fba9fac5a10c654fce32182caa7e313f41f8849ea7df01ac2a5515da2ba0df29f6c0630055)) (q (ReplayFast.packedGroup 6 0x390472b85a51cba173472d8e5f9fea396272dc055051217341238e5b081214c47e04e5b860201542e684090a2e0de41918df71caa00c40da815902fe542c37a45a5816638b41338e6104b639042ea82e50b4e186c72c8ce3086200d41f18289198a33c47338e5b00a216942f78d4d0f8a1bf63b786fc998b0c9c1948df71cce33148064e5b9bee338c72b81cd036a0c4c4ea4cc58652399c28d831b1caa1b1472b46fd806a10c41f68de90a2e11bc0cc802119891b3636686fc85cb02cc1328e2c81670a341488d4d05ca338c0a2861b051202cc020959101de123c72f826b0ca2563a702c33f132902ce7028301045a357414682e519c60a446a685b30c3650a414482350e3a3fb474e958f04be39040a2804301d202cc0588db100be45f419d833f068a395472d838304120f2a74ec28d05ca09ac6714e6388de0faa702c61b28520a241d542e5851a0a446a685b30c3608b4144807100660b947028d5d1d3a398c6fb804b20be397ca8d842f0eea3aa439280ef01d208d401084650622066424e85291ccd417e025814b01d20084768c1cb03253a76116861b05ca3814019828d052235342d982890602509c39287752a363a7472f4ead88de03ba754c121026a052c6d88e5f00b64bb4a8d4e73884a123c8f142e58c360a3473982e51da206d472b4e9d82960b42172c2890c3650a414682911a9a39cc027803300e216cc1168ead046a1c7439187e11aba0b94733832b2b010b9638281af1d520c7472a865f1d3a145c0ca802102ae0574074951105ca417c19d833d06e60f2c72d4ea9835e065c0c9851702be395474ec65f0cf139ce14682911a9a013c01980710b66186c1448ea91bee3a7475682350e4a1b6c739807a9d5b0c04ac08ead0622395aac0c52b0396065a754c28d052235342d98ea90602398a754c04f00660a2411a87250db639cc03d8e9d8242013c0778b19091e36c40938e5e9ce7016c6d8821581620852731c22d1aba06d4187816500e20734727c62513b93816ac88e369abb38c41468e5699e30a2493785cb24da487c0168055008e3574678826704b6565c7318e051d3a560475493791c9e088405583d90baa017403f86d51fda1ae4982815906761afc7395597851e37dc72e8e611cae390421894c3036a0174acac7770dba01fa6aecd451aba355c65c826704b616c46ad8d4b1aa210c402e81b500fe1b5c3b795938c4e0faaabfd57f1aa53ab6733828d1d59564674e828d1cb93b467688df6ab1f39841468ea8a85350a4746558d8a2e19e2678ccf1051e338aac5c02f08ea37a2ac4c5d52609561e72c828b1c6556162cf86888b4b0a247fa85a50b8e099c017825b2b060a3c7548e9d2b02393c2ea805d0bde1f143e3876f0db60fac068807cab07398c7308e5d1c82530c21885d50e59560675484311d3955fe746828f1cb155f61448636aaf70a2407740a5884a0292abcc32924d955de8949084aaeb1d8c3bd90c129ae4372594c1d1165155ce0e893c8aae343bc84952c183ae03349608588a9ab075ca6a5211a42208caab7c069023155b68d5857523a955ae87d821889b7103c26d84b2aad30d2c1a687808e771cec3ca541fa83e0f52ab3c0cd29d555960b9851eaac7106427d844e8f171e2c3555271a7ca157c93851c3872a470a215c7990abe10aaab0c76107ad557e06386b90eda0fbaaaec1652ab71a1c298555782ca555a0f6c17303d955662fd8452aaaf19ac29855559fba07eaaa9c1e30426082aaa8c213266143ae87584caaa9f025c0e454eba9d61622aa6c0f521060842aa5c7b32a8e482a594c3b91651552633586acaa8f14ec2c3554583ba1c6a9e5d5430ae615a427e8d0727e21b240ae94cb01be4f2c0c455438ae615a427e83f501c7038c24f52b9891e4ae2a60c32105ed11162a58445039537a62d594c08017078c35183c7073d001e0058007067e0b8c2c7824e89ab116426a84ae99a737a466984311bc9330e01a8cc2aa8316ec318553f8af20fc424e4995860e2652333d47b1ad2199c2bb553d830a071aa9dd05b209954e6280852d0a0554de1d990669e9f0c0c7a75535a56209b2a99c22b04520e8aa2fc51305f94f6e07f93da817b02f408c544b87720ed41d88ac08ee31dc406d53f78b264fda033c44300ce108a9f3c5b727cd4dbe2a5860f28bd4d861e190549f0b3e147cdcf9b1ef6192c7be4f859efe3e143288f86a0bf052409a820882ab072c82f813b02a9457e0f082089ebb3d7470d50b9a1720c1c1888ec2a1733b4c1858f3c9ebb457c7ae408d811a026480dc02b20024dba7f2c363202d3e460e4835f010a027ca694ef18982046a777c21321a533e62d18fc90d0219a61778668932b0dbc7f29510932700c42d484310a360fb4396d44b0bdd180e301872f04f2000c005872c8c071c843a08602931b00cc982901b19f126064c08ef10b623bba4c0c5b90b663e424bdc4e90b1125be0e381cb008a0662405c80b12f507fe20781fe92af1d44406494583320722497c171247d246e0eb9360901b1a649b0439b8d320e6a405c993132a202c4b090b9076a25bc830891b101a25140d5892e901b264c1e383d30ece42542c1898d130220348b28957192e54c61d282d0a0c315541b389870b0d202e4ca906112de0f1482a880aaa5f0ee4a5e480b9326255c405891b2a5b15541b4952ba21a) (q (ReplayFast.packedGroup 6 0x4ec458b4e059a8a253c27a8b3a9c0335144a78df7a296519c38344af967635144a78b39148e12bc58f81d71bee2ccc66dccdb299937de6fa8b2d1a0e059489b8e00895f051c59d8d45129e2ce45238df5165a143c445888903c637dc0b2818d030e37fc59983f10af238043d887b30f7a1e34384876903e607bc062954d0aba380c26684f7166a429c2574e03a35e540a700cb3b1a8a497c4a74dff819e53347db81f29bef37d49d68b2c9beb35144a78b3b0f521ef43b481471a972cec6a28d4b210a2c7a6f4c18f0a652c860b28b209a8b051c6a28a469abf014c8c84d5781f6462a6a2cd451dde2ab46ab8d5d8f7a356e1dc93dc9a8b2c7c59d8d451aae2ab43d982130e12424c0b28b069aaf2cec4448f990b0e162459c8553165a1b242748b329a97291c4a78d4b21a64ef45564d4b911208646a58d4fa6c20eac7eb4d4b929e2c5c6a58b0b1a9b0d8ca5d4d4b962e0ed44a787b91f32533459c8b331a93063caad4d45963e33ee0ee83b3279133ce9d883c50d4622240f1917519e33f5c8dd9031074515862b0923a99df0da40bb911e99db155c8654ce7877252d2672d2b524d9338e7f794d28e03074407d870099c3074483841f983a2452c69981f899b73edc8964ccd8cca53f2662c467263d32e684881ba964b1d247d04b1984ce0cc24cac59d13270bf41ad47e183a2490a3b9c0351bd11c0606793988dfb027410c46c58e02437233dc54f0a4119de1e09504870f0f04a6742e58aaa48e2110d1f52541085681691b881e32c941e640ef875e41aa076c1d1033e43f205bc3072a2102ce2479190807f02cc172828f01da352401f8e37051202bc71c80b7026a36b415a8e2b04c2194471d40e98daa01ea05bc0b305ca0a3c0768d49007e38dc0278e33188a0a2410a80ef01d2126405b83a9070e5462076c03f05ca0a3c14480ed01e2355c73c804d2af23a7c33b8e99029608846ff867b063639b40ac86c504ca26540da8cea8d8b0cfc12d8e488cf739e4144804d2af23a7c0a582211bfe0c4c1328ceb039a06d47274221809a55e419382208cef099c3288e9a81e303b417280b300aa0a242e68247063655e47fa828f04ca096c33b867b015e32e46a88d5f1a8a353c0788d4a8cf739ec7378ea719f638040788e4a8cef0a2412d82670b9a099402a8247063655e47fa86511c063aac7388cef1cfa3934078c1b502b23812076c03f0c360a24abf8e8704ce3a2c05786511d1102be0a5848f01dd00fe057803f05ca02cc0768d5d1c7603c433b82611c5519de6f981b5051e352401a85b100ba18a471c842f2b2a546a314c14b0b4b0a2416840f1807e02cc0768e3b05ca0a241478d49009608546d68261056a38aa076c0af006a00fc33b85b105ca0a3c14482671ab639f402695791d5603b47fa83270b2e096c72685a51ce20c1c19f9133032e03c40c9851708de055c1f794e90ed916966b49483270503b6144804d2af23aac73e80351c0606d418980ed1ce20c6c1d540ed8a3616c40ac867b0c52514a057c03f015e09941338cee815f02cc66f80b3007e09ac71d403f8cee0f8c172828f01660a240578431085a00fc2d28d4901da012c58c8dad056a33322d2c32724de01441328cb919da03b4110c0ef01d2124c0109097033100fe0578431016600fc6f9826519b500fe05982e5007e02bc2168431051e352414480ed05a100fe057843105ca0a3c30d8289007e33c41328cb925aa487a01fc0af086219dc194803f04ca33ca01fc0af086200fc1328ce6807f19dc18d80af085a10c4172828f007e099465c403f81da00fc1328ce4807f146c01f85b105121b1475683ee81db05140a58cec815f0b9414780b3051202bc0168035199a03b46a48cdf028a2c6415a8dac81db33341478265056a264a057c0ed0baa163c33b82e5051e02cc1448cc5199a02bc12d8e451a960134abc8e530b4a0c0418983071bea390c0af8ed0815f02cc172828f0cee03b437e85d5199a016c057858f0b6208841448d491aba1dcc1f5951b08de545c71c477387b21db43bb86b90dba055c03f81af036a37cc025819306020cac2d28e3e8dfb174c2ea86fd1a9236b47158e3d026a01a494d84b90ca238e237ec5d50512096c6a587e11b5d03b637e87730b620b94147828919c2096c6a58daf0bde013405881350f8a03b43b78e6299c302cc37e82e5051e0a246a48ffb1b591bf62d882e5051e02cc14482b50dfa1f143e3876f0db60fac2378ccd00b601f40908ce104b603bc6a44ce181de352a666ccc519c2096c66f4cc584be0994715477385ca0a3c0598289056a1dcc4c982651a92051416849938512337c65c8ccd0fc3013410a47738dfa1f143b786271bd11bf62d885ee8cef16c417280b30c360a24719957f009a0994133825b19d23a2c72380350862175415a8db3016204d4076846f0e5a37a22d2c5b1006a564c3b987e10c4a19da172ce590b4a39742d882e5084a02cc716861b05123314678826704ca096c7338e6119c639042ea95830bde264c6a687c51bee013437e4e55807e4032662ccc5064e00fc6fb45a5816638b42d2826519c5169672b80b31c5a169412d8e408b4b02cc716805505121734123830105ca109402e85a51bee00c40da807f0daa396c72a831b1cb1396e0ac950a8b4b02cc71682890b9a397a172c0b31c5a0a241728ce304b6) (ReplayFast.packedGroup 6 0x175c2c642e18ad6143c2b182e285bf1c9436d82df183a0db4000850f05c2162c60792e1089246b463e848d18fe192c2c6c6b31901162e01c80010a1e145402e836b261e01ec61a81af03290dae091836a86db00040248053181e30d40da92b506d730ac9cc8c4a85c30b7c60e803918f60b840248053181e30d402e8129261d0b8663d8c1d0e4e1e9439286db0ad6143c2b182e118fa17542f7842505c7479420242e18a1e4b84a8e8c0f084a017497e42df8e4e1e9439286db0a1e013c1708c7b05be31f4970951d181e1094019805d00fe432c0d793dd18690b86027850f0166123c63e84050baa404a16fc50f0816194463f400585be0012000c00105bf16dc2d68c830d1e31f2000c0010e561c7c124835f016e001611a802d006600f46078c3527e2312a000c24906be02dc63b83450a1e0014382871d000245f41278c7d0b1608d4020803318f24b8460740018a1e000402e82352a1a303c2dc8c7d25c231e205bc301060651ec6384005800a02dc625400598ea31dc1a2858b0b1e0b7c63882e305c2001411a872307621d3c1b642df8baa31f42c58c7705823204124835f0a26145411582ff05f60c7418f83a5186a320c933950f18fe1c943ba82df057e30ac168812102764c3c60742df8a1e017c02e8c2b181e4b849f68c79183a11e47fb40b798ea31dc1a2824906be144c28a824f260a00040048c0f029a02dc63882ff2a620bea05bcc77068a09241af850f016e0b8c16f8c830b1a0ec411a8b3f170e1c8c195874f186a0dac0b98a5ca7fb333434853ed8086144428a80b127d94fc6287851527cf070c0ca53dd8a1e1454a0053c7987206d460a4c0d981a06d4619530f80660c3c0da930f04694e8e72d86d49e9f0c447a75399827e081410c538988f232ba9abc5c329914d5623b8cb09fa73f4c91650df8a9e437a9a4c0a320913d760e89338897b152425e85769c4f02ec08b43519eba0d4470683111c4d4c7e5e983e517c94c5e019822f26174c2c03f498d8bae26321c9c47921210e461c98390a61300bc97ec12900f94bb60af8194a5af3ed42c252c7855a0b4290bc1e3242d0fb621883ec826f02c409b84b92add4b061e39316a123010484852b5805e4c22768c54d1da1352e05d8d4aa5131544ab2526d8b62546a7fec51526910fbe2dc83ee85430a847fe52678c0e426a661c0711985490e0989388a46b1544a1c4e558b6a39521fec57907f948ae3519404a42b0f149e3453d8afe14f28f6c4d326ad478e07f935480ef154403b4fd183ce3f428e9c57927e10fbe02083eea35f196496892f8a323493c8dc516f9fde096287ec4eb29d943ce879855d0ab64ff489650f3819e11f48e987870abe1fdc35550e38dce1bac08e87b7295143660e893d8910b4b5c8a446a58d4a2212865c1b500fd42462dc9289046541ae2bc944ca0bf1654ac250598b664bd272bc3091cad410e212842292c32e745c3904316f641644b08eef208941665c383ad173e2e7492f87bd0ed21edc3e986ef0f66411c38484f5154e18ec32c85e90d2219ac3548a65222a05941dc8acb03c6553480f504587722b2a821ca651f433edc7d0896120634214816c767212a497a7d0c9e91f421ecc384900da1263fee0b292089f433e842c44ff58aa6526a7dbd0f320993e860eb84f509ba13a4277896117322e4c5c784611f5e42ac07a83b126722b2a774c0d700ea41ea082c0a9020a45ba76dc54d20853b460b990d89d5b55ac9494eab83a207ea754c367037a43049d14e798aaa2c7c82c92bc9c9b074486640298aa639e200bc3dd002e00a42bc90971c9a14be2bc852e9d3f067c0e892348a6b48ec2b087f90a6a425495e4db182ca19ac74c4daf9b5e36c415b8dbc9d3b084c8714e9b875e4faa74cd57120d939e695e91eb099d158634c857f08b21582738c6991cdb0ec4a6a4e67820e48920ffc64303fd398e1e495089cc3086c1074e0f81fe04b2271c54d09c5382e343852c9c13383c70483070616382a72fd0b91dd12c3e587920a9caf0c3c7344e53842641da727c3b30e324112726c6870325392e335906c9bd31a1c6f44e0f9c12383c18283091db53926a148e329c8305940e34e3d8a9e40d271dc56d0a95358e6b18d79051a364a716d2c7298d38167f0909a9c070c449f34883a09a05c44414e018b9652826fac35f29c1352e10291ec9a8b539c9154cf389ea4b02678c1991677003ca6c4b398cea499a59ac75107352cce0b88dfa965b4cfc17d434186860d043d045df8bbe1a4258fc36721b52c5e104857321551c062768700955b114c22a83f507bd291e0b98cec895f12bc59d49cfa2ea078c9d886a319e122262b9849c895f291c25789cf11122ab48908b0b8772051a444cb0b163e22246798b16961712bc4e78a47209a1ecc384837321f22c2c1d4913f21262ce40b2850f0d0e14ccaad83390a961a444a7c43f1f81222e1b3898691132cec25789cf20c2051a1a9c1a305aa0d4a257c147095e2cec7cc87bd0ed2352a3c8c2f306b512be6a2894f167612bc5568791166613aca6687b111122cd4a218a4691132ce46fa936b16591e462578aad167237d45968d07148e05943c88e01163d1e462578aad167237d45968a4703a22cec6838187031a05942bc83f11a8a253c44588891c0a162497e87b1018a047470184f7166a1e4490a863b0356))))) (q (q (q (ReplayFast.packedGroup 6 0x15d42b686b11ede08442dd8f0300d24a9a63bc3672a75301e1d883b516791bee736904c82b3056401b86fb2a2127564ea80f10d46301c615c3b907622ac2603c3ad180e15d461591aa980f1a8c60349d58d460e9c3588e850d621abc34f86a313aa085c10d8c73827e398a638c7e522dd03c635183a701e21ac46388e2118e63dc463ac3131ea531ce34f86a10d4615b42e5cf53061e0c1476e8f41044a172c6fa932b0fca168a638c69f0d421a8c9c18f411ea64cac18383031ee23b74112926f23e23dac3578f6f0c960aa47b64c35a12641041cd45bd8d62227a078c6a3074e15d407885bd186a46ac1dc83b1136e31961b48e7498bf0ec451c4c4b875a0d6a61acc350b7a085a61ac3ad0aea08442de8c1c98573074108477d876226da2dec6a30d3e0eb40788c2b0fe2505c1d386a10aea15b49958c310a960d7c1ad81c9042608443f28fab0b461df413485bd0d5e53e425b8f8484d31a44134835098631a8c34f87f10dfb1bf40e44c2b875a03c444fc69f0d46071c3f8d38306b503c61d880f08eeb1a0c96a46b58fe20f5a078c3b50d460eb41dc8ac10d4603c435a89df06d22df4886904c8d6b1a8c44d889f0d3e1a842ba86930416084c5be895d207a2dec71d947d1136227c33586830d52168c3fc841b212a1ea45ba45d98d26159c384904703de44ec35440f18d621a8c3ba8a3b074e1764078869f0d421abc35a4a3b87720ec456e46b59ede16ec781825b1dba0c3c1818e2127063d02078c6a30ae21ad40e883b901e239d46188a3a8d6b1a8c3498add03ae0ec47a986b51eb60ec47a98e75079a4e643af8c2b1bad30c61d986931ea603c41e686b50ebe3d6c615c751057a0df251dcf5301ea041c07d86b5178628ec4b94c0f856a0af478547758aea1dac3ba83c90422303c60ec13f0435303e35187750792301e34f89d586be0d6c9c187c984be07223bec5c70b860d4231bd3ff0c6d1dd6358877486a748e429c83528eeb1a8c34f82f90ed617641d3877501de1df44f6836917421554a62477d8d461a7c17c80ef04262e844b283b11e823d4c18290930e121ecc92f47758d461dac5bf877504262f246a689728eeb1a8c5bf83630bb227ec0b886a316fe27ec0d187c917911dae2ba86b10415176e16182b71baa537478c45d98d460e9c34f8a770bb20be453483af05aa3d0435a8f490bb628cc73583af05aa3d041028dd5057a52b4382c3770df31d443af45db8d4629dc16a83af0d2607741bd8215842a1d622ecc6a3074e176451986a314ee07741d885710d5e1ac484e8f6f1266190c7428a9b027e28ea2ecc6a314ee0ec41d385750ace0f2410886af1ede2a84321908515361d943b381110dd61f4c84a89330f52533427a8a8d236a2a522ddc2c3056e3764a6e8f268b1f1454a2f458d876641a22c5cce306bd0dae1b593891969151e1028141043114466208cb70a3632c2283d2d50b450e4e01c803718610db628785491fe24ebc024845286d711d49aa42e384d21a420dbc50f0a2a06520d8c50f0a2a2512000c00118be06c40db8c0f0002317c171926f186a00c412d826718ca31cc63e805d0baa0dac63c843121961b547f6824f06760cfc35f8c7086d701740008c5f24de30d4018850f0d76460421283010646432c9d18c7085c7000462f82df84ce1a420dbc00104ca317a0d8c2a518e900060008c728263050c923407f8bba01fa05bc149043500060008c7480ff144c28885bb243900263038648800b05240e5400198960004155814905a100060048005183a00e403f8c0f000231f4a8687230e4a1d3c36d80b7186a06d495a8c2b18964e6468a8c76800300041308c64816f0cac34840098012303c03fc00104be3192004c00118ca002401ec2610d210026002800900e2072461a81b5007a0004632935718fe509c39286db016e30740988c2b00b601fc03d812718f60aac13080af18fa10c463c413180e2089c28885150a9201a4058802b009e31e41308c7d08a210c44ea40b7a6ae031405b85c9299100262878515000e06640228053181e002405bcc790b72001460e8039046a1c943ba800118ca31fca61826118f9002615683aa800b0c041878311060630d46418c71000e307428a9007001231e40028c0e800f012ca714005a6ae31fc3478c7d08620a441c94001849200040028301060602dc7fe8c75070631c2002c0010a1e001439286db000e16e42d985b70b5a31e463f8c8318fa102c9708c1d181e00e402e836b00fa01ec21281b506f230d2003c001000e0cfc63885130676145417f838318e9001e0038c1d000a0b7c63c80410e4a1b6c38e8fed18ea04c41358c0f00ba0aac1688121029601f42178c7a826331f42ea917d260a017c6078c2b0262060e15582d0800f001416f8c7900821c9439186f90e3a1c147f68001043a001c17140098a1e145402283250331001e63a8c4b00e20f643ba8c070a26141c28a836d186a001c1c1858d05fe320c19d8ff70a36162c0678475030606040d881b70012093c8be85db0bb2151c3be84391ca9001e124835d18e20cfc00381590ed61b1c1b9805f204e30aa2c6c5130a2a0e0c18f82fc8b17143c7fb851b08ea202c0a78c7a86db143c28a804527cd0b8e00282df18f2010439286db0e3a3fb4000850f181e01741b5930f00f630d40d78c75032e0c74638833f049e) (ReplayFast.packedGroup 6 0x13d432d4daf9ca20b0c6d74e519cca394415a8dbca13b15cc0f29007094939be71c8e7b060639ba84bc1d70eb5419e2bc9096a083066c849502da476409e2749204a0270ebc86a86f929593f9e1de8f9d0e2a1d4c1cd82d3208e3f9c0b2939720d91c668dc83bd0e312c8e2bc8b229e6b40046b34cf1a9f233c223ec4ed0c4611f2776c4e9231135f69ec83d32ace073c6be45ff8d2e17fc3554ebd8a5a341c6d1c66b02ca22026bec0f523291b9e37386eb023a1edc88381f69acf1a8c1d14c5d89da033c311847d2259316e279865898b34fa41e64c51832e4bb41984c49a89631241dd83c115a13126a1b8ac2988b31146248ebd051e359a624c291051a35f2622cda31dda0a2c79a4c1b9ac60a3c1488eb885070a0c7e88284982f55dc89f46d98aae1dec86091dd086d177e1e392168727018c25c813d046d0b862d8803b07d508de05d8118836f152c60d8c51027e152c09d823705c2014c0e581b685c3143c0a1813b05c21aec133845285c304fc2b18135028615ac25192f3000211bc09082e104c20e4c0558c59188a0a2c2ef919e85c304fc09d8c0b072604fc2b18135028615ac25192f3000202ac237812118ba316c17084251892017409f81430242315c60b86d898b70e4c9798001015611bc00a807f1892017462b8c1718b210cc36cc0d7273e4c2211bcc51027e152c0a1813502761b6400a823718ae11dc62d92f306da0004130807f18bb312415b8c5c9ffb13a44d64c3d988211dc61e4237827e152c628850f070208dc60bcc4505160a4400092f318b508de09f8143046e4bcc62b8c5b0c9a313c62e829b23751b66287934705c108de090813b027e143c1c080010286313c36c80ab1816311462d802f0b66035c37186df0e421cfc11b951306020dcc1d346d98156143c7f893af06da0054016842504c201fc06b86e30db2312415b8c171fef017403e4c5385163182628c13f0286152c62b854b183604d40a1856b0ac6127c09d844f027e15ac6058c53085e11d45e58bed17d2130c0888aeb07721acc6284c1b826a04fc60d4fab826a4a6a7b8c57921e938b62048cb18af2459a599c36916651e2ea7881f288fb15742af878b08f932060eb91fa98ff1d441bf4c7b82ca1efa618c1d7278241b21bac3751cd5255e00791cc913f1d4464047f1877e30d22efd27301ad16f61dd839a85f313a470f923a842b51444ab87ee81e3177c34f86a3074e16f435880f106760b5417c8e2c81e31ac42de8cb10d460e9c63f82150bbe075c078869f0d4215b4a588c7b2656152c44f8c310fe20d7c10981c90bca09a485b866b0d0641b43fc90950e1e44945f1925f101531ee3498b891db62e1c2b885d90f6616242c184cd09ea13a45c0895f18f62e0a710c55326d116f60788cb10d460e9c63f82150bbe2d7c2de8e21167e2d7c0eb86b11ee22acc8dc83bd245e1c542ec8b5c9ee32d7c2ba85710d2615b42b38213042225542a584f508d616245ac87b30e12411c0f886ab018a186c25284a3087a395625b85029c4303c42ef86a3074e32c42de869f0aea1ac461887f1042608440e4895501ea01c427a8df5a46216222decdf50b7a2cfa6fac5750d62082c74283bd156532c60788e211caa2cfc4e986a3074e31fc6fa819716ba05cc6588dfc9beb39540788b5f13a631fc10a85df03ae37d272acc7f042a177c0eb80f11caa281478c8a030d4215c42ec87b30b12160c26684f509d227f448b8c7b13fd3c662a690349cab03c463f85df1c4239545c48cb11e313dae129835e9e33075c8668707023a15d48d5921315cd395663f8e190bbd38862ef8e2105aa1a8c34f833b05f20e9c3588e2d87763d02710cc7f042a177c0eb80f113a62d7c68a8b5d1beb17649424d158336440a3cec17d02e2280a3b5c011237d11ae8968623019e11aa2efc0f10d462d2c63f821501e2177c35181d10ae21abc5d5933b175217643d985830b122e8c26684dd129a2e9a2efc5df01e21a8c5d545df842a03c434f86a10d461a4c2b688b511722b443b5879d0426259c27a85890f66411c35486ab0cd619d43118ba9174a0ff42ef85a28f3b085463f80f10d461a4c2b389ef02e2220c826879d0cd61ed45d490c1255a0b948ef8b7298ff03c463f89a3149a210c3518a6b107e0e9c10a869f0d4247c4348866b0d5e1ac4540906d0ff242542c18a79014634549c181c89a2b0d6c52e82d51e8a3d243278588996315d410b821b079242a263fc0f10d4608545358a810aaa210c41f869f0d424da463ec66b28f92d3e07284a491db05dc53f45cb83ba4fe210ac21501e22a0a10acc7f042a2d3c078869f0d421a8c2ba856d0ace0e9c5d688e911da075c358820b042625fc5f384f50b121ecc38481ef224a44b40b28be517b6428c1fe85cb0b461f946fa86a3175a0d6c63e4215842a03c45744c838aa613bc3f042158d6203c43498b4f0d462eb410a8b8b186231fe63f8b4f01e22f9c35192850e1243e45d64c818776435263fc0f1140d08561de821521a930c6618889e98fb0eec5c54c7ba3a654fc29680e5234d31e671687a8969f03c45b04b43a05a0f4a4eac64d0b77419c35540f193aa1a8c07883a7180e16ec1e58e850d4603c41d389d5180e16ec1e586af1ede15c410c83d302a604fc3af8f69098e376408e84ab169e2d0c8dc8ab88b771a8c60386af0d42)) (q (ReplayFast.packedGroup 6 0x39542a54beb879246347e38bbf812e2ee60c581c897630f241ad80f10d6e18ec32c85e90d223f7c8118fa701ea407a592c5890f7a1da457dc3b507a5055646088bf042605540e34aa989ea13bc26e880b176243445df487383a22e3c5d44871820e47ba388c18103721c4443890e510e6413c8ba915904260bc440588af915e4ec24b0c16519e22204907866b25a922be31d80f509ea497ca7587bd0f6e031437787d3203e195c0cc8cf10c36014c456c4b9094121ce58183c506b60bc44b78219013a07240cc805310e61ecc2c1858915de1334847487382ca1c248239115289e0b3c5544871977222bc4b08eef115a21c443983b507a61d9c84a85830b122bbc26e809f164a2bea457c8dd11c22b9488283c710162a9c75684f50c7603d42c494eb0f7a1edc06686ef0fa6051c0968659074a01c42f485df27fa0722456c8af115a44145654bb997722fac4b0c80b17de25845a14bef9732202a5f5ce5315962aec1da94ad0ece42542c1858915de13745ebd18315f52ee65728be521a63bbc1e3956b101642c407a84f50c7616243d987bd0f6e1bbc3e9812d0cb201c42f481c91b461a425ccc3b516851c460c0871103712e4e9018766965f05940e447118e22439438888ed165d2a460fa8b9f152204743d8858924be160c26e880b17e6460c6004b2f91ba23845c39145023a1ec42c4858309ea13745e7880b17ba027c592d16d288a17742fa864519f11c4659781d103ea4ec41e2835b0c760bc44b78219013a07240b2871103de07443838709023a1ecc2c3853b276d1c465f2914b0e1a1c443e987fb16492e3e1dc93c8965f2cbc1e08960965f07443dd83d303a22e1c8bd811d0f6216242c184f509ba2f3c405918317b923d6360872f2a2506060c088f514e629fc4d585550b0e1ef43b48b2f26c2068452a4b2f935629fc2aa85870f7a1da49e18a2e91eb2cbc47a818103722e3c5c9855517522f1c2c387b70fa61ef437787690f661c241e483d71732202c10d84f52356083c0e780f521e207ba5ccc3c906be094c1ad82eb117e23045cc8bbf09f20444a2b864528de483a5ccc64302ea0b3c58d4b9391ea15545978ba90b0e1ec408e93b915b12e3e47a8b2f1752065c5a883a702e20da470d4b2f83022c4c5974b458f7a1da40d04b2f8302439447a904d0f621ecc3de811d0e121da459793b903422aea597cb5d1c9a2b9247ac18113ee23d4589d04f141f30748ba48f594062704476c3b92ae506060dc88ed11ea06045bd9061175106060dc8181173e299482687b70fa61ec408e8b87115a22bc9dc8acb03c61a8c1e38f4b216218ec5078b13165e2d141684b13859e2c4c98e817509de2e648688b8e941f18ec5074b2f90163ab407a8f94837f037c8974181a0c206040df83c703c61a8c7a5904d0f6e1f4c3d99047216218ec597880b1d5a13d407a931d0cb23e540a38b658bd22d16038823904d92cbe858863b164b0b3c0a38625263a1ab4277866b15eb40945e74a0f8bd21a3c2fb85fb267a483c5f78658837f41845f24181834615541808a0f1096213c53f8a2f0b0e0d9c1db935f0f62447c0df871b023a00c40ec81db2836060402d918495232c0c7ce8be4941f41343d8811d228a41845724987a7b2157ca2748f593d2280c47a83b516860f4c4058767212a23ca47ac9ab140627041db957291db23d42aa88ed14aa29941b2952b14fd23b647a88ed209a1ed486082e520c22d7247ac1b9135627a44ec8a031fca0d8c4e094bb1016261c479c5890b06137450590d1142923b682687bd0ed22e1c37dc1a1168906e60dc8af51db22f5a36cc1dd077e4a3c90941b997ae06e45c98b2f152106e654881b917720f245fd869917f21b64a5d880b1cda41342c18a0f1d3a2faa36cc1b917720f245fd869911ea23cc36c8b650df6283c88288ed10151bee37d8bf891db2fe434c8e6d24bd1b660dc8bb917f20da45078e532062202a0dccbf911e6078c35183c70372283c77790fb15222f5c4058b2f17264ec48728b6517f615ec4e7928306be11b427a925f297632743d98261054a1a44631866b061e22020dcca9117f215545eb8587165e1ef45c9876926c22d940d0c36907ad06761eb87650dd61d8c860807911da43740dc812f0db217b40ce81a102de557a29cc363075e496c86b853b0a722c943af4b2f965e2ee41d791dc965f2fe45978b6506c646fca5d880a965f3b6457a81e317f21a8c1e390b117f615ec8dd880b1d5a13d407a928308da559c5978c9ca3bb2fe45fd91bb23a72d0c40551bf97f646ee5fc8ed915ea46ec5b28a91237e4134507821321a62ee48e6c699202546fe54883631db22bd43da87bd21821da417294ad21ae283c1d69553177146ee5fc8ed915ea23d4479910520c2283a891c769163d2cbe1d28b2e9e47027c8b64ed997f20ee4ab98a9082b3075c1cd906d2126498489181589ac751fc4b748ed80f255d41eb44bd9f063b8c1488d9c817b01ac2a48577097a02f21f7d21107dd1e763ce88ed1345351e6a38e25051e384a68bc28f1a2d306e60d8f231ac60a2c76c51b5862638fa8d6d4e30a95465600d800f033146260be817113ed45be27283e508fd459e05f82089c2b004470a515d838601140c9513b83ba45748dc510781f64c6a587c19f0aaa2c3a865c4f524593e5627a92311f29399636d92b49ca3) (q (ReplayFast.packedGroup 6 0x6f41f18acf158e44540f781f30d561574062861b094213f427c9065958a2b24831c64309ad41160b985511d522b32552c21702e6145c552819727f637f2736cb0526662af2552cce702e639b482687b30e12411c89f90e515ba4454a2782cf154939b68728ea48a0f41d4352850690ff13a432b470390fe39b48228b050e06270a2ddc6230b751c0e2a8933302e62af4311906303de07cc88a81cf01aa1aac55587f90d961c0c0de8acca0c705cc3858799246a185c335902515e14116736887f19ce3f967f28a1c9fd30ee47f3c70920c93f961dc90b3297a27ac29d83c520aa4ccc4ed4fa18cd6426276cc6230ca939b643f8e6d1d4a26dc5eb89c49d4b3a943848761210a2b6a752d13f15b539b66738a1d07720f4c87f8e55a47627e257fc2391c8121fe2a685870f661ef43848fbd0ed239b49e18aff246a4a240b9887f0cd60f942688e9d204a2bca57fc4e91ca921fe2a685870f6a43043d990471f7a1c2491a928902e619ac1f183e5037a21fc88a8e9d08e61aaa43fcaff15e62b3c43e887f09f6106422693b10d4a17d49074e9da22a07cc23c92d69cab15342c387b30e1227143118e551d37411c3c286232132146c3f94e6d8a9a161c3de8769210a15342c387b30e1223b44db8add09d205cc3118e55a22a4b5a726d20d022a00aa720c39b2a52424a6d1c3b5208931660678c589afb092c126919298ef190c07f84da98c754dc91d4c47821a01ba600c1d71d352dee1e38eac8bf30f149d8809d06b60bcc90785f922d92bbe577923a96d70f5c89493e48fbb41343d8878d24fe54b45b5467982d6464a1aac1d70d320ebc86b90130ebe1d843a48751208e0e6c1be906d0d560b74300861f0cf21f742c8868d049a0d523f4c64309c203fc32b84b10256186c8ab415596f605545ce47cf8cae1f3c3e8878d208e1fa42584bfba81e3a925fcd085178d0b1e3848753058d0676279819c97df067ca97429585720a525ebd23b0ff7541c3fd4b6f88ce186258dc5530fc12bd607a90fc8e030f043804aef8fde190c29e4a91819e43f2235c0cf08fa11aa4ecc62309da43ca4e5d0470e1249c248dc4e90c4623d2481ca1b1c322dba480c1d727c923d6162865691e703fc6ee48df83ae0852425d44f21de4f6238cc40f27b50b6e34c92d682b313d4a44402d805a056438c82db0122202c818884a91b71be41bd40918792505c9958090909f4cac882484b91c223745f283c90122202c92f87b30e12411c849906d02ca19ac131c6910392098c1af40918792084c8a4809103950b6e01681550e32056416d8bef0e32394c0ac46f7a13e1d441bd86f706f91bd63598e8e85b705540d781d711b6237c729880b24be1ec43d987350ea21c248238be503e207bc34c86ab0196031c30f861d0d320eec1cd90d505ba0b6c0bf86f50b221ae4320824d01f20b322acc5590d3a464c0d684150f41033606693ea8e3300b40ac8719109606bc4278b0307620cec2d7858924be160c26e880b17ae2bba427c1590e3200b467d884b97ca2b9419d83bf035e16bc2c385890b0614ec27a8bcf03f2202c406c16522991c660168159035e075c1b981550e320a241d4880d075e14e4425884f160622be1e9869921fe513a427c1551fce2a42425d3c9157520365728be523721a64926944e8e330554406830110960ebc38c8b0323a61a640eb909f0ea20df41cd81210def075c842827527d61d843849093006e1bdc0bf47198e320552425c155101a0c040eb837315ca2f94a1991b903561a6438a811d03f244ec38487530f6207c41cd8589006e02ac0bf84f50ded203640685390e322aea406cae516ba412c5f247e38ace15c424f416f9202240c8824159805a05bc0ac904d0f7a1bbc3b487b3208e1ec43a8811d242642145728be50d321aa4a28866b028e1a641e481d706b60b4c1cd837f05721f8c8708af48fc70b3c40541598676280c1d890850ebe1d843a88709208e056450d45af8f621ecc3a88709058f411c0ac41d981ea3f1a0b7c1b9005a0554163904d0f66411c38487b10ea21ed40d1855503b20c040eb857d077631dc46d88df17ca1a6484992610d525144355839b06fa05bc0b385af0c3a0b7413a86790fba1f8c2c886b90dca1744126868d00b2105c06b82590f02048410d8c46858f075c50183bb210a2d0c3b387bb1016425447989c083b7203437c908483b3076470c8c8f16b907664ec8539140506061dd891a82ab3e845c3402d837206040aa8a7314fe2c6c016880b09ea0764517917526c2456417888ae83b307d41dc80fb0432438c899812c805b29cc58d89cb14e62c6c53f884f10960ee454f93b1078a43941ad863b06be0bc412483d3013a07243af87610f76066439a90470abe07640ed802d059a0b1ca2786ab020623d258dca6514fe0ed458d91d297e71ee42c44b1b94fe3bbc5178a651636295404e8bf30aa62a2427e85fb204a55647e181c9065a09b25f9ca6517d70ed4a4d4b1b86c64eec92e8fe90ebe04742a98a97283650345444aa9a452418c97d49cb945e2306109904e90e707d48a582191c811c4632c90b7139505563888181037221cc56c8ba915522c945bd83c90b121edc3e987bd0dde1da43d98709118222fc0d7815506b6202c6be8b1b29762ec4180823906de1d3438f8beb01ea04ac80f854520460c746308ee1204a) (ReplayFast.packedGroup 6 0x1cd428489fb122a17fc9ec82c9018e09e2334c20d043615342c387bd0ed227d40f186a3078e42c49498f4b0c7603d42a685870f6e1f4c3de86ef0ed22bec48989ed09ea559c999812d0cb2271c5b289d0841b086c48e8831105a08341e490e72ada46ac827820f1a5a4a340e7857313f2287434c8c81109628444e683e1076212e47268e8501ce4b1c25145b5a24a44a4a56420d93d608344fc83af03ae247406683d3143a27343af87610d321d44384904720262bfc4ed420d93d6086c1e383b51d0a0b441d289db02fa22720d9c0e30cd208340b98aa3209a3b4492087b30f6a19ac3848fbd208e1dec860913f25120f642da893515ba24ec430866d222a1aac30e84f5297607bc0f981d303aa00ec8128ad318f233b407c9479036524d69d8863b209a1edc3e987b3208e1c24768866b248205cc2a881ef222a073c49a84f5211124d64a49333289e24dc365893495472a8c6738ea49547154467393b1078a21dc736887b1c52178c28386132a6241ba334c20d02e6154410d85171786413476892410f661ed43de866b0e12411c8608769037a217c42e8acf12724ccc4c383d303de2abc55183ad039e19a489f8ac08cd308e481286a30cd20e941cf8dfd04fa4b248e091f12a692f0e6739044976f33b427981b2841b086c4b6820d079255b48d5820f1a5a15bc1f084c10a950f8608c806906bd08360b9855107c2413476887b30f6a1ef4335870921821bbc89f9103037a073c4ae8b43075a083407a94c7204a2dd25d7c0ff25d125b610d90d28d8713744b6463f975e2ecc5d784d9178118162cf86488ba317c432440e38c0a038c31f85d10a9a161c3de87690d8627d657d89e7a10a277a44cc3af1c811b0e2a685870f6e1f4c3de87690f661bcc858863b15f6226416786c2913305d498e89cb13ce13bc4f281111f5e278a379cafb13d91b0e57d89c68ba3181431f80e3113228744f589f9105e20ac0908bb504b227d220bc11128b109660bd816d075e237c34c81d70a122bec60090690ebe1d9c28c866d0ce21d441be827704ea035c37186c10d8601640d6824b0ba21a3420b864104b21bcc63586b318dd2ed634c83af0b7527d64f589f913930ebc7f390929133226430248c9876a2beca0a85ba913b145c0cb89db06c6387244cc63f01c627ac50e90b10c762bec3b08765208e1f4c16789cd1043189440fc65529261ab231fc0e30aa205cc40f83e1209a1ecc3da8709218244fc0de8b7f1da241343d98fbd251216d41f181730aa21ed486081bd0e1244fc44c889d208e1ec43c681210cda445488181f30d56513c2ae81d5018a00ec30d86230c3a2ddc06b84a10dc613e427e86c316f22dd431f84d687c30f8460b8b7c903f0f1c61e481d8cd61f4c3fdd0870ca90f862a881731d51038e1e480e31db20f843fd8bb50a9a161c3de87691eba15342c387bd0ed24214464817b02da15342c387b70fa61ecc82387b10f1a207440f882101ea04444fa84dd0c864ba4259855b08ba116c209841528d61aa2410c3c91cc618ec1088821282e46347e3954313e213bc98e82cf139123262a685870f66411c7de8709079207bc28f911503e6073c1f188c90d552ed61e480e31db228744fc8b5586b60b4c37cc3b1210a1be41cd4b4faaee424a3fdca11142627cc2a68e710b0d0f8676c80e307c215342c387bd0ed21ecc27487fb1d363d723fdc54d0b0e1ecc7de87092126147c74e89fa87c33b640718133943a27e43fd8e5481c70f8476c8bb701c604ca465c1a116a9038e5a7904d0f661c2489f83c91da219aca0b918d204a2ed407185692152439a071c4ef119641343d98fbd25120f8c3db87d30e121ec43c680e31786190c26b86570aba115c30d91d703d92d3e82687b31f7a4a241f190470e1205cc1e49115220607cc35581cf1193031430d91ab04221c2e0a084a08267305c0b983c9026607bc0e790a9235504ce1e48bc906be505c383870b0e1a1e343cc87d3246a4a2433583e3231a094c8128bb31192159c2b490e723aa084409981110282192430384a0919323240718bc10c861364207931d0cae12b458e861b08ae2d3a071c11109f211840718fc6976f0f2486381731fca41343d887b30f1a1c2489f81ef039e157410880f502224ba45db4fe597fa2eec1d88c349db30f2461ed0fb154b04fc7d147038bc60d7a1f0c1730a2e11bc2bd805708de05cc2a883c9282e145c1f0904d1da213a43d987b70cd61f9c38487d3227e3a74465939d0d2217a483e94aa87c3305c0b983c91792188c1b68e63042218ec0e7907103de19ac38687d3210e3b621b6c0f5022247b45e0405788de0f24a0b936103c61a8c87d8fa32162273c0cb83e10266043409c8109028211b428a8c19187a00ac9b286072a820db412280568c0b1c0c55286051fca270c4da90f38a9a2faa7f2c8ed103342cc4f546058e062a9430289c5138615342c393330f7a1edc4d987690fa6206484289b69033206c40c83c5276238a431d85e30a0e191430989bf20de05d41d289b08c0b3f9447686049ebb42144fd460583a2142450e882f105627e41d9869921e205b40bd8fe724c24f4c8428f5d0ebe02a4081875122fe00341be86050da543c61d981d11fce07ba7f2cfe521df15346aecd5d0b0d2a966738aa502e61544822904d0f621ecc3da878d0e123ef482390c12512)))) (q (q (ReplayFast.packedGroup 6 0x408c0e4431984b20f2407886b706be0d6c9a5932b0a2e3ab417882f304c2097c34881c92496401c67892bf0b8612e426090490942152c18c8411132e2fd45fe84f307ca32ba208c0f50a2e4ccc4b0854f0dd2260c7d28bec8683327464f865119410c664ac8b7116c62d9c279846a84b3164412c8b7d168e05f45a742598b220e9c208825906821acc18c89c902ca1f2428c431996a6230c18c451995f61d943758761208e1d7c3a883b503ae1a644e4839b0d560df40b293250c9a303c80f434195f61d7c3a883b50a12326464b854b081a3d4c1b18b53139241a41cd8519068116460f183c721623ab42c885df1ace0a6c1d545b585961ce43b24591a8f6152c26094f91659142e4a389592652258a208cbc916e22e840eb83af0b69092e4b88959239a258a030c22301c6018410c824b21ca071c0b28741169e2b6a125c061049609d64b193bd1599092e1258997277a2c12125c21915f61d840e381cb02ca09ac8a8888080c3033403041ad8ade152a066c3c906b60d7c872803d20461f2201ec03d06bd0186425806112c62df45d081d7210a0ec4066875f0ec22c543a8870904e9018644e884b04b24cac0d683af18020f4c06580c7019e1d7c3b087630eca1d9c3b487510e12411c375909302ca05b40e493ad00e2092c483890512122ff45fa854f09e6018409680f501fe300c230877f099617a42f685eb083e1a4483a866b0bfa464c345869b05ba142a125c3af20d2226433582e2835b227442582590a2e231c4618bc9076a2bec3b087630eca1d9c3b48709208e1dec3e98c5d130e2eec0d6866b11021ab4354816502da05ec30d861f0c3a157c34986950392071c9d693eb0d6e01c4a4e82051766031406384a128ba153c27980610a0615948c985eb0efd06b658e8239179231745dd88c3118e23149958691204a4b542f485f3176642dc2a784f30d6e1c6432c865b1782190431e861b0c3e11842c891f125860a6c30c4061835a092c07c8073082201822c8c6910bd206bc289865d216a152c2c8840d0e3a1b5421c905900e207240e58165063a08140f992b51b8122764258259265624d45e483b5210a27240eb875f0eca059406687350dd61f4c25789070c764cac9d6823917ea0b342798c030cb21914323889c926b096449a83af07a641a43af87610cd61d4438490470d22099c44c49358c7623141da8afb0ebe1d843b287350e12411c37587d3130e2c7411c82cd1782191432390750d2240942f48c5b17650b3607f84e1059a04b432c824900e24e6a12cc99712e2204c4078699076227242dd8258913b41d4843484ba656078c35183c721623ab49a695330c76451c4258963174222744308063296d227607a811301762e6c00584e10f9e0e943128b1490c30f1c35181e32a6642c499581c925b609b434785dd0bee0b4499e85a3074a184c005484b878e3ab407a90b10c760ed457d875f0e6a0b2c1379531001520b60b292508e8b1c243a98275a08e2bfa111c0e3044615342c387bd0ed209d4729874507a628ec9998c2a8e8b15342c387bd0ed21d1499587b3208e3ef438483d307ae0eb451d835b05d24d2c19d8301024206bc04e81c9231a0dbc0b2818b00561d3428f911503e6029c370944f0d5600ec31180d68e8b15342c387bd0ed2512c1e946698a9a161c3de8769210a0f4c57d8c0703662dfa2fcc16528e909d67778275041a0f141af809d0b0307240b2903b0a4719ac01e420d8a9a161c3de876915f64f0c10642758a461a3c2a685870f663ef4291866b0a3a40ec0b290e51dde1edc3e987bd0ed202745839201275a1a8c57d827507a60eb41dc92b1158a09b427784310652054c68d4523a1ca3bbc2a685870f6e1f4c3de87690d224cf41edc5e915f609d41e985f5075a0ee4553885f10ba18ec907865909ba2b2213acafb07a60eb41dc8aa7227a2b12111c0e304ea088a18cc17d062d088e1ed8509063216040e883b927a64f541e99339034a06a43af876102021c24823912503de2dc45a9817b0bfe088a18cc31901222af456d8b05076219d483443199ca619a456643178cea0ed41b183cf26b21d7c3b086230c3e18743a487451f7a0c5c18c85210cf6148c16c8041221e093490d43db90623bbc28b8abd10ee21ec5828e6d02fa19d42a7888115e21d8457d83d3159a0eb49d8902506b60d7c2fc85e30cca4acc344427581c620b4418827484471d440e885090d32318c8bf822307b647e23a0c1d11fd207ba13ac3010242394c43a887915b62c1484281d70762085434c90690ebe1d849f585bb0ea21c241cd837d212609d40b6817b01ae1b8c3a0951106760962416c82d106307447f48ffb03dd20b677790e5159a2bec3b090470e122c141678aab289e027459791148d970edc0d593d48cd32c1456d91cd157909e61699138841b2b345578acf036705f494540e381c606cc10682790cd215342c387b1023a20b4594854d0b0e1ef43b487b3208e1c2440d89c5210a4ccc4c389b7136626c41e282e70d960e9499181cf222e0cba416c8ed121d19a648e93bd138509e613c854d0b0e1ec43de811d0ed219a45948afb136919a64898f9d121d09e640c89c2841b06cc071821b041a19a419d83c92ada46ac827820f0c76073c07a835f049215342c387bd0ed21ecc82387090f6215f41eb912506de1d2c39f908503e2) (ReplayFast.packedGroup 6 0x1f763ee8a1a917f06e402b816f02aa41844f4416fa65605bc81688bf22091f7681689f68df700f46028bd71789015e0dc8eef216218ec4ef80570df645d407a81110fba285450d84d32a011bee02b89df1dde06e44f4904d0f7a1da483086fa80af3bbc4ef857b03722db46028a1902e2015c4648b9c93bf42c431d8eef03724d844ef89ed173e39e450d49ed93da27a64f484e9164927b682687b70fa621fe311887e93bf4d841e38eef180a28645ce862306ce436c1da876113962cdc1b783a5053e3db24eecd071b6214b24e3cfdf255906f61b392808313394c4e3846f162a143c00b83fd037a225c0c480f113ba0f24a0b86b70a96277c33f8b1d241e2bfa4efc5790a5a4aac7f58fa693bb2c34335867f163a27744f689df1c42278a4eec9f1075e14e483489dc963b15e41fe80170a1e341c1f88b292862168c9e591a0961b15e4851852d02ca2d3c4f889de8313005c287955b0d0e05942968b4f13e2277c0c481e1163927c64f888ef8aa62faa44bc9f9143a0ec45a78895aaae41a20dec46f162a15e400b8b0d112a41343d987bd0e121da40de81cf03be07bc9558fdf02e241848ef9085167906f607885790a1e43d42bb845708c62c9c82687b521821ecc82387090f621e342aa88970cd606f40b89061169241b459e41bd8e12424c0de888116fd225e2aa8579214614b40b29093037a2dd48318b78912b11bc58a8017161a15e444b81df25563f7c8ef83a711de225447883671c3523be0b294cb11e2550c477489788de2c5400b8b0d01e215e428790f50aee118c44b8b2787921adc3818648912f11bc58a85790a1e005c58680f121ea2c9c683853119c62d8c44ac171168e2d4c44a889706aa2dc25b1d4e1074e384470b88f1067e386a593c46f162a15e42878017161a03c42bb846307fa0594a1888f1164e19fc29585a311de2ca627e9498964f14b44774b0d8a1e556c34381650a5a2c340e781e1031248fc59341898792505c213825103112c360b28b1d164e155482687b30f6a1c2482390c1212607bc0de8b7f0abe513c1678b0c964f059447788f0963b0f2421382110222338a478cb4f16f923be7548557176623c45fa88ef06a92c5601e802d11fe23ec5518ac5178a42141d883550ebe05543a883c9218e0e6a57fcce3084d0d5601e836703460d524fdcfe10c65271e0f1846f007a0f1c85889d1138e2b1428789fa958b00b450c49c7878e274416789c6954700b4602484b9102212a4fdc57926dd27d62f0854a93a3044487d49c7878e078c3519533139e42c431d846f007a27440168c05138e2e74312881d95f60ed41b38765103a4d624e8d0b10d46078c28785790aee183c913864900160d242ee83ab139b0c7c34849c7805a2cda4d8c4df164d21864308330930f033c9f54983a41208640e34871874a21c24b0c2911aa5254e2b1856b0949252e2b78210926b0da492b490782225542042c085039522763b09082913317a45db48738cba128425183f3238d21c611c932110c33f64197442ba0e210ac91a469f82fa1a7a425c76115f51dfe1d78b428e8341546b1469f8cea2202349c6b31f211a2e11c86698e2a09d6384875304e9197631793008c7b13ac067932c8c0b1534a4d45fd89b221c22fcc709208e261a2e1c75106ed1646277941e8b03053409d92928a33044494f90aa8a170984213c3c906bd10466fe8e870a363a421b7c3a500150d261e381e307450cf67d492ff22cd0c5e24284930aed088e00d9206841b276c1b189ea81c70f9c8c940618b3a181201ec0610446038c18b8219007a0cf428b820d038e25bc0af834906b50cf610c8517041a0cf44b783c528fd0d261d68b42807b15342c387bd0ed21ecc384834906de2d0c1d6944b06b6071c192803c86df21cc842893a869315342c387bd0ed243941a390f309ea43942a685870f6e1f4c3de86ef16860eb4553863b0cb217a4348866b0d0a1a0481d8165039a01c409693bd10be217490780ff15910d1e57d88ed12710c5e030822301c60c5c1a3833d09ea15342c387b70fa61ef43778bb10cd10cf62a685870f7a1da4842833c868f15342c387b70fa61ef437783c721623ab431d80f5082215342c387bd0ed22bec1a383c706be097c2c0434792a206cc4b2433d92a606cc4b9431781c6088c030854d0b0e1ef43b483170a162d0c1d694bb067a0c0499581af019a0dbc3a6876f210a13d42a685870f66411c3848b7f113631741a386b70d261a8434f8c7d0d510d1e44d854d0b0e1edc3e987b3208e3ef43d8878d0c76195c32c861f0bd21a4433586850d0240ec28e86a9241e05ec1f584270ab612b45bc433d8a9a161c3da8509067615f4a5d8b43067a0d241a38345075a1e042068e3b0a961454289856f05fe3d2c633450b95f60f4c066846b8762257218bc54d0b0e1edc3e987bd0dde1da43d99047078e42c4756863b01ea0c5c208c4f50727196409683198bd201c434885f903910c5e9b090b10c762bec4b28821103e252c30d8259874a42c400586130bbe0bbc1e386a326c2078c7a595331d5a4cac12c886123e2152c1c9834084eb411c720425983c61a8c8588ead1e963fac051886080c3088c071851700c2096410c827512de072c0e3815f04be0d7213ac2590a1609d49de8abd160a05f443a831684b309641e4835b06be0c64130825f0d22)) (q (ReplayFast.packedGroup 6 0x13568588b7b01ea143c26a857e8c43258c4ec8ba08aff42c431d86a303c60f1ca998b7b01ea143c4b6932b0a9610342608feb0bc2060c5ca928313122fdc27086cf0bd20db49d680a322310dbe01e8057015a0dbc287805716f642c407a863b0afe152c2608a910bc905be268816f24fd179627485890f621ecc3c687090f0a411c93f8673132115fe02b8b7b01ea42c428784d58a961034260857f09da276426a8c028aff143c2a584c101ea265c4c788392a010dbe1b780ac8ab3143c2ae84570bb215da1b7c50f03c62dec1e386a3216203d4a99863b0ab24cac2a5840d098217847f58fcb03062e645fb8bfd09c212cc3c787950bf21da459883d706de0d8c5b3456186ce52ea2acd0b10c760f1c0f186a32a662dec07a850f2656152c20684c10bc23fac0c189890a83261412cc4dd24a616220c1c579294902b6056880b0306413c1e191750436505c07a89cf04b230145488aa284b345d421390b122b20bcc17885e326560f0ca0b9361101627640dc826104be197434881c9200e33c495f88ac83072e7c5ce816b93b200b2056c80b015a06e406789d9180a2bd45bd40ad8a82078c237802d158a2a8c47e8b7b078e42c40568bff097e130425c86450c8e152c1da8563192e060c86740ada16218ec5bd80f5101623ec47f84e10f9e186c30f861d0c4a2cdc12c8b6d06c60f5c3af87610eca1e3438486eb096212cc095855d0ab602b42098415019607bc35a816b0cde464a2a0c1af12d912be38484238ad2073ca0c436d8a1e40942c543538ece42544bd4189875e0d4a0bcd34b2656456a0b7d1eb0b1104ce27485890f661c243c290470ce5034e4e5956080af062402b816f01a605e404883c902660db421184e90b121ecc3de87090f0a411c3b486731eb9108e82687bd0ed21ecc82387850e121554257908511950db61b689d713e6284c5a783b1213e41a41868b3486db41343de8769210a06845a641338a7a04cc1b68bc908462dc21b6cbd70c462d4c1b483d706da1d841088709039e433229eca1116ce2eec211c171169d05e60b7818900ae034c1d3803d084605e429e84e90de6084c7448151039514f629e8bbd172e14e45b4453d874e14f445588a913ca2ddc10983b10d3222142d786b30b122754747453d824214f429c81da8a7b394c4f941799ca605e2211c4230a7a41342aa87b30ab21c243c29047095d14f629e8bc917422dc40b889c88a7b15041b3853d0df62d4a257cfa11161108e1fb8423168238645bb4423a09a1ed486082e5191e2d32069c50f0d0e034c1e4932b282e152c213835b0d22179403682eb204a17dc85b8423241e1ada069c57f007a034c25786f30ac115fe10991428ac30c04090856103b6394c50941db8762075c0ed86990ded158645d89f3117a4412257ce5313f228744f58bb51421034e34380d308f612bc2acd04d0f7a1da473c908516fd12be82687b3208e1e143848555116111ee82687bd0ed241848428b7681a70fdc0698bc91742075c1b38b6b059e12ba069c6870a820d9c069811108f5034e34380d310420eb43b083d08a832f5c5be447b86ce11ec29ed23b21fe435a23dc8c915f605943b090a30e121e148238565041a46c49bd40d38d0e15845e4890512122e8460181d7075e0d9c2bf845909a60f443af87610f1a1c243c2926121260324069816502ce428c299856707c61adc23d863b0c42431429e85370a82104c34d85588ac31a1c311881f16fa2e6c0eb84d30ac24b54812936509fe32ca40fc367103d20863848785208e083491d84d31781207e96a902526ca13fc7af8f63075e18fa1fbcb9517762ff447c88f706a905be02b818902de3b641fb46f389d216243d987bd0e121e1482387690de619ce84c866b041b188c41086aa82f3276c50e820d13d620bc4158a110c460ed446490db0b764d640b581790ebe1d842af86950d2e19cc18687490e1207c41a780c91af91dae82687bd0ed241840d08b4087ef0fdc16783c70756177c9608fa725cd0fde16783f68df705c446443f7a1620f1c77783ab0016177c96092270c260a147d380110ed60bec2998597267e46c4203416fa1624d84343933d02de1bec1fb863b059e1a442f484e9224e207a1fbc6a303c60f1ca9990b11dde279441483b529360f4c2a98767141242542c484dd141a04448d8920f0aca0fda37dd0b10c764d8434386fa916313a431192d710431fcc88a87eb87c61faa37dc6fb209a1edc3e986910bd20b3c40fc4e91dda4d4425746fba04a0b3c37d9061172d1bee82687b70fa641845c68b1109de4c72267d2af0b1105be3438eef078e42c431d93610d46078c0b79533099e1bec4f5862315f61d843b287dda08e1f4c40f44cfa67a2e8457d875f0f1a242c31d902525aa2fd490784cf18051bee77783c7216218ec9b086a303c605bca99933d0c76409496a869126ca17a437d88b11f662e4490784e525ca2e6a37dc3670c460ed47af416f94222e545fe836715f60ed43b08765208e1f4c7a98821074a2cc202bc189007a06e402b816f0df622fc04883c90fba41343d987b7208e1f4c4ef8903178d22fe0aa8e530fba323c0de918916a11bee5b68c05178a48ec34c87f920261c3c0aa90f9012228620b7c03d00ae06e437d816f117e0f243ee904d0f661ef43db90470ed21f4c5fc89df8c4613a435592d90cad) (q (ReplayFast.packedGroup 6 0x155482687b10f661e343848785208e108c458876b0af214c429690f50ab205940de9064802f085c2a080170a7a28745e4910116e114f61d386210a7a19ac2c6453d8d320ecc33785bb0a7919be44b8c7b0a6118865a98c6513f1005e2a08017143a18845b840178a82085c23d93b1078a1ad433f8683282e005c9b3866f0c461b0a00bc1d1002e483c9e9952f033e285a35ad3b10c760f142f2866f0c461ad43fd46c387723a5a35acd5b0fb119be5b38a110c430ee4a6745e58af215fe956835a8a83085c55e89c306d215041d38e748a832af44e1836902e22c142a0866b110255822a0c4cf159a4ec41e28abd13860da40b88b0510f621dc35283d70ec21c248238423222a1aac3118af70e061352267cabd138605c458284cf0cd6212a267cabd138605c40d184cf11922bda267c9c3157a14b457885570fa90f3616e92d30799083627485890f661c243c2904704190f3616e8057079a23b41fb84cf138a3edc56e44cf8d0e12bc4db902d137a14b4aad89bb02ca44dc2c144afa09a1edc3e987bd0ed21a1c34885e925aa40942f9908510ca218c56983d3216e13bc69743f7a1ca1a1c99e8691204a0fdc4da88ef13750fde82687b70fa61ef43b483da879b0b741fb92d303a20f342578a1d1792067c1d993d4895f0f3423ecbef13f2225c34c83b30b7628421e6c687079a11ee5f7881887ef0b749698057160a0b74343835307ee2b6c34c83b1169e16ec0b2846d8a622bda1fbc687079b1a441aac3c504c238a21a9c0571386085c582887510f22b341aa836715b62c14343850f0d2239d41d28aab01a618941eb8af71cfe1d842bc84af1c090c368a581f90e1214ec75042dd807a0c3402b8353005a0b7401683cd07ee2c0c274858908d71ecc3848ffb22950fde0c4802d07c313a42c487b30f6e411c3e990990cd61a442f493b10c763bb21e6c8ed005a2c0c55d89c109d2188c2aa904d02e24b5ca0987b286a700f402b830d160220c45b682171432065c599430d807a015c1868353005a0b7647682dd16050d4e01e830d00ae2c045e28353143243c40b2898286a70ecc0cf94bc861b00f402b90e503110b768168ad883b72c0c6028aa3173e13a4a438f9c831306246d183d30ece42540ed8acb11da2e720edd0b312f62c020c4c02d160242cc5ce4155805a2b145808b9d06ce405a066d4f91f4d02b61d8906880af02b40aa8057007a03340ed818905ba40c496980f10a1e152c206932b061a13d492f87bd0f6e1bbc3e98bb0861b2dfc44d8b4309ea497c4ec83ad0f621ecc3db8b770d6e1e3482387d307fa18ec32c85e90d2219ac33f86a9241e156c4d88b7885bb4b4c078932b079a0c341e4835b0d6e0b4c213825105ba1be44c5835321090c360eb846b12ca254483483d3169e1a6418688da879b4cac4ae897307920d6c35b863b084e094416e896b0497188c27484ce83b7062496981af1732092c29c895b205a076a125c3b515f6526c3b38553212a25a42c4936b0d8506261258189069f0d3c92f87bd0ed2279c842925f0f7a1da43da90c10ef62dfc4ec83d708f60da459e86872ab614b4348816511322dd21a7c46b12261554a4d4189849605fe5cc817f191e14e40c48687122106260bf8c8f161a1bcc48c417fa0c22452066c057019a05fc0c492d301e2143c2a5932b069e075c1e683c906b61adc169842700da0b7437c8bfd0762261a16ec50f0a961784a0b92d305b90f365d0862111e22e541d88894869f4b4c078850f0a964cac5be88c517920f241ad86b70bc2109c4ec806d17760b761fe857905ba19242d184c10cfe3f1c0c6826285bb33743074189849627ac478818902e22d1a0c4c621172a5574478417f819a143c02b817f0a964b4c1d3818917922dc41d782d506c652b43af87610e921d44384834f21aa0ddc88a82b7056a05949d68f5b1fd6375a0c4d2d303120ebc34c89d9139241a480981650cd614c45b34189a5a603c41d3850f0a962d4c4ec8afb076a0d8c5dd87610e123d4c35981890cd61a3c9ac93811eb506262bc850f0a5a108c5d990f5017a13cc5e0953911e505fe066817f179228740eb83af06ce068c1e6875f0ec21d8c3a48709218244b40c490dd17fa2dc47058bf482ff0cec01e89d902fe0ebc83483d30cd61d84384909302ca14c41fb8a1082ff276446388c3177627e41b383d7033a1d8475e8bb2819b015c4b8899702fe258c1e4824b019a0e9c4ac83b1169e31d4834424b8a1e152c1e4821b2ada083c69684c107c105fe02b89970676015c409880f12e20d5412592d312390556056803d00ae202c0aa802d019e53343d9870924c207c423e8bc682ab00f45e28c0502fe05541e48b5482ff00f402b880b03ae0ebc0bf8a1908da0d9c62c417f807a015c40581af075e00f46028699202641a460083d301961d7c3b087510e12411c1cd90930d560b740bf861f0d9911b601e8ac5007a301401e88fb11fe0d521b7c06b098208da056c03d00ae0dbc23680ac89ab143c1fe85791f92549a236c50f16f642c407a863b09aa11b42a0904f0a96086c2608feb0bca37fc0b293ac8a8313a42c487b30f7a1c243c290470dde19cc7d2896488db1354858863b0d46078c1e3953316f603d4287896d21a64cac2a5840d09823fac2f0818308da150492f84f50f7a1edc37787d3203e19640e185272765) (ReplayFast.packedGroup 6 0x62677c8dd505863d220bfcd2d023105ae683832b0a59058e30784ba82ab061c0b14133896e152a033cf5b1e3a0af46eb4057a002135201ec0a1211d007e8fa8fac802f007c02b8017007a05540bf88ed043205ac0338abf12922d0ca5d83ad06d227140e3918d033a28ea033c50f01e208640998189038e072c2a581870ffa06741d38b4309ea0eb474486b7132a12d4033418983120e9c92f81bd0f6619ac82383e120da26da0c4d3b10c760f1492f84f529761ec43d987b70f1a411c3e994170cb217a4348866b0cfe1a0c354855b03120da440d920f175e26fa0c4c85b175e483c55c41338a1e04cc4a08189038e072c0b287fd033a2d3c49d4189926e243c4418e190cd624ec1e285e482ff055401e8057002e06249de817e833b0634995934b078a4ec480081c482ff00f402b8017003e05540c4817f0a1e086440a8811033a071c0e58165030e06343fe90f1005625c40f383c5276207161ad870305e614f20cecbef12390626078817f0a1e086455e894710ee2c1443d89d915ee15e40c489c3038e072c23681c5030e1ff488d418993b22bdc43a887906d205c41eb819d0ec22bc495b888082ff202c9de8b0082ab007c02b8017007a0554476817e81a7034c405417f82fe4b4c0b5c16b160505fe0bf89491686439451d417f82d643940bf84af0efa2d0a0bfd0e5095e243a0b5c16b101505560aa801f00ae005c10c803d02fe4b4c0e390e502ca43c45e2417f82aa00f400b801f277a202c4cb90e508f9055600f801700ae00f45808947160a439456d89d915ee092caad401f807a015c00b801f02aa06240bf88ed003e015c00b803d02aa06240bf90b3277a258a0bfc17f01e2076c42f8acf10ba24e45a1925f09ea04cc1d687b10f661edc56386b70f1a411c3e983fd0c7619642f486910cd619fc354920f0ab62ebc56441db82fe2e64078817f129224dc0998539128224ec0ed87bd0ed20d1a0edc5791006201428785890b06137449f894326fe0fe4a5c417f8432251c55e8acd160a0d8c4ec80f107ae2bdc3af87610eca1e3438490470dd61f4c1da817f0cd61ab43478e771cfa1acc3258e8082ff15e44a3850f084643d4a9c87e915f905560c4815503a22e3c23d815582aa05fc0ed89b5155e0da4a5d41db8ac235344d9417f921e24e449a893682ab133c56640d399b600b200fc057002e086401e801f2286062200fc01f11da11ea00fc057002e00f400f835307ee05fc1a7401f9016076c4ec8154802f015c16e83cd002e034c476801f26564d2c036820d15ba421451d876129361c242a99093101a2bca106d34b265601b404e81c902ca08343359023110222741ad420d813a07240c6818702ca4d2c995806d204a1a44106831323ea0db41d686b329364a842a984f915d50db6130835e86271a442f490250a1e0db467183ad06ba0b4c61a8ad70c7e2b4c8938540803f007c43e8acf15f60ed43b3949b212a154c2c48af309d21b2457c401f8b1a007c1d383cb28963d4ca25836315822d3c189906884470634835401f813a0f6c33586530446007c1d683d30ab21d8200fc6830cfe2a9c34786450c8e1e4c00f83988ca702742c685fb25224dfc1cc83ad0ca63f0c22984cd0b121ecc3de87090f0a411c3b48673295a2b1a329c09d04da0b3c93781c8873303c495883988c431a3c3c942238c420eb455383db013a1a3c11185e3073309b416783ab19ca1afc87642238a1e088c97386b31f964fec1cc43db8b1a03c410690250d2217cc1ed8653075a526c2a9886f15d619bc29846538ca64feca054653a7f6194a337c18d0cde143c2bc84f908c2419c87a810f07ba4002329d0250ca614c42998fc106a1194e0c3818d0ca619be5638aeb076a0d8c2c846538a1e15e427c846120ce3f4408783dd00550f6e287822307b62a9c1d6862187a6526c3b38553212a525457643db8d6619247e5859f05f6359c211870d0e121f4c3b083da8b1b21645578afb076a1d9ca4d90950aa6162455a84e90d922ada036c50f00d9034e00b805705ba0f34418846d01a641da236cb0515b61a641d88b4f20d216ec0b2866b08d9034e43d88770a1e034c036c54b078a4ec41ad835f0e060bcc036809d03920634800853d8a7a14a43ef453da5aa483c1b640d3959a2c1455e836315f61d943e98761076a027429e80d30cd61566597888081a740943488af10bd21acc2a08afd059e2c1455580d3027e054ca2b8af68a83190c9e7453da7f63d4a0d0c6530fb61f442ad90be802f015c16e83cd002e23b400b81a1138a54b455f41a183420e9c07881bd0cd619fc1f089b7205a4da429e89bc87c3413444187b31562411c83641bd81e2085c0de89b7205a26f4298824b82ca2d3a0dec50f0aaa41343d987090f0a411c21188b1037a15e4298852d20ce43d42bb81650902424c31f8e88837b2b5470c8ab6834303c40de83c5276218ec0d0866b0cfe1a0c1f094170496206c4de920f163a26fc4dd85830f621ecc3c6904727ae135a125c63b01e2413444187b10f66216c55b878d208e483c58e86a91572510455a41a18bca068412589bc8343155482687b30f7a1c243c290470ed222c40d08ab6837b03c40de866b0cfe150437989b5076a26f4a4d853d963a14f22a0d04d11061ef48918aae837b06f437989b5076a26f4a4d852d0a7b154c4dd41bd8a1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1766503904d0f6e1f4c81285d909de2f4a4c3c1d12296440c9f2816517ca556c5ed45d9a11642c20b4c43500ee051c2ec89ef13c2268c0b486870652280c4b89299137105a64d1902502d227f496e87b10f6e04743e98987228a26e24c3d0b10c764c722ecc55500ee051c2ec866b12e74e842c349718d460f1c0f1868f1e9609b42c082d08bb301dc1d48147204a15542c387b30f6e411c3e985d9210e18942e586ab0c762a9c1d69319219224422ecc5550b0e1edc3e990b10c761a442f485cb8c4a195221ac077231d05a681284ef13f901de1d285d9150629ac4d1843514fe29740d185550d32210441e85870f661ed43de90470ef64304377906d0d5619ac338866d204a29e403b84ef0c3a0b3c4938ced00f243840b4851b087603dc07c9478886b29742e58a270aaa1a1c812869114f217a42c182f909de1ed453d877b20ce0f8c21d843500f210342078927215e29f22ecc3a50bb2281c5d6904d03ae1ecc38481ef220605945f2955b17b644b44b4c2cf12fd176611c83a503aa17644b489e114060eec7cc896b84ea1eca4b4c1d7209a1ecc384827522060eec5c345d9874a07543439025059e518434885e903ae08e44b287b30f6e09d42ec87d31a5d2596826948a83ab0a2445b89ef11662dcc2aa904d03461ecc3da87091f7a411c3bd90c112ca2ea4768910302e64a24335855f03a607540dd81f3006a40943558ba308f233b4774496596e6068c2aa8687204a1a445d185e909de1fac03c82cf12cd1fae21d87eb037525864cd83a51341257600b8aa092b713c42758bca92b3357451148f7a8a2137470f4733a98e29b2386c8f714550a5606a81d127ca1c1c386811d0e6649e414a91988bf3497c2fc87b292a3529c8264949831602640e449479a66436229ec1d10a79250e34c81d70eb925068e8916e927724ec4ce8363133d24ee1b383691491216628b801702e6216249cc1dd14d524de54d801717c124d65748017146524a62fe91cb2449249603c855722220f5a362c36703460ebc362491f89a61a640eb8aee91a715448818173197114e600b8538908f234c00b8846923b2b9400b8a2e9233005c512491592ce005c4924913927a005c48f491195be005c514490f92ea005c494490b837e1282484c3c1296924166258eaa92074e9c06148ff81ce442247ec1d115a1108e2118a068d6b2b4435a893c8fdb4ec48ba863b0fd923e600b8a4311f228ba47dc3b711f306ac47748f782d628a2479c01714562f5c51248f1863a0d6a477c62507a64e4c9ea48ed877216ec2af93d491b70f8c3f9c785208e1fca465c68f04d92326124835e918f32fc68b8d02918b0af41618cfc917f22fc6a181291bd5230e219930d05b922fe09381231b4922f645e8d7f024e34ea45ec1230252373245dc4e912ed22a60cf855523150aee7b48f7f05763caa40cc819115122c67738dc1057a3aea456cdcb0516370244dc89b19810d2601a83489133226442948aba6c641d2454cf7b1a3610c47b9489d97d21e5244dcd05051633da44cc01711c5225e00b8bde912b00046298c2291133b8c6ce828b1e59221676e8f270516365a43ed5871aa521964328ce890f746549004879891e3dda43bc4250a0921d609f8e8c90e3054c746486f82923a32432cd53024636ca431c5691111203e02e880e90bf33a46a981291d1121762b38ff290b7159c8ed48598f3a274a425c56923fd20c62449014905f140c9b685049057341468f828f198120a69e38c8c90433c1c79582b71efd207e1888f80903701a47d5481990363dd42198d1890272064409481b885a10bc68e428d851a3e0a40cc8191b8a0acc6e54819857e0ae477b4815902a3b0c1828e0c902b0c0c1878e169027376478182b51e4d037606e8f7c851b3b8c1468f2c90233df477082911b350376795828d1dc103660cf90368007036400180dc901f00bc03e480d9952326c28d8c38841b3db41068e8c880f109420348058242045a401c6130fd11fee3fd927325dd1fee01c900e8fd30a7491b4771a5a24af21f5c03b0ee20faa3edc34522f91f662a88cee8fab12e47e547cf8f9e29ac1dd8a5c8f9f0ec41da8a5a8f2b48645f884e517ed1df63be80fb020e25e23bec93d01fe2b8a3b5c0fb020e24b23a4c19f1c9d1c0e30680c10f820a1a37dccdd0aed1be63618be68def2b843118ae88de703047fc46cd9542188c54946c38c462f6235fc5970b3e18ca25dc0790aae1dec86084ba8d6b005c6408ae0819f005c49e80cf15c11a760c994cb26f919ce01f8e8c8cdf362c769828b1e39194e74689611c65068620781a08c7f13e4230940721e9183e0af92be8bcb18943138bda8b1b3b9c6d0828b1e61158606f915a8ab35394107453d9fba466229cc9d91749133e31181b886db3f241b644bba36e33b2257c551266511f6a7092ac88f70bcc8ac446d818a46ca211c62313fd0fe61738870858f0b1c38a43f7830a0ba494341d983b204b21f6ce650e490f86169837684ef1a7413b837c87b712e427a8e88879b278c1f289e4873f4eb467142cd8c860b321ccd48f07a50db6931839e86a74cac950434f8d0a4b521a4c5ab07d90d1e0a1928286270c1472d42e18d460d2216ec033233d092e23c82e0841b04e46a541db806a49b2059c04f016507160a190e8811b502c04641bd878a54820cec4f3288d) (ReplayFast.packedGroup 6 0x764540800d15ce06845c441d980ee07641108227044a23a445a83a5028e20fc31285f9100e027413685e90bf64324467422180ee003411083dd114e210c4368de903a20f0491788e084430b6c168807704421a441959208844301dc04e8221064e0722110c2db075209d41c28383075a01dc0a3800d0d6617ec351934d0d1e4cf419a91f102ca062c18d83290816186c16284cd044250fa205c31b0c32528c2338be90bca0b12194cac3061a297218dca83061a24d2162c5890f621ecc08e8709208e1aac2af911522f6289a13ac077013a0b6c1d486a304ea1a441958329240254d213ac2db07522a9c03b868f267a47c43098275064e0c6c11f92011e6909d616d83a9154e1a3c99e91f10c2601dc1a7920f24ce41dc2fd943f0bd2051c0a982610292306c13a8c45068a2e2c1628b8085b7076400683a516e62b441678159122907661b9800d0796076213aceb51e1e0a446b841d983b20dcc03b800d035e0c041d48219051208e48a18c491cee38d41b8874d0e3e151411994251aaa3a4c2058e9683b30dcc16783a8801b01dc00680c3a3be0c7c1e488f104c5003600680771ca6030ca988baa818701dc0068e53177e038c99581d90d220cac18f81c9038e4eb4900928700e2518401581e104ea0f1c10283a914d62eb448a853901c2119414d80c284eb038c7e386b501ea0b846fa891483b301dc0068e53177e0d3c07192d3265617a42f985fb216e51840ec83c7075229ac5d688b711662ea448a8ba30b12153429c87190f661ed43db90c9174e1c243bd87d30c36187c30e84610cb218ec320868f049a059418e81850f1646740f790b5018e032c33681d323e2464c30c805904fe00aa126c1c9038e01c4102947108710766071834f265617cc85b85e925a61adc34781d9063a42d48f8920f0c260b845d48279174d076613581c881c708ac11482e1116900360068b89077601dc5df8373075208e499588e3220a25f454081d717ce1a64969868b01c60764348866b06560c7c4ec906d1862071c900928717b21fbc0628205040600ac3a884651205076603b8be70bf652fc2fd8bd111c60d3c2f990b70bd2075c34c89d904ea1c645ec87d117be196c32c84610c3618ec34781d902ca0c7484990b50e0e47c43a893a70c31076613a87790a9e075c0e4833500e20b4c21d875b0a3630d2071cbbf069e4cac0718691065609d40e493ad24021ba403894bf03b1038e2f485f30bf642dca5f86b704ea18ec3e88658801b01dc99592d30d1615f4284837307520a240d783010472394c1a78bbf0db20eb416d88eb11ce2e2c541897f03ae13d431e92f9265a2f6c3d887b30f7a031c06587510e121bbc13b81ef02ca05b40e481c7275a4804038820517a6102409680f901fe1ae40068be10e3a1d2c3698461271615141b8875d1d623b5434d824d01c50b6e1b983a90a9a01dc28385fb28c24be43d9870905b6186c14d826b03920594195831d212642d441f86b30d6247c417c94a314f51b6603b8bbf1ca64cac969868b0db223a4541897f03ae13d497c87b30f7a1c2437781ef02ca0724900807103b11b6603b834f1ca64cac969868b0a9a141c2f485f30bf6518497c87b30f6e1c243e986d9212609ac59746d9907e1c4235ac22924923f1a345cbe314fe23740eb910501a519a693c94b50f7e1c545f18165208e556c91d8bd88bb3497c2c2891709ba4344500427989ba190c8d741698aaa41343d9870905f20a5203bc16904f201dc5738a0522562f8c540915119c109e603b8169225609e42ec89ef140e280c1d28f99028e1ecc3488625208e55222ecd12b0aaa17641d281470d2219ac3348973150519a68268ed10f662f944e5802c8bb32ea4535924115a109e61b983a9047209e450389a313720efc13a87152a9509e62aa82790a0f161c3d99047077b4544836407782d201dc4e691de82133f1c0158109043634b214ad13f005905a62f482950be617ec0b483bc886b1a048e243bd95ce2f4450288e511c62f9c03b8a81077a0ea4a0193b117be191428343bd874a08e45d583bf0cd2484a1aacbad17460b1631290c8852b01dc1aa81690bf601dc1d48239052a27bc50389a3137225941df896a852b17ec2f48555052a29ac5d18ad10b0e13bc0cf918722421edc162910a852b155411c82790b0e1a643d887b3059e098408e8709052a075c13a913f21260eb4069816506b2556c16986d90d690a569098a2684f32a0ca1a893482d3142c03bc077171228145f38a8102d22b9c13c82950cd61a1c6708be2852b0e940a38625052a24245f14295874a051c1e082950f7e3ee45ec4279950206865f38bab075246e41de868a82d301dc5f38a81140a05a4335868706522f8c91a87990fea41b45d583a512e105a603b8be711ca238c8128bd102d20e94858933d028e18ec31286910bd217dc9078bdf09b206820b4c07704f22f8c8128bd115022e245028bab0752075c0d188d300f205a213cc077204a2f445f388e511c60d3c34885e90be609e41d281e321624cf40a384d50c76483c3128bdf0f2a068213cc07717ce2a048128bd1140a2e240d18bab07520eec11c82750dfe10d43f787f90ea21c3c1cd8279212510d691d8bd90a6205946768169859e25f203bc077028e10d40b48a07175a2a0c82687b30e123ef44c38ae90bb219ac343923517c9)) (q (ReplayFast.packedGroup 6 0x4a24338866d037619ac01a902516ae0b6c26b80750d1a0d0c2ae845b08ba056c8c9410982d242c431d8191002e0f1c0f189d3209a1ec43c687b3111e224c6a7917501ea04340888b5b245605bc26e92e905e20bcc5ac84b30aba0424206840f266e2d5c5ae83f503d905a600b819113a6005c5a5904d0f66411c3848b6120da424c91d81690cd605942988b58842b03d4108419183220d544b641d58272086a0c8c01703220dfc5d68215002e07521bfc68b03220dfc10a86b5209a1ecc38481d70d0e07bc0b2850c8d6b005c5c581a3209a1ed48608be51da205cc335902517a633b44b4437f83ae41343d990470f621d4410a800d0d3248f435580c50c361ad4169837f04de08e415846b58aaa030c0b2904d0f66411c836866b06651a9e854820a88e311c44a141918d16005c3538bad03ae064468a8be483db13f4594865d03d91a9e34580170d4e0f240c88ba9209a1ecc7de81730aaa147c1f18709222a411c00b8d1503e6073c35580c508f2082c108861b174a1c2c10d46a7a09a1ecc823855520da030c0b4866b02ca44ac99b85330672556c4a7468b802e1a2c4f089ef140e08541dd8355122e497c3a287b28d17005c00683c9084e0d5410d89172ada083c69684f504a2046425c8e888cfb281c21189ff204e1aaa1aac2cf042901de2c18076850b0f0c33e4215842a005c9b08373001a177c00590b101c6184c142802506561a1c7008970842b005c0a38215209a1ecc38480170d161a1c81286910bd20d540eb890112a207bcaae8bda8d171a2c3534191a3be0ba4213825107924d2c995912b0d0e042412e819106711a9e00b8be512a22ea2345d04d0f66411c384801702e644fc88a944f1759085600b89ef04e2075c34589e107760854503468ba3be0b4c50394510d3231fc3f7467d83c6003435342eb85d60d6a236c23f067107b67de870903da11b494444eb89d64b1231ec66b02ca0b4c19946198cd6059419c406da65601b2302c00d2585176600693448ab300349e84545a6564a8a2a0c00d0cf914fe00b893a8a1b00349c34465801a4bda22fc00d20dd10ee006850c866f003419b4333801a0cca19cc00d06710cc60068330865f003419743ab801a0eaa1d3c00d074d102e0069356800f00340034105801a4d8a07ec0fd02090f762b4909c8753003458c406da69601b21d2c00d10c10e1602291ac86f713cc38c433580ba4c3a195d33d28f90ca67da8582864f0354480862712810c7e0838928863b15342aa89aa863703fc9f942db8a1205cc94487a1085206ea03bd2bd00ed0b16165873b0965043e23084f927be043c0df42218ab2082a0eecb89002e299a0d0c289075105d65738017146105ae2b49056818744dc2c3407793fe17644fe400d80ee030c4ae800c818705d4006801700ee030c0b58a751462439447d8a6682eb030c0ba800d002e01dc0b5828914ea26b477782d082eb003400b8077018605ac144885314ea353c31290b114ce18ec40e416b94ea0e9452240c3818601dc0068017060228c40b5833b03ba0ecc34c8e4f267241a41e985bb27a60694080875f0ea214fc1bd827708be1d0ca88416b802e28c40ee86cb14cd030e0b5837300ee003400b89ad07520d3c00b92d3153a215442991051262030c53383af0d3241a41e9866b0ec21d8c3b290250d22411c3bd87d3151617a42f9923b0d56153c2798659216e2a4c30d863b0d6e150454c8461049a0c7485a91f10536528a0b5c37300ee00341d48017035e1a641d8816b14ce477c84282d30ebe1d441bd81cf23560b3c10d416b802e068c1b383d10ec2411c836866b204a2a2c49282cf126101de03b816b001a005c0ba83a921ca06845198a69076e0f4c3b387c3212a15342c48a9f09d2352454a41a1a1ca06841dc801729360f4c29d854d0f7623bc521855f1a9216ec51f41a1802e288c1da8afb29361d9c2a68553212a23e44bd870c82eb003400b807702d60e940ba8a3319f629da0bad2d3074a005c0ba81a121de29ca0d0c3a519f605d600b8a25076223cc6a48605123901de006801702d601dc5198175135d01de0068077075205ac8728373002e06842aa85870f7a1da458f89588343005c4cc896111f6267a03bc3a5001a005c0b58077146629dc3a489ae80ef0e9400b8077144a26840bac5551ab901de00b86991f6e26641d9807682d705ac72982d102d6030c00683a525a6005c3e78e53293615348e9416b801a08841d4936102ea05ac1684175802e26bc534855503460d9c1eb91130ece059484a8f99257a06820b5d0b10c760dcc00b817512c2267c1da8afb29361d942a685530fa626ac4d2931d02d609d67fe89a682eb005c2aa85870f7a1edc3b487d3163e28dc98e817509de298c8c18a5e8443003400b8289074a0b3c10d8275122a25842aa85870f7a1bbc11083c923be083c18f902501ea1cca110c5550b0e1ef43b4822084eb0034167821b04ea0f248ef956d2356083c18f90251fd606b213ac3a5002e09d464789230f9e2d0a13ac017121a1dfc4cf4221802e1f3c8398a5a83432a7caad8a9480ef005c2dd949b134e15342a989ab02d62692006c1a100ee00344c1832b063a1a44130835c83b3153498341a183b201dc0068ae717122a040e881a1074a051c1e0822112fa251c8bd4221813a0f040e8917b0e2a1c2459781ee8343) (q (ReplayFast.packedGroup 6 0x1c4016861b094607245ed8b5902ca4a2a0f7c08d0182497c3de86ef09ea01d40908b7b00ee005c07181d901ea33c480f41d9a1624cac006934d0bbe002c96082ef03b24aec907818b048607ae342833883b33f2c11b85dd00c61a4419281c8818301dc00b807501822ea496980f1011a2eb492f85390f621ecc3c68ebd116a22e499b822303b2066e08484211f89030603b8017175a023403a84f524be06cc3de87b716961bbc3e980c103d62e9c20c9165033615ac7d784cb18aa2e920f5c4f51c1e0c6413c40c1811a005c03b925f0f621e345d681b3169617e40a383a7024201d45d181d9177e08e41a781eb0aca15ac2b980c108c211a47f192cc83d7005c03a8077011a13d40d98b4b24be1ef4377819b0a9a1ecc7de85f9028e08e41d287b70fa61ed43bd8709116e22cc0f58165064a40ec3f3869107d217a472886590c3a18ec32081f303de132c3d180c703a610343638073087107ae00b807500ee023427a81b31696497c3de86ef03360d3c2fc814704722efc3da877b0f66411c7de87b10a9a142445c88b7116622d42be81c906724804038866b0d023f1c097812d233a1474907824d0196031c07c816d03d60f9c2f586c7206617fca24419b916a03d40cd812d030a458a0eccba318ee2e9a046c07500ee023413180171dde2dec858933701ea18ec260840d04b225e2046c07500ee005c131932b078e3bbc5bd86a301c642c40ec880b12fe06cc4aa800d269a177c00592c1011a09f40e4818b064a4aec2e8869083b3005c0ec807500ee098c9958eef16f6038c858880b12fe25d4a3080f50c763fac2c393330a961ec44aa85150a261e348d18979241e4aec253868503160ce213bc62f239223fa131c0171ca6259a0aad32b22ea055408a811300560634aa7419b917203d408a81130056062c80f4191831e1a1c6f48d491f820ce20b4c4e909ba235c3648bd481a713d445d40778322075c0cd827705e601dc0b2816880ef09dc0cd826303ae0dcc00b83a705e6336c03b80d31a0e4dac9528b5917060b5427a8f4329c2409203bc19b04ee005c2a6807716c247849b442f383ae005c4aa897f00ee034c4ee936b12ee14d44bc42778336098c0eb801728c216243d98709222e005ca3085890f621d440eb827719b60dcc1d385890f6a1dec3d9904700ea005c0e4807105e64cdc20683550cd641b45e98bdb0aa610dc1f1852e86ab14c41348b5885e716243d9870903ae07bc3da877b002e0764069817d16c22d5c9b485070a36458213bc01712aa257c4bf82d50b79066e03a81d725a60bcc0cd93ad00e9066e03a92d303ae0bcc00b946100ea4b4c0ec85850f66411c13181c900e20b8c335906d1716005ca3081d90b0a1ecc823906d12fe33cc5e988eb11ce1ef43778fbd0e121ec43a881d70336034c0f8816d02f6142428e83e7263e031c2be83bb04ee04b407f80f90d821f2c378862b0f06432434d947885c70724171833884c701d41b983c906b60d542c7826322ca4eb499f938284c701d41e4835b06e60d542c7854b01e21adc0eb801728c23fac2c48fa70f663f7c384911704c50d5603a81d725a60d5417993ac86ab01d40eb801728c216243d987bd0e12411c3779117039201c41e482eb26964cac00b82630cd61a14836897f025a03d407f8e63241e2f821a1c22b044a0cc2179c165033707bc0cd80d285b700ac1ef8c4683db044458b41919ca601d20b4d02b24bd056e060857680eb06442aa815b02d201d400b904d0f6a430491c895f171612bc0f68b86832301d400b891702b606440b4821b21a6005c4f089ef03ae01dc16a8cdb140627fc2bc83a708fa39aa0adc19101e205a403a821b0792475482791ab041e073c49780f5074e18ec00b821b122e0f6c0ad41ed8aaa41343da90c1247205c400b888313b219ac5c190670a5a0f8c0f68b8082d301d410d90d302d108567d382fc83db13c425d41098a1e3dc2066c0cd165903263d88735059101de0be904080eb042403a819101e2005c03b855502e2413470c87b10f661ed43c68709208e430491c8b7303c642c45c5863b110612bc86691150cd62e1c2ae86ab0a1e188c5c185790a5a43d45c084d7170901de0848075002e278403b8111140e03244f781bb878e43ea064c0170d320eec86a875923064254a454077802e209c4118075032203c45008077140e13740dd81e3078e42c431d91270b121ec43d9878d0e12411c0f689ff084619f49348eed218a1fcc35686970d2a445401d80c90b521054209867883db143c2bc857708ae085425841bb802e042450389ef0d3201d44f08a0109ba162444f87b080ef01d400b879d140615345038675233601da084ced90211056e00b8a01140e13742c487b10f661e3434f84b31406103499b4109879201d4084904d0f661c2486681cf0d4d04261e480750322005c50389ef0d323b6c5018109022208447d3835b0ad2271a084c01700ea281c34c8edb1406143c0eb8a010a6a27fc4ee8afe80eb005c0c889d3209a1edc3e9816921622d8431d807510fe2d6203ac191002e042459f8169216218ec5b083c703c603c403a89d116b501d600b89d3209a1ec43c684dd00ea2d7428785790aee115c26b84ad16ae103427e852d07e240ba03ac01713a6068c82687b521821ecc7de87b10f1a1ef42aa888d112215f442c8ed124aa) (ReplayFast.packedGroup 6 0xfe61fc81468a1b14340a3465d8cba051a429d3a9028d212614489fa83830a240e0428385120a0a423c2892135210e14493128c6f0a2431b4839851255e241ac28924cd02be14480ae90670a248c048278512487a411c2892581207e14494d0903b0a2491347fd8512469a3f9c28926e11e9e14487a68fbf4c840a347d985123cfa3e6c2891fa91f2e14493428f7f0a2493747bb85123f5a3d1c28920411e8614487cc8c730a2431c479d85123f6a316c62d028d0aa61548146847708ec0a342478512091a152c2a5028d0a9e153814685570aac0a342af855e051a073c0e7028d0a6614c8146853f0a7c0a3429d853a051a13ec27d028d0a6e14d814684ff09fc0a340e181c2051a11cc239028d0a0614482808c5f18bc0a3423d847a051a122c245028d18ce144863287570a241d542cf859e051a13dc27b028d039607281468f331acc6ec4795a3aa0f2410988c1251a083c088806113251e2e8af802a8f0729d416a8a668eff0b9c19841f983f23adc75f83071d711de611c832e846b4c3411a47718c26168a168d32b05a112c699584b08c334cac30c41f3a65607ca3b1d32b110d0bd699582f483374cac0cd475da656548a3add32b25750b6e99582da83074cac0c1437fa6560dfa195d32b065508869958220821f4cac0874759a65622aa31fd32b0c7d1586995856086db4cac1b64057a656015a32ed32b0cb9135699584d4837f4cac0df474ba65647d23a4d32b27951d1699594aa837b4cac0de4743a65633e22acd32b0ab1095e99582568e774cac8f84733a6564b7a38cd32b20011c4699591488e1f4cac907470da65641d2385d32b0fbd1c1e99590b68dff4cac7e446fba6563f1a2d1d32b0b4500ae995802a8df3294403a8ab68de7346c3278d1c8b3316649fa46f1a656242a36ccfd505611b4e40f8ee08da32b8400b8a2a8d971b3400b86f8862b50fc5e884d917bd02360468315061e46d218ace83062a38c212cc6cb1cae0962365cdf91bf60c0c6f9408d811a381a1acc25306b11a9ea3094bf12f90ab615683aa86171a9c6ca830b1b0d1a9e18183111b1118ae2c786fa83f307e479283031e3507e6188830b1e2d03b60ca85d8804f009c73740839d923bcc1838ed6804f20e401384dd09c22622013c839130a13d45fb40159132020c0fc88250aaa223c1128027002a08ac41f819300ea05c443482171be637e418180ec83f318ac041888f113220fca588225045601d443481ab03a20f040ac8f9703f2201c08e81650f6238242c1868f1e46233a315c0832962226446b84dd0c5621a40d5883f020e461a30ec0171075176e7cc90c30fb116ee08380ef8d4e0f4a041c899010603bc36845a191de14eca4d40ef802e08a4115883b01de0b8441940ef802e0ee45c78d5d07a6073c2af854d0d4e16ec351884d020e211c2878f711091020e3658373002e168401380150046089c115801d0c3a0d841d3808301de0b543598f490bb63be2365c89919f61b2a368c01710ad1b2e00b88328d8f443497d4361844e08ac1e483608d6b1ff40e546ad8b264aca353c75f0ece047484a954703f9159e2b392948d3b4cac11492488d372d7c00b8a568d2f1dc443f4695885a349a346c67509c51a2e7228e43060638aa1ebc01707722882158c2b11aca051a1ccc3b7292109061cc8b8e83d709040f542d1898e1324233841f20ea0caa142c107020604048fc4147850a005c0a342858d16051c14283b9143d0a160a3868b050a0ed451b4285828e0b444cd8a450d2a0a1451a83690d1a0f5a34ac14718be1a2a168c68b05a22c2c50f42d18d160eb4168955314720ec40a3468b948a1a2c16884dd148213bc8c18a3c8d1b0b4426e84e909de290451f90d114791a2e5f9814687af2e4c1eb467da29e071a269c0bd017201ac08b416982d219c42698679912e2a62338cbd9002e2a4a0b4c4dd02d213a4336c017151d19865d583bf15cd1906471862b80ea20fa30ec88f002e20d230cc22924c517ae0a98504811b02346fd45d1861638c22dec5550aa626922aed25f209a243229cc4e3152907ce072857903e514d633f86a48a6719ac856403d87e213f401e452f87e22ca2290c68720cd146e0af835c803f4cac00f450785a60cc225fc0fb01fe28b225dc92b00ea2622258c23d0476095a257c92300ea258a256d3e328d911f607d84f521c61052236cfd3245111a686f861923ed1176379828688b7397c17b835088af023c9ba42f59f924004015839d05ea0db221cc08b039510de0be86750cf5108e19c815f0661105627a812c88273ebc97f944487cf154429043df808a1a72012c02500320044010837e87b74ab47ff92aa86ff502c80d43558aaa067c368904c863315540cf948520990bce27491271dd909e6356866b02ca236c2994263877e0c3212cce2f060a38c2126c555033e355a121c0c32aae4da20f9c3f10a5a2ca427e867f10e507bea08858683b305b4330418b9c761ada071c18b039a011e0238045067103069768338811b0c446f94077831611b203ac0c103c602340908077002e01d49958b7b01c642c499b80f50c7610347f584c10bc2060c00b84f524be1ec43c684b317c227645ea407580ea023409080c116f601dc00b80e303b242c431d80f509ea497c3de87b70dde1f4c0f784c1097e12e42a58563025604b45488657018a)))) (q (q (ReplayFast.packedGroup 6 0xe8e12f835e81b333340e3402781fa009c00b80d902ea54b44cc40278cd6003400a80fd074e001c3328383154e009c4d18a811506289c2aa9053209a067c8198a7f0f62157c341811d0e1e07dc0838676804f19ac006801501fa009c0ba8a0517ce33840b88be311021a0c38a870f1d3e11aa013c66b001a005407e80271372281c99d8a030d061c3c50084dd020e16248c387b10a762cac819402781fa220c0b8904d287624d2003c2a5059e003400a8241000e22341d3868f01fa0964341867f12ae0ab415583a307ba4ec43878501004d0f7628780fd04b24cdc953826d2382110c9b58026874714ac294867f0a1e0054a2e83dd22e21352003c0fd0482096400680150872496483b866d1cde141428183a308c2001c3ae849302ba03c42bb43a3848210e407e8259055a00341bc945d10b612842b185650ad214a41d385031c2a485408b829b27160e8c34586b31b5d223607e800d032e0962421cd61060e35aa413c1c304351fa638386b68cdb1a9c06c866d02e9174674185d11cd100b600b802d17c51f767538e7b062238e23b3d0b50cb9120e24884828d9b15b4a3d83a281a71a6c06986a68d3713a4276897c81a71a6c2ed944501a51a6e5ec94450bb519de53e80d9145919b627a84ef127d157627484dd0cda15722edc5db17be13844be45db89ea13744bc45bb862a005c44f457f8cfe14b22aec4e909ba2f52235cafd01b22f7a1ccc2ab001a00fc3f48595104e0aac07e803f04b20e24421431d9e423d941478d9083e7025c01540d981b2059e1b983a681b30eac0b383a701b207c40fa81f304830b3c10c41f384be072a0f8d48306b9059e1dc8167002e29a40b381dd03e219ac12041f1802e409452f85531ab903660f980d9002e0c740f889aa863b036400b80fd0bb626bc81e855f171d036600b80fd135a2a7406c8aa083e707cc18e816703ba0c740fa8017042e26b41e283b901fa0da473b431d863a07c61dc81f0863b005c4d78167002e00344cf93b1078a18ec18e8017001a005433f86830e1e26a41c9c3b90b750c762bf86910af217a417989a683e70ee400b81f284eb005c52d41f3918226840f8c0fd0aaa0da492d4169830e00aa0b3c0fd06c606ac1db801702ce2a849ca86cd002e059c07e83b706c606ac55090bb073219d454e83d10ebe04740e7800d01e2042433b8a9882cf0edc07e8363075606ac1e88767212a42ec0e78017001a0054a3994970b12059c0b48275063a15720b4c00d01fa525c2a980f1002e497c27484dd02d2227c0848a8482d3003407883ab002e00540f8892d03e605a20f8c109230624aa0b3c3b701fa0d8c1e8875f292e154c3b390950b12417408e941b01ea005c54484e909ba06e47d78a9681fb003434d8393001a03f44aa88b911c203ec27a85890f7a1bbc20a8071149a086445481cb13a503f63ee807511c20e4c00680fd02ce2cfa07ec7dd00ea03f410b88e1074e0e4c006806d16ba11ac7cc40fd8fba01d447081d1074e0e4c00680fd16ba07c459f83c50e82239a0f8c7dd00ea2384006839302cf03f494c8b5c81fb1f7403a88e10726003407e8b3f0e2605943ee800d01fa0eac1c98b61167e01d447083a702ce2d64274827929dd059e28786a3002a07cc2bc906b0c7e2d5ca1f8b1a81fb143c1d386a30fba01d447081d1001a0e4c4468891002a01b45b083ab13a622a482687b30e12452c0f88165006e059c13c8b5901fa15e4835863f16b509e682384e90c4609e2473cd1513a522e603a87dd872623aa37cc7b30fba1eda1c9c017001a239c52788b903ea0e4c28783a703c600541e38aa711da1be48b8818291db003400b88b9074e07d452c839311ce293c9b58a53078e2a9c31d801723c61a5c49085551dde2672473c00d002e22e40fa8a5907260e9c0f185530b061ec43c680f1078e2a9c31d88e70d2e2942473c50f0af204242bb93e114a522e600b800d14b20eac470801510c2248445c853b0a9a154c52a8a4f03e623964768a50917335744704393874e238447288e700ea003452683c70726554c45c4393801a0f1c553863b00ea24845bd80f50726434a475c00d1499239e03a800d14a923964708075001a295400688e100ea413c8ba80f5276218ec1c9813f12410e4e7cc87b70fa61ef4377812109ea0e4c10d48e1801a2acc00b8a2091bb4d7498e415b878e1ac40ad48db9496005c5a548d39756230600b8a74917701d472985bc8a7f14fc4d18a4d06ca297245cc53f26210ca634c8328863b0c742de48abaab61aea11dc23b0de30eac15243bb876a0eec5d5423b8d6622ac11d88a7027e04341128711251a01540a186f0847722ac112823b0d6622de09f8710916744c401548ab8d6622ac00c821121f615bc7d48fef102522ae3598fa7044a22ac015823b0f9a096c40948ab844a1acc00886fa914f171c42c431d83e60c7244fc89f15321364545489f89de137454348978cb64b442c24893802e07741b389ac911f005c03a8be6910f06145834873865a3804943486d87c6147681c851c90c30ee407d80ee8ef3129c34283308db3145409994f8828f1de40a3428985121b6242cc289200916661448598896312c40a346198c32051a0f9c1f3028d0bd617a814684ef09dc0a3475d8eba051a012c025028d0dfe1bf814690ab0a249fb46bf85121afa1b6c36d028d) (ReplayFast.packedGroup 6 0xe0435d856b0a92158c15c849d016e00fc965889d18ad02de0db80b7054d0ae60e581b70a1e14540a59401007f06dc153804d054a00040e5850f0ff63f3401f41b78a920e0428786bb054a00042b58563094a06e415c8505036e13fc26582250a26129c38742b986d630946148473184d0a9615282b904ce324a15cc2651826143c1c086bb192200042188bcf002e2a22152c2b904ca000428783810d760c1415283a9036a30ec2188349179e1db412d83671fda562460643a984ca0724000850f0ff50a96152826518290c1615283a885730aa405bc7bf05bd000605b8001054b099c2058690816f02dc00082a90f82000406a82a8816f0004154850f07021aec2b58563016e127cabe40b7989e000405b82a881ab05242d240b782a61692000c50f0a2a000405b850f07021aec06a880d1c02000206ac0010a261454006882705f6096c1af40b780a20c840cc40018002325464580b701fa0a9415c83070f7e32da05bcca10003096c287851501aa0144000800d0331000613280b7060a0a6428783810d7600042b58563094a220460a8c9b08620ea61338c9e860b099406a835d0ad6158c28783810d7602dc2528c69190a32343df833f1846326c6548c1508f20c1c5c68b4108620ea464f40d584ca15ac2b1850f07021aec05b84a501aa0a9461180b70ad6158c28783810d76129406a82a51052158c0e4856b0a1e0e0435d84a5193611e40bbc9a7002e27fa06ac1c906ba143c1c086bb01aa03f41338305192230846098c37192611e4218817714110c161e68365060a144460f4305860a0cfc61945118a1e0e0435d8c871822322423c843114110f3628783810d76144440f8177060a0f34643481f8a1e0e0435d8c3b187e302423c84311719144628783810d76309460c8177079903560e4835d18d23214646833f1052143c1c086bb133e27941e680d5184902de1538267016e0e663df8690816f0a9c026850f07021aec05b85111072207a05bc81f04ca0e640e480b6903f099c28783810d76323464d8c85193e099412d81c9182a20a41ae8c6908620cfc4f14381903e143c1c085cd0a26099c44685a51121227e00688330549224611c8689204922362a484fd271d222e00b8a9491030d7464d8c8d190a308c63485b1015611e419f83eb002e2e0a421c1530435209e1c1858e903f099c2a4826508a11fee501801713551fae06489d28f830eac627408381063b023ddc73b04d91e566e98dcf0c9e37323b8d28d0eb6083a0cdc57928ae066c8d2476390aa181c00484610c6d1d667ac828f1b15134e2188773006a56520cdc19b09a51d2628a815d0e7900fe01f9378868f152428a83468a5f22b469e4281903a0e4440e881f0f820a02268d57d05610f5e0648a4c8087010c02581cc830713448b440ef86ce416a064c1830e924ec41e2801701de24840648a2101f60f5c52b82190a5d1d2600b80ef124203245108a49245204743d8925f14ad14be27a8e9521d236d20c1c01701de24840648a2126b6236a077c01714ae03241eb801701de1ee400a8f990b0625ec52a8a4f14a21d24297818281df005c0648a2107ae1d6407a80ef14ad1d6600b8a57002e03241eb8a2114b233ec52593b1149206ac4728759149e154ca31945914a51d6600a8fad0536294ca3b8a548193005c0648a490eb2267452b85550ec6222c2c2476389d213d427784dd14a2248452790d114a51d6600b87591ca624823acc01714ae03245cc8a4881931d8c8ba80f5002e1d6449080fd01e24754005863b04de295c27a84270b120924064476391b6005c3ac89212062295a3acced9002e03c43ca899d11b63edc52b473f84e20b3a37fd17503aa413a36fc28b0ff5116e180845a84ef138470741d984261d8a0e9c1d303b1091612282768d1713648f7467786c21eea058c22701610aae11482aa86870d0c00a4105820a00522b2c22b0cca168a26ad4d70fd50db6a05836c88ef00343ac446b8dfe34c42d14443979a005c54343dd82422cea1a3c06f00550c2e031869c816302c4034802a8573322c1828c40855717743b8429b8a5e15fc3a484d483f304d46b24167971201d452e40d992fa01d449340838616020c06c82ab1cbd020e1818e5f055a3b342218ecb0106192c76740838606110c765829b03f2397c1568ecd0ca2020c0b3846f068e36fc15c83dc82cf397c18182ad053607e42218ecb1d9a1944041847701563824180816708d511de017803b19ea3b1c0a8825f08923abc28184b9056a36fa235c0ab08d5110e72f82ad053607e41818ecd1c120c04221856508ee3b3c34580ab0cee3b1c01d846b81ae048436f8dbf024611aa36fc4b92a7233c233bc447059e09ac2818cf5097200bc6df812301ad15961818e5f055a3b34221829b03f202ac04186770d16035c01785648d170c0c72f82ad1d9a0a6c0fc80ab02cf059c36f4677825215961358cf4888738242378479088511de15b82611d5d11ae717882719e9110e23b8ec71abe020a14dc29b1cbd0f763598ec48607397c188830306160f74221829b1e35110e06c8e5f06060c442b28d1106060c4412f84431df63d44159846a8acb02ac1568f4f20b21c740b3c73f02ce544a235c6b31e99110e12f82b71df50f7672f82ab06170eac72f40d98616210a013c10702dd001e1208027000e0e9c1c180d90396)) (q (ReplayFast.packedGroup 6 0x5c542431f857a3cba18ec0071d190bf60a68e8c85e3001c1e3882321f50bbe306884685d302dc10d892712620ba4489947312464ec40cf85550ffe0ee4a3187c3125a16949dd86450c8e0da4064870d10a50ba6003801716f6413c00590b101ea248c137863b076a16d458f42e1a2e21c3216cc0071d150b2e5738bd117be0c7c5d542ad800e19ca122c0070ca507e60038e4883e319145b741d9842e47a2019c0331185058e2fb85ce82ab183431940fda2ca15ac8d840e981d234947c584311f1d03a60748d2308663e32074c42f0d2903467ac8e251e8e3c2468f83130062017407440cd8c1a1ff205ec43902d100361438fa924e9001e1d5800d02c6001a035c5ab01a1003600681bb074d015e6dc8dbd0c9636ea006c00d074e3074869400d801a00540b180fd017a005c1d380cd111e01d48698eef078e25f45bd80f5154e276431d867100ae2f8c0be93330cea1a7c29b854f0f1e2f4403591652552158c9f6831d0386310a035cbdf0bb612ca02bc50f266e088c9df841b00d615fc02b40cd82c60eac00340bd82c60eac00383a7078e07640fc83a7017a055454c81dd076a03f41b1800d2aa624c41e8875f019a1cd418d826f05c105560ee83b503c603f40068907295a1d7c39a80f1078e2dec35b80f50c761304165854b04de1b3205ec1d9055a0e9c006801502c61a4404883c322ea0d6c17881f112620e3405e924b0b9205543ad809703924afc55392a90972130454584a10a9613cc3658cb483b30ba4122800d002a0762122c2e9048a0e9c00680f1078e2dec35b933706de130416c42e9848a0e9c0fc80fd1ca60ba4988836314d212bc33a903b1f3205943de8b7b0dde40a2174c1f901fa29946a6880a848b058c34883a722b2003400a809103e20e3405e924b0b9245d417883c30cd60ab40aa875b012e07240b2860f20762a9c54f880b0c7612e492f86f90942133a0aaccf10f9102f68ba81e30a1e4cdc05e81550a520e7a11fc6110d2107e61d583a702c607e4777800683f300345408a8307560e9c00a816301fa249c27a800721622dec31d80f50b121ec43d9878d1f7a07e47f58a790a964cdc26d85150a2629fc53e86751672437c25c870f0eb605941228a7a83f32a0449384f515060e9c0b183ab000e16243d990470f621e345bd90b10d2219ac35480a30ab64aa45d78a7c800f001c34841a18762234a076c05d0e525622025c04b047e03b41c481a1040a0e0a0d0c225116d03b6112800d0bbe002c19186130655012e167800d1ca607e42cf86130c0e191400581a105620ba4025860502921a1ca7f80ec83f30034177800b0732068402582fd02220ba2025c00d001e004c04991970bb209b40258835056106861cc800d0016394c0fc81a1029213421ccc00d044e008c1a185990512051446542fd801a0bbc1cc83a9029a0bf21d4c26d0d66178c388864902a615121ccc5f3106a192415886b302921dc2177c00d04521e8c3e687d9003200441e385df0b020e2c17787ba8713096c1c4438ba32e0f2437d438984721f6400686b310250e0e97f811105d2089411f82fd8d661c42174c00d059e04d43568859056107e61b083c923be1c441d38f6b251a0cf41078111267e002417e823f03f20b3a0d0d1df05d20f248c6821b037e31cc11d82cf0fb2054c09f81a1042215a43b1436b89ea29ac1da836b0aaa15342a989a114e629b45c98a6b07aa0d8c99a83d686d729ac1da87b925f50c1e4d1807514090bee17d81d711f90bee49c8a2682d306340b4424182ba4afa0b1c2410bf61a3c37885f7001a0e9c1c1836b02c643ec7f5854b0a1651ea0b1c3a706d617ec0068015060e058c2b182fb0d4a07c43878ce285f70eac1d3836b0ac60c1c0af838301fa003417d82cf267e086433693c50fb9058e1c585f3001a0e24a3d866702c6152a1c4c26103e10c1e4c1830684831a3c37885f70be60e9c1d5838905c2090404180fc871318641c490b4860705d427486d08107174404183031c7d08568ba8214860f03f410b808c81070c44183808286d70e0c55341a183420ac2068c43101a10c762b594c90816516a184c66b0a1909e6019930b25e909ce06c893d124e257c38980d9124e24f44af827910160f04139430592be25fc49380d9127a07444be8f1910160c1413cc16512fa25fc8a28715023a09e43d889770b06341c4ba430581b224f4389892685b3033417042d7924e259c4be80b701b250d449e427383a248bc4be421f92b6139a01acc1b063a00d413288c6806b0b6460d8035043e0a3c12d8ef4843f096c6b6403585b20c2401a83d90b4e306c10f85d500ba0c14ac4833b06d635e430082b304e6362c6c680fd0c720b5c6c3436b85b20c2402e8431006a092c3bb86dd00fa0d2609085a48613306c184828f1e3e227c78e43099836363c6bc889f0eb10c16395876f0c4e1dca16ccc1b1b26099418288c685af0b5c16c9192860b3d6444f8f610b5610c412d8f0101a317542f784310f8a1f1c3b786db0ee6034440742b9902a4e32152c857002e23a20dbcc8518c20c2461c41b18efa005c3b540b7922e005c486404d9012005c400403f811600aa000c265036e013401f8149000200340d8821a800306dc153826700020e640e44001836e099c9ee80010a1e0e0435d8c9b182a20a464f8431141500fe0db82a50a1e) (q (ReplayFast.packedGroup 6 0x42e23e4c0072a3d06f600381bc8f8f001c7c247c5800e502a151c00705450ae600382b88f83001c99347bb800e4c923d2c007259d19de00386768f47001c6b74789800e3aca3b9c0071b391dbe0038c9e8edb001c781476b800e36623b1c0071bb51d660038f668e5b001c7944729800e3a1a393c0071ee91c960038f048e3f001c64d46f9800e3772378c0071ef11b960038ca28dc3001c65246db800e3dfa36bc0071a411b360038da08d53001c6f146a5800e3dba34ac0071eb519ce0038e8e8cdb001c7854667800e329a32fc0071dcd19560038eba8ca7001c76f42b1800e0ac231cc0071c65183e0038cf68c0b001c70945ef800e37f22f5c0071e89175e0038f428bab001c64e45d3800e3da22e8c0071e7916d60038f408b53001c74245a7800e388a2c0c007189915fe0038c4e8a5f001c60a452d800e325a1cec007073914460038f5689ff001c78344e7800e366a268c0071981133e0038d528977001c77044af800e346a255c0071b89129e0038e46893b001c77e4479800e33a223ac0071ea911ce0038e748897001c6ef440b800e37021f6c0071a790f660038f3087a3001c79543cd800e372a1ddc0071cb10eae0038ef68753001c6bd43a7800e3cca1cfc0071e390e660038dd6871b001c6d94351800e344a190c0071ea50c7e3128002863b001c6cb430f97a201d453c42dd842e04da159c01700ea2f7a147c0070a5d09e604e826c846b17c480c421d800e3a22106c007112904de003887c81db0f143c840b1a51a02c410740d1884e1762059c00706a102be00391e88103001c852407d80ea467453f405f822a1c3c9b6405987ae032403a8b5e807f1f3c00b80750776059a01cd34d007d00ce0038d6f051e3bda001c00700063a32017cef10a95000e03e802f0432000c01c802f0976036400b893109d2001c0178ca11efa14148b28500800700cc02c8039005e086c10c80d9002e001c01c81af084a11bc0518d1f01021b5c38f86e105ba000c77282a71b3d00ce00380331f06016401c802f0d1e14b4405821901b2195400b87d7246624c202cc039006600bc487821901b2005c49884ef255e160a01cc00700663e1c01c8de100b200bc6508e8d2732017c1b7854a80bf001c7b68f0905663cba01cc00700fa02bc6cf80591e12017c0918d1f04ca001c0198f871b3e3b9401c826b1f063d64068871d1fda1f6c07640af800e0c740198f8710063cbc02c8f0905663db49cc82b51bc1016600380331f0e097c68f807d00b2096c0358de10246367c746800700663e1c12f8d1f005e096c0358de100b63b941308f830b5a086c0d78279084a10c443c850480d7001c2f181370faa0ac202cc00704be347c7be8129024e367c6f08e8d103609847c18433000e3df4017821b269213d4a5f804d802e2a2a019c033009a01f414c404d800e00cc797825b043900ce019807d009900ce00385d70ba600ca026c007009a02cc7c1404d800e013403582b10176083468f80af1dca00bc65085ad05ba1c743938fed0f4a17bc21284311eee1414245848100b208d417ec5770d46117211ac00704023a3202cc007017600bc6508e2716120164784917d05820cec7b68391079501ae003820d1a3e02bc0268ee500fa01ac14e87271e5e1e9415b8f0904c23e0c2d685d30bde001c017843125723dda106c007009a097c78482b705820834797403380663e0a10ec2b71e1103460038f591dca08cc8cf822f1eee3e0c932830f089608d2059c2611e12001c059804c815f0134057800704c23c24059ce8d27320b047b640af800e3e6a035c00705ba08cc7c180b31eed0136003804d1a3e0bf46f0404d800e01346f08ee5005e0344abd846f043a01ac0578f831eee16b42e984310e5a1dca10ec0071bc218ec0178f7d28ae049c2558979002e24b2068c007053a0c7a03ec02f0b4901360038de101a20134035c00700d50136003804d1eee3e0c7728d9f005e0c8468f812300b610c42d294f2809b001c7728f831b3e00e4054802f1eb20c8468f812300b601341cc8e25043a01f4212838d06f23e2210ec0071dca367c01c821d0daa1b5c35c871f02ae5434180900724c90e6601c830f036a0fb4a86438d800e048c7ac8039015200bc70187250dca3a342f585a520390e2621283788643001c17ec25f071908d61bc8e2481a3001c7be864f1f06001c6f0806b858600ce1308f08805f001c035831d02a63e1400382fd1a3e0c740358f83005e3b941c48de100b604840a98f7d00660e64158881d1b3e00e42d6824f1eee10cc11a8ca105121f6400880bf0d4615dc0688f0922ee49948d885c90a4a1022068c007071203446f0424f885e11d497594de81db1acc7b6406b800e0e246f082611e1201ac7c380d18d660afc7b6406b800e0e241618de0805f001c03585c104ba00bc784406b800e3e0c03580070712378417e8d1f0732367c2e68f770862537c36b876f2b160e7a035c02f04b63c22017c2cf000e0e646cf82fd1a3e00bc1c48de100b60344712805102421efc12382671f120c041908f591f063d1c03585d50b520cfc32f8f77049e03b439584250f12563435d40d184b60b3c0038f0905fa347c1c481651bc204847ac81b501a20ad416182bf1e5e3e1c7b6838f0fb10bf600382fc873f21c47be4399800e21ba1c6c2c31e110e2600388748707) (ReplayFast.packedGroup 6 0x1ec439a843500162dec9d8826f01ea18ec1648249084d10d60268017026224c427785530b0a1ef43b49085122904c60f984b10792013421a821b1cc255b42d48131034213c410e443587920d84213850907ee10d42ff86b70ada1a8467187e50e1a01dc3ad45ff884e10d4969804d069e2efc204825f0262142c003443587920d841088e630ade338c5df84348a130f241ad80f10b1e1adc9df82150cca142c34844b183e60f2402686a30016177c5bd8677276200943098feb09e6152c21384b10baa01ae978806a875f0ed4a1741f3802e01340f98931124613bc2848915078e0eba284c0170a1224c21a0c017126202dc1748c8f122907ce00b804d0682299c0f983c709e60ebe1da84da83e7005c1a08a67009a234c36283af135a13cc26d83e103e6140a1f0c5d50d6631c42d286db102a13fc1619341053a1be43e3820504d620020f9c8d30b22141435981f3040a15fc09941f3802e226453383af26da1ac41f081df03c207cc42943e1802e042454e90690cea19ac1eb869104d60f8226dc52d0ba6140c9e281332a110d0602687a90f7a1da41a080170f9e0f4a1a0c04d0f521edc3e987bd0ed21ec43c684f10aa6005c1e38b7b154e03d431d84db15f6298c0f78657097217a430d8341277d16f632186da8b232574284804d002e29dc0f183c7154e13bc2c1863b0f7a1edc3b486ef0fa619642f485911ca6084434893bf126603d4335850f082a2a7c218851c8b23005c4d78b1f162629a2294c2cf0435142602683b11fe9110e102953d0eb510d635993bf278a15121fcc017135e0d9c2c840ef81de45e20bdc3b920fd01361fc890f009a05ec00b84351732297a21ac17b086a2444294801707f2243c02684f50b121ef43b4908514da2dec8588feb097217542a5443587f2243c02684f502f6005c0fa82190b121ec408e80fb077211f4a368071039626921fcc17b002e0fe421a8eef1222013454683b90b420b3a21ac17b002e0fe4351804d134a41343de8769163e54b452f83d727620f1421a82e70876117c1ac81e70f9a0d3c30c43f982f6005c536804d076233eca4d88bb12210e0e2a883f8861f15242b58c57104e32b2142d24f244505ee187891114f205ec5c083c1070505ee19d817b050a27f21c1c04d119e0e0c89089fc850b29e4187891103a20134467828527621a8c454892f020e2d5c22182e7086a1de43874285861e244453c804d286a2e8a0bdc04d14f20c3c4888b81035e05ec5e9828517460efc2d7830d0b12059490486a6850b013453c830f122205ec5e7850f276201b40178975043203ec1c6417b8afa3e643d887b30e12411c0bd8b5703662f4a0bdc11d0a12074446888cd21ca2f4c5d19093247648944a185ff02da05ec1424383870604741878a79228a24421c1c7b1009a0c3c4888f9924be16245e7890f062a0e0c28781910af2088c5e98b5720962e8c078863e809b01345e8458ba75648ea294c017151a005c54585bb108a110c29480c926c229b42c5884f0b7a23dc167458b802e2a2c2dd890f0a062d0c2ea83ad0b1514a629485030baa2bfa294c017012226945458b4522f10e6e31e839a87430594335826984d2072209bc88f1505021653d80750ce1010e19c90670fb90016167957d0b32027400283a1026e052402180df110e021401543a190aa1e9c30682a1038243944238019074104de00282cf2afa0d3c42c863308c604dc1679077027e054c2638856826f0b3c72982670d221efc37e8b06800b0b3cabe809d0d7e03340028661044652043488835026e13e42944137859e1a44133885702a604da330c2cf013a001406688550fe61984004885702a6072a42bc7a50b1a16ec41cc64f0bf6207a330c2cf2afa13e43308529813a118416786bf230607242948691106a515c09f81ca8a5352041bc8529093d033606692d502a919860a490768af706843304507830a07221c1d42b09d213bc1c143e180ee22641f086b3039607240c2874b02a60d4a235c6910be60d3c8c1819100ee4d3499e832b0e9653ec1a98549084213e401587190af611aa1f0c6910bee17cc0e48165075a226438383e1002e2f9c41c83c71756237c61a82390a0d20e600b897d02ea03ec0e8955487c317ec03b889910720f844298219079610e438c48538406072a41cc1cb079208621f0c1c9030a01dc44c86b307c21d6c10c81ca87c32a845408077075a22641a9882f0a0a00ac9e684930396519410c826f078e29d484288af0ebe08e43a883e1066120ae44c81e3065616542cd859f05e20db237ec6fd042d20a65f38a07161e2ba2413d3990989208e7e582b090331cec3484007800e20620ecc00703b12086003882a8b1b001c2c641b7800e06da337c0070cdd207e0038888903b001c44d428d800e0a3206ec00701b91e6600387988513001c1444811800e2042379c0070de51bd600386f48da7001c369445b800e116a17ac00705e90f7e00383de87b7001c1ed4815800e2082012c00700490dfe003837e8577001c15d4813800e2212406c0071025019e00380669013001c4584801800e217a3ffc00710c91046003841086db001c1b64189800e06221a0c007068112f600384bc8ffb001c6a347dd800e3142141c00705051f6e0038c0e84d3001c13445df800e177a1bac00706e91f5e00395868017001c00547d5800e))))) (q (q (q (ReplayFast.packedGroup 6 0x36615484a0819318841a140b78702176c3ad82ba81471064026400d8f96003413f94dc80cb0da406440458146244c02280b700ca005c49882e9122a0eccaa24065808a0b5c49380a3122607444be8807008a02dc13993b1115224bc4aa83110ef901160518219122603644be892703a201144af830512aa450c94b880a808b0364493897d0146086448981c703960594022817f06b60d7c0af8065061a259c81180c30afe1a442a9844500990c362d286a306fd05fe1d6830c81b3005c49880a30432244c92c804d0b061ef43b480d912460edc1e940d9839633ec48a83c50745028e06c80171262028c48a8b7b0d460f1c00580f504de05fc49186b70c760dbc1d7838a82ff09bc07a93b10c760dbc1c587b10e6a232416440a381b2005c02580a304360d042bf892321020f248b2817f1cc1028e025837301b2005c4988933204a028c0e4866b02ca408c836903b23be1fd440589230e8e4b4c3d580c88733002c7e590b087173e6499b880a87031a6c5ec84f512ed095e13e827b04ad0dde571801714590dd67338bac86cb08ac11487c506ea20ea188c6450c8e0bde386832a8577176c7d786a685671cf4138c50f07021aea134c09f009908c6277804c844f1c343484007800e085622a804c840f29c400b8ba683e7028c026418983a21c5c0fb853b0a86494c2c2418188c204c64a6804c80cf4e9443f40598f321aa2025c10f026e04c41b981f30096019c30d86250c46021402c83c91cc6109c12d822680b304dc02580670c4a0b3c35380d90c46021402c81f302620dcc0b3803f05aa136c1f0850308c21acc417938b030217a426d86910d6653840c441818262012c02c816705aa0dcc01f813700ce189416786a701b207cc0268377060e136c359818905ee5384134406783e604c4026800300b204dc1b9806701b2394c167830704e21e9c35f839f06ca059c1e4821523bd019e001869906e6048427984370b4a2a0414f82a903ae1aac3fb87d30cae18ec73180671012059c01f83112a49012e0f98131026e1a641b9804d009603643538231000610dc44c8a810d561fbc3fb87510f1a1f4c63b86570cb6068431d85e9040e398c20f8167069e1a4438381810d021adc32e8442846304dc31180850c4a08e430d81f302620dcc11886b3044f08442b781e11f520ac440680e7044e3fbc1c54231826e188c04286250472187c02580d9060207cc0988373009a398c0b3803f0566081c230936d081a4e2c15d864b06ee0f3c11887230e9e0dc41cc82c309390f3e20582c30f110dde0d78079043612c423c42bb8cce1b9434a86a90cbe1eec33687db04620d341a583770e461d543a787810aae0dc2159c6a70342140c2de404b826e012c0018625059d012e098837303e6012c731803f0566105c2dd81a10c861a9437086db0d621244381873f07b10aceabe82ce840f43ac26441f383e6044406c80f5026204dc34c804d079e186c35587f90dda081c8708306840f013409b81310d3207cc08880d9079e186c1b986a7086e22641598fcf057603c410391d50d6e110e28283e08577044c08a8111177e00ac22186d9057510de7da87a8879f000c0f9811101b204dc098804d0c46021415984371132081c1e78307043601e433984790c9612c613582d8840f2a040eb837300b203c48ea86b702ce00fc1039525021219d45f14437826e188c04281110d4e036407a8131009a01d43d4883f0f7a1bbca638307079e01640788d450d6e29fc1038108879f044c08a81111a920d3c5df84090056110c36c85670d6d0ace0f984b902221a9c2ea93be83e703d409881370d3201340d0868b0f1e411ca27906d0cd60b3c06c908706f504c60878131026d06861598a7c826304c446981a10262043c0268b7b21623fac4b690b11502002c5bd80bb078e1f142ef854b266e144c5f1854f26662d7c9b0882b0d0a3334387916b0391068609881a1021e0f1c351804d15021adc0dd80f502223fac5ef868b0f1e3ef40258b5f086e4cdc5f141a191a604c603a81a1026201341e38aa70b061edc3e984ef0c7608ea0d0c04d0aa601d40d083c70016177c5538b7b04de18ec3098feb01ea043ca3085850f621edc39a878d0fa60b248d18659049229f42f486470a96109c348947b0d0a15920d0c075026329ac087c10f0b7607cc0988591009a06842a985850f7a1da400b83cf0c86421453843cf8aa60d862c287b70fa608ee98e82ce8343043c0f981310b22005c0d08a990c8612c4356823b08de188c9718002847707cc0d080170262043c54c86430962013420785bb152608ec1b080f5028604d436782c50976139c2f686de86c3043c0f98591034216ec09883cf07920d842e943cf802e299c1e78e5313590f3e1b383cf11ba0b3a258c5bb0d4a1b6c0a986f4821f07cc0988591002e0134088810f082e398c3e784b114ea19c4365858b0006001444944b1802e160c3d99047096229bca2882ce8963160c3d99047002e48ec52d8e791ca62682087c1110d663e9c31d8645002e043c7fa88990962174c2a284e5001e004454981bf050e08ec40982ce896304441b0c153041d043e0888fa7002e1f3c1d881a106c2154c34b8211041e29bc2b485730292054c1678637021d07ce1e381f321f510d6abe831e83e704c41e38aa48263005c02681f3026224c42a984ef0b0a) (ReplayFast.packedGroup 6 0x47e550811f009a1ea43de86ef009624d427a80df245a067403881cb135d047e27a80df023e13dc10e411f883213d454182a5152a047c4d7813f06ce0da453483d7204a17ec1a7912b0cd61a0454f919d0e1e05940da91d908ee33147ca413f935e25ec3de876915060f5409f8e7914d104fe4d780df150640441d88935209e29da08fca9512f61ef4377876909ea037c08f8935226648b208fc0df1506434c8428a7681bf037c54182a5023e29a409f89350792043c0aa91d50e8a15b435080f105c21a420aac10f0293109c2f183c906b64eb40e1814922ca144c2b7870f042217d495441498732408c812413f95062a841c9893703ea08641dc91831fea013201ec7b11f3225ec2c18a9f152a00f4026411f9542047c5cc8a82823f2a0c1da80df054a0114109893503560e4c49b80e9230601342c1941f0f620d8c08e83d7214207f40c88a7701ea2a7c188846b05a219ac27c853881d313bc8c1804c81bf2a0c4d780df14d20ed455082170436043c73c80ef152a1374868893681bf037c507821681bf085c10d8aa114ee26bc541804b0792146449b80d58762155426e87b90b0902fe5118017158502e61c08017133102d6347842280f71be436d82c309fd00e60748214806b025c01c4031806a01ec4018031106a0354156407b8b4a01ec01a80b50172000c0a4814b0c9a087205cc0b9006901ee01a807b0b4a02e60a4867280f7169401a813502920b72018c031006a18a4003403580f6037c09f840b0172195401a82b50f1100d6018803504c2001a01ac13f00f602e405f803501be102c091811f008902e605f803501be01ec09f840b0246011405c861b04de0a4c39887d102c2133432d85e902a9058605c860d0062211c003413f8b4a04fc05c803102c2001c0aac1552af9058609f82ef017105563068031092213f4026830d050104fe05f803501be01ec1478123008a0a2c018872d0b72330c12787a5023f054c3eb40df81724bcc05f807b0b4a04fc3eb40bf8692011405f803500621dac00384e7085e03762fd804c817300d4018807b1986000c05c80dd000e20440ed842f0eee1b7406f82610b4a1e8c0908ff681bf000c0ed87770dba10bc148812904c2203c3c440dd80f605542d240bf82a6133a05cc76b0522194a03dc0310b4a02e4266822d017e186c03d82970e621f4412d87a302860fb4161865680f700d412d80bf00f6099c018800701ba16940a181b681bb171c02685a5028613f425586350f420f3415b86a880f700d405f85c704b600c4091804501ba099c003815300f6013427e87a1094e0b0c15a83d880f70114018807b000d037615080bf806a096c01882670006001c05f807b0b4902fe05f87250e4e16940a1864b0ec60afc37886b30eb102fe2d28121028602fc12587770dba037440784aa81bb092c3bb86dd29bd02fe1f687730f46192c15f86cd0d660c7203dc153050500d62d2807b103a00c401a80b984ce001a03dc07b0c1a211c03d8031000e14bc0e087a72afa12448de407b8b4a1344001803100f600d4003407b8522099c307403582a611e2019c4af03ca1be2018c5a5006205240a580b90066099c3e38803055900ce0188149026a052c02780b90006189c312837f054a126406f8489006616fc34785fb04c217cc0258409068e1c1c29885610aee53dca6581f9072a1192019c0030f8e200c06e8651051900c605c80030c4a189c1bf803105be055415880031022194432684bd023e16fc2ee82891f9600447df8e2c806302e400185c900620ac401a811f0c2600cc33285650556178c1364033817200c415880030c4a189c1bf8035023e0a2405f87d902aa00ca01ac64b0d1e12f2018c0b900061894313837f1066099c3df8323006201ec01a87c680f71f3405f87d9106600cc01ac4fd115500ce42e86b3073900c641983230f7e099c12d80550172000c312862706fe048401a88210ffa00cc0da803100ba01ecaad86d523fa0c4c27e85d70ca217aa0aac1530489047e36682910cbd02e62d2815501720e8c2e2957d0c16166442c8633091a0fc41ff8609023e0de434882670f4a1d242dd874b098d047eabe848d0b8a21640aa83a3023e207436b82670de5047e05c957d07e201341ff848d0b8a05541d1816104ce047a0b0c1612ab6091a0b0c7a50866207a0aac5c502a902e61d185c501721aec20484030022014c24681c1023f01343d2881d0866216440f858d04c219bc08f816107560a2c3d14161856e0ea43028129066a16dc34783a6823f195415b8788817302e4246957c817355f405c83a30b8a125c1598155041902e61d185c50172055442c87a51072163205cc5c52afa0fd424383a3044a091c13388a702aa51140b080b9204a115c5568873023d05860b085a483cb049c09184e682c3096c11281611f76077c16d416184ce096c11281e7155a07940b082e91019079e12d81e7204a0aec1e5880c856715b41a0420d8566083439e43a3893655f21cfc45100990e2e358821087030c1c4dc437f911617921a0c57510910c36297871f08621dba182c14b0b4a0a9a141c47905b210c4394428185020a0a0dbc44b08621d8a000c0010b1e06da174c35d07950b761c682bd07750b5e10e8729085a0b6215dc79d06b909cea7f878a819b05140a682cf05ba0334122417f88a601320afc08f0099)) (q (ReplayFast.packedGroup 6 0x5433585790a1e0f040d581d1002e2d7c1c39525140a234c88e80d5008a086407d86b5022e0e3206ac2230af2143c364863f018d033e29880cd82ca1c4a063c04d03a2005c33c831503fd01ce2c487b50ef6154c0d990330a662472020c041059e00f431280030062001413280cc808305d4022821909ea08740ba8219008a497c3de86ef0f6a430427a8017019e11bc06585a5007a03dc20a812b018e059c01681b3156608e406a83e30082013484884f7023636b2020c0730081059e022841500e2005c434850f02ce03c455982e5071a26e49a9811b27de0734399810882cf382c6a4804d21c226e207bc03d02ea011492f87b5218213d400b821901ea1df407c80f708c23ebc026855302ce08e402083e30916123c24682b101aa2474287824308ca470c56840d58a3a03543f3404182ea154c92f87b521821ecc020872882cf005c43480f1156606cc172891d1372088c084824308721c64568404188de005c43588670472010471881670a4224720b3c3011f7a005c1f483a505a6059c35e874d06e2068c523404186023ef4020822f07de1c741d286b905a6059e0d381d2819f05d400b81670da225ec3de86ef008a13ac03880cf04321ecc3c28303034a14142fd903f07c61bdc23f41a59ab24ddc37b8ea282cf05d4368897b0f6600f44e582ce82c3190c01441378c861b440ba801712f61ec43c691e7081a1ecc3c281370bd211441f186f7030504de179803c8197005c0b380bf0196069409b80bf002e06a44f081dd03122e140da87b1023a058475541b591463e644bd8b870d922e0a0d4d12103b9069600b80bf03ba04dc89089e1009a154c0d28b212411069605f80cb808a032c0ee4137802e02fc62483ad007a07745538189019618ec5c28045034a17a40d489e1209a22a43db80f50fa621fc5c18faf026e01320d4c0cb008a005c0c48b85007a3c8c026855309de0d820d2c63b007a005c45181dd05e62e0c0d285530a9a013414d8b86834b005c0ee803d05e62e0c0d280f51f5e08c40f741a58b0e1edc3e987b1023a032c0228017007a06245c288a303ea22a475589e1075a3124553863b0c8e069426684ef09d201345c1809f08323efc791942d089e17a41fa85bf0b960bd20d2c63b06c1032e00b803d114222940e881f501f613d492f85f929d64c6c37391870f621edc06380cb075a0efc624922d0a7606a40d287350fa61af43608aa70e561cbc31d81ef0cae5624a8a82c88313137432181070311020604085a681830304198419d99be10c471b4191891a3fc20bcc20104061bea09fc19f03ea4664a3681f707ae0ee41e082fb21ca297209bc4ef03ea06bc10b821d02a203be01882ce81d3484c0cf81f505f62e9438d891b03ed03560b28308807b00f400b8137126a07445f380e9009a154c2c387b1023a3e5c5c5878d01aa03c45b082a50bfa24dc07783ad077e1adc5d6801701da1c3c96a866b0d0641445f240ef807a005c5f380e9009a154c2c387b1026e24d406a84ef03a204747cb8b8b16c207ec41480fb008a03bc036933b17c903be01e8017026e24d45f380e9009a154c2c387b1023a07440fd80fb008a13bc41487b30e1240345d640e9807a005c06a8b61026e24d45f380e9140e05c4454831901f6041c2fd8071008a45b449b40e9807a005c09b80e904324962074c03d002e0a945f38137126a19f40b2943b002e3e644bd8be50d922f6a06ac03d002e04fc5c58137126a2f9c15280d5140e44841d683bf01de2eb206ac03d002e04fc5c590e5175a035409b893517ce4b4c5f28f990f6204740748375244a011449b816181ea03f209fc0d5007a005c09b893503a22f9c1e08f97224248bc08e8a0717ca1ec40c78d0712f62f6a074c017244643945d640d5807a005c5f3804d0aa6161c3d8811d026e24d427780d501d22e2c09f83ad078a4c6c1ba80f501f624dc02284f9284504fe01e8017009a03540748b8b17ce154c2c387b1023a04dc49a82a501de2eb41ba9223244a24dc02280f5021f13e4a2b82eb069e1c3a077d3b105ce117c309835905ed03a601e801717ce13bc2a981370fc224d206ac03d002e2f9c02684ef0aa604dc49a8bdb01aa1f845c540d5807a005c5f3804d09de154c2c387b30e1204dc49a81d101aa1a1c07781650f5e03a2077d3e50a1903a60e8816521ee037e167804481ab00f400b8be7009a154c2c387b31f7a2f948728469175a0c9c11c403d950603a449a810f007a24dc06a804509c2037c550813f14d20ed40779259135d04fe087811fa3560f242b781e1041e420408c40e9807a24dc541839315410356541803d126e2a8406a8393126903565508a83007a24dc06f80e914d2024482789af01aa29da074ca83076a2a0c087803d126e2a8426e80df023e2a5427e80e8823f2a0c5508e531cf226ba074c64317f500f65508a83023e011406f80e9126a0ee401e804d0b0613bca0f87b1023a04fc534907707f104fe54183b9027e26bc846914106d229dc0e7843b07ad04fe06f9076807b13ec01e856b22c903a606f8a8303da043a01eca83007a24d4855810e807b2a0c06f83b9007a29a407480f5021604fc0bc936b135e0134a0e946c827f037c5418a9f1f321ec408e94b328da29dc4d783c50e8103a68d884c7009a13bca07403d9506037c01e811d283603a407a940f098d) (q (ReplayFast.packedGroup 6 0x1b42bd88d3007a425c1d087f0805f005c05b801f007a00dc9b5850f11c600b40228219018e03ec078838d005e4d4c099819b043e087200fc01f002e02dc0e88be3013e2d7c81a803c813f027c01e80c7808a02dc00290e511a6488c38a87530e1200b42bd82850736424a04fc06720ee005c05b8be3003e00144718067006e00b401e933316be43942bd80c70a9650f42108153013e032c09c810b1772141c015409fa87a1914359809e8197238c263945708ce1b0c11395410005031e2a4856b0a5a1acc26181410139007e00b80b700ce00dc016801f01962f8c2a7804d0832459433e838529c6031c0e540cb800a019c05b802d019601b42bd80b700ce0014065806d11a6145c01e853b035e0cec163920a819700dc00b936b0a1e00b402282190d4e03ec10e81330719007e05b802d002e019c00290e50af6234c471803725a62f8c2a7804d22ca19f44a485150a5a05943598df7003d02de03380b7009a154c0168b21130502de01b806722ca14549b58419005a19f405b8199070a25bc063c0532ac6086205bc067000a439401b936b005a005c33e8165265e098c5d4401f803e0112033c005005a005c0338a05007a02dc87288d30af619a205bc017140a00b410b8b5f01e205c4a6785ef0a7a0eb42bd83df01f6023e01880de80cf00f4002803703a2005c033808f209a4484454892f049a1ec43db83ad077e03d45a58045023a1f4c45a810f01d1027e11382eb0e75023e033802d042e00dc00b89ef077e023c31d809f008a034c883409f8afe4594026855309de0be410e84f902ed019e002803703a20f149d890e50f8a18ec03387eb1e321fec29a870f07fa1a0c0bb908705e5019e00293b10c760f1401b81d1002e4134454892f049a1edc07a80450fa6019c5ac8faf009a13bc11d403783a201cc00280170cf200dc5009121125e0efc5ad90e5040d00de04f87b1023a00da04fc073002e19e446b925f1f3216240228bdd0aba1b242dd403780e6005c33c803d000a06bc46a88d903a200b419d87b30f7a1c2482386ef013e04840638103020202dc10383bf24c2424c46f85af247600dc06b816d20f502de0398017000a00f433c90e5016d031e0028073002e19e401e81d1244a241410382e7016f01b45ad8f1917b9027e0228219036244cc20a404ba2ca012a04ec549226900b603980750cf20014016809180960f2420c916509ee13ec71d894b25064752016c075002e19040398679005a012c20c91652ab214542ea809b016d00b60398075005a19e2039c073000a005c048821b0432190402583c9013a0d6c9d683250d2205243a2409d80e6024410c80050096005c320821b01e205248ea4091812201cc2548005023e012a048c073008a03fc254811b071901ce25480170c86024403a84dd0312027435680730da205bc893809f25c61bdc47a86b31d2d027e0488075031201cc3688161009a085c04f813680e712a404e80050122062426e80750c86005c2c487b30e12411c063821700e6032c56890930baa059434940cb807a01d400b90e500da2acc0d9891c80e701d410b84dd007a16243d8878d002e13f40a7804d0392103c2a984d702ca156c061807315a2439455940c780ea005c01e86af0d66031c56890e5156606cc48e806d0af20e041ed866b1105031e237801720da424c33581650a62071c14a8380813b005c048818900ea00149d88ad109ba190c2c487b30e1219cc80682168123005c4718005013a024482788d3007a247c5ec804b079246acaa18710812300f406388d3002e247c5ec809d000a0244183804b13ba2f8c8f0842a818f001404e8091095245d437f81412762012c00582351f95027600284a9002e2b9c0e8809d11a6031c01e90e5276201b40768b5f0d5a2f8c3448e3d01ba1a42063c01715ce041c0e88005140a466438a90e50e1243345af409d8c86005c57383bf011e0dcc08384a9244a0b2c38a809f105a0722047c217010b1bd42d44061802e02143684059813a0112002c00500ea005c02580c7008a023c01f803d13b2021402c86b30d5e0184296908125610166022804b288a19e432180ff00b21a949cc86f480c3001402580c7008a023c01f803d019a032c359880d0a5a1db48b294f900c20bfc2da833f0641033603a88d30d32075c00b826f06fa1d5c3a887390fde0c6c91d81a108260212047c04b002e19045bd81e305e20f1c2ef800b21621a8c7a5836f011e51ec2a5408f8bf60c4411c8237011e09b2063c0050096028407740418012208a016c04b022203f2002c0cb002e01041e08005005a320c0c494f5009a451408e87b112f62f549b581b8805b032c02081d1000a005c5ec8701008a451438a870927ca0b3a002c017019601041e0846f019e00b4a7a88e3007a06ac8a28715208e1a7c5af80d5019a038c06384f9285a00f404e834f0a0e06fc07b868f00ee102400284a081ef1a44335929d059d038e27e809f204a17ecaac8fc303920cb413c40cd819601041e0846f019e00b406a8219019a19ac92c8045002e451438a8fbd009a1a9c33d940908d9033610c80cb0082005c1e0846f019e00b4a7a803d228a1c5434f8b5f01aa1a4407190252a3a033420840d5a9ea005ca5a8a04819f00f41e08017019e19ac343801501e203540ac8c832242011402691910d920a6c4f740d58d0e) (ReplayFast.packedGroup 6 0x13340948127117e0d24326864f1a8234fc14f8261117a0adc69c40c181e619343278139024a33246638349053e098406082b5197504e6327864d19ae33541a4829f04c2030415b8cce81e7332c0928cd8818332f40928cd0812b030c0bf4093891a101a044c0051501021e2e481070d0e019a039c0050dbd01b60028a7a80cf00141eb4061a762005a023c0a301c60402016c5c510b1007e38784c2802f0304469806d0112160c3d98fbd031204e403384ef0f6a1dec86080950336007c00b80470cd60f9c0b284e300e61a1434083010f62047401680f30126021c0b7806107260ee438d813f040e073c07a870f029e46a41a9416f8d020f248ef8f6b0df600340b740f38312234c04485830f62025402386850d02066c3de86ef023a04e4033802d00da3e5413b817b01ea081c030870f1cc50306469806d0112160c3d98fbd031204e403384ef0f6a1dec86080950336007c00b80470cd60f9c0b281af0062023c0a38f9501e603d407d815500c1011e03681890272019c04488d309de160c3da877b218202540cd801f0f6204740d78047011e1504074817b021604840304047808e0994060401fa2561a1c2f4801e83370224036807100f2023a04ac8db0312234ca96806c8113062409c806711a601b40d78095033601840d0820709ba190c8938659079217a40d288d30342081c26e86430312449c32b861b00da45e43d8878d0336018409c806707920254016840d018e4314259807301ea03fc04482111f4e00c43ae884a834b152c0bf894b03aa315a0d0c19b00c201b40d780a303420eb42a5856f1296082c07481108343028c0cd8061012a234c2a5856b061e131427a8110833702540c4806d11a615541c983b9040e1f0c1ea80a306d2236c06e869122560134335886d002d02560c488d300da13348bc87b1023a0254030817b0726038c103409580da062409c8067035e025407a81558792210c107409580da062409c8067035e025410380e301d204861e4956d0972083a04ac1890272019c469806d099a45e43d8878d035e12a493e8073079201140748d2d041e463408c4089831204e4033802d0792025404486fa80eb1184090406d91a601b40cd807502aa47cc0e54155800a29ac09c8067005a055420685490342012c1034155879238ec2a591d50ade055410541a18336137c07f81a1002e3e643d8878d217906860028a6b0272019c03a819b0a1e3ec42a580f1081a2184030804b23aa081c31d84df29b603fc929407580e2066c03a806103e613c43d487bd0dde48b40cd40758342069400b92d3005a01d453581a7079203c40aa86b6834f068401683c9044106960d08071005a066c2a681890b0e1ef437781a509ea04b407a83c9041e055473141a5833615342c387bd0dde018403890ca834705e4aa641a18342019a00bca73002e2ea20d0c1390311066e02c808e83130014535417d8b92041a0bbc0c70a9505c60f981ca827305f40bb88d302e204e20bec06d20c2234a0bbc8d300c205c4469947300da06ac1db8177007a16840be925d29224e542a9866b0c4601cc076906682fb0cec1b188db00b208e40c785070bb105de00b88d314e615340bb8d5d00c105de469817111a641840368139827205ce02c81ca82e3005c1b5416f8d0a1c3419187070d6e1c3c3038fab056105b6051817e82cf05fc428810082c3030c383412181461312052c1210149056609088768217048408541538242140208cc121023103a6090821a808b03a402240e381c6011204ac09500890286050804481130224022415184d20112072c0e50089053e27c8044829b054c0224143828601120a5c14b008905260a68044827b04f40224145829e01120a0c151008904ee0a280448127024c0224087810e0112086c10d0089044608880448273084c02241378276011209ac38f04ad047e669821480bf007402f411b8a9a45ca01fc03f1891045e09a938480030c04000410f8d4207c2085c4250a05041e212840882071094202404d889a0132080c44f009903f627b804c81ef111c02640ef88920132076c3f1009903a627e804c81c713ec0264095812a013206bc43f0099035621e804c81430284026409b81360132069c3f30099033e1fd804c819b17c402640cb88820132044c0890099026604c804c818f107402640c38836013205bc0150b45027e5c1801714c101ce5d2801714dd01b64f780171341019e13a8b7280c324645684051970a005c531402f904a005c40b402d8c3a22d200fc55709a90016002802f002e007c016805115a214d4039837710d21dd401b4051805e007c016801715ce00f4287807306ee4594026855305f2090c030402f802e007c016802f156624740be8ae7251600f201bc70f276100be00f802d006e247401e801715ce00bc05c904d0f661c243d88555042e15f400286872256014456882430d32498403094550b0211c2028c2e70efe3e7c1994037802e00b400f8ae7005e02e42aa80050a2e3b440b9866b01862b44173877f06664b240288558805f00b400b800521ca007c5688ae725a624742a68f990f66411c01e80c320da059433582e2803f019c00f802f006e450c0c79078806f005c05b8b5f016e0014033801f007a00bc03688d3006e0b4c1ae920902ca3a6433587d504ba1a4201bc0b7005a019c00f802f000a)))) (q (q (ReplayFast.packedGroup 6 0x1e4c06a93b10d4601ac01288b3009e1ffa086c3b9076a02fa081c0d5075a06b410540d1875a092407484cd011206ac8bc85550f621ef408e87350dde040c068815500d655b2081c1a524f6488c55480fb018a005c0d982b124424ec2068cfa3007d02ce827801681270b64001864b010900be0e78899005e00141d69468801f0004007850f03dd02360028770801f000424680df01de49ac059848d24d61714022800f00ce023482f8630801f1234935800f0002024c2e280f701de0114318860704da0cbc85881212015003e0008093091a171406f80d5008a040c0c8800f002220140688630820747cc07b8103021a02bc033410d8d0e020a081c48d047d034630394fa812712340a980de8027123424782b0800300040a68093002602de08385bf02fa1a42009c05300260004059c1c901d1024e04983ff02b1024e0ac809300260004022848f0916120415882290a1e03a48f980b3016e03440768fb101e103468f980191f5206f205bc39121f502ce28791f30176080417e4013800247cc07480450092070c0498105010617240be85251ce6101c28782b10902004c05d830b00c6080422e9287072e03b2009c049008a000407481c3010617242038481012639cc158817d0a4a47cc009810a810702cc19c80668027143c0e181050092022c12f86fb02f20e44287810908ba008406880f08003040c02280010026024c158814b091e03aa009c001008a013c158848d016d0006000827d0452040c04180450026003c024810d016e120420083ff01be042c402813502861d0c2f981288287019ca4f8258826b143409a410d821a050c9988000821b0004085801ba16212e49984013800208a40818083008a004c015801b2662043408a810a80370114041815b0336019a009c01300360bb4033815b838e076200dc25900ce015419b40139f460e3c94340018206020c0228001002614541438fa90b2a185420381070916556c033801b03ae1adc0ef815a8037004c00d81930281075e9a781d88003000402481030106011406f81590916120420083ff050e3ea42cf861503ae1a2419786b72012232a0ebc50d00ce18ac70440018002040c114802b03d20cf406f81bd82b2042c08a936c8003040c04180450336019c00080df02b2042c143848b0c2a43d2081c10301bd066e02a8338820700440498019010601140ac810b091e1204158827f0176040c0948193838e029209ac08d00cd04a6022826d015e4e2c12980670672051c2e48564820716fc08380af2ab6019a041c103010601140298093016e123c15880bb0712037c3ff826b0d21040e029848b0a4e040a041c083016f056406f40838712014c04980b7008a123c24082b104fa08a404191c30656538a041c0830fbe019a05bc04500a6024c06f8159091e0ac411482871f52165430a81070a1e042c87a815d29ee00ac3ad936c8127171404940558d0e05f2028c0630231011602a85cd03260994022823905be014409a81d706a2037c15380e9027e04a46a84051847217340c98265008a08943478051042e02dc16c865103cd0146078805129c2527c7ef842704a6475429281df0e15014600b806723be075c1a884750a22174421982d503b605b426e8050832708e4022819303360114294419b83ae11ca0c9c19b032504d60de813522a5064e022821700aa08e413281930d1e071616c830501be0aa43ff8003038a192c3394193842e019c34887c904ba146c0c9419b84b6109a05bc2170439011611c81ed016e0b7c0f8819b008a01641c481c883e309940e5419b8902122c02a827103360e240f7c0d50a95066e112920101e203b68f981790aed02de16f82a9047207b402a85cd01da041c2bc867f054e02da076c23903da066c02a827101da07cc06e887b291a417c0b686630392066470a815d1062037c3248119018200ca05bc19b0946118c05b41ed8b9a015420381f301ba1a4430881c883cf0aa400140d78a96035c34841e589ea138433c41e1878a005a011c02302310016002836483b700143c141d7800a14fa0eac005097d074e00283ea83a3001441b41cf800a20fa06dc00501b507360028a648383001453e41bf800a2a5a0dcc005153906de002884c836b00144d641b3800a29720d8c00514fd06ae00289a28353001442041a7800a20f20d2c005144d068606e826c8337164c0cd85f32992152c2f087c6833716742cd80151031062618f803c82f747cc10e416f89e60e24040414f89e604fe074821c8273001415c83d6824f030c71d41258dd61f4c09591550cb503ce279821c818313cc06080dd027103060608349053a049409380f3027e053c326864f057a3cda0a7cd370ca234d209fc261118a343415a8d008273030409c864d0c9e04946f64139818237bc32881251be103ce06080f304d60d2412f8125053a04e43288f13056a3ce209ccf15056a3cea079c0c10c9a193c079812586920aba079c34904be09ac14e8f11056a3cda060c0f3018204e4092813f0c9a193c0a7826b1b4d053e1a4825f053e09ac6b982b51b0104fe092834904be09ac6bb8da90ca20ad46d5829f1b0904e6266800501e6030427681391a860d24132826b1b8637bc32885ad1be21b7c14f8794827303cc060864d0c9e04e41358dec8273193c26680f301820d2412f829f04d61e5415b8dc881e7) (ReplayFast.packedGroup 6 0x1e7a028c00d005a00f424980c501ce0384266800900a203a48f981050392480403881f3005605e4085851521ea04bc374904701e21434725803480a300b4028822b028e0052028c1c7001200340168051092a121403c810b054e0a7409a810f0d1e076403381eb0d021c34387841f0bce132c12a811680f30034016805101fa0a9c011405180a2072c082800d005a002402882a701ce020c0578067065e02c403c80fd00fe206c0d0407fa9fe09cc031807f018e508203cc10b00f21dc40d581b5075a3fd2058c00d005a0a9c24280e700b200242378ceb1816337c84888cb1fde042c09980b106ae4e2a028c00d018a13340048071025e1bac3b287b70b120224842805080b300b4000403786e6016200bc037002d00d601a801681770e0c00b40ab8376005a054c791002d00960128016814f1fb400b403f86e600fa050c36d002d023e23d8016810b4cf400b407f86e61762005c00b002d01ce3a1801680d30a8c00b4063a662005a02bd0e5002d0146869801680930dcc9a0403b8d46005a010c1e3002d006e176801680230f0c00b400d805a0034317801b002202ec016800d001200043178011007600844a993ef2162201201dc4b90d5900862ca94dd003708f41584011807600b4006862f00360ac4000816b10b6165400491f304221acc02490b123aa042414380110042058c1a792e7033204e201dc02d001a18bc00d800900020ac42fb85cf02d6165434283fd00ce02bc8ca8e1504120a1c01d810b004500ee00d8067015e00b4000800d0c5e254c0b5885b0b2e118490a938b1ad2129c1ce86b300ae0b0c3e0401b805a08f4006c00d01fa0142006c00d005a01fc267803b015202ac1c683bb053200b4006801b096e0024039880500c601a4465933703964b2409a407f82160022039c0a70077006c006802d000211bc39484cf0076036c371872100021ca4119863904ce09940e2401b80fe014407e800d005a000400d82670505006e006807f0012006c07a87fe80371334016800100120144006801b024200fc03e87d30dd601fc07e846f025a04ac0398085071901ce30d829f0cb610c42f6819d00e63972042c051096e00b400089530a9501fe028800d0012097c03884cd0242006c01f807d0dd604b425382c3010901f63b287b70b120f4c044407b81ba0e7a028c00d099e00b40008729001211bc08580dd21220b6431c85ab0532074c05583ba804700b4000800908de4c0c0ea8dad212236da006c00d0046012600491f3009215d41c540498012042c8f9802d000201242b7816b0406152c31686b701861922024c009021647cc0748211079201440f9800901d247cc108802d000203740e4839f0f2601242a480c7254e09b2028c00901d2042c016800103e603741cf8549018e4a9c14c826c8047003400491f301d200b4266846f01fa118401183ad0d661ac41e3820307924db404e81090906005c9c5803d00a201ec03881c304d61a443359069034e06a404481b10f52351428e83e90f7a019c3778239082a04bc2ec80a901f2036c0ab907a80f709bc14c8059802e232c22d806706620b4c02c870507a5016604487a90b861ec2028c0e923e60ac413382650d220724335816520d201f40444023801247cc4a582110aea4f1435b400d8a8e003425b84b9031500362a38009005a0004085800d0d460094011400d801203a4085801d0a8e00b4000807b001a008c02c807f25e20d7a011c009003a046402880c70315007600e802280f70024074810b23e608042a3807b00ff1adc09387e880f700fc01680010d5e4bfc02880590a5a120a02cc021002200b400082b11646099411c894480a3002408c8051018e05dc1cf85630ad601fc25240498d660f241e394c100921524065848318e2016403d86cd0ee6192c6a082b51ae901ee6c18d810c96361202cc00900b201ec0918dd11ba6192c6e7407b9a1634243258d0c80b300b4000800908de0164378807b0c96000a03dcd2b0246379a02cc0ab03a616c42d58f11056e3e4a024c02d00020e7c2a580490b82033498a4049819a1a3c3b3402d869200260048141011d002601680a10252012401680df10aa00c4004813704be01ea024c18901bd00b6016826b011d00b60168007005a02840a482d6805b023c06f8265026e515c02480a101ca0164077802d196103be0be80ee825313bc26c867881b3011406c410d84fa005a081c0950081028605080de81cb039409d80308143028401840f78ac615ac24f40ef8fba020a06ac27b002d034633881810cf101ae6e381231ae1004e8588016801f190c0e04001800203dc06a80ef008a0f8c06f800f01a201ac0e4826d02ca046c049823f01fa004c8bb81bf01fe190c2a5818b0a8e30ba035c0f701de01ac0ee81c904da094402980f701aa1a44308854b01fa004c28a91770cf21a7407f8643185d01ae03580f701de13341f183b50392059408183d506c6019c0c781b9047e03f4009867904de03fc321831b058a1cdc29b8fbd0a3d040e07b875f0eca1cd437587d3059a19e407e823e81a303bc0e5406b81aa03bc03540938a561a42035c08907c607240b2811b009f4cdc0d8400f809e037c074800f000203dc049404f800203bc07b804504da037c00780d1009e0ec400b404f800203bc07b804504da037c00780d101d20eb4081810d04a2)) (q (ReplayFast.packedGroup 6 0x1603382390aa613d42be802d040a00bc2858004805f154c27a857d069a0d2c19f8d0f058637946169244805b34946558f8b1dd610a4ab4898c8057004411c83ad04c20d7c27f8345000900961ea826105823bfa00ec00101d2006c010800b0aa6000c27a801d0d8e098413388cb0da5007600080e90006008400e801a8043002c00080e923e6006c2c187bd0dde1da427a80710116070c04b812d020a068a002c03708d20732001c00101d2000c00d4001801613d410e8003000a01140518011000207cc03d4005801613d410e8003008a028c0088001004203741cf8071000a009401980b912f639e41b487b30f7a02fc0338fbd0ed244ac48e908501750096005802501f63e52012c02b08f9001600584f5043a000c008800101ba0114051839f013601c40028021005e00942c487bd06aa1da401583d4804b002c27a8011017251a41d683b1116600ec012402b877202e2010c00b09ea08740228049024200fc5a14011801a00f2005c02b09da002c0ba817b01f60ee400180dd002201c40f984ad03690046001803100b1002e01584ed0016004409f809100890046005801b000600ac276801107620f242e9401180420044047835f1ed60d2412f826101421a442e480068017015407481dd005613b444c801b000600b40e1834904ca020404180670cd600f4056803501aa002a016c0e90036000c1da802b09da07240b28023005a17a41bd8679061e00e40dc8de900ce0d8c23a40398bd2429c3cb402d82ca000c074802b09da226401c9399023e03fc33c805303720f9430b8d290f36048c3c3802d08fd014e0c3818d0d660d4a011c0530046024c05b401b81ba07cc0e4803100b205fc10a85490036035a02cc0450002028c1cf405583ba00ac276821d000605c444990db0ec2411c0248051a47600f2024c13f01d2011403184b90025000e0018158808b000c0a94043800603aa020c00302cd00de001809e8067000c368402d80061b2a015c0030ce1008e00191ce8037000c3084015800601b2006c0030869002635b8571026100160af80c700fe00040bf4003800a000c0068015003600240c0801d8d2200dc0e440098036002400a8023260600741ee80050006003434881cb040a001c35b818b005a17240b0402380120014060802a803700140114015800a008c006800903e613cc0bd8097000a005400186910026006c8ea802d094203dc6388049001a2052016c02d001a0024022816f010d006e00a800d0fc601540784005802a00b4001800d001200cc35980d9000a07cc04b869109e605ec00d81c3020a020403381eb0d02015438780f713ea010200dc02d038e082c1c4801a800b00cc359800d0012000c0a7813f01d2026c27a81e5000a0234348808902ea06d432286470e1a067c032900280670144019800d0012010c0e4814e8087014400a8003001a010a028c015005a003406c4033802a000c0068033008705b408140338066000c00680368067000c348402b802a0034019800880470034004814f027e06040f24015805a0024006802309e605ec14e803d0006002c348866b002a02b40e74015800600240068023029e1a440158015038600de1c48006802b00b414e800d0012008c279817b0016053c15380c5240202040e4875d00ce01c41fb812f007e0052015c00d001203cc011c009001a11bc01184e109ea079444c80d1014600ac074800d00ea00b407380030d6605b43b892428057000c00681f302fd008e006821d001200b40738003001a03a40f98215012a05fc06984990912152406380c90e0e03b200dc5690055000e001826b0062010c0d7800d003612bc00482670976008c13084ff00ba4c5c03385e902f61a3c1a78d49084e01dc01f8107006e01f415a812480870034004814f01b900ae006857310c60abc24f40038006006e00484f301b9000e016802b054e008c14e82af001a0f4423a84bb000618042d9801b0bae180c19f8042803700ac11582a70046019c00d875d001a175414e83d127de1be415a804384c213fa011c00d004500ae00680d90056008e3478022805700ac033868f06860214316873a8057003400484a1008a0ac408685bf10ba212c03480dd0be601cc033816f00471b4c23a40158dd601f2006c02b00b2008c290801520ce19fc1fe8051001a00b40708009030e05a405e915d23e601fc02f810a80570034016805900461484287805101ce532c037800c80470144006802d01ce010c01581972592065411c805b001247cc07e802280b70024006802d23e6039c02c80a5016a0a0a015c009001a00b402191f300a2059424980e701c2133421c802b0a2a06140ae81cb03e6042c07890f4805700ac0e8889926e60d0a021c05102ca00f4266805b039e02240d894af0086019a02dc051001a00b4073805b29c60904037c0f1062d016e0288165099a016c44c834326e606da02dc009001a0314266806f0b1253ac3de80f50ed242140554043801a00b406284cd001253ac2c487bd0dde04bc02d80710f6e1f4c11c805102ca039c070805908de046c8ce866b0086108c0d7802b09a601fc32c863b037901be006802d01ce038411c800900a200f40628059099a06e403c802b032a022c03f810b0eb610840378523015a02aa03fc0dd018e0e7a03cc165030a077c21180e9036a0824335855101ea) (q (ReplayFast.packedGroup 4 0x260448003039e0f24009804b0146024400880088027001c27480030382004c22c83bd014d004600a894a8017054405180e3008e152c9da8041019e15ac00f4003800e002c04484e90022000c01e801b00324be4027401b800e000c0e08089001e00a200cc0070c46070404487b30f0a060c1f187b70fa6411c0098691009a0e7c335906d008a04f40a280628027001c2f4800f1dd9000e00180130022002c2a586b31295000e00980110005004e00880890016073c0098015800e044408a811309d218ec25c813f002a152c459851301321c3c0678100802b001c2a980148027002c0088007011200f400993370362153417c400d800e00343c74011800e1034044897b0f621e3400881c1001e479a008c007011225ec00580a30aa60044003863b002b1a5c01e4011800e1ecc82380510025003682380508017001c044897b0f66411c3d8811d034a06cc7cb855f24ee00f2003c03d002a0006006800101bd00169c881c0800702742a5400180060004074801b0042072401180070042000407491f3003a019c7d88507177e004411c801b0392008c00585830f6e1f4c3de87690f663ef42a9800309ea17a444b86590c362604012802b0c7617cc2c187b31f7a1ed43d884f504c200146368f0d19fe0814064806b0a960d4c02180192085) (ReplayFast.packedGroup 3 0xf40008007011200240d280030382003c0134003800e00240d2808909d20014001800b00c21eb40d58061077e072c038847d02e5002e31d800b000e02242748005096a0872005d337036200f400380890a9a1a5a004c0070112001400181cf01660f24ab6820f001a18ec07a927f0382130400a4005800e001400181cf011225ec3db87d3007a002402b806103c202a4033863b0d1a3bb401481b10bd207043488683002d00260028089007a0ca4003862300790016003803d039e02244bd87b10f661edc3c690470fa600240d291f3042e001405193370015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35314 : (runProg 6 (evenMask 217) (s35314,get4 s35314 0) p35314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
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
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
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
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6237 := (m.poolC false [15, 18] [40] 0 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6371 := (m.poolC false [18, 30] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6391 := (m.poolC false [18, 54] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6571 := (m.poolC false [29, 30] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6591 := (m.poolC false [29, 54] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h24 h30 h46 h56 h64 h75 h78 h84 h87 h88 h92 h108 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have good : Claims4 f s35314 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3979 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z752,(R Z5014 u96 96),Z752,Z752⟩,⟨Z1776,(R Z5841 u126 126),Z1776,Z1776⟩,⟨(R u49 Z2688 49),(R Z7182 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4329 u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1089 u87 87),(R (R (R Z5152 u78 78) u96 96) u112 112),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1970,Z6438,Z1970,Z1970⟩,⟨(R u124 Z2976 124),(R (R Z7359 u16 16) u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u23 Z314 23),(R Z4686 u126 126),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1307,(R Z5298 u112 112),Z1307,Z1307⟩,⟨(R (R Z2099 u112 112) u120 120),Z6803,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z3434,(R Z7527 u92 92),Z3434,Z3434⟩⟩,⟨⟨Z484,Z4870,Z484,Z484⟩,⟨Z1492,(R Z5663 u96 96),Z1492,Z1492⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6966,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3665,(R Z7785 u30 30),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4080,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5060 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1828 107),(R Z6062 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2746 56),(R Z7257 u30 30),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4473 u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1128,(R (R (R Z5185 u78 78) u112 112) u126 126),Z1128,Z1128⟩,⟨Z1992,(R Z6586 u30 30),Z1992,Z1992⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7383 u16 16),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨Z353,(R Z4755 u78 78),Z353,Z353⟩,⟨Z1341,(R Z5464 u96 96),Z1341,Z1341⟩,⟨(R Z2178 u46 46),(R Z6853 u30 30),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z3491,(R Z7592 u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u43 Z521 43),(R Z4910 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1517,(R (R Z5700 u112 112) u126 126),Z1517,Z1517⟩,⟨(R u113 Z2517 113),(R Z7006 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4151 u78 78) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z924 84),(R Z5095 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1869,Z6218,Z1869,Z1869⟩,⟨(R u56 (R u23 Z2794 23) 56),(R Z7307 u16 16),(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨(R u65 Z239 65),Z4532,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1166 23),Z5247,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2041,(R Z6722 u30 30),Z2041,Z2041⟩,⟨Z3321,(R Z7434 u92 92),Z3321,Z3321⟩⟩,⟨⟨Z388,Z4776,Z388,Z388⟩,⟨Z1363,Z5590,Z1363,Z1363⟩,⟨(R u43 Z2222 43),Z6897,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3557,(R Z7697 u30 30),Z3557,Z3557⟩⟩,⟨⟨(R Z591 u16 16),Z4931,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u23 Z1589 23),(R Z5733 u112 112),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2552 113),(R Z7073 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3769⟩⟩,⟨⟨⟨Z113,Z4209,Z113,Z113⟩,⟨(R u88 (R u84 Z1022 84) 88),(R Z5130 u78 78),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u109 Z1918 109),(R Z6314 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2916,(R Z7327 u16 16),Z2916,Z2916⟩⟩,⟨⟨Z283,(R Z4568 u96 96),Z283,Z283⟩,⟨Z1276,(R Z5269 u96 96),Z1276,Z1276⟩,⟨(R u56 Z2059 56),(R Z6765 u16 16),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3373,(R Z7455 u30 30),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z449 65),Z4843,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1412 u75 75) u123 123),(R (R Z5615 u96 96) u126 126),(R (R Z1412 u75 75) u123 123),(R (R Z1412 u75 75) u123 123)⟩,⟨(R (R u45 Z2312 45) u46 46),Z6935,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3615,(R Z7750 u92 92),Z3615,Z3615⟩⟩,⟨⟨(R u109 Z659 109),(R Z4992 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5772 u96 96) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2613 113),(R Z7141 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4011 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z772 u75 75) u111 111),Z5021,(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,⟨Z1781,Z5962,Z1781,Z1781⟩,⟨(R u113 Z2712 113),Z7191,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z174,(R Z4362 u126 126),Z174,Z174⟩,⟨Z1095,(R Z5159 u78 78),Z1095,Z1095⟩,⟨Z1976,Z6514,Z1976,Z1976⟩,⟨(R Z2997 u126 126),(R (R Z7364 u16 16) u30 30),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z328,(R (R Z4703 u112 112) u126 126),Z328,Z328⟩,⟨Z1315,Z5435,Z1315,Z1315⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6813,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3452,(R Z7535 u30 30),Z3452,Z3452⟩⟩,⟨⟨Z495,(R Z4878 u112 112),Z495,Z495⟩,⟨Z1497,(R (R Z5667 u96 96) u112 112),Z1497,Z1497⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6990,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3675,(R Z7792 u30 30),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4092,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5064 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1841,Z6086,Z1841,Z1841⟩,⟨Z2754,Z7266,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z195 1),Z4482,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1134 88),Z5216,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1996,(R Z6594 u30 30),Z1996,Z1996⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7388 u16 16),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z366,(R Z4759 u78 78),Z366,Z366⟩,⟨Z1351,(R (R Z5468 u96 96) u112 112),Z1351,Z1351⟩,⟨Z2200,Z6863,Z2200,Z2200⟩,⟨Z3498,(R Z7598 u30 30),Z3498,Z3498⟩⟩,⟨⟨(R u43 Z530 43),(R Z4914 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R Z5711 u96 96),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u49 Z2524 49),Z7028,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4162 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,(R Z5115 u78 78),Z936,Z936⟩,⟨Z1876,(R Z6238 u16 16),Z1876,Z1876⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7313 u16 16),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z256,(R Z4536 u112 112),Z256,Z256⟩,⟨(R (R u23 Z1171 23) u24 24),Z5251,(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨(R Z2047 u111 111),Z6727,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z3326,Z7438,Z3326,Z3326⟩⟩,⟨⟨(R u88 Z393 88),(R Z4782 u126 126),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1367,(R Z5596 u126 126),Z1367,Z1367⟩,⟨(R u107 Z2232 107),(R Z6917 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3572,(R Z7702 u30 30),Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z615 u75 75) u92 92) u108 108),Z4955,(R (R (R Z615 u75 75) u92 92) u108 108),(R (R (R Z615 u75 75) u92 92) u108 108)⟩,⟨(R u127 Z1617 127),(R (R Z5745 u112 112) u126 126),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2556 113),Z7090,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4214 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1031 84),(R (R Z5136 u78 78) u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z1931 109),(R Z6366 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2942 u123 123),(R (R Z7343 u16 16) u92 92),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4582 u96 96) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1283,(R (R Z5275 u96 96) u126 126),Z1283,Z1283⟩,⟨(R u56 Z2063 56),(R (R Z6770 u16 16) u30 30),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z3393,(R Z7459 u30 30),Z3393,Z3393⟩⟩,⟨⟨Z463,Z4850,Z463,Z463⟩,⟨Z1425,(R Z5630 u126 126),Z1425,Z1425⟩,⟨(R u109 Z2317 109),Z6939,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3619,(R Z7770 u30 30),Z3619,Z3619⟩⟩,⟨⟨(R Z665 u78 78),Z4996,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1746,Z5789,Z1746,Z1746⟩,⟨Z2628,Z7158,Z2628,Z2628⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4030 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z776 u75 75) u111 111),(R Z5031 u112 112),(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,⟨(R u43 Z1793 43),Z5986,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2719 113),(R Z7206 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z178,(R Z4431 u96 96),Z178,Z178⟩,⟨Z1114,(R Z5166 u78 78),Z1114,Z1114⟩,⟨Z1983,(R Z6542 u92 92),Z1983,Z1983⟩,⟨(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R (R Z7368 u16 16) u30 30),(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124)⟩⟩,⟨⟨Z335,Z4738,Z335,Z335⟩,⟨Z1322,Z5446,Z1322,Z1322⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6837,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3458,Z7557,Z3458,Z3458⟩⟩,⟨⟨Z505,(R Z4887 u126 126),Z505,Z505⟩,⟨Z1506,(R Z5675 u112 112),Z1506,Z1506⟩,⟨(R u49 Z2505 49),(R Z6996 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3684,Z7819,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4104 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z905 u20 20),(R (R Z5068 u78 78) u112 112),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1853,Z6174,Z1853,Z1853⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7297 u16 16) u92 92),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4496 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1146,Z5236,Z1146,Z1146⟩,⟨Z2020,Z6638,Z2020,Z2020⟩,⟨(R u128 (R u127 Z3241 127) 128),(R Z7401 u92 92),(R u128 (R u127 Z3241 127) 128),(R u128 (R u127 Z3241 127) 128)⟩⟩,⟨⟨Z380,(R (R Z4763 u78 78) u112 112),Z380,Z380⟩,⟨(R Z1355 u92 92),(R Z5483 u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2204 u108 108),Z6871,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨Z3528,(R Z7602 u30 30),Z3528,Z3528⟩⟩,⟨⟨Z568,Z4922,Z568,Z568⟩,⟨(R u23 Z1574 23),Z5719,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u49 Z2528 49),(R Z7055 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4168 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z970 84),(R Z5119 u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1887 u108 108),(R Z6262 u16 16),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u56 Z2852 56),(R Z7317 u16 16),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z263,(R Z4555 u96 96),Z263,Z263⟩,⟨(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120),(R Z5258 u96 96),(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120)⟩,⟨Z2051,Z6735,Z2051,Z2051⟩,⟨Z3339,Z7442,Z3339,Z3339⟩⟩,⟨⟨(R u88 Z398 88),Z4826,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1382,Z5602,Z1382,Z1382⟩,⟨(R u43 Z2246 43),(R (R Z6922 u16 16) u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3589,Z7730,Z3589,Z3589⟩⟩,⟨⟨(R u45 Z622 45),Z4979,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5756 u96 96) u112 112),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2575,Z7103,Z2575,Z2575⟩,Z3827⟩⟩,⟨⟨⟨Z141,Z4230,Z141,Z141⟩,⟨(R u23 Z1044 23),(R Z5141 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1953,Z6406,Z1953,Z1953⟩,⟨Z2963,(R Z7348 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R Z298 u78 78),(R Z4603 u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1292,(R Z5280 u112 112),Z1292,Z1292⟩,⟨Z2067,(R Z6775 u16 16),Z2067,Z2067⟩,⟨Z3403,Z7475,Z3403,Z3403⟩⟩,⟨⟨Z471,(R Z4854 u112 112),Z471,Z471⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5645 u112 112) u126 126),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2325 109),Z6953,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3635,(R Z7774 u30 30),Z3635,Z3635⟩⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z5003,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨Z1768,(R Z5797 u112 112),Z1768,Z1768⟩,⟨(R u124 Z2662 124),Z7167,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4054,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z5042 u112 112),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨(R u107 Z1815 107),Z6034,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2731,Z7246,Z2731,Z2731⟩⟩,⟨⟨Z182,Z4469,Z182,Z182⟩,⟨(R u88 Z1122 88),(R (R Z5173 u78 78) u112 112),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1987,(R Z6571 u30 30),Z1987,Z1987⟩,⟨(R u45 Z3115 45),(R Z7377 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z349 u87 87),Z4743,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1333 u30 30),(R Z5454 u96 96),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2171,(R Z6849 u30 30),Z2171,Z2171⟩,⟨Z3465,(R Z7579 u30 30),Z3465,Z3465⟩⟩,⟨⟨(R Z510 u78 78),(R Z4904 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1513,Z5687,Z1513,Z1513⟩,⟨(R u113 Z2510 113),(R Z7002 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4144 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z920 84),(R Z5091 u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1862,(R Z6198 u30 30),Z1862,Z1862⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7301 u16 16),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4516 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1162 23),Z5240,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2032,(R Z6715 u16 16),Z2032,Z2032⟩,⟨Z3317,(R Z7413 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z384,Z4772,Z384,Z384⟩,⟨(R Z1359 u92 92),(R Z5497 u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2213 43),Z6887,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3540,Z7624,Z3540,Z3540⟩⟩,⟨⟨(R Z586 u16 16),(R Z4927 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u23 Z1580 23),Z5726,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2532 49),(R Z7063 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3762⟩⟩,⟨⟨⟨Z88,Z4202,Z88,Z88⟩,⟨(R Z988 u87 87),(R (R Z5125 u78 78) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u45 Z1892 45),(R Z6274 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7323 u16 16) u30 30),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z271,(R Z4563 u96 96),Z271,Z271⟩,⟨Z1258,Z5262,Z1258,Z1258⟩,⟨(R u56 Z2055 56),Z6745,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z3353,(R Z7449 u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z414 1),(R Z4833 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1408 u92 92) u123 123),(R Z5609 u96 96),(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨(R u45 Z2307 45),(R Z6926 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3595,(R (R Z7737 u30 30) u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u45 Z631 45),Z4985,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5763 u96 96) u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2590 49),(R Z7137 u30 30),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3832⟩⟩,⟨⟨⟨Z159,(R Z4235 u112 112),Z159,Z159⟩,⟨Z1067,(R (R Z5148 u78 78) u96 96),Z1067,Z1067⟩,⟨Z1962,Z6422,Z1962,Z1962⟩,⟨(R Z2970 u60 60),(R (R Z7355 u16 16) u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u23 Z306 23),(R Z4631 u112 112),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1302,(R Z5290 u126 126),Z1302,Z1302⟩,⟨Z2079,Z6786,Z2079,Z2079⟩,⟨Z3417,(R Z7513 u30 30),Z3417,Z3417⟩⟩,⟨⟨Z476,(R Z4861 u96 96),Z476,Z476⟩,⟨(R Z1488 u30 30),Z5656,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2360 109),(R Z6961 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3653,(R Z7779 u30 30),Z3653,Z3653⟩⟩,⟨⟨(R Z747 u16 16),(R Z5007 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1772,(R Z5823 u112 112),Z1772,Z1772⟩,⟨(R u84 Z2670 84),(R Z7177 u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3982,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z753,(R Z5015 u96 96),Z753,Z753⟩,⟨Z1778,(R (R Z5845 u112 112) u126 126),Z1778,Z1778⟩,⟨(R u49 Z2694 49),(R Z7183 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z167 u20 20),(R Z4330 u96 96),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1090 u87 87),(R (R (R Z5155 u78 78) u96 96) u126 126),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1972,Z6442,Z1972,Z1972⟩,⟨(R u124 Z2986 124),(R (R Z7360 u16 16) u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u23 Z317 23),(R Z4688 u126 126),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1309,(R Z5301 u126 126),Z1309,Z1309⟩,⟨(R (R Z2100 u112 112) u120 120),(R Z6808 u92 92),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z3437,(R Z7531 u30 30),Z3437,Z3437⟩⟩,⟨⟨Z485,(R Z4871 u112 112),Z485,Z485⟩,⟨Z1493,(R Z5664 u96 96),Z1493,Z1493⟩,⟨(R (R Z2456 u46 46) u64 64),Z6967,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3668,(R Z7787 u30 30),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4081 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5061 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,(R Z6066 u30 30),Z1833,Z1833⟩,⟨(R u56 Z2748 56),(R Z7259 u30 30),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4474 u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1131,Z5210,Z1131,Z1131⟩,⟨Z1993,(R Z6589 u30 30),Z1993,Z1993⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7384 u16 16),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨Z354,(R Z4756 u78 78),Z354,Z354⟩,⟨Z1342,(R Z5465 u96 96),Z1342,Z1342⟩,⟨(R Z2180 u46 46),Z6856,(R Z2180 u46 46),(R Z2180 u46 46)⟩,⟨Z3493,(R Z7593 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4911 u78 78) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1518,(R Z5708 u96 96),Z1518,Z1518⟩,⟨(R u113 Z2521 113),Z7012,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4152 u78 78) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,(R Z5096 u78 78),Z926,Z926⟩,⟨Z1870,Z6226,Z1870,Z1870⟩,⟨(R u56 (R u23 Z2797 23) 56),(R Z7309 u16 16),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨Z244,(R Z4533 u112 112),Z244,Z244⟩,⟨(R u23 Z1167 23),(R Z5248 u96 96),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z2043 u111 111),Z6724,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z3322,(R Z7435 u30 30),Z3322,Z3322⟩⟩,⟨⟨(R u88 Z389 88),Z4777,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1364,Z5591,Z1364,Z1364⟩,⟨(R u43 Z2223 43),Z6898,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3560,(R Z7699 u30 30),Z3560,Z3560⟩⟩,⟨⟨Z602,(R Z4932 u112 112),Z602,Z602⟩,⟨Z1610,(R Z5736 u126 126),Z1610,Z1610⟩,⟨(R u113 Z2553 113),Z7079,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4210,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1025 84),(R Z5131 u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u109 Z1924 109),Z6326,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2924 113),(R Z7328 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z286,(R (R Z4570 u96 96) u112 112),Z286,Z286⟩,⟨Z1278,(R Z5270 u96 96),Z1278,Z1278⟩,⟨Z2060,(R Z6766 u16 16),Z2060,Z2060⟩,⟨Z3375,(R Z7456 u30 30),Z3375,Z3375⟩⟩,⟨⟨(R Z455 u75 75),(R Z4844 u112 112),(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1414,(R Z5620 u112 112),Z1414,Z1414⟩,⟨(R u109 Z2314 109),(R Z6936 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3616,(R Z7755 u92 92),Z3616,Z3616⟩⟩,⟨⟨(R u109 Z660 109),Z4993,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1731,(R (R Z5774 u96 96) u112 112),Z1731,Z1731⟩,⟨(R u113 Z2614 113),(R Z7142 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4026,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z773 u75 75) u111 111),Z5023,(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨Z1782,(R Z5966 u16 16),Z1782,Z1782⟩,⟨(R u113 Z2713 113),(R Z7192 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4364 u126 126),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1101,(R (R Z5160 u78 78) u112 112),Z1101,Z1101⟩,⟨Z1980,Z6518,Z1980,Z1980⟩,⟨(R u43 Z3015 43),(R (R Z7365 u16 16) u30 30),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z330,(R (R Z4704 u112 112) u126 126),Z330,Z330⟩,⟨Z1316,(R Z5441 u126 126),Z1316,Z1316⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6814,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3454,(R Z7536 u30 30),Z3454,Z3454⟩⟩,⟨⟨Z499,(R Z4881 u126 126),Z499,Z499⟩,⟨Z1498,(R (R Z5670 u96 96) u126 126),Z1498,Z1498⟩,⟨(R u49 Z2490 49),(R (R Z6992 u30 30) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3677,Z7797,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4101 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5065 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1847,Z6118,Z1847,Z1847⟩,⟨Z2759,(R Z7293 u16 16),Z2759,Z2759⟩⟩,⟨⟨(R u1 Z200 1),Z4484,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1135 88),(R Z5217 u112 112),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2006,Z6605,Z2006,Z2006⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7390 u16 16),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4760 u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1352,(R (R Z5471 u96 96) u126 126),Z1352,Z1352⟩,⟨Z2201,Z6864,Z2201,Z2201⟩,⟨Z3500,(R Z7599 u30 30),Z3500,Z3500⟩⟩,⟨⟨(R u43 Z531 43),(R Z4915 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R Z5712 u96 96) u112 112),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u49 Z2525 49),Z7031,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4165 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z953 23),(R Z5116 u78 78),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1879,(R Z6242 u16 16),Z1879,Z1879⟩,⟨(R u56 Z2841 56),(R Z7314 u16 16),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z258,(R Z4548 u126 126),Z258,Z258⟩,⟨(R (R u23 Z1172 23) u24 24),Z5252,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨(R Z2048 u111 111),Z6728,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z3327,Z7439,Z3327,Z3327⟩⟩,⟨⟨(R u88 Z395 88),Z4801,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1368,(R Z5598 u96 96),Z1368,Z1368⟩,⟨(R (R (R (R u107 (R Z2241 u75 75) 107) u108 108) u111 111) u123 123),(R Z6918 u16 16),(R (R (R (R u107 (R Z2241 u75 75) 107) u108 108) u111 111) u123 123),(R (R (R (R u107 (R Z2241 u75 75) 107) u108 108) u111 111) u123 123)⟩,⟨Z3581,(R Z7703 u30 30),Z3581,Z3581⟩⟩,⟨⟨(R (R (R Z616 u75 75) u92 92) u108 108),(R Z4956 u96 96),(R (R (R Z616 u75 75) u92 92) u108 108),(R (R (R Z616 u75 75) u92 92) u108 108)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5753 u96 96),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u113 Z2557 113),(R Z7098 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4215 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z5138 u78 78) u96 96),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u109 Z1936 109),Z6371,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2946,(R (R Z7344 u16 16) u30 30),Z2946,Z2946⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4583 u96 96) u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1284,Z5277,Z1284,Z1284⟩,⟨Z2064,(R Z6772 u16 16),Z2064,Z2064⟩,⟨Z3395,Z7462,Z3395,Z3395⟩⟩,⟨⟨Z465,Z4851,Z465,Z465⟩,⟨(R Z1434 u20 20),Z5632,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2322 109),Z6944,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3620,(R Z7771 u30 30),Z3620,Z3620⟩⟩,⟨⟨Z676,(R Z4997 u112 112),Z676,Z676⟩,⟨Z1754,Z5790,Z1754,Z1754⟩,⟨(R u56 Z2634 56),Z7160,(R u56 Z2634 56),(R u56 Z2634 56)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4031 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z808,(R Z5034 u126 126),Z808,Z808⟩,⟨(R u43 Z1801 43),(R Z5990 u92 92),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2720 113),(R Z7218 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4432 u96 96),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1117 u24 24) u30 30),(R (R Z5167 u78 78) u112 112),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z1984,(R Z6550 u92 92),Z1984,Z1984⟩,⟨Z3105,(R Z7370 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z341,Z4739,Z341,Z341⟩,⟨Z1323,Z5448,Z1323,Z1323⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6839 u30 30) u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3460,Z7558,Z3460,Z3460⟩⟩,⟨⟨(R Z506 u78 78),(R Z4889 u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1507,Z5681,Z1507,Z1507⟩,⟨(R u113 Z2506 113),(R Z6997 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3686,Z7843,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4122 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z906 u20 20),(R (R Z5071 u78 78) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1856,Z6178,Z1856,Z1856⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7298 u16 16) u30 30),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4513 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1159 23),(R Z5237 u96 96),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2021,Z6657,Z2021,Z2021⟩,⟨(R u128 (R u127 Z3246 127) 128),(R Z7402 u30 30),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨Z381,(R (R Z4766 u78 78) u126 126),Z381,Z381⟩,⟨(R Z1356 u92 92),(R Z5486 u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2205 u108 108),Z6872,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨Z3531,(R Z7603 u30 30),Z3531,Z3531⟩⟩,⟨⟨Z573,Z4924,Z573,Z573⟩,⟨Z1575,(R Z5720 u112 112),Z1575,Z1575⟩,⟨(R u49 Z2529 49),(R (R Z7059 u16 16) u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4170 u78 78) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z971 84),(R Z5120 u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1888 u108 108),(R Z6266 u16 16),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7318 u16 16),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z265,(R Z4558 u96 96),Z265,Z265⟩,⟨Z1254,Z5259,Z1254,Z1254⟩,⟨(R u56 Z2052 56),Z6742,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z3347,(R (R Z7444 u30 30) u92 92),Z3347,Z3347⟩⟩,⟨⟨(R u88 Z399 88),Z4827,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1383,(R Z5603 u112 112),Z1383,Z1383⟩,⟨(R u43 Z2247 43),(R (R Z6923 u16 16) u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3591,(R (R Z7733 u30 30) u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u45 Z625 45),(R Z4981 u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R Z5759 u96 96) u126 126),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2576 49),Z7104,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3829⟩⟩,⟨⟨⟨Z148,Z4232,Z148,Z148⟩,⟨(R u23 Z1045 23),(R Z5142 u78 78),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1955,(R Z6410 u92 92),Z1955,Z1955⟩,⟨Z2964,(R Z7349 u16 16),Z2964,Z2964⟩⟩,⟨⟨(R Z299 u78 78),Z4626,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1293,(R Z5283 u126 126),Z1293,Z1293⟩,⟨(R u56 Z2068 56),(R Z6777 u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z3410,Z7477,Z3410,Z3410⟩⟩,⟨⟨Z472,(R Z4857 u126 126),Z472,Z472⟩,⟨Z1466,(R Z5653 u96 96),Z1466,Z1466⟩,⟨(R u109 Z2326 109),Z6954,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3637,(R Z7776 u30 30),Z3637,Z3637⟩⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u46 46),Z5004,(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨Z1769,(R Z5805 u126 126),Z1769,Z1769⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z7173 u16 16),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R Z5045 u126 126),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨(R u107 Z1818 107),(R Z6038 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2734,(R (R Z7248 u30 30) u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u84 Z183 84),Z4470,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 Z1123 88),(R (R Z5176 u78 78) u126 126),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1988,(R Z6574 u30 30),Z1988,Z1988⟩,⟨(R u45 Z3124 45),(R Z7378 u16 16),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R Z350 u87 87),Z4745,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1338,Z5458,Z1338,Z1338⟩,⟨Z2175,(R Z6850 u30 30),Z2175,Z2175⟩,⟨Z3467,Z7586,Z3467,Z3467⟩⟩,⟨⟨(R Z511 u78 78),(R Z4906 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1514,(R Z5688 u112 112),Z1514,Z1514⟩,⟨(R u113 Z2511 113),(R Z7003 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4146 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z921 84),(R (R Z5092 u78 78) u96 96),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1863,Z6206,Z1863,Z1863⟩,⟨Z2787,(R Z7302 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z232 65),Z4522,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1163 23),Z5241,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2034,Z6717,Z2034,Z2034⟩,⟨Z3318,(R Z7414 u30 30),Z3318,Z3318⟩⟩,⟨⟨(R u88 Z385 88),Z4773,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1360,(R (R Z5501 u112 112) u126 126),Z1360,Z1360⟩,⟨(R u43 Z2214 43),Z6888,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3543,Z7627,Z3543,Z3543⟩⟩,⟨⟨(R Z587 u16 16),Z4928,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u23 Z1583 23),(R Z5727 u112 112),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u113 Z2549 113),(R Z7064 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4204,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R Z5127 u78 78),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u45 Z1904 45),(R Z6278 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z7324 u16 16),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z272,(R Z4565 u96 96),Z272,Z272⟩,⟨Z1266,(R Z5263 u112 112),Z1266,Z1266⟩,⟨Z2056,(R Z6748 u16 16),Z2056,Z2056⟩,⟨Z3357,(R Z7451 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z429,(R Z4836 u126 126),Z429,Z429⟩,⟨(R (R (R Z1409 u75 75) u92 92) u123 123),(R Z5610 u96 96),(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R (R Z1409 u75 75) u92 92) u123 123)⟩,⟨(R u45 Z2309 45),(R Z6927 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3596,(R (R Z7738 u30 30) u92 92),Z3596,Z3596⟩⟩,⟨⟨(R u45 Z633 45),(R Z4986 u112 112),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5766 u96 96) u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2591 49),(R Z7138 u30 30),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3837⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4236 u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1076,(R (R Z5149 u78 78) u96 96),Z1076,Z1076⟩,⟨(R Z1964 u46 46),Z6426,(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨Z2971,(R (R Z7356 u16 16) u92 92),Z2971,Z2971⟩⟩,⟨⟨(R u23 Z308 23),(R Z4673 u112 112),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1304,Z5292,Z1304,Z1304⟩,⟨Z2082,Z6787,Z2082,Z2082⟩,⟨Z3418,Z7520,Z3418,Z3418⟩⟩,⟨⟨Z477,(R Z4862 u96 96),Z477,Z477⟩,⟨(R Z1489 u30 30),Z5657,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z6962 u30 30),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,⟨Z3654,(R Z7782 u30 30),Z3654,Z3654⟩⟩,⟨⟨(R Z748 u16 16),(R Z5010 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1773,(R Z5826 u126 126),Z1773,Z1773⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7178 u16 16) u92 92),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3984,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,(R (R Z5016 u96 96) u112 112),Z758,Z758⟩,⟨Z1779,(R (R Z5855 u112 112) u126 126),Z1779,Z1779⟩,⟨(R u49 Z2700 49),(R Z7184 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z172,(R Z4331 u96 96),Z172,Z172⟩,⟨(R Z1091 u87 87),(R Z5157 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1973,(R Z6498 u30 30),Z1973,Z1973⟩,⟨(R u124 Z2987 124),(R (R Z7362 u16 16) u30 30),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z318,(R (R Z4701 u112 112) u126 126),Z318,Z318⟩,⟨Z1310,(R (R Z5305 u112 112) u126 126),Z1310,Z1310⟩,⟨(R (R Z2101 u112 112) u120 120),(R Z6809 u30 30),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z3439,(R Z7532 u30 30),Z3439,Z3439⟩⟩,⟨⟨Z488,Z4876,Z488,Z488⟩,⟨Z1494,(R Z5665 u96 96),Z1494,Z1494⟩,⟨(R (R Z2457 u16 16) u46 46),Z6968,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3670,(R Z7788 u30 30),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4082 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5062 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,Z6074,Z1837,Z1837⟩,⟨(R u56 Z2749 56),(R Z7261 u30 30),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z189,(R Z4475 u96 96),Z189,Z189⟩,⟨(R u88 Z1132 88),Z5211,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1994,(R Z6590 u30 30),Z1994,Z1994⟩,⟨(R u109 Z3150 109),(R Z7385 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z357,(R Z4757 u78 78),Z357,Z357⟩,⟨Z1343,(R Z5466 u96 96),Z1343,Z1343⟩,⟨Z2198,Z6857,Z2198,Z2198⟩,⟨Z3495,(R Z7595 u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u43 Z525 43),(R Z4912 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1550,(R Z5709 u96 96),Z1550,Z1550⟩,⟨Z2522,Z7024,Z2522,Z2522⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4154 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z928,(R (R Z5097 u78 78) u112 112),Z928,Z928⟩,⟨Z1873,(R Z6234 u16 16),Z1873,Z1873⟩,⟨(R u127 Z2827 127),(R (R Z7310 u16 16) u92 92),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z247,(R Z4534 u112 112),Z247,Z247⟩,⟨(R u23 Z1168 23),Z5249,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R Z2044 u111 111),Z6725,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z3324,Z7436,Z3324,Z3324⟩⟩,⟨⟨(R u88 Z391 88),Z4778,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1365,Z5592,Z1365,Z1365⟩,⟨(R u43 Z2224 43),(R Z6901 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3564,(R Z7700 u30 30),Z3564,Z3564⟩⟩,⟨⟨(R (R Z613 u75 75) u108 108),(R Z4935 u126 126),(R (R Z613 u75 75) u108 108),(R (R Z613 u75 75) u108 108)⟩,⟨(R u127 Z1611 127),(R Z5738 u112 112),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2554 113),(R Z7086 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4212,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R Z5132 u78 78),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u109 Z1925 109),Z6350,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2928 113),(R Z7329 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z289,(R (R Z4572 u96 96) u112 112),Z289,Z289⟩,⟨Z1279,(R Z5271 u96 96),Z1279,Z1279⟩,⟨(R u56 Z2061 56),(R Z6768 u16 16),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z3378,(R Z7457 u30 30),Z3378,Z3378⟩⟩,⟨⟨Z459,(R Z4847 u126 126),Z459,Z459⟩,⟨Z1416,Z5626,Z1416,Z1416⟩,⟨(R u109 Z2315 109),(R Z6937 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3617,(R Z7759 u92 92),Z3617,Z3617⟩⟩,⟨⟨(R u109 Z663 109),Z4994,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1742,(R (R Z5777 u96 96) u126 126),Z1742,Z1742⟩,⟨(R u113 Z2617 113),Z7152,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4028,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z774 u111 111),Z5029,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1784,Z5974,Z1784,Z1784⟩,⟨(R u113 Z2714 113),(R Z7193 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z176,(R Z4429 u96 96),Z176,Z176⟩,⟨Z1102,(R (R Z5163 u78 78) u126 126),Z1102,Z1102⟩,⟨Z1981,(R (R Z6534 u30 30) u92 92),Z1981,Z1981⟩,⟨(R u43 Z3019 43),(R (R Z7366 u16 16) u30 30),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z331,(R Z4733 u78 78),Z331,Z331⟩,⟨Z1317,Z5443,Z1317,Z1317⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6815,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3455,Z7540,Z3455,Z3455⟩⟩,⟨⟨Z500,Z4883,Z500,Z500⟩,⟨Z1499,Z5672,Z1499,Z1499⟩,⟨(R u49 Z2492 49),(R Z6993 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3680,Z7798,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z35,(R Z4102 u112 112),Z35,Z35⟩,⟨Z883,(R Z5066 u78 78),Z883,Z883⟩,⟨Z1849,Z6145,Z1849,Z1849⟩,⟨Z2770,(R Z7294 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z201 1),Z4490,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1136 88),(R Z5220 u126 126),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2017,Z6606,Z2017,Z2017⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7393 u16 16),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4761 u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1353,(R Z5479 u126 126),Z1353,Z1353⟩,⟨(R Z2202 u108 108),Z6869,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨Z3517,(R Z7600 u30 30),Z3517,Z3517⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4916 u78 78) u112 112),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1572,(R (R Z5715 u96 96) u126 126),Z1572,Z1572⟩,⟨(R u49 Z2526 49),(R Z7053 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4166 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z954 23),(R (R Z5117 u78 78) u96 96),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R Z1884 u108 108),(R (R Z6257 u16 16) u30 30),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u56 Z2843 56),(R Z7315 u16 16),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z261,(R Z4553 u96 96),Z261,Z261⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z5253 u112 112),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z2049,(R Z6732 u16 16),Z2049,Z2049⟩,⟨Z3328,Z7440,Z3328,Z3328⟩⟩,⟨⟨(R u88 Z396 88),(R Z4803 u96 96),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1369,Z5600,Z1369,Z1369⟩,⟨(R u43 Z2243 43),(R Z6919 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3582,Z7710,Z3582,Z3582⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4961 u112 112),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R Z5754 u96 96),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2558 113),Z7101,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4216 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u84 Z1039 84) u92 92),(R Z5139 u78 78),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1939,Z6378,Z1939,Z1939⟩,⟨Z2952,(R Z7346 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z296,(R (R Z4584 u96 96) u126 126),Z296,Z296⟩,⟨Z1286,Z5278,Z1286,Z1286⟩,⟨(R u56 Z2065 56),(R Z6773 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z3397,Z7464,Z3397,Z3397⟩⟩,⟨⟨Z466,Z4852,Z466,Z466⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5638 u112 112),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2323 109),(R Z6949 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3632,(R Z7772 u30 30),Z3632,Z3632⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z5000 u126 126),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1755,(R Z5791 u112 112),Z1755,Z1755⟩,⟨(R u56 Z2640 56),Z7163,(R u56 Z2640 56),(R u56 Z2640 56)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4032 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z824 u78 78) u96 96),Z5036,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u43 Z1802 43),(R Z5994 u30 30),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2725 113),(R Z7238 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z180,(R Z4449 u112 112),Z180,Z180⟩,⟨(R (R Z1119 u24 24) u30 30),(R (R Z5170 u78 78) u126 126),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z1985,(R Z6554 u92 92),Z1985,Z1985⟩,⟨(R u45 Z3111 45),(R Z7371 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z344,Z4740,Z344,Z344⟩,⟨Z1327,(R Z5449 u112 112),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6842 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3462,Z7561,Z3462,Z3462⟩⟩,⟨⟨(R Z507 u78 78),(R Z4892 u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1509,(R Z5682 u112 112),Z1509,Z1509⟩,⟨(R u113 Z2507 113),(R Z6999 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4138 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z907 u20 20),(R Z5089 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1858,Z6182,Z1858,Z1858⟩,⟨(R Z2783 u120 120),(R Z7299 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4514 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1160 23),Z5238,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2028,Z6658,Z2028,Z2028⟩,⟨(R u127 Z3252 127),Z7405,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4769,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1357 u92 92),(R Z5492 u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2210 43),Z6875,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3536,Z7608,Z3536,Z3536⟩⟩,⟨⟨Z579,Z4925,Z579,Z579⟩,⟨(R u23 Z1577 23),(R Z5723 u126 126),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u49 Z2530 49),(R Z7060 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4172 u78 78) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z972 84),(R Z5121 u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1889 u108 108),(R Z6269 u16 16),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z7321 u16 16),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z267,(R Z4561 u96 96),Z267,Z267⟩,⟨Z1255,Z5260,Z1255,Z1255⟩,⟨Z2053,Z6743,Z2053,Z2053⟩,⟨Z3351,(R Z7446 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z401,(R Z4828 u96 96),Z401,Z401⟩,⟨Z1385,(R Z5606 u126 126),Z1385,Z1385⟩,⟨(R u43 Z2249 43),(R Z6924 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3593,(R (R Z7735 u30 30) u92 92),Z3593,Z3593⟩⟩,⟨⟨(R u45 Z627 45),Z4982,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5761 u96 96),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2579 49),(R Z7119 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3830⟩⟩,⟨⟨⟨Z150,(R Z4233 u112 112),Z150,Z150⟩,⟨(R u23 Z1056 23),(R (R Z5143 u78 78) u112 112),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1956,(R Z6414 u30 30),Z1956,Z1956⟩,⟨Z2965,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2965,Z2965⟩⟩,⟨⟨Z300,Z4628,Z300,Z300⟩,⟨Z1299,Z5286,Z1299,Z1299⟩,⟨(R u56 Z2069 56),Z6782,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z3412,(R Z7491 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z474,(R Z4859 u96 96),Z474,Z474⟩,⟨Z1477,Z5654,Z1477,Z1477⟩,⟨(R u109 Z2327 109),Z6955,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3639,(R Z7777 u30 30),Z3639,Z3639⟩⟩,⟨⟨Z724,Z5005,Z724,Z724⟩,⟨Z1770,(R (R Z5809 u112 112) u126 126),Z1770,Z1770⟩,⟨(R u124 Z2668 124),(R Z7174 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4077,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5049 u112 112) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1819 107),Z6050,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 Z2736 56),(R Z7249 u92 92),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u84 Z184 84),Z4471,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u88 Z1124 88),(R (R Z5178 u78 78) u112 112),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1990,(R Z6578 u30 30),Z1990,Z1990⟩,⟨(R u45 Z3125 45),(R Z7379 u16 16),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4746 u112 112),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1339,(R Z5459 u112 112),Z1339,Z1339⟩,⟨(R Z2176 u46 46),(R Z6851 u30 30),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨Z3488,(R (R Z7588 u30 30) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u43 Z516 43),(R Z4908 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1515,(R Z5693 u112 112),Z1515,Z1515⟩,⟨(R u113 Z2512 113),(R Z7004 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4149 u78 78) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z922 84),(R Z5093 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1864,Z6210,Z1864,Z1864⟩,⟨(R u56 (R u23 Z2791 23) 56),(R Z7304 u16 16),(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩⟩,⟨⟨(R u65 Z233 65),Z4524,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1164 23),(R Z5242 u112 112),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2035,Z6718,Z2035,Z2035⟩,⟨Z3319,Z7415,Z3319,Z3319⟩⟩,⟨⟨Z386,(R Z4774 u96 96),Z386,Z386⟩,⟨Z1361,Z5587,Z1361,Z1361⟩,⟨(R u43 Z2216 43),(R Z6892 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3553,(R (R Z7688 u30 30) u92 92),Z3553,Z3553⟩⟩,⟨⟨(R Z588 u16 16),Z4929,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1584,(R Z5730 u126 126),Z1584,Z1584⟩,⟨(R u113 Z2550 113),(R Z7065 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4206,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1019 84),(R (R Z5128 u78 78) u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u45 Z1905 45),(R Z6282 u16 16),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2893,(R Z7325 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z273,(R Z4566 u96 96),Z273,Z273⟩,⟨Z1267,(R Z5266 u126 126),Z1267,Z1267⟩,⟨(R u56 Z2057 56),Z6758,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z3359,(R Z7453 u30 30),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z437 65),Z4838,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1410 u75 75) u92 92) u123 123),(R Z5611 u96 96),(R (R (R Z1410 u75 75) u92 92) u123 123),(R (R (R Z1410 u75 75) u92 92) u123 123)⟩,⟨(R u45 Z2310 45),(R Z6928 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3613,(R (R Z7739 u30 30) u92 92),Z3613,Z3613⟩⟩,⟨⟨(R u45 Z634 45),(R Z4989 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5768 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7139 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3842⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4246 u126 126),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1077,(R (R Z5150 u78 78) u96 96),Z1077,Z1077⟩,⟨(R Z1967 u46 46),Z6430,(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨(R Z2972 u60 60),(R (R Z7357 u16 16) u92 92),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z309,(R Z4674 u112 112),Z309,Z309⟩,⟨Z1305,(R Z5293 u112 112),Z1305,Z1305⟩,⟨Z2088,Z6793,Z2088,Z2088⟩,⟨Z3420,(R (R Z7522 u30 30) u92 92),Z3420,Z3420⟩⟩,⟨⟨Z478,(R (R Z4863 u96 96) u112 112),Z478,Z478⟩,⟨(R Z1490 u30 30),(R Z5658 u112 112),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6963,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3656,(R Z7783 u30 30),Z3656,Z3656⟩⟩,⟨⟨(R Z749 u16 16),(R Z5012 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1774,(R (R Z5830 u112 112) u126 126),Z1774,Z1774⟩,⟨Z2681,(R (R Z7179 u16 16) u30 30),Z2681,Z2681⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4010 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z764,(R (R Z5019 u96 96) u126 126),Z764,Z764⟩,⟨Z1780,Z5903,Z1780,Z1780⟩,⟨(R u113 Z2708 113),(R Z7186 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u84 Z173 84),(R Z4332 u96 96),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1094 u87 87),(R Z5158 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1975,Z6506,Z1975,Z1975⟩,⟨(R u124 Z2988 124),(R (R Z7363 u16 16) u30 30),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4702 u112 112) u126 126),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1311,(R Z5433 u96 96),Z1311,Z1311⟩,⟨Z2102,Z6812,Z2102,Z2102⟩,⟨Z3451,(R Z7533 u30 30),Z3451,Z3451⟩⟩,⟨⟨Z489,Z4877,Z489,Z489⟩,⟨Z1496,(R Z5666 u96 96),Z1496,Z1496⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6982 u92 92),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3672,(R Z7791 u30 30),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4083 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5063 u78 78) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1840,Z6078,Z1840,Z1840⟩,⟨(R u56 Z2750 56),(R Z7263 u30 30),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z194,(R Z4476 u96 96),Z194,Z194⟩,⟨(R u88 Z1133 88),(R Z5212 u96 96),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1995,(R Z6591 u30 30),Z1995,Z1995⟩,⟨(R u109 Z3151 109),(R Z7386 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z360,(R (R Z4758 u78 78) u96 96),Z360,Z360⟩,⟨Z1350,(R Z5467 u96 96),Z1350,Z1350⟩,⟨Z2199,Z6858,Z2199,Z2199⟩,⟨Z3496,(R Z7597 u30 30),Z3496,Z3496⟩⟩,⟨⟨(R u43 Z528 43),(R Z4913 u78 78),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R Z5710 u96 96),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u49 Z2523 49),Z7027,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4158 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z934,(R (R Z5100 u78 78) u126 126),Z934,Z934⟩,⟨Z1875,(R Z6237 u16 16),Z1875,Z1875⟩,⟨(R u127 Z2830 127),(R (R Z7311 u16 16) u30 30),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z249,(R Z4535 u112 112),Z249,Z249⟩,⟨(R (R u23 Z1170 23) u24 24),Z5250,(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨(R Z2046 u111 111),Z6726,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z3325,Z7437,Z3325,Z3325⟩⟩,⟨⟨Z392,(R Z4779 u112 112),Z392,Z392⟩,⟨Z1366,(R Z5593 u112 112),Z1366,Z1366⟩,⟨(R u43 Z2225 43),(R Z6908 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3566,(R Z7701 u30 30),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z614 u75 75) u92 92) u108 108),Z4954,(R (R (R Z614 u75 75) u92 92) u108 108),(R (R (R Z614 u75 75) u92 92) u108 108)⟩,⟨(R u127 Z1614 127),(R Z5741 u126 126),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2555 113),Z7089,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4213 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z5133 u78 78) u112 112),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u109 Z1930 109),Z6358,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2937 113),(R Z7330 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z292,(R (R Z4581 u96 96) u126 126),Z292,Z292⟩,⟨Z1281,(R (R Z5272 u96 96) u112 112),Z1281,Z1281⟩,⟨Z2062,(R (R Z6769 u16 16) u92 92),Z2062,Z2062⟩,⟨Z3392,(R Z7458 u30 30),Z3392,Z3392⟩⟩,⟨⟨Z460,(R Z4849 u96 96),Z460,Z460⟩,⟨Z1419,(R Z5627 u112 112),Z1419,Z1419⟩,⟨(R u109 Z2316 109),Z6938,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3618,(R Z7769 u30 30),Z3618,Z3618⟩⟩,⟨⟨(R u109 Z664 109),Z4995,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1745,(R (R (R Z5781 u96 96) u112 112) u126 126),Z1745,Z1745⟩,⟨(R Z2626 u123 123),Z7153,(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4029 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z775 u75 75) u111 111),Z5030,(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,⟨(R u43 Z1789 43),Z5978,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2718 113),Z7200,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4430 u96 96),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1105,(R Z5165 u78 78),Z1105,Z1105⟩,⟨Z1982,(R Z6538 u92 92),Z1982,Z1982⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z7367 u16 16) u30 30),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z333,Z4734,Z333,Z333⟩,⟨Z1321,(R Z5444 u96 96),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6833,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3456,Z7553,Z3456,Z3456⟩⟩,⟨⟨Z501,(R Z4884 u112 112),Z501,Z501⟩,⟨Z1503,Z5674,Z1503,Z1503⟩,⟨(R u49 Z2496 49),(R Z6994 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3682,Z7803,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4103 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z904 u20 20),(R Z5067 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1850,Z6158,Z1850,Z1850⟩,⟨Z2779,(R Z7296 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z206 1),Z4492,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1137 88),Z5235,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2018,Z6630,Z2018,Z2018⟩,⟨(R u128 (R u127 Z3239 127) 128),Z7400,(R u128 (R u127 Z3239 127) 128),(R u128 (R u127 Z3239 127) 128)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4762 u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1354 u92 92),Z5482,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2203 u108 108),Z6870,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z3521,(R Z7601 u30 30),Z3521,Z3521⟩⟩,⟨⟨Z565,(R (R Z4919 u78 78) u126 126),Z565,Z565⟩,⟨Z1573,Z5718,Z1573,Z1573⟩,⟨(R u49 Z2527 49),(R Z7054 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4167 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z960 u20 20),(R Z5118 u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1885 u108 108),(R (R Z6258 u16 16) u30 30),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u56 Z2846 56),(R Z7316 u16 16),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z262,(R Z4554 u96 96),Z262,Z262⟩,⟨(R u88 (R u84 Z1239 84) 88),(R Z5256 u126 126),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z2050,Z6734,Z2050,Z2050⟩,⟨Z3337,Z7441,Z3337,Z3337⟩⟩,⟨⟨Z397,(R Z4811 u126 126),Z397,Z397⟩,⟨Z1381,Z5601,Z1381,Z1381⟩,⟨(R u43 Z2244 43),(R Z6921 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3585,Z7728,Z3585,Z3585⟩⟩,⟨⟨Z618,(R Z4964 u126 126),Z618,Z618⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R Z5755 u96 96),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨Z2574,Z7102,Z2574,Z2574⟩,Z3826⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4218,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1042,(R Z5140 u78 78),Z1042,Z1042⟩,⟨Z1943,Z6391,Z1943,Z1943⟩,⟨Z2953,(R Z7347 u16 16),Z2953,Z2953⟩⟩,⟨⟨(R Z297 u78 78),(R Z4601 u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1287,Z5279,Z1287,Z1287⟩,⟨(R u56 Z2066 56),(R Z6774 u16 16),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z3399,Z7468,Z3399,Z3399⟩⟩,⟨⟨Z470,Z4853,Z470,Z470⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5641 u126 126),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2324 109),(R Z6950 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3633,(R Z7773 u30 30),Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R Z5002 u96 96),(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨Z1756,Z5796,Z1756,Z1756⟩,⟨(R (R Z2652 u20 20) u60 60),Z7164,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4050 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z5037 u112 112),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨(R u43 Z1804 43),Z6018,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2726 113),(R Z7239 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4451 u112 112),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1121 u24 24) u30 30),(R Z5172 u78 78),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z1986,(R Z6570 u30 30),Z1986,Z1986⟩,⟨(R u45 Z3113 45),(R Z7373 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4741 u96 96),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1330 u30 30),(R Z5452 u126 126),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2155,(R Z6844 u92 92),Z2155,Z2155⟩,⟨Z3464,(R Z7578 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4896 u112 112) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1510,(R Z5685 u126 126),Z1510,Z1510⟩,⟨(R u113 Z2508 113),(R Z7001 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4142 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z908,(R Z5090 u78 78),Z908,Z908⟩,⟨Z1859,(R Z6194 u92 92),Z1859,Z1859⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7300 u16 16),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4515 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1161 23),Z5239,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2029,Z6694,Z2029,Z2029⟩,⟨(R u127 (R (R Z3263 u111 111) u123 123) 127),Z7412,(R u127 (R (R Z3263 u111 111) u123 123) 127),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩⟩,⟨⟨Z383,Z4771,Z383,Z383⟩,⟨Z1358,(R Z5494 u112 112),Z1358,Z1358⟩,⟨(R u43 Z2212 43),Z6878,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3538,Z7623,Z3538,Z3538⟩⟩,⟨⟨Z581,Z4926,Z581,Z581⟩,⟨Z1578,Z5725,Z1578,Z1578⟩,⟨(R u49 Z2531 49),(R Z7061 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3761⟩⟩,⟨⟨⟨Z87,(R (R Z4182 u78 78) u126 126),Z87,Z87⟩,⟨Z982,(R (R Z5122 u78 78) u112 112),Z982,Z982⟩,⟨Z1890,(R Z6270 u16 16),Z1890,Z1890⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7322 u16 16) u92 92),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z270,(R Z4562 u96 96),Z270,Z270⟩,⟨Z1257,Z5261,Z1257,Z1257⟩,⟨Z2054,Z6744,Z2054,Z2054⟩,⟨Z3352,(R Z7447 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z406,Z4832,Z406,Z406⟩,⟨Z1397,(R Z5608 u96 96),Z1397,Z1397⟩,⟨(R u43 Z2251 43),(R Z6925 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3594,(R (R Z7736 u30 30) u92 92),Z3594,Z3594⟩⟩,⟨⟨(R u45 Z628 45),Z4983,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z5762 u96 96),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2588 49),(R (R Z7128 u30 30) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3831⟩⟩,⟨⟨⟨Z156,(R Z4234 u112 112),Z156,Z156⟩,⟨(R u23 Z1057 23),(R (R Z5146 u78 78) u126 126),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1959,Z6418,Z1959,Z1959⟩,⟨(R Z2968 u60 60),(R (R Z7354 u16 16) u92 92),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u23 Z303 23),(R Z4629 u112 112),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1301,(R Z5287 u112 112),Z1301,Z1301⟩,⟨Z2076,(R Z6784 u30 30),Z2076,Z2076⟩,⟨Z3415,(R Z7492 u30 30),Z3415,Z3415⟩⟩,⟨⟨Z475,(R Z4860 u96 96),Z475,Z475⟩,⟨(R Z1487 u30 30),Z5655,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6956,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3641,(R Z7778 u30 30),Z3641,Z3641⟩⟩,⟨⟨(R Z746 u16 16),Z5006,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1771,(R Z5818 u112 112),Z1771,Z1771⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7175 u16 16),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4079,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5058 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1827 107),Z6058,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2745 56),(R Z7255 u92 92),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z185,Z4472,Z185,Z185⟩,⟨(R u88 Z1125 88),(R (R Z5181 u78 78) u126 126),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1991,(R Z6582 u30 30),Z1991,Z1991⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7381 u16 16),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4751 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1340,(R Z5462 u126 126),Z1340,Z1340⟩,⟨(R Z2177 u46 46),(R Z6852 u30 30),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z3489,(R Z7590 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u43 Z519 43),(R Z4909 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1516,(R Z5696 u126 126),Z1516,Z1516⟩,⟨(R u113 Z2515 113),(R Z7005 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4150 u78 78) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z923 84),(R Z5094 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1866,Z6214,Z1866,Z1866⟩,⟨(R u56 Z2793 56),(R Z7305 u16 16),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u65 Z237 65),Z4530,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1165 23),(R Z5245 u126 126),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2038,(R Z6721 u92 92),Z2038,Z2038⟩,⟨Z3320,Z7421,Z3320,Z3320⟩⟩,⟨⟨(R u88 Z387 88),Z4775,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1362,(R Z5588 u96 96),Z1362,Z1362⟩,⟨(R u43 Z2218 43),Z6896,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3555,(R Z7695 u92 92),Z3555,Z3555⟩⟩,⟨⟨(R Z590 u16 16),Z4930,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u23 Z1586 23),Z5732,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u113 Z2551 113),Z7071,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4208,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R Z5129 u78 78),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1913,Z6298,Z1913,Z1913⟩,⟨(R u49 Z2902 49),(R Z7326 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z277,(R Z4567 u96 96),Z277,Z277⟩,⟨Z1275,(R Z5268 u96 96),Z1275,Z1275⟩,⟨Z2058,(R Z6764 u16 16),Z2058,Z2058⟩,⟨Z3372,(R Z7454 u30 30),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z440 65),(R Z4839 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1411 u75 75) u92 92) u123 123),(R (R Z5612 u96 96) u112 112),(R (R (R Z1411 u75 75) u92 92) u123 123),(R (R (R Z1411 u75 75) u92 92) u123 123)⟩,⟨(R u45 Z2311 45),(R Z6930 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3614,(R Z7744 u92 92),Z3614,Z3614⟩⟩,⟨⟨(R u109 Z657 109),Z4991,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5769 u96 96) u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7140 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3843⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4248 u126 126),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1078,(R (R Z5151 u78 78) u96 96),Z1078,Z1078⟩,⟨(R Z1969 u46 46),Z6434,(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨(R u124 Z2975 124),(R (R Z7358 u16 16) u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u23 Z310 23),(R Z4675 u112 112),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1306,(R Z5296 u126 126),Z1306,Z1306⟩,⟨(R (R Z2096 u112 112) u120 120),Z6800,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z3433,(R Z7525 u92 92),Z3433,Z3433⟩⟩,⟨⟨Z483,(R (R Z4866 u96 96) u126 126),Z483,Z483⟩,⟨(R Z1491 u30 30),(R Z5661 u126 126),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6965,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3660,(R Z7784 u30 30),Z3660,Z3660⟩⟩,⟨⟨Z750,(R Z5013 u96 96),Z750,Z750⟩,⟨Z1775,(R Z5838 u112 112),Z1775,Z1775⟩,⟨(R u49 Z2687 49),(R Z7181 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩,(R Z3978 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35314 ok35314)
