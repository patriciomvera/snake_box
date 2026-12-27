import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s33598 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3178789) (lf 155659) (lf 155659)) (node (lf 105014032031887) (lf 819734300642738192) (lf 105014032031887) (lf 105014032031887)) (node (lf 1126002723126591642) (lf 8265096200508301541416) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 680011) (lf 6125057699778824273932) (lf 680011) (lf 680011))) (node (node (lf 110510650499207) (lf 3318163) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318121824421) (lf 927825091356753944) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670170696942895236) (lf 8265069186607118663734) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 9003056024455457079316) (lf 7315726437) (lf 7315726437))) (node (node (lf 87420906365067) (lf 878301993096364056) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228259879) (lf 954849988058529820) (lf 4228259879) (lf 4228259879)) (node (lf 114912724033677) (lf 1062965520066510862) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 7231916400593078714404) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 83418980840616371454885892) (lf 837768497676632116) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7852171315) (lf 8264898036627138740254) (lf 7852171315) (lf 7852171315)) (node (lf 1008921229322190992) (lf 1071972723750453328) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1007731))) (node (node (node (lf 1597587) (lf 3162419) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044227608610) (lf 6862945479326081286160) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11658630516849915559964) (lf 7600896322462261133356) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1126020867216195738) (lf 7010555458514021908492) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 7379454317793297612932) (lf 3457393) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1400875) (lf 7527028270378879615000) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 7600959383852160712768) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 114360350015526) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898509) (lf 98966985670684) (lf 44531361898509) (lf 44531361898509)) (node (lf 11142328842870677880846) (lf 900814488306286620) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 100948774286038799349235726) (lf 14161330214) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449944145) (lf 8707800042780114944038) (lf 7449944145) (lf 7449944145))) (node (node (lf 1677910023) (lf 954863182198259747) (lf 1677910023) (lf 1677910023)) (node (lf 134152566751380) (lf 6863008537417445982238) (lf 134152566751380) (lf 134152566751380)) (node (lf 102762974726248130400632852) (lf 90169080578056) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2023663))) (node (node (node (lf 11074117765) (lf 3260741) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 7379508356586416799760) (lf 1368103) (lf 1368103)) (node (lf 105015911309471) (lf 7822239241346715402292) (lf 105015911309471) (lf 105015911309471)) (node (lf 794719) (lf 91268994875406) (lf 794719) (lf 794719))) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 3020251149) (lf 7600869289869380583448) (lf 3020251149) (lf 3020251149)) (node (lf 8560262138234951729288) (lf 950337595827666952) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 860261) (lf 130853695766576) (lf 860261) (lf 860261))) (node (node (lf 114908697059465) (lf 878294296917508126) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751766697) (lf 918834384642424860) (lf 106114751766697) (lf 106114751766697)) (node (lf 44535523156041) (lf 1062965521542905892) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846332147) (lf 8707908131370195288106) (lf 16846332147) (lf 16846332147))) (node (node (lf 1677893641) (lf 900825483422728227) (lf 1677893641) (lf 1677893641)) (node (lf 9076653868811560468630) (lf 7822338308443889827870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038938879508502) (lf 8707601867903835865096) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3178761))) (node (node (node (lf 10134610055) (lf 3440975) (lf 10134610055) (lf 10134610055)) (node (lf 3288670247) (lf 7600923328666862616592) (lf 3288670247) (lf 3288670247)) (node (lf 46734412161093) (lf 8265096207105371308084) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 8707908115977032499214) (lf 1892581) (lf 1892581))) (node (node (lf 112711552868493) (lf 864780748316999696) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125925) (lf 7527136356769936703512) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336231399437) (lf 950350790235832332) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 130855843250256) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403094675) (lf 810740302842593320) (lf 10403094675) (lf 10403094675)) (node (lf 102816485367955) (lf 954873077803057180) (lf 102816485367955) (lf 102816485367955)) (node (lf 6510223433) (lf 950367285460631602) (lf 6510223433) (lf 6510223433)) (node (lf 1103514964915290292) (lf 9003074054247129382960) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671579275) (lf 1008922875703066708) (lf 10671579275) (lf 10671579275)) (node (lf 11511056562061215858712) (lf 7822239234749645635624) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 5973385241) (lf 78074720927756) (lf 5973385241) (lf 5973385241)) (lf 3178773)))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 1138821) (lf 1138821)) (node (lf 104464276177038) (lf 954842291477118992) (lf 104464276177038) (lf 104464276177038)) (node (lf 532539) (lf 7379508371979579588652) (lf 532539) (lf 532539)) (node (lf 1007643) (lf 7674584201973245181964) (lf 1007643) (lf 1007643))) (node (node (lf 84122371432581) (lf 3473761) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104984289447) (lf 6346391613663047041048) (lf 128104984289447) (lf 128104984289447)) (node (lf 98531217785703672605851654) (lf 7600923351756606799930) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 96768029491236) (lf 7315693605) (lf 7315693605))) (node (node (lf 113810124972175) (lf 864780748853870616) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449600049) (lf 819747494782369820) (lf 7449600049) (lf 7449600049)) (node (lf 130306960629957) (lf 950349691261059092) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 8781442902787499622436) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136283283) (lf 954862082686615587) (lf 117110136283283) (lf 117110136283283)) (node (lf 958517) (lf 7084324430306089467934) (lf 958517) (lf 958517)) (node (lf 696403) (lf 1099005866588143720) (lf 696403) (lf 696403)) (lf 2056427))) (node (node (node (lf 2483101701) (lf 3424567) (lf 2483101701) (lf 2483101701)) (node (lf 95119098552453) (lf 7600815242275805528080) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356211743) (lf 7527136367765052981292) (lf 35738356211743) (lf 35738356211743)) (node (lf 794717) (lf 8707655913298387664908) (lf 794717) (lf 794717))) (node (node (lf 2885787659) (lf 3252619) (lf 2885787659) (lf 2885787659)) (node (lf 129205167022219) (lf 6641602569237720039448) (lf 129205167022219) (lf 129205167022219)) (node (lf 99135164195684672269221896) (lf 7822347334334842257472) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 96768432144426) (lf 7449927719) (lf 7449927719))) (node (node (lf 26939175837705) (lf 102258473984028) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288702993) (lf 1008900880973791260) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300559) (lf 14161526846) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315726385) (lf 7674638261661448142890) (lf 7315726385) (lf 7315726385))) (node (node (lf 10268893331) (lf 864793393975787578) (lf 10268893331) (lf 10268893331)) (node (lf 4228309043) (lf 7600878300367170224158) (lf 4228309043) (lf 4228309043)) (node (lf 9003002018649834406084) (lf 104462731952136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1835200))) (node (node (node (lf 13221798021) (lf 3375433) (lf 13221798021) (lf 13221798021)) (node (lf 127004935774343) (lf 7084369458605781860368) (lf 127004935774343) (lf 127004935774343)) (node (lf 864796144299327646) (lf 7527109350565335220276) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 12986944728738600517712) (lf 107761669537806) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143965709) (lf 878285499884830736) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055082509) (lf 7084369463003828371480) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 950356287525617672) (lf 5302231115) (lf 5302231115)) (node (lf 7047028777) (lf 134152364916786) (lf 7047028777) (lf 7047028777))) (node (node (lf 114910844559501) (lf 837756396002107422) (lf 114910844559501) (lf 114910844559501)) (node (lf 105564995944616) (lf 864793387331960860) (lf 105564995944616) (lf 105564995944616)) (node (lf 53331750412361) (lf 950367284655325222) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056519836713138) (lf 8560145030894435418160) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84122707067016) (lf 918841539252813888) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362526745) (lf 6862963506918730334248) (lf 4362526745) (lf 4362526745)) (node (lf 1777815) (lf 7010528434717234380808) (lf 1777815) (lf 1777815)) (lf 3178765))) (node (node (node (lf 13356032135) (lf 3375445) (lf 13356032135) (lf 13356032135)) (node (lf 7046766631) (lf 8265042144118633463824) (lf 7046766631) (lf 7046766631)) (node (lf 97926681115943859833552900) (lf 7600896327959819272246) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 104463537258516) (lf 1876131) (lf 1876131))) (node (node (lf 7527046280383705464964) (lf 1008913528579162128) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 7822320290746845429784) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551661581) (lf 1044951121422778380) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 134155988795496) (lf 16040943819) (lf 16040943819))) (node (node (lf 7748434236364146507923) (lf 837761900606865448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133602945163411) (lf 954876376337989660) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858317001) (lf 1071972721737187378) (lf 114912858317001) (lf 114912858317001)) (node (lf 974951) (lf 9003056047545201262654) (lf 974951) (lf 974951))) (node (node (lf 837756402512576650) (lf 6198790635077291409424) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 3959840811) (lf 7527109343968265453608) (lf 3959840811) (lf 3959840811)) (node (lf 729161) (lf 6493920523659648335884) (lf 729161) (lf 729161)) (lf 3490073)))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 6641539514444890226704) (lf 352291) (lf 352291)) (node (lf 483357) (lf 6863008545114027376684) (lf 483357) (lf 483357)) (node (lf 2056413) (lf 8560036924712169029644) (lf 2056413) (lf 2056413))) (node (node (lf 110512261111941) (lf 3162467) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104447385737) (lf 7084261376612771282968) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503843527) (lf 7600959380553625829434) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 114360215797796) (lf 15906709733) (lf 15906709733))) (node (node (lf 7600770206283894702214) (lf 927848735823216664) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7449436199) (lf 918826688060915740) (lf 7449436199) (lf 7449436199)) (node (lf 8707854109071898132676) (lf 950363984912433172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909415) (lf 8707800041680603316260) (lf 909415) (lf 909415))) (node (node (lf 117110136283269) (lf 837769597188259894) (lf 117110136283269) (lf 117110136283269)) (node (lf 7852171301) (lf 6715425577628246376478) (lf 7852171301) (lf 7852171301)) (node (lf 1990867) (lf 6051162634893771505672) (lf 1990867) (lf 1990867)) (lf 1007733))) (node (node (node (lf 4630618117) (lf 3244349) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 6715389541134645952528) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228341791) (lf 7527172396562072010796) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 8707718963693170966540) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 1053944578863022218) (lf 7527046284777389129752) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107132035269) (lf 8265060189303468556360) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 114360618450986) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035244958226898321416) (lf 107215269134364) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 401449) (lf 900818886352863260) (lf 401449) (lf 401449)) (node (lf 131405532717199) (lf 15839420524) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657385143260479536) (lf 9002803834970951778346) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10671546515) (lf 900827140340645946) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730988573316399126) (lf 7379535385880762466334) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002017000365523092) (lf 129751499767816) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3252619))) (node (node (node (lf 2617319431) (lf 3490121) (lf 2617319431) (lf 2617319431)) (node (lf 1035920284480454790) (lf 7084387473004291375120) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 532529) (lf 7379562419573154644020) (lf 532529) (lf 532529)) (node (lf 1585320401457315920) (lf 130851414065166) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 81000834017446539126980612) (lf 810727101253836816) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3020201997) (lf 8264961083723387158552) (lf 3020201997) (lf 3020201997)) (node (lf 15772262603) (lf 1044951121154342920) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542568) (lf 129755123646526) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7674638247921714299016) (lf 864780749256523806) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 864788446778294416) (lf 954865381221548060) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 53331750412305) (lf 1071972720931880998) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852433461) (lf 8707746005082144538672) (lf 7852433461) (lf 7852433461))) (node (node (lf 118757524684936) (lf 1008913531800387648) (lf 118757524684936) (lf 118757524684936)) (node (lf 450585) (lf 6862999535715749363752) (lf 450585) (lf 450585)) (node (lf 2023623) (lf 8707628889501600137224) (lf 2023623) (lf 2023623)) (lf 3326221))) (node (node (node (lf 22541666230281) (lf 3490133) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727649128485) (lf 756688302966538264) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377215173) (lf 7527136373262611120182) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 134150351650836) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 878294296514854936) (lf 1171471) (lf 1171471)) (node (lf 8707655931444491223180) (lf 774706000279355420) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 950340894765252622) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 6494001601647080685604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46731190509587) (lf 927848736896958504) (lf 46731190509587) (lf 46731190509587)) (node (lf 8929061901273685835922) (lf 6641584558137745408030) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858284177) (lf 1071972722542493758) (lf 114912858284177) (lf 114912858284177)) (node (lf 2023655) (lf 8781695128555888640080) (lf 2023655) (lf 2023655))) (node (node (lf 10478164980977407000588) (lf 6862873421732043227152) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911211163) (lf 7379562412976084877352) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368585) (lf 96766418878476) (lf 14564368585) (lf 14564368585)) (lf 3440925)))) (node (node (node (node (lf 1204363) (lf 3260715) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 7379409277394614468624) (lf 1400995) (lf 1400995)) (node (lf 532509) (lf 8264961094718503436332) (lf 532509) (lf 532509)) (node (lf 1728667) (lf 7674611223571009454092) (lf 1728667) (lf 1728667))) (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 6715371531134182948888) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120453701) (lf 7822338323837052616762) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 134151425392676) (lf 16443613413) (lf 16443613413))) (node (node (lf 927828394254614662) (lf 92369915805724) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4228177935) (lf 810742494416699420) (lf 4228177935) (lf 4228177935)) (node (lf 8707854107422429315212) (lf 1062965520469164052) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877774) (lf 9003056033251550101540) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 954862087049461892) (lf 900819991971561526) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322573461) (lf 7527082316872943042590) (lf 134702322573461) (lf 134702322573461)) (node (lf 51132995510293) (lf 6272532570977943535624) (lf 51132995510293) (lf 51132995510293)) (lf 1711434936395595868))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113757855906) (lf 7527046280379342618640) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575611) (lf 7084369478396991160372) (lf 12953575611) (lf 12953575611)) (node (lf 15101305045) (lf 8781587004781436207116) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131661) (lf 6862999526919656341528) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906121) (lf 8265096220299510841420) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 104465416306736) (lf 15503777959) (lf 15503777959))) (node (node (lf 79724190736521) (lf 113262784528412) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288703017) (lf 1008905279020367900) (lf 3288703017) (lf 3288703017)) (node (lf 1071971074416656526) (lf 950356289404665892) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1990771) (lf 8560172049193664806954) (lf 1990771) (lf 1990771))) (node (node (lf 12282159239) (lf 954865386523361338) (lf 12282159239) (lf 12282159239)) (node (lf 1107989974220161190) (lf 7379562407478526738462) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 679959) (lf 6272631650169745866760) (lf 679959) (lf 679959)) (lf 3326211))) (node (node (node (lf 9597689991) (lf 3457357) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663461) (lf 7822257235954015617040) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 7822320306140008218676) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 8560226076996030562318) (lf 843877) (lf 843877))) (node (node (lf 112709673787531) (lf 819744752043212816) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390292645) (lf 7600896311467144855576) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772246155) (lf 950337596096102412) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 129755526299716) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 954870333990141982) (lf 1204243) (lf 1204243)) (node (lf 92487031319405306755432466) (lf 927847081589604380) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535388905489) (lf 950373882396278832) (lf 44535388905489) (lf 44535388905489)) (node (lf 134706416615636) (lf 8707908134668730171440) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1946378259) (lf 954875284275494988) (lf 1946378259) (lf 1946378259)) (node (lf 4362412057) (lf 6863008542915004121128) (lf 4362412057) (lf 4362412057)) (node (lf 1777753) (lf 8560081958509419560968) (lf 1777753) (lf 1777753)) (lf 3457297))) (node (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288670217) (lf 837753097467166744) (lf 3288670217) (lf 3288670217)) (node (lf 117111747289221) (lf 7822320307239519846454) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 8707664924895688933396) (lf 1990851) (lf 1990851))) (node (node (lf 5301739535) (lf 810731500307120152) (lf 5301739535) (lf 5301739535)) (node (lf 3288686631) (lf 864777994168942620) (lf 3288686631) (lf 3288686631)) (node (lf 130305886871749) (lf 950356287928270862) (lf 130305886871749) (lf 130305886871749)) (node (lf 893005) (lf 7674611236765148987428) (lf 893005) (lf 893005))) (node (node (lf 46732801155093) (lf 878307491996762156) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187605) (lf 7379454321087469649950) (lf 3557187605) (lf 3557187605)) (node (lf 123709085556881) (lf 1071972722945146948) (lf 123709085556881) (lf 123709085556881)) (node (lf 974953) (lf 8781713156148537688168) (lf 974953) (lf 974953))) (node (node (lf 10551960982613777399822) (lf 711647907975233552) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 855786745484361882) (lf 8265042157312772997160) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564270233) (lf 127552744914956) (lf 14564270233) (lf 14564270233)) (lf 3408159))))) (node (node (node (node (node (lf 548883) (lf 3195173) (lf 548883) (lf 548883)) (node (lf 87421510402190) (lf 837748699420655632) (lf 87421510402190) (lf 87421510402190)) (node (lf 9224227823600260169882) (lf 6715425585324827770924) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007699) (lf 6272631652368769122316) (lf 1007699) (lf 1007699))) (node (node (lf 92919001325703) (lf 3375457) (lf 92919001325703) (lf 92919001325703)) (node (lf 92919941079177) (lf 954846689523630104) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172895966150788) (lf 8265096208204882935862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 9003074038853966594068) (lf 7047258181) (lf 7047258181))) (node (node (lf 113809185431691) (lf 837759151089598488) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288653839) (lf 1008893184392282140) (lf 3288653839) (lf 3288653839)) (node (lf 130306960662733) (lf 1071972719321268238) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307497500845) (lf 7674638258362913259556) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 83418980840616371656237060) (lf 878304193998700596) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64324987412501) (lf 6641602572536254922782) (lf 64324987412501) (lf 64324987412501)) (node (lf 1008921229322158224) (lf 1098994321514725456) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1007723))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 7084306408210998558736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 7822257251347178405932) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 7231916387398939181068) (lf 1810525) (lf 1810525))) (node (node (lf 7379454317793767399558) (lf 3482023) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 90068884532266470469812234) (lf 7600815246673852039192) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729259970569) (lf 7822320312737077985344) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 127554489745446) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854089) (lf 107214463729692) (lf 26939175854089) (lf 26939175854089)) (node (lf 11142328850567661961230) (lf 918828887084204060) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 100949364644900102929465358) (lf 14161362986) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449944113) (lf 8707908129171172032550) (lf 7449944113) (lf 7449944113))) (node (node (lf 2080563219) (lf 954863182198366262) (lf 2080563219) (lf 2080563219)) (node (lf 1098977826827436180) (lf 7084369466302363254814) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134704738771093) (lf 91268592222216) (lf 134704738771093) (lf 134704738771093)) (lf 1958079))) (node (node (node (lf 13221601413) (lf 3293509) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 7527082309176361648144) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819325111) (lf 8264961099116549947444) (lf 12819325111) (lf 12819325111)) (node (lf 778319) (lf 93468018163726) (lf 778319) (lf 778319))) (node (node (lf 15944059559947) (lf 3506557) (lf 15944059559947) (lf 15944059559947)) (node (lf 7315234859) (lf 7822230218754297856024) (lf 7315234859) (lf 7315234859)) (node (lf 8560262142083443769480) (lf 950340894362599432) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 860233) (lf 104465550524466) (lf 860233) (lf 860233))) (node (node (lf 114910844559503) (lf 878300893987373086) (lf 114910844559503) (lf 114910844559503)) (node (lf 97318390276241) (lf 927841584031383580) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750412365) (lf 1071972720797663268) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 9003056036550084984874) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573011789929414664) (lf 900825489529700416) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3691421721) (lf 8265096195010743402526) (lf 3691421721) (lf 3691421721)) (node (lf 1777875) (lf 6494001586253917896712) (lf 1777875) (lf 1777875)) (lf 3211529))) (node (node (node (lf 11208351879) (lf 3457359) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663433) (lf 7822284257551779889168) (lf 26940786663433) (lf 26940786663433)) (node (lf 55531042054213) (lf 7084387493895012302902) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925349) (lf 9003056021156922195982) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835717) (lf 878307490117713936) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125901) (lf 7600923333064909127704) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162629) (lf 950356287794053132) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 134154378182736) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 810740296400142376) (lf 12013707411) (lf 12013707411)) (node (lf 133603213615283) (lf 1008916274136809500) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750363153) (lf 950373882530496562) (lf 53331750363153) (lf 53331750363153)) (node (lf 134705476960436) (lf 8560226103384309628990) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 12550660251) (lf 1008922877850550356) (lf 12550660251) (lf 12550660251)) (node (lf 1531963) (lf 8264961092519480180776) (lf 1531963) (lf 1531963)) (node (lf 6510288969) (lf 9002650696090946486284) (lf 6510288969) (lf 6510288969)) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1204357) (lf 1204357)) (node (lf 855771350710796430) (lf 1008885487810871312) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 483381) (lf 7527082324569524437036) (lf 483381) (lf 483381)) (node (lf 104576584825608356753915930) (lf 8560027917512914272268) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110510650499205) (lf 3490145) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447402121) (lf 6641539518842936737816) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893181639) (lf 7822284280641524072506) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 97867541135396) (lf 7852564549) (lf 7852564549))) (node (node (lf 113810124955787) (lf 864774695835664408) (lf 113810124955787) (lf 113810124955787)) (node (lf 7449485327) (lf 837761893560287260) (lf 7449485327) (lf 7449485327)) (node (lf 121509793800333) (lf 950350790772703252) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307833036972) (lf 7674728330355460833316) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 99516071190661) (lf 954862082686738484) (lf 99516071190661) (lf 99516071190661)) (node (lf 7852171301) (lf 7379472335485979164702) (lf 7852171301) (lf 7852171301)) (node (lf 679955) (lf 1071986467847127148) (lf 679955) (lf 679955)) (lf 2056379))) (node (node (node (lf 4630585349) (lf 3178809) (lf 4630585349) (lf 4630585349)) (node (lf 125905692598437) (lf 7822176171160722800656) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592287) (lf 7600923344060025405484) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 8781442889593360089100) (lf 6510321693) (lf 6510321693))) (node (node (lf 2885804043) (lf 3375481) (lf 2885804043) (lf 2885804043)) (node (lf 837764100167843978) (lf 6715389545532692463640) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99135754491495030974873608) (lf 8265069192104676802624) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16040927463) (lf 97867943788586) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361882121) (lf 102265520603164) (lf 44531361882121) (lf 44531361882121)) (node (lf 401453) (lf 819754091852234780) (lf 401453) (lf 401453)) (node (lf 131405666967751) (lf 14161576004) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315529777) (lf 8560081977201117233194) (lf 7315529777) (lf 7315529777))) (node (node (lf 10671562903) (lf 878307492936286266) (lf 10671562903) (lf 10671562903)) (node (lf 3691405351) (lf 7822239229252087496734) (lf 3691405351) (lf 3691405351)) (node (lf 8117540287063797563540) (lf 107761266884616) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3162371))) (node (node (node (lf 7231862348606289805445) (lf 3408201) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875298439) (lf 7379517363785671557136) (lf 127005875298439) (lf 127005875298439)) (node (lf 1581121) (lf 7600896326860307644468) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 114358739402766) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42334217707533) (lf 107212047613968) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288702989) (lf 7527091320773662916632) (lf 3288702989) (lf 3288702989)) (node (lf 5167996939) (lf 950357387037261832) (lf 5167996939) (lf 5167996939)) (node (lf 128108608430249) (lf 107764890763326) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 114910844559497) (lf 837759151492251678) (lf 114910844559497) (lf 114910844559497)) (node (lf 97318323159184) (lf 900822184887795740) (lf 97318323159184) (lf 97318323159184)) (node (lf 5436465225) (lf 950373881725190182) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 9002866888664269963312) (lf 2007157) (lf 2007157))) (node (node (lf 972861642219094152) (lf 927848738507571264) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 532535) (lf 7084324435803647606824) (lf 532535) (lf 532535)) (node (lf 1728711) (lf 7231889363602151653384) (lf 1728711) (lf 1728711)) (lf 3195149))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 7600977371862391160848) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747322053) (lf 7822257256844736544822) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 114359142055956) (lf 1925351) (lf 1925351))) (node (node (lf 918828891648401546) (lf 107212584484888) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130303739076749) (lf 7822338305145354944536) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 1062965519932293132) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 130857722298476) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220629) (lf 878304193193394216) (lf 1220629) (lf 1220629)) (node (lf 6863008549520194945170) (lf 1008919572671741980) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085573325) (lf 1098994319501459506) (lf 123709085573325) (lf 123709085573325)) (node (lf 974903) (lf 8707800059272789360708) (lf 974903) (lf 974903))) (node (node (lf 1946378261) (lf 6346364587667236257808) (lf 1946378261) (lf 1946378261)) (node (lf 105015911276715) (lf 7600896320263237877800) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973286937) (lf 90169349013516) (lf 5973286937) (lf 5973286937)) (lf 3522841)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 6715326490739862650896) (lf 417827) (lf 417827)) (node (lf 4362510381) (lf 7084369473998944649260) (lf 4362510381) (lf 4362510381)) (node (lf 1810587) (lf 6494019602851450667020) (lf 1810587) (lf 1810587))) (node (node (lf 92919001391241) (lf 3228003) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104984289417) (lf 7822131139562495524888) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893165191) (lf 7822320309438543102010) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 127554355527716) (lf 16443580645) (lf 16443580645))) (node (node (lf 927820697673220230) (lf 954870333587488792) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4228210703) (lf 927833887449874460) (lf 4228210703) (lf 4228210703)) (node (lf 8117504253868195217548) (lf 950367283447365652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909391) (lf 8781587017975575740452) (lf 909391) (lf 909391))) (node (node (lf 810731505810817156) (lf 878304194132918326) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7852171285) (lf 6862999530218191224862) (lf 7852171285) (lf 7852171285)) (node (lf 1728659) (lf 6124949611188743929864) (lf 1728659) (lf 1728659)) (lf 1007725))) (node (node (node (lf 4630683653) (lf 3277117) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 6862963493724590800912) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309023) (lf 7822338316140471222316) (lf 4228309023) (lf 4228309023)) (node (lf 761933) (lf 9002866868873060663308) (lf 761933) (lf 761933))) (node (node (lf 13624254603) (lf 3473785) (lf 13624254603) (lf 13624254603)) (node (lf 1417261) (lf 7822194189957278826520) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 7822347338732888768584) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 127554758180906) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090457605750796) (lf 109964249595932) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362477585) (lf 918833285130780700) (lf 4362477585) (lf 4362477585)) (node (lf 131405532684431) (lf 15973638254) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657385143260282928) (lf 7674701312056231444522) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 12282159251) (lf 918841538850160698) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 7527109338470707314718) (lf 105015642841255) (lf 105015642841255)) (node (lf 729159) (lf 130851011411976) (lf 729159) (lf 729159)) (lf 3260675))) (node (node (node (lf 1543626759) (lf 3375437) (lf 1543626759) (lf 1543626759)) (node (lf 8486322021408760414342) (lf 7379535378184181071888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575601) (lf 7527136372163099492404) (lf 12953575601) (lf 12953575601)) (node (lf 15101305041) (lf 134149948997646) (lf 15101305041) (lf 15101305041))) (node (node (lf 81000834017453136196747268) (lf 810727102260609040) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7315234853) (lf 7084387477402337886232) (lf 7315234853) (lf 7315234853)) (node (lf 13758980235) (lf 1062965519663857672) (lf 13758980235) (lf 13758980235)) (node (lf 1049465172316979368) (lf 130854635290686) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 936845489248256140) (lf 878307491057238046) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1466419) (lf 1008908577555300380) (lf 1466419) (lf 1466419)) (node (lf 5436465169) (lf 1098994318696153126) (lf 5436465169) (lf 5436465169)) (node (lf 7852433461) (lf 8560226095687728234544) (lf 7852433461) (lf 7852433461))) (node (node (lf 118757524668552) (lf 927851487487967304) (lf 118757524668552) (lf 118757524668552)) (node (lf 532533) (lf 7084360464600666636328) (lf 532533) (lf 532533)) (node (lf 1630359) (lf 7010555456314998652936) (lf 1630359) (lf 1630359)) (lf 3375377))) (node (node (node (lf 40133852274697) (lf 3539285) (lf 40133852274697) (lf 40133852274697)) (node (lf 2751766537) (lf 774702701744455704) (lf 2751766537) (lf 2751766537)) (node (lf 117111478853765) (lf 7600923349557583544374) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 8560027921910960783380) (lf 1990891) (lf 1990891))) (node (node (lf 1140973579) (lf 878296495538143256) (lf 1140973579) (lf 1140973579)) (node (lf 1062946280693907596) (lf 810734797835190300) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344827939109294114897932) (lf 14161133582) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 8560036937906308562980) (lf 1941613) (lf 1941613))) (node (node (lf 15944596496389) (lf 1008913530189774888) (lf 15944596496389) (lf 15944596496389)) (node (lf 1482805) (lf 6715371534432717832222) (lf 1482805) (lf 1482805)) (node (lf 123709085573265) (lf 950373883738456132) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023607) (lf 9003056057440805912656) (lf 2023607) (lf 2023607))) (node (node (lf 1302559) (lf 7084234350616960499728) (lf 1302559) (lf 1302559)) (node (lf 138001528610987) (lf 7527136365566029725736) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368537) (lf 104463000387596) (lf 14564368537) (lf 14564368537)) (lf 3473693)))) (node (node (node (node (lf 1335435) (lf 3326251) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 7822131135164449013776) (lf 1466531) (lf 1466531)) (node (lf 434221) (lf 7084387488397454164012) (lf 434221) (lf 434221)) (node (lf 2056395) (lf 8560054939110678544396) (lf 2056395) (lf 2056395))) (node (node (lf 6198790635083801870468) (lf 3375473) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044928033423917192) (lf 6862945483724127797272) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259987013) (lf 7822347331036307374138) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 93469628776486) (lf 15906676933) (lf 15906676933))) (node (node (lf 1187857) (lf 107213658325020) (lf 1187857) (lf 1187857)) (node (lf 7449600039) (lf 819749693805658140) (lf 7449600039) (lf 7449600039)) (node (lf 8707854109071898083468) (lf 1071972719723921428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976937) (lf 8560054953404329705510) (lf 7449976937) (lf 7449976937))) (node (node (lf 954862087250813060) (lf 918841538581725238) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702322458773) (lf 7600869293167915466782) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 6493893499862860808200) (lf 64327135043605) (lf 64327135043605)) (lf 2056439))) (node (node (node (lf 11074084997) (lf 3178821) (lf 11074084997) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 6715425569931664982032) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691372703) (lf 7379517383576880857140) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305037) (lf 8707908114877520871436) (lf 15101305037) (lf 15101305037))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 59926672416811) (lf 7084360455804573614104) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769540) (lf 116010288668720) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 114361021104176) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 97316511015053) (lf 116559171977244) (lf 97316511015053) (lf 97316511015053)) (node (lf 3288702993) (lf 837769590141796380) (lf 3288702993) (lf 3288702993)) (node (lf 1071971074416623758) (lf 950363985986175012) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7852679219) (lf 8560226092389193351210) (lf 7852679219) (lf 7852679219))) (node (node (lf 6715326495144419672198) (lf 954865381221621818) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1107989974220161174) (lf 7527136360068471586846) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 974919) (lf 6493992579054663139336) (lf 974919) (lf 974919)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3539277) (lf 10134560903) (lf 10134560903)) (node (lf 2751782949) (lf 8264979093723850162192) (lf 2751782949) (lf 2751782949)) (node (lf 1630403) (lf 7822338320538517733428) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 8707800029585975410702) (lf 876645) (lf 876645))) (node (node (lf 112711552835723) (lf 819734301515366416) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390292621) (lf 7822257240352062128152) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634004080183119200394) (lf 950340894631034892) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 134153572876356) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422724115) (lf 1008913529518686238) (lf 3422724115) (lf 3422724115)) (node (lf 102816619602099) (lf 954868679756480540) (lf 102816619602099) (lf 102816619602099)) (node (lf 6510223437) (lf 1062965522348212272) (lf 6510223437) (lf 6510223437)) (node (lf 134706416615604) (lf 8781695110963702595632) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 3959660571) (lf 1008918479804039244) (lf 3959660571) (lf 3959660571)) (node (lf 532521) (lf 7084369471799921393704) (lf 532521) (lf 532521)) (node (lf 6510288981) (lf 8707745983091911983112) (lf 6510288981) (lf 6510288981)) (lf 3490065))) (node (node (node (lf 79791760605869319544422404) (lf 3359067) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7046832169) (lf 864774695634042904) (lf 7046832169) (lf 7046832169)) (node (lf 8412670172896167502018) (lf 7822338321638029361206) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990819) (lf 8560226080294565445652) (lf 1990819) (lf 1990819))) (node (node (lf 2080497675) (lf 878300893584719896) (lf 2080497675) (lf 2080497675)) (node (lf 4228259883) (lf 900806791724777500) (lf 4228259883) (lf 4228259883)) (node (lf 130305886871693) (lf 950357387439915022) (lf 130305886871693) (lf 130305886871693)) (node (lf 892973) (lf 8560054952304818077732) (lf 892973) (lf 892973))) (node (node (lf 46731190509573) (lf 918841537910636588) (lf 46731190509573) (lf 46731190509573)) (node (lf 7852171315) (lf 7527028273677414498334) (lf 7852171315) (lf 7852171315)) (node (lf 123709085524113) (lf 1098994320709419076) (lf 123709085524113) (lf 123709085524113)) (node (lf 958569) (lf 9003074085033454960744) (lf 958569) (lf 958569))) (node (node (lf 10551960982613777367054) (lf 756683904920027152) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1126004372998078634) (lf 7822338313941447966760) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1008925627771322520) (lf 129751768203276) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3440927))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 104464276209814) (lf 864770297587531792) (lf 104464276209814) (lf 104464276209814)) (node (lf 4362559533) (lf 6862999537914772619308) (lf 4362559533) (lf 4362559533)) (node (lf 1007691) (lf 6493992581253686394892) (lf 1007691) (lf 1007691))) (node (node (lf 110511187370119) (lf 3408225) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447402149) (lf 1008889885857382424) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 7379562422871689527354) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 91270471270436) (lf 7047258149) (lf 7047258149))) (node (node (lf 87420906365063) (lf 878304192119652376) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449485351) (lf 774711497837576220) (lf 7449485351) (lf 7449485351)) (node (lf 121510062301325) (lf 1098994317085540366) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307833233612) (lf 8560081973902582349860) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 99516071190675) (lf 864790095440904244) (lf 99516071190675) (lf 99516071190675)) (node (lf 434213) (lf 6715389548831227346974) (lf 434213) (lf 434213)) (node (lf 1008921229187940496) (lf 1062977069569114216) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1007675))) (node (node (node (lf 872488965) (lf 3227955) (lf 872488965) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 7379454313390888255504) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592315) (lf 8264979109117012951084) (lf 4362592315) (lf 4362592315)) (node (lf 6510321749) (lf 7674638245168773726220) (lf 6510321749) (lf 6510321749))) (node (node (lf 7379454317793767399556) (lf 3506545) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 102815948431499) (lf 7822176175558769311768) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729796874249) (lf 7600977398250670227520) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 129753513033766) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898505) (lf 100066497314844) (lf 44531361898505) (lf 44531361898505)) (node (lf 11142328850567661928462) (lf 927836086473162780) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 100949364644900102929432590) (lf 14161412144) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449747505) (lf 7010555475006696325162) (lf 7449747505) (lf 7449747505))) (node (node (lf 2080563207) (lf 954870335600754742) (lf 2080563207) (lf 2080563207)) (node (lf 134152566636692) (lf 7379517371482252951582) (lf 134152566636692) (lf 134152566636692)) (node (lf 134705007206549) (lf 93467615510536) (lf 134705007206549) (lf 134705007206549)) (lf 137455464202430))) (node (node (node (lf 11074183301) (lf 3342661) (lf 11074183301) (lf 11074183301)) (node (lf 100616656707719) (lf 7822230214356251344912) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819325087) (lf 7084387492795500675124) (lf 12819325087) (lf 12819325087)) (node (lf 778271) (lf 96766553096206) (lf 778271) (lf 778271))) (node (node (lf 15944059559941) (lf 3383707) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403964941) (lf 8264952076524132401176) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443753096) (lf 14161084424) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 860201) (lf 114361155321906) (lf 860201) (lf 860201))) (node (node (lf 97316510998665) (lf 819744752982736926) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751766673) (lf 954863182198259740) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465229) (lf 950356289538883622) (lf 5436465229) (lf 5436465229)) (node (lf 16577880243) (lf 7231979457584931782704) (lf 16577880243) (lf 16577880243))) (node (node (lf 84122774184073) (lf 900827140743299136) (lf 84122774184073) (lf 84122774184073)) (node (lf 450613) (lf 6641602578033813061672) (lf 450613) (lf 450613)) (node (lf 1777863) (lf 8560036922513145774088) (lf 1777863) (lf 1777863)) (lf 3293449))) (node (node (node (lf 13355835527) (lf 3490127) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128487) (lf 7527172381168909221904) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681079912863791333380) (lf 7379535399074901999670) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 90169885884436) (lf 1990885) (lf 1990885))) (node (node (lf 774698310208405636) (lf 900827137522073616) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390243469) (lf 7822284261949826400280) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 950357387305697292) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 129757942218856) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 819747502097350696) (lf 12013723795) (lf 12013723795)) (node (lf 102816619585683) (lf 927853678659469340) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436416017) (lf 1044951123972915250) (lf 5436416017) (lf 5436416017)) (node (lf 2023543) (lf 8707800055974254477374) (lf 2023543) (lf 2023543))) (node (node (lf 12550627475) (lf 684626310076760080) (lf 12550627475) (lf 12550627475)) (node (lf 4228341811) (lf 7084387486198430908456) (lf 4228341811) (lf 4228341811)) (node (lf 794713) (lf 81373255860236) (lf 794713) (lf 794713)) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 6198817656675055681552) (lf 303139) (lf 303139)) (node (lf 3959791645) (lf 7822230229749414133804) (lf 3959791645) (lf 3959791645)) (node (lf 1810643) (lf 8707601870102859120652) (lf 1810643) (lf 1810643))) (node (node (lf 92919001325701) (lf 3514795) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121808009) (lf 6715326495137909162008) (lf 97318121808009) (lf 97318121808009)) (node (lf 15503794375) (lf 8265006138411358617658) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 104464611000356) (lf 7852564517) (lf 7852564517))) (node (node (lf 113810124955783) (lf 878307490654584856) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228210727) (lf 864783491727163420) (lf 4228210727) (lf 4228210727)) (node (lf 130305886822541) (lf 950356288330924052) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307430383788) (lf 8560172045895129923620) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 117108257235077) (lf 954870335466537012) (lf 117108257235077) (lf 117108257235077)) (node (lf 7852171285) (lf 7822194193255813709854) (lf 7852171285) (lf 7852171285)) (node (lf 1745107) (lf 1099008065611399276) (lf 1745107) (lf 1745107)) (lf 16846315707))) (node (node (node (lf 1409392645) (lf 3211577) (lf 1409392645) (lf 1409392645)) (node (lf 99517145063557) (lf 8264898028930557345808) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228341815) (lf 7822284272944942678060) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 9002803818478277361676) (lf 6241820749) (lf 6241820749))) (node (node (lf 9597722763) (lf 3408249) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578930204834) (lf 6862963498122637312024) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99135754527527676485877768) (lf 8265096213702441074752) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577798375) (lf 104465013653546) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398541) (lf 107214866432028) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362477609) (lf 837768490630152220) (lf 4362477609) (lf 4362477609)) (node (lf 131405666967695) (lf 14161674320) (lf 131405666967695) (lf 131405666967695)) (node (lf 7047094321) (lf 8707655929791062081578) (lf 7047094321) (lf 7047094321))) (node (node (lf 10268893319) (lf 900822184887795747) (lf 10268893319) (lf 10268893319)) (node (lf 7986405427) (lf 8264961087021922041886) (lf 7986405427) (lf 7986405427)) (node (lf 9003002018649834406036) (lf 114358336749576) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195139))) (node (node (node (lf 1105927) (lf 3424585) (lf 1105927) (lf 1105927)) (node (lf 819747502366670982) (lf 7822239221555506102288) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 532543) (lf 7822257255745224917044) (lf 532543) (lf 532543)) (node (lf 1585320401457348696) (lf 127552879132686) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42334217805837) (lf 756694357259911184) (lf 42334217805837) (lf 42334217805837)) (node (lf 7315267629) (lf 7600878297068635340824) (lf 7315267629) (lf 7315267629)) (node (lf 7181295691) (lf 950363984107126792) (lf 7181295691) (lf 7181295691)) (node (lf 128108474212521) (lf 114361960628286) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 792713258540826760) (lf 837756396606275614) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105564995944592) (lf 918836583665713180) (lf 105564995944592) (lf 105564995944592)) (node (lf 44535523123217) (lf 1044951123167608870) (lf 44535523123217) (lf 44535523123217)) (node (lf 958549) (lf 7674728336952530599984) (lf 958549) (lf 958549))) (node (node (lf 118757524684948) (lf 954868685058244672) (lf 118757524684948) (lf 118757524684948)) (node (lf 3691323417) (lf 8264916056523206393896) (lf 3691323417) (lf 3691323417)) (node (lf 2023635) (lf 7674611221371986198536) (lf 2023635) (lf 2023635)) (lf 3244301))) (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (node (lf 3288670245) (lf 8265096187314162008080) (lf 3288670245) (lf 3288670245)) (node (lf 125907840344261) (lf 8264979114614571089974) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 127553281785876) (lf 1990887) (lf 1990887))) (node (node (lf 918828891447050372) (lf 878288798956634136) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 792728653582860428) (lf 8265096191712208519192) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344237589254090412032012) (lf 1071972719187050508) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250155) (lf 134156257230956) (lf 16846250155) (lf 16846250155))) (node (node (lf 15944596496403) (lf 864783498371137576) (lf 15944596496403) (lf 15944596496403)) (node (lf 8929043885775664726162) (lf 1008922871206674460) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912858316945) (lf 950373883335802942) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023667) (lf 8707908145663846449220) (lf 2023667) (lf 2023667))) (node (node (lf 1946378253) (lf 6641512492847125954576) (lf 1946378253) (lf 1946378253)) (node (lf 105015911276699) (lf 7822257249148155150376) (lf 105015911276699) (lf 105015911276699)) (node (lf 729113) (lf 91268860657676) (lf 729113) (lf 729113)) (lf 3375389)))) (node (node (node (node (lf 1335431) (lf 3162411) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 6862900443329807499280) (lf 1351843) (lf 1351843)) (node (lf 532533) (lf 7379517379178834346028) (lf 532533) (lf 532533)) (node (lf 1728715) (lf 7010528436916257636364) (lf 1728715) (lf 1728715))) (node (node (lf 110511187435657) (lf 3309923) (lf 110511187435657) (lf 110511187435657)) (node (lf 792726454291169416) (lf 6346436649659320827928) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8486430125394151096454) (lf 8265042167208377647162) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 129753378816036) (lf 15638241477) (lf 15638241477))) (node (node (lf 927828394321764490) (lf 1008913529116033048) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7449600043) (lf 954855485616750620) (lf 7449600043) (lf 7449600043)) (node (lf 8707800064226900869260) (lf 950373880517230612) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943823) (lf 8707908128071660404772) (lf 16040943823) (lf 16040943823))) (node (node (lf 954846693886673028) (lf 864791194952532022) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 99517816152213) (lf 7084360459103108497438) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 8559919828922833928200) (lf 1744981) (lf 1744981)) (lf 958573))) (node (node (node (lf 4630814725) (lf 3309885) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 7084324422609508073488) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691405495) (lf 8265060173910305767468) (lf 106115691405495) (lf 106115691405495)) (node (lf 6241755165) (lf 8560226075896518934540) (lf 6241755165) (lf 6241755165))) (node (node (lf 10403045515) (lf 3506553) (lf 10403045515) (lf 10403045515)) (node (lf 26941055131685) (lf 8264916047727113371672) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595131529) (lf 8265069196502723313736) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 129753781469226) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605750792) (lf 112161125400604) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 532529) (lf 927840484519739420) (lf 532529) (lf 532529)) (node (lf 1071971074416656582) (lf 16376291444) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1657385142991847472) (lf 8707718980185845383210) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10671546503) (lf 927848738104918074) (lf 10671546503) (lf 10671546503)) (node (lf 100617327796375) (lf 7822257243650597011486) (lf 100617327796375) (lf 100617327796375)) (node (lf 729111) (lf 134149546344456) (lf 729111) (lf 729111)) (lf 3285391))) (node (node (node (lf 2617368583) (lf 3391821) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981061849222) (lf 7527109330774125920272) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953567408) (lf 7600923348458071916596) (lf 12953567408) (lf 12953567408)) (node (lf 15101272273) (lf 8560027918612425900046) (lf 15101272273) (lf 15101272273))) (node (node (lf 81000834017453136398098436) (lf 878300893047848976) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59926403915789) (lf 7379535382582227583000) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772278987) (lf 1071972718918615048) (lf 15772278987) (lf 15772278987)) (node (lf 128108541313192) (lf 134153170223166) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 936845489248256136) (lf 900827138461597726) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 92484965266054652776169490) (lf 900825483422728220) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750395977) (lf 950357389721616432) (lf 53331750395977) (lf 53331750395977)) (node (lf 134706483601589) (lf 8707800048277673082928) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1269787) (lf 1008916280780783688) (lf 1269787) (lf 1269787)) (node (lf 434217) (lf 7379508369780556333096) (lf 434217) (lf 434217)) (node (lf 2023575) (lf 7231916385199915925512) (lf 2023575) (lf 2023575)) (lf 3408145))) (node (node (node (lf 40134926016521) (lf 3359063) (lf 40134926016521) (lf 40134926016521)) (node (lf 7046766629) (lf 810731499300290584) (lf 7046766629) (lf 7046766629)) (node (lf 125907571875973) (lf 7822284278442500816950) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925315) (lf 6494019607249497178132) (lf 1925315) (lf 1925315))) (node (node (lf 2080514063) (lf 810731499300347928) (lf 2080514063) (lf 2080514063)) (node (lf 1062944631225090188) (lf 819741997224149020) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082885) (lf 950349690858405902) (lf 114912724082885) (lf 114912724082885)) (node (lf 893035) (lf 8707610890496253411364) (lf 893035) (lf 893035))) (node (node (lf 29139004497941) (lf 878304193461829676) (lf 29139004497941) (lf 29139004497941)) (node (lf 434227) (lf 6862945487022662680606) (lf 434227) (lf 434227)) (node (lf 123709085556937) (lf 1044951125180874820) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781943) (lf 8781713142954398154832) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551960965571011592206) (lf 7526956208386795044880) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 102816351084699) (lf 7600923341861002149928) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272265) (lf 107761535320076) (lf 15101272265) (lf 15101272265)) (lf 3522845)))) (node (node (node (node (lf 1597579) (lf 3359023) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 6641584550441164013584) (lf 1351717) (lf 1351717)) (node (lf 434205) (lf 7379535393577343860780) (lf 434205) (lf 434205)) (node (lf 1663131) (lf 8707628891700623392780) (lf 1663131) (lf 1663131))) (node (node (lf 7379382255801213173892) (lf 3408241) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044931881915957384) (lf 7084306412609045069848) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 40136939708425) (lf 8265096210403906191418) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 96768163708966) (lf 15906676901) (lf 15906676901))) (node (node (lf 9346855575561) (lf 94568939094044) (lf 9346855575561) (lf 9346855575561)) (node (lf 7449403407) (lf 837764092583575580) (lf 7449403407) (lf 7449403407)) (node (lf 1695823) (lf 1098994317488193556) (lf 1695823) (lf 1695823)) (node (lf 7449976913) (lf 8560081975002093977638) (lf 7449976913) (lf 7449976913))) (node (node (lf 1237015) (lf 927841589735833654) (lf 1237015) (lf 1237015)) (node (lf 99517749035156) (lf 7822230222052832739358) (lf 99517749035156) (lf 99517749035156)) (node (lf 102762974726248130400632900) (lf 7010402333927667777544) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056431))) (node (node (node (lf 13221568645) (lf 3195205) (lf 13221568645) (lf 13221568645)) (node (lf 8412526037914533249156) (lf 6862999522521609830416) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575607) (lf 7527091336166825705524) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 81373390077966) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624500363) (lf 3391869) (lf 13624500363) (lf 13624500363)) (node (lf 3020251173) (lf 7379508360984463310872) (lf 3020251173) (lf 3020251173)) (node (lf 7969930299079227113608) (lf 950336496316022792) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 127555160834096) (lf 1908841) (lf 1908841))) (node (node (lf 114908697059469) (lf 116561319460892) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288670225) (lf 864791188308672540) (lf 3288670225) (lf 3288670225)) (node (lf 1071970524325265550) (lf 950373881590972452) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8255332403) (lf 8707800044979138199594) (lf 8255332403) (lf 8255332403))) (node (node (lf 1253401) (lf 954870335869190202) (lf 1253401) (lf 1253401)) (node (lf 1107986125593821334) (lf 7600923336363444011038) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 581655) (lf 7231862342004387381256) (lf 581655) (lf 581655)) (lf 3514795))) (node (node (node (lf 11208302727) (lf 3359055) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 7379562399781945344016) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 7822347327737772490804) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 8781587005880947834894) (lf 942187) (lf 942187))) (node (node (lf 95117487743109) (lf 878301992559493136) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577771) (lf 8264979098121896673304) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 14161117196) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 127557308317776) (lf 7449960491) (lf 7449960491))) (node (node (lf 82814444134824463330082835) (lf 774711505823563816) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 100617462112403) (lf 1008911876090232860) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750395921) (lf 1071972721602969648) (lf 53331750395921) (lf 53331750395921)) (node (lf 134706416484532) (lf 9003056039848619868208) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 3959676955) (lf 954876383787122766) (lf 3959676955) (lf 3959676955)) (node (lf 532505) (lf 7379517376979811090472) (lf 532505) (lf 532505)) (node (lf 5973385289) (lf 8707800026287440527368) (lf 5973385289) (lf 5973385289)) (lf 3522833))) (node (node (node (lf 84122371432583) (lf 3391835) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727649128457) (lf 900803493189877784) (lf 57727649128457) (lf 57727649128457)) (node (lf 7822338331541218279556) (lf 8265060179407863906358) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 8707800032884510294036) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2080497671) (lf 819738698689306648) (lf 2080497671) (lf 2080497671)) (node (lf 3288686607) (lf 918821190502694940) (lf 3288686607) (lf 3288686607)) (node (lf 121510062301381) (lf 950363984509779982) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 8707628904894762926116) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801187861) (lf 878301994975412276) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187621) (lf 7600815249972386922526) (lf 3557187621) (lf 3557187621)) (node (lf 1008921229322191048) (lf 1044951125986181200) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1693418338862825560)) (node (node (lf 86441664369572064459407374) (lf 774698303697944592) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1126004372998078618) (lf 8265060171711282511912) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761931) (lf 130851279847436) (lf 761931) (lf 761931)) (lf 3473695))))) (node (node (node (node (node (lf 1106053) (lf 3260709) (lf 1106053) (lf 1106053)) (node (lf 104464276209806) (lf 900799095143366672) (lf 104464276209806) (lf 104464276209806)) (node (lf 4362559517) (lf 7084360466799689891884) (lf 4362559517) (lf 4362559517)) (node (lf 614427) (lf 7231862344203410636812) (lf 614427) (lf 614427))) (node (node (lf 110512261111943) (lf 3440993) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318121824393) (lf 6198817661073102192664) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302198343) (lf 7527136375461634375738) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 93469494558756) (lf 7315693637) (lf 7315693637))) (node (node (lf 113809185431687) (lf 864774695634100248) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228259855) (lf 810740295393411100) (lf 4228259855) (lf 4228259855)) (node (lf 130306155323533) (lf 14161182740) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307833233580) (lf 8707655926492527198244) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 117108257235091) (lf 927848737702264884) (lf 117108257235091) (lf 117108257235091)) (node (lf 434197) (lf 6862963501421172195358) (lf 434197) (lf 434197)) (node (lf 1728595) (lf 1071984268823871592) (lf 1728595) (lf 1728595)) (lf 2056435))) (node (node (node (lf 1409359877) (lf 3277107) (lf 1409359877) (lf 1409359877)) (node (lf 99517413531813) (lf 7527028265980833103888) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592311) (lf 7379562415175108132908) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 8560081960708442816524) (lf 6510321741) (lf 6510321741))) (node (node (lf 1006739467) (lf 3539313) (lf 1006739467) (lf 1006739467)) (node (lf 129205167038635) (lf 8264898033328603856920) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485877828) (lf 7822338327135587500096) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 130853024677926) (lf 7047274535) (lf 7047274535))) (node (node (lf 44533509398543) (lf 107214597963804) (lf 44533509398543) (lf 44533509398543)) (node (lf 1450033) (lf 954857684640038940) (lf 1450033) (lf 1450033)) (node (lf 100949364644899552838074382) (lf 14161428530) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315726417) (lf 7231916403891613597738) (lf 7315726417) (lf 7315726417))) (node (node (lf 3691241495) (lf 1008913531129298998) (lf 3691241495) (lf 3691241495)) (node (lf 1499191) (lf 7527091324072197799966) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 96766150443016) (lf 134704470204565) (lf 134704470204565)) (lf 1843393))) (node (node (node (lf 13221666949) (lf 3342663) (lf 13221666949) (lf 13221666949)) (node (lf 127005875314855) (lf 6863008529720864587792) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819292319) (lf 7379535397975390371892) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 104463134605326) (lf 1843297) (lf 1843297))) (node (node (lf 24740957921293) (lf 734170311808974864) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288703013) (lf 6863008534118911098904) (lf 3288703013) (lf 3288703013)) (node (lf 1663051) (lf 950350789967396872) (lf 1663051) (lf 1663051)) (node (lf 7047028777) (lf 129754318340146) (lf 7047028777) (lf 7047028777))) (node (node (lf 114908697043081) (lf 878301993499017246) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751733905) (lf 1008906378532012060) (lf 106114751733905) (lf 106114751733905)) (node (lf 44535523155985) (lf 950357389050527782) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846315699) (lf 7674701315354766327856) (lf 16846315699) (lf 16846315699))) (node (node (lf 119307280490633) (lf 918839888039215168) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362526761) (lf 6715389554328785485864) (lf 4362526761) (lf 4362526761)) (node (lf 2023641) (lf 6494019600652427411464) (lf 2023641) (lf 2023641)) (lf 3326217))) (node (node (node (lf 11208417415) (lf 3539279) (lf 11208417415) (lf 11208417415)) (node (lf 2751782921) (lf 7600959357463881646096) (lf 2751782921) (lf 2751782921)) (node (lf 97926681115941660810297348) (lf 7527109351664846848054) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 97866467393556) (lf 1876163) (lf 1876163))) (node (node (lf 918813498284261508) (lf 954870333050617872) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304007577765) (lf 8265006119719660945432) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162573) (lf 950367282910494732) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846282987) (lf 130857453863016) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013756563) (lf 878301994170105896) (lf 12013756563) (lf 12013756563)) (node (lf 133603213631667) (lf 954875276826345500) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510223377) (lf 1062965522482430002) (lf 6510223377) (lf 6510223377)) (node (lf 974963) (lf 9002947961154144174142) (lf 974963) (lf 974963))) (node (node (lf 12550627467) (lf 5829855753602429288464) (lf 12550627467) (lf 12550627467)) (node (lf 4228341803) (lf 7379535391378320605224) (lf 4228341803) (lf 4228341803)) (node (lf 6510288921) (lf 6272559594774731063308) (lf 6510288921) (lf 6510288921)) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 6346391609265000529936) (lf 319523) (lf 319523)) (node (lf 483373) (lf 8264952087519248678956) (lf 483373) (lf 483373)) (node (lf 1810635) (lf 9002749775282748817420) (lf 1810635) (lf 1810635))) (node (node (lf 110511187370117) (lf 3539297) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104984289445) (lf 6862900447727854010392) (lf 128104984289445) (lf 128104984289445)) (node (lf 13490512007) (lf 7527172404258653405242) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 107763145932836) (lf 6778560549) (lf 6778560549))) (node (node (lf 711647915559436422) (lf 900827138058944536) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 2886000655) (lf 900812289282998300) (lf 2886000655) (lf 2886000655)) (node (lf 130306960629901) (lf 950357387842568212) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 8560226089090658467876) (lf 1957999) (lf 1957999))) (node (node (lf 117110136316053) (lf 1008913530995081268) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557072917) (lf 8264916051025648255006) (lf 3557072917) (lf 3557072917)) (node (lf 1728707) (lf 76974940848136) (lf 1728707) (lf 1728707)) (lf 16846250171))) (node (node (node (lf 2483134469) (lf 3277113) (lf 2483134469) (lf 2483134469)) (node (lf 125906229469349) (lf 6641602564839673528336) (lf 125906229469349) (lf 125906229469349)) (node (lf 34638576148511) (lf 8265006130714777223212) (lf 34638576148511) (lf 34638576148511)) (node (lf 761941) (lf 9002812825677532119052) (lf 761941) (lf 761941))) (node (node (lf 10403029131) (lf 3424633) (lf 10403029131) (lf 10403029131)) (node (lf 1053936882281627786) (lf 7084324427007554584600) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485861384) (lf 7600977402648716738632) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257863) (lf 107763548586026) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398537) (lf 105564055535644) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288670225) (lf 864790088797028380) (lf 3288670225) (lf 3288670225)) (node (lf 113813078204559) (lf 15570985064) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657385143260479568) (lf 8781442906086034505770) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 12282175639) (lf 900822184887869498) (lf 12282175639) (lf 12282175639)) (node (lf 4228309031) (lf 7084387480700872769566) (lf 4228309031) (lf 4228309031)) (node (lf 9002984002601856041108) (lf 127552476479496) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227907))) (node (node (node (lf 1006706695) (lf 3457353) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981128999074) (lf 8264961079325340647440) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 4362592305) (lf 8264979113515059462196) (lf 4362592305) (lf 4362592305)) (node (lf 1585320401457348688) (lf 129751902421006) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 80999653353768227677749252) (lf 878294295977984016) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 7822239225953552613400) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893214411) (lf 950373879711924232) (lf 13893214411) (lf 13893214411)) (node (lf 128108541542600) (lf 127556100358206) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 936828446616682632) (lf 878304192522305566) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105564995911824) (lf 927843783054671900) (lf 105564995911824) (lf 105564995911824)) (node (lf 6510223439) (lf 1062965521677123622) (lf 6510223439) (lf 6510223439)) (node (lf 958517) (lf 8560172052492199690288) (lf 958517) (lf 958517))) (node (node (lf 972861642219094152) (lf 954870336271843392) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 450601) (lf 6715425583125804515368) (lf 450601) (lf 450601)) (node (lf 1728663) (lf 8560054936911655288840) (lf 1728663) (lf 1728663)) (lf 3293453))) (node (node (node (lf 13745036271623) (lf 3473749) (lf 13745036271623) (lf 13745036271623)) (node (lf 26940786647049) (lf 711652306021744664) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713432342661) (lf 7379562420672666271798) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 129752305074196) (lf 1892547) (lf 1892547))) (node (node (lf 918828891648401540) (lf 756694357796782104) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1062946280693907620) (lf 756691601501437980) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827885064449117683724) (lf 1098994316951322636) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15772246187) (lf 134156391448686) (lf 15772246187) (lf 15772246187))) (node (node (lf 46730922074131) (lf 900827139132686376) (lf 46730922074131) (lf 46730922074131)) (node (lf 8929061900174174208146) (lf 6346436652957855711262) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085573321) (lf 1062965523287736382) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577880247) (lf 8707908152260916215888) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946329101) (lf 6715299469142098378768) (lf 1946329101) (lf 1946329101)) (node (lf 138001528610995) (lf 8264979106917989695528) (lf 138001528610995) (lf 138001528610995)) (node (lf 15101272277) (lf 93467883945996) (lf 15101272277) (lf 15101272277)) (lf 3391773)))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 7084261372214724771856) (lf 1368227) (lf 1368227)) (node (lf 532525) (lf 7822239236948668891180) (lf 532525) (lf 532525)) (node (lf 2056403) (lf 7231889365801174908940) (lf 2056403) (lf 2056403))) (node (node (lf 110512261177481) (lf 3342691) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044931881915957412) (lf 6641584554839210524696) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1646665) (lf 7600977394952135344186) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 130852890460196) (lf 15638241445) (lf 15638241445))) (node (node (lf 927828394321764486) (lf 107212987154460) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7449436175) (lf 1008898681950502940) (lf 7449436175) (lf 7449436175)) (node (lf 8707854109071898132620) (lf 1044951121959649300) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911055) (lf 8781695104366632828964) (lf 16040911055) (lf 16040911055))) (node (node (lf 954862087250813074) (lf 878307492667850806) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702322573477) (lf 7379508364282998194206) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972254741) (lf 78074452492296) (lf 48933972254741) (lf 48933972254741)) (lf 893021))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 6641602578041397330052) (lf 7379472327789397770256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691405471) (lf 6863008549512073887796) (lf 106115691405471) (lf 106115691405471)) (node (lf 761885) (lf 8707800028486463782924) (lf 761885) (lf 761885))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 3288703019) (lf 6715425574329711493144) (lf 3288703019) (lf 3288703019)) (node (lf 128107132035209) (lf 8265069198701746569292) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 130853293113386) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090457605734408) (lf 112163272884252) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 401425) (lf 954862082686615580) (lf 401425) (lf 401425)) (node (lf 936862535504150670) (lf 950350791846445092) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1657384043480219696) (lf 7674728333653995716650) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 12282224791) (lf 954865381221548067) (lf 12282224791) (lf 12282224791)) (node (lf 855784546461073558) (lf 8264979101420431556638) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 680007) (lf 6125057697579801018376) (lf 680007) (lf 680007)) (lf 3293443))) (node (node (node (lf 4764852231) (lf 3440973) (lf 4764852231) (lf 4764852231)) (node (lf 1384489) (lf 7600896307069098344464) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 7822284277342989189172) (lf 565315) (lf 565315)) (node (lf 123709823844560) (lf 8707601871202370748430) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 95117487743115) (lf 819734300642795536) (lf 95117487743115) (lf 95117487743115)) (node (lf 7315234829) (lf 7527109335172172431384) (lf 7315234829) (lf 7315234829)) (node (lf 13893197963) (lf 1098994316682887176) (lf 13893197963) (lf 13893197963)) (node (lf 128108407095464) (lf 114362363281476) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 936845489248239752) (lf 927848736225869854) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 92487031319406406334308386) (lf 918839882200645660) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5436448841) (lf 950367285326413872) (lf 5436448841) (lf 5436448841)) (node (lf 134705544077493) (lf 8781587024572645507120) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 2080612379) (lf 954875282128011340) (lf 2080612379) (lf 2080612379)) (node (lf 434201) (lf 8264952085320225423400) (lf 434201) (lf 434201)) (node (lf 1108004269683425430) (lf 7674638242969750470664) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3440913))) (node (node (node (lf 40134926082057) (lf 3408215) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112224777) (lf 819738698689249304) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377247941) (lf 8265006136212335362102) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 8707655917696434176020) (lf 1925283) (lf 1925283))) (node (node (lf 43432789811215) (lf 810737553325326360) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062946280693858444) (lf 837756396002066460) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323595) (lf 950350790370050062) (lf 130306155323595) (lf 130306155323595)) (node (lf 893029) (lf 6494019616045590200356) (lf 893029) (lf 893029))) (node (node (lf 46731190542357) (lf 864785697394393132) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187621) (lf 7084306415907579953182) (lf 3557187621) (lf 3557187621)) (node (lf 114912724066449) (lf 1062965523690389572) (lf 114912724066449) (lf 114912724066449)) (node (lf 974965) (lf 9003074071839315427408) (lf 974965) (lf 974965))) (node (node (lf 10551960982613777399830) (lf 7822104113566684741648) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 138001260109995) (lf 7822284270745919422504) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272217) (lf 114358605185036) (lf 15101272217) (lf 15101272217)) (lf 3359007)))) (node (node (node (node (lf 1335443) (lf 3457327) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 6715371526736136437776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 368669) (lf 7527109346167288709164) (lf 368669) (lf 368669)) (node (lf 2056347) (lf 9002776796880513089548) (lf 2056347) (lf 2056347))) (node (node (lf 7379454313395251101828) (lf 3441009) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044931881915941000) (lf 7379454317788934766616) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 57729796874309) (lf 7527172407557188288576) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 104464745218086) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175854093) (lf 107213926793244) (lf 26939175854093) (lf 26939175854093)) (node (lf 7449600015) (lf 864785690750451740) (lf 7449600015) (lf 7449600015)) (node (lf 100949364644900102929465414) (lf 14161313828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976881) (lf 8707655927592038826022) (lf 7449976881) (lf 7449976881))) (node (node (lf 2080579607) (lf 927848737836482614) (lf 2080579607) (lf 2080579607)) (node (lf 134152566751396) (lf 8264952079822667284510) (lf 134152566751396) (lf 134152566751396)) (node (lf 102762089264516544363790356) (lf 8707529810309797806088) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2056383))) (node (node (node (lf 10000375941) (lf 3227973) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 7084360451406527102992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 7600878312461798129716) (lf 12953575583) (lf 12953575583)) (node (lf 123160135106764) (lf 90169483231246) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 7527082313574408159256) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560226109437932765320) (lf 639585919447449608) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 860263) (lf 129754184122416) (lf 860263) (lf 860263))) (node (node (lf 97316511015049) (lf 123158389325852) (lf 97316511015049) (lf 97316511015049)) (node (lf 4362477585) (lf 900819985864507420) (lf 4362477585) (lf 4362477585)) (node (lf 1712209) (lf 1044951123033391140) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 8781587021274110623786) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677910025) (lf 1008913531397734458) (lf 1677910025) (lf 1677910025)) (node (lf 1107989974220062870) (lf 7822284265248361283614) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 974871) (lf 8560027915313891016712) (lf 974871) (lf 974871)) (lf 3547567))) (node (node (node (lf 13355786375) (lf 3408207) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 7527136352371890192400) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 8265069185507607035956) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 9002947934765865107470) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112709673787525) (lf 878304191582781456) (lf 112709673787525) (lf 112709673787525)) (node (lf 95119232770189) (lf 7379562404179991855128) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710789) (lf 950349690724188172) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 129756331606096) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 810740295393411107) (lf 10134659219) (lf 10134659219)) (node (lf 133602945179827) (lf 927851479636181020) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436448785) (lf 1098994319367241776) (lf 5436448785) (lf 5436448785)) (node (lf 1103514964915290292) (lf 8781713125362212110384) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671579283) (lf 1008919579315667022) (lf 10671579283) (lf 10671579283)) (node (lf 335897) (lf 7527091329569755938856) (lf 335897) (lf 335897)) (node (lf 729173) (lf 8707908112678497615880) (lf 729173) (lf 729173)) (lf 3391763))) (node (node (node (lf 92918464454791) (lf 3440987) (lf 92918464454791) (lf 92918464454791)) (node (lf 7046766601) (lf 918817891967795224) (lf 7046766601) (lf 7046766601)) (node (lf 8412634141899923931268) (lf 7822347328837284118582) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 9002947938064399990804) (lf 1876069) (lf 1876069))) (node (node (lf 5301854223) (lf 819738699561877528) (lf 5301854223) (lf 5301854223)) (node (lf 7449485355) (lf 927828389891653660) (lf 7449485355) (lf 7449485355)) (node (lf 130306155323589) (lf 1044951121556996110) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 8781415881189735350308) (lf 7315497005) (lf 7315497005))) (node (node (lf 83417800140907063963435012) (lf 837768490630152227) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187605) (lf 7822176178857304195102) (lf 3557187605) (lf 3557187605)) (node (lf 941365585509941392) (lf 1062965524495695952) (lf 941365585509941392) (lf 941365585509941392)) (lf 2056315)) (node (node (lf 87421577519247) (lf 810727101253779472) (lf 87421577519247) (lf 87421577519247)) (node (lf 1126004372998013082) (lf 8265069178910537269288) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007709) (lf 134149814779916) (lf 1007709) (lf 1007709)) (lf 3522847))))))
set_option maxRecDepth 524288 in
private def p33598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeea860c0c903e142fe26786209797187428c4bc9917e22b21dcc34b08a90ede1db85d507712c1684b877c92bb2c144ae8bc8978b06bc54ac5f3039925765e58a9512ba10745e2835b086a1dcc3c587a507760ee435a81b904a142f6308861307f942ee2c490b98e9a16825e5cb0508322f2a85bc35b088640fa85ac33f026942ce04481c8a16306bc2fb81cca0c7184c83150af8886417a856c0951f4d42ae38d8798a1533e8c4564bcd811201f40114bc78df23f1243ac8c510ea17025b7c76d0ee219f2431c8a310c52a565e38a95179a2dba853c1d7214719148514bcd87962f2c85387a71799429e58290a583ae19142f290a38c56193444188c50fee3e162198f84a1431794315864c952b2a545824fd19fa20ffa54acbc7152a2f1c1e58bca952b2a545e4c41117912a5684481ab07a22a5284fc4451f1116b60c785aca13b0d6c1d046498bc61584324509b82123e5a84cc0b30045425e2dd84aca12b01cc0e150938d2e08e2848c43b211e0164104508f8876419481d81df004542362f185630c95422e2ea9089886e3e2282bc62b20ad406e2c6901aa10f415c0cf888f03ee1ffe41c87fea10b18ec2bc8656905322c441447e791621f9a833c64103ba192c44188c5033e10c48335069a0d21fda841c52d0e3142063c487870cf941fe2c887870e9141f63c584450f4941ee2c6863d0b5941e62c685ac8b5311ac2d450779d823aa41888e9ca0eb1a44383507388a23ae2838c58d0b5102960b1836a8147028c00380a4a0df191407a81faa0db0d6c1fc506b86b60ff2834c8c51105419e3fb81f6a0cb10ec831c1b7040941860f081010405417e1ad83baa0bb04740f8505b83c63e241fe81b1036e0db2823c17d208d416622081b71f11415e2f3864ca0ab122c2615053917e22f2828c8851f0d413e385904d81921be46fd504b895e21ae4359049917e212a436c8b110d9411e31890458b12176c2d08fa51f0d1f9643588bf0fc9410e43588bf0ff141060d781cc8fdf22fc3f748b580da04d2445c88b111a22d281fc1af0ee60eea81ec1ab1f1113660f384d90c4140ee0f08204844700d411150398c7a11ac2d5503789ae3e4a81ac0b11f9d1ade35c86b70bad40ce339867702ce0dba3f4c88d0fd140c634f85a70ec540be34886d0a05b1a4c368502b827603927fec6b11ff903be05d862081d703ac00480ee9fb71ad43758fdb04a940a637282aca04f1a4435882890da1407e10d901ea04b1a7c3ad50238d620a247f65021821e01842eb4833913220ca80fc16307323f5280ec7e31132201a80dc6390b59406605b82ae88d3115c27484689087220442150178d22204280ac80d100113ee27d850f0c41404e2478022a02302a4069500f8cda1994368500d88ae166c233500b843619ac339825500260dc2803c21b200d40260f79004a00f004400c82550cda0dc2802c0a7023e033a801c5f10bad1ba602386e8a0031b7c3834fff83ce07940114ffd80c609527fdc16303251f2e45c87ca8f571eac0024ff983ca0ff27fbc20f07560d5a3d6c7ad00093fd634e87068907116428684829fe7115c345859b08d1208628484f90c411fae45b88208f7f1efc3f54ff188b2120a7f7c0690bad3fb60318250901b22dc4064897842a0124351823c90231aac36847b18f62204240dc81b0f77197c3dd88968d67116c03285330d6612527f5c6e10dc618827f4c1b9077d3f9e10a86a10e8608fc005836c9fcb1d0c3ad4fdd850208547f2823b0cc2198c7ee4fe5800e0024128866b055d3f8e35886d09fc31b94157482782b60d523dac7b5104d3f7e22c80490d4611fa411c45900921a8c2404815916e2052407c80f1172208a7eec2511fb70044157451b8b920efa28ac51b0c1e14527ecc4d30a2d1f3e44087ce9faf1f3441fc8a9107d3f563a1836e9fa7085402486a304752016454880491271ec4449865e9fa302dc7e7c6eb055d1c3631c85ef0cad1c2e38586630e193f363e98fcb918a1fda08bc6950d9d045608a8011022d29ae3a183970ebd299e53385650aae29aa533cfcb14d615145334fcb8abe154c6574fc987b60f2c1ee8a989f8f0f3c1ef8ac89f8b155c7e1c6c31edd29ae535854b14c939ce1c883931ce5372614e82950d2e1b3a6e3c0bd0c4136763a18d9b8d261d626cccd9b1b32372417e8d9c9b330c1c17d8d989b37374c6cd83131b8d3f0605c86209f7f02dc37282b09f7b1b0c3628b789f7722cc427c8a3109d1b5e2fa857b0cad1b5636b86610da93ee62c685ef0bad096613282591b7d3ede2b584cf0a6d3ed605882db01c93ece37587189f631bb41574faf8f1e1e3433e4fad9f1e082c7d5c1e100451316246848f04a912fe26285c5097d1ba622c85a70d3e120a373c6e90dce18827d4c5f9039d3e9e2fc81d09f4b22147d1c8bf10d53e860f080be9f3f18c42cf8f9d83e21fc643688b10fe13e6e31581f10c9621963f788bf11091ef63de88649f2b1e8c7ca4f99831e073a7cbc48b099e15a429b4f958ade122c29d4f93891615bc29b4f918f161d1c1b743fb9b8609a46ec41d38dd60ac20e4c1d30b9207221fcc3fb0c3e0fe27c7c1b103be082a7c6c71502253e2e34986ce9f13078c1024f878c82176c312864c9f0b069c0fb4f838c82159c2f38650816702bc05986209f03058c1b64f7f841a088a7bec03f01cd) (ReplayFast.packedGroup 6 0x67c0eb81f4a2c73f2c441864ca1ff18943a68f871f4a1672877caaf185e179c8a490ef21fe03c45c4819f163e4586315864d03ae220c8afcfcb03e945767d188850c994506230859f09d6216443747518c4a1d448a0515b8b3e3e8c442864aa29345243d4857b184e1b0c2b98c2b090e15e461484c90df24566389851f8a3e1cbc3dec7bd11494126253904909d5428655785e707ae301c1e88c131f3e450c2088c2d183641648508b88a2af06c401151538df21cca8a4c7a90e1a30b48a48e6b155e0f5c1e88c13163e301c8a9874d1dc60e642088c1b088642f28a9c7a90cae171c2e49152a2ab3e8c2e0849d0b3d454e3d4870d185a45247358aaf07ae0f446098b1f180e1d347718399077610442218c1aa2a30d740b4514f8d3e11fa8a6c4cf0a69452e24385248ec71c4c292475d8ec619943ae5149955e05dc58f51478c0e14828a2c0f103e9450e312874d2283192c7d285a0a27f06c40b4513d8d6a09523dbc7b7108d44e634a847ea26317b40bb90b90fcb1f940e14fe9848a3fa2892c1e72195433686184bca11f423c3be50a18ee6075c4bb897911063f2c0fb84110846306c1ad878b076e0fe41fe87a5048e09140f386eb2199424602486a3047d423e2dd84a6a11b132428f5067872a0a141de50458c5644e2814c35b076d3f6e023847e89ef13dc3104fc78d2a11ea3d6c48701fe22ba0b7c02702de01e43d687c29f3f446c58f4f9b891612ea7ccc74b0f31231601c803d0b5522fe0dc88b980be175a45bc0450b5d22c60d98022915f190c89848a98be64492451c1b7211d22660db9090912b16247cf48918c823e6a446c5e720cd2206312904490ff190484642238d1e088a43ec641214121ee10c902888d31a1c234487984323f6a131c3db1f8d09661318258904f084c41348778be63e620fcc64503f11946320865086af084c1ab435984260d621aac21306a90a8e10882a288cb115c232446788ae119a110c20d0441089610682248a43190c29045a18b1216822cec5890b39193e320864e83fb19140fe41f58c8a07d20fdc64503f5149e32185268a4b190c292451f8c86147a291c6430a45087e106821e8fb722343ed4851911a2142353c8a90d4d1eb645c87ac907b22e441e48039172200a42cc8a310b11f6645187d88b8322c42e04855916222ba3dcc8bf0f71057645f815c906f22fc42a47df918a1f7a40ec8c51039122641b8488908b20dc42247c591021f12417c899105d1f8e44c87e28cbf22dc32f47ab916e1eaa32fc8910cbd211e44a865e8c1721fc30547df90f6182a3dcc87d0c15170643c85c08f6721dc2e04489908e12220aec7df02b900163dc80048f5f1ecc00246a78f5e0012121c6a7041f083c12146498c82192289dc1a703ef19140fb51398bce192e320864a8b5317c431e85a8a26f06ac10251038bf2440a052c21b01493fce0198ff29ffb085c7fe5019843240627f6c2171fd940d610c90349f7f08647df4a6b8d4229aa7eac21b1fa93f9e1cb8fe6898b085c26251358d6a3eca7d8c2191f613e4610d8f9083a708640e9423f842a08fa11ec215047911ee22c847a8903116424047498b221d220b4c59302d108e610a82388477085411d4237842a08da129c21704a5095610b8254855708641554251842e0942127c217049d093610b824c8b6316342d845ab8b1a16aa2d7c58d0b5d136e22e84da88fb116423e447f88b211fa24ac45b09290ac610c82b0855b086415642af84320aba1b7c21b06dd0dc610d837086db086c1b6436b84360daa7c0c21b1f0144562fa9114a1931104864507f8eda41fa811c21720453f7616c8fdca26706a40e5513183ea181c290512f891615c426150ff8a9e43fc877512d899e145a895c44720c544a62bb84bca24f122c2eb5125839a07440c38bcca24711040db83baa243166c6af511f867a1cd2879c735109b43cc426487190e2230a824d04910a94476387872ea0af190482b511ba1c22abc1ef895ca23304040828022a17317b431b90b8a22f17dc3d450e1a1c2104460d51158c7615d432b50e192ba107487047f7918a1fdc7c2464d8c821932889c1d71f0944462e984c2a21f133c886c63b0ad61442885c8ad0ef92f160c78bc4a21319140cf81f6a20f158439a5093842a424a882c16b039920e6458884c8feb20e43fa5103835602540e5482591522092880c0c91bed43fe0848c2aa1fb037c011459f8b12167a87dc89b0e6943e624384aca1ef21743e950f587aa2572860c635218143ce458889ea1e308541cf50ef8ab615842a78c29184e3e5c61550df873e437c1d047b7800a22043db50ed8c56075c843c645210d43ae1fc90e983ce3f3e10c8fcea1cf1a4433e50e583ce134c31050e38b1205ac2d050e1879e301c85b8c12a1bf011411d50dd8eca1dac2eb81af18253e163228f84a1b712f486cc5d3039521c644688708fbb20e43ee485d918a217286bc03701c93f8610c8fe0a1ab16242ef817d0ea218c42d045a98b1a16a2869c0c90a8e04ca81cc58d2071228645188a0a1a30f3c4ae4fd18ee63f4483e50cf888a40f25e4c5670e690fee78e827f07f5207e451881e8b5b16342d648bd979222f27e8c78b0886078c7e890c8a17316240bb90b8a19b432c1d087550eae19f2865c1910312008a864c1b7218f078c10550c58d8612b2861c5d30ba2)) (q (ReplayFast.packedGroup 6 0x1fdc44150e986b61e2c86e877307f243a43d252278dca3fd2912c6b103720942911d1970a4948863f381c2a43f02c41574c318aba158c618506f833e41ba90ec4cf12f214d290dc03d1fe148663508758a42f03fc0fa521580ea04d2909c19d0775484622f8512a41f223c3ee8134a41b1894325520ba0d23e1a904d1c5209d481e19b80f50269481635586930cf9480e219906ea40310bc0ee88831f9644ea8ffc6ef017a0aba82fc5c90b8e10d482f51fd83ba47e621881f8a3c3010411f51918d961b3433e4489891200128c5c69922371b7c33e4847908e210c23250e18d9a11b425d50dd86b641163c583fc9f7703dc8228522985b03dc0fa4c2b83ba10c48844b1f8df22c8a51ac845101525e638b87150cf925de34d847e90b3078408582029093212442c8a35163e063c4bb45b98bd2121c32181d701ee1494430886712f21ffc2dc81f49853075c0fb4a35946a21643d48639109217dc2d590790d3e2c7c87081c9118a026423f4c27894e3eec3be4c07892a175a51ac8490f52216431c85f720f21c342d59115184e15ac61584870e96117c29f858d0bd21b0c25381cd109e174c45991e090b32c7c42c8977883a301a42ccc2d12ee28d458f911b02d61ea4424818b10b230ac86e8c2708fa30a423086f90e163b6286ec5f70ade026424584bd2316130a42ccc29099243742ef8858a1bb151461448598c5a216461386f92281216631688490f5217dc04c8fa70b9e174c37c874d21ba16844378fa310b222b427591910ef947d645d8798946b25dc51a51e38b3a42a6854877c946b30a46168849163e446c0e480930132023451a80eb184e11f406484611be92e263c287de92f320e42e084ad033a478a4bbc849185a18bc8fc816b23fa2e240d591f512ee301c20e8b1e92ef21243d485f712ee25e40c2818b163e008c88d808303a147d642481ab0f52445461385f70c76195c2b58c2b090e177429f9085146a134c0f0820301e202b419b87130a4a217c42e8fa31136167c8fa8732a3fb47e40b58c2d0c5e1ea488a8c27109217dc31d86570ad630ac24385dd0a7e421451a80f70e9a1b0c2d08fa310da22b48bb85bf0ef947e661688490f5217dc8fc8b8923f706ac0e651f98f52445461388490bee18ec32b856b1856121c2ee853f210a28d407b81c9039a01b40ce916722ed47de02c8112a3eb1bcc22f8518a30b46140fa51f3816603928f8d0d30e3e13c28f7c0f503f147b63498f8b23d719b43ad486590ca19323a0c7410eb547a60d6809ea3cf02b407251e58f161e928f1c06d03a1478686e877ca3bf122c29a51dd835e07428edc083035a072a8ecc63d20f616ac3a5845f211d475e30284f0a3ab215441c908ea3531be48d484eaa3a713243ef51d18baa07328e7c61d0a2d456e31285db0aaa11848ad51cd820e008a8aed15d0b41472e240869b0a2d472603182548d9301d43648b04a38f1bcc39b51c5a0d2192a8e1c093039147060b5806d039146fe04981d086cf0d9c3a450d98b8a43628b3c83910aa459a8dec4cf0a791d8e2438762a36f1a8c7f851b5873a36741d251af8baa07428cdc863111146360d581d0a30b16f4290508d8a864232827c42f03ba44ea822c60703e93e7e245858098371b7c3844c1380ba0a5a424cc1b1f3e28d442485650abe309c88a8c28955f1fbc0f8484998362abc7cf8a35209e445461380730bd64114616870d0ad630ac24386c307a212b460988491f9621748cd8b89088e06dc850c20901e21d8a822caaf1836445461385eb1f3e28d40398b1f21721b0c898886f0b7a4612617c0c92319306e5578b1f1f3e28d46178567208a221c41c8855236e30b42f3904f0c7a306c61380730d8612b42de85bb236a428260dcaaf163e30bc82291b7185a17c481c841102d6306c85083d1033e46bc609504f9f3e28d458f8c2901d6413a8ddc06d026146e62238204a36f2c7c5578177185e179c7cf8a350ace450a276c45f09d9412e230862d2096167a8dac77d02d646928d9c04308fd46c62ce887190e21e628d7d059171146b624380f7235a45da3f2c7e50b4146b641c84aca35713c48d4c6050f311d4e31781790ea616828d3c1b70ee6111c1dd51a58bd61d2c2d8845f0ef612ba8d1c61b0a31468601e809ca33f1dcc22387a4a33b016404e519b833e22be07b88aea333004c0c9519790c61ff28cac50701d1438e3a590e2a3270cdc39a519188be1af4260518f807a00dc28a518d8c6a1fbc41b81f10c0e13b28c5c6cd1fe1462601f80e4812302448c3c4730979461642784ac8f1f078c1ad90c907fa0fe43c79018a307162426184bf090a117c3d98fa30b39460600c8192a2ff00dc289517d8d263e2c8bdc66d0eb145460d99150a2f302dc7e751778ff6218445744a98b7a12a28bac6f30e6545ce22f8514a2e31b9c29884daa2df122c29b516d89a6144a8b5c6bb210145a601e847ca2cf1d348a4c6c3160944be19b8134a1df1a643834f9fa1de452429f870d185a459c6148f9f155e1c2c2ab85450df2309c61585f5012e122c89784bd0d9a2c7c7f88177008e39ba8a2cfcb228922c60dc88b0a06f040c81b5167a1de452455790850a7e1c34616863b0b8a170c88a8c270a9630ac2678fb70a6a03c40848b89033e1e7431081d522ce457e8af8868a2cf42e458f4f9d8c6e05dc7ce90b8a2cb) (ReplayFast.packedGroup 6 0x4ea29d9c45908b64ec604a85f909794ebe1328dd91e0a097478e53ad851e437a9d5c28f26e94ea60d785d6a74f06dc1df53a585ba1c229d1c43d207d4e861138341053d4e7e1958f2ca73b0edc12282471ffe3ebc1fe539b844e0e7a426c84d0e6d4e6608184d70a6d21c631788710b41454e2af9152a4a718e42d5415fa4a6057c0038192a72f177c2d0539586764e4e37d8732a28717948a153918c9e41a40fc538f874a1a649c6c39d0e861d62241c0430d36120a9c5c74d17ed4e260368136a70f001c0048118a70b0e541fe538385560ab40049378a47f02c491f53818de219f29bfc05d01354df633582aea6f71a5c11d52d780824b5a9bcc66304754dde05882aaa6eb1a5c9b9c04104754dc6358824ea6df1cec1ac536d80220aba9b5c69705224d8601d823aa6570a2c9b0501d82fe4074995536980f21f1440453678cd61c229b2c6b1205d40260169008a6c700bc0539257a4ae08929b0c6b126bf0174129535d82b21fac1aa535b8d6a093a9acc7cf10694d5e031824ca6ab00e404f535380ba09429a8c05d04994d3e02e934d8d6209429a5c04f00f12df607c80f516f94d261ae83baa4af495c067534784a2005c33e5345850e01749a1c6b504a14d06028820ea67f046c08a533d80b2046299dc11b01cd1eee02e802280070d6400187baa6731c0433e5337816e074a99ac1d70c5607c2999c5e50ca148362ed920ca6632c34997c41117c94cb635a8feca65700bc10f5329838a494a993c0291efd4c9603480630a6d4c8e37282dd2031420e36f86b521054c860178f7ea63f17dc84252ad8e860db209cc03702724ab2657c55b195d32c62a2854b196132be2a78561195d4c7636f8704a63714d429e81410b094c6623085571ed54c5e23b8510a62b12d434a803d09014c4e2f185490c954c460b080b500454c3e2f18650a61b018c94e530b836e10ec10453098bd21b0c8ea53078be602240c681caa60b0ab415880b105ed4c0e39d8ff6a60300f434a84b508fd4bfe372869d05c21c2297ec6c50d862fe297dceeb1d821ca477352f985be010407652f78d8624ca97ac9a7079e25ca979c2b105d9370e2f28dc30ca14a6e45088889b874a6c4444dbb892e1b3a5eac00d0036039213ec6c5161d09ae3618bd484cb09ac138826504fa36da135c26b04ee097c6e1426b84d636ea978d2f1056e0b1c77d52f19e0a0af479552efa5de389c1638e0aa5df0b441658f04a5db36bc751825d1d254bae362895ca5d30b0415e8e08a5cf38641688ef8a5cb0e940b183709dfb4b9416082d11df94b9670e82bd1c194b8e12f8220a5c304ec0a48536a5bf002400c8194a5bb001c00981949e6b28cc58e80c9183d38c696e8f35058238c296ec2c305ae385296dc6c313a94b6635e8017001e116404d84c10d8625ba96bc69d04754b564ea854b13bd4b4e3ee888ea5a3032409b40cd8d4208e2065c0cb019a031c52a52cf9bde0af46f540cb9406032c5a652cd808208da965d1c503e94b260599188a58f1bac15652c5811a4b0e041802284d709ac77852c1851a08da95fc01903314af6059928301c94aee0848718a57300fc0cc51c98d6a47224fac5670ab627d295bc5230bfa192a95ac6270c954ace21f9118a563189c2ad864aa55f04340858022a55b02b407352ab8162039a954c0450b614a9e3b58b90a54b011402485aaa54719bc33a8718a5431aac367929f8cc61c6294ec2550ee21ad43d2529b91421cca94cc6fb0df2302a300c7fd10c61fec32280f7090e17043008520955f2abc3fc52978d321d6a949d071252641e294ad07920e2058c949c04703254a46308861307fd4a3e2c190390b014a3626b8022a51714ec29c85d30c3a082a81cc5f120714a26073855f01923892943c3031d4d4a1633586cea50700fc02185aaa23349bc88c8faba4de082410381b51f5549260209248a50302b4089527f8f32032c8eb527d8bce193293dc61b0a2149e60f18206a4ef17242e984c0a417482c89d52758926041c29b5273812e12f2938c69f0981496e339875e86ff49c41bf925aa4e3399c1c78e8aa4df077c0d88204a2bb18948ae4a35946a119289fc1df227d00160628004a4db14b42c0526b8a8649a62648522a4cf0db41fe526581ea0cdc099526383ca0db28abc1b522ad4976243843324b92ba62ef85e915d13efe7df82eca4c317d42bd84c2a4bf075c884511d8de6447292ec0ff2447488c0fe525b86fa399292cc7890f49495e40287cca4ab0bb47df82f69def3bdc16382bd05a2384a77bd2551c0a0b0477b5255856e0b2c701525382be06ea928ce2d05823cc2927c045249b1a8411f52438bca490a925c0471fe1490e2ef85ed15d91ab635786ad0bad490631285a08703490c1c09240a4931a74175823ea487490c764524787fa3ec41fc524580120aba921c37d1d3149061c88e8aa47f0b8c7f0523d86820bda91dc2a70cf948e66f08d970252391291bc5670c9d48d604c9233835e3e9a90dd21b0975480e21a835b21793e960d3920283373e9486a41978336002c0cb48918aba03244485231a336149282ec6b104a91fd60cf81d70bc205dc31887e50b4221a44398fcb0fea41740fa51418bba4502002c0c9018611944228004a45f0104072522d816e008a915c08700451ede37a87b68f1f10ec3c752299f0e22147d190b88fef))) (q (q (ReplayFast.packedGroup 6 0x131ca1a54f18ee6110c8f2484f8bd2213aa77c1af039d53b6245857127f953ae0d794e981323ea28f1c0c105d9423e2ef91e290df05ac1d2484f8b3a21bc7d1884f115a423aa73c78b1b8e0ffc26dc6ef09b553961ad939a9f8f155c36184dd08c23f1aa71c4872091538638791e4a9bf17bc80d54dd8bea122c2b784bca027116c80945598ab204da8d5c83720a646aaa6dc3d707a230e2a6cc55f066e508290dc56f091617d490d91d6a9af1a6c34884baa9ab1b0c62847cb8f961f0aa69c6bd053553467e681329f8f3b5c7e38edca2bf4efca40860922bd533e2b9927491871e6445e88c30b76214425654cd8e964f32a65c5730e19532634886ce8bfb089c1a185fca98f1dc43d254c58a8a03fca0e54c38a8a03fc0fe9197283953060209444a3d719848f554bf8cce19e43ad54bd808616c2a5dc6790eb152e612a84910d6a14f2a38c66128e152de33486710d9d52d6333866f0d9d52ce35686cea9631ac43674ffd852a3ff414f54af8cd219c436854ad8bf2027aa55c64503ba1e14a1554a985ba1c2aa53c059021d52961df83b70ede0dba8dbc049236d182e2e0860aa947198c33586d0a90f011411e4fbf844e3efca4354a1896e1b52a4fc1c11b6952760229448a937089c1d252e5a5ca0e7aa4cc0ad021d525e0b1836e9827304c043829e80cf093412780670d6d525689c91ed2799453e2f7901b229e494aa49c25100ce0eeaa48c4b3118a11faa47c0bd0561523624790028bfb01fc122829489e7085410c82ec89df13bc2fe84f2a9170a7c14a86b11f1551bea3783df07a22f82a44c43908a9521e113923c84d71b141355139896244e2a42c11f03e9520e0b183fca903177c85d547f8f0a4efaa3ec69b0dc61c12a3dc3df155151e634e823ca8ef1b843d24b058bd21b0c2ab8b04a8eb1b9438254738d221b3ca38c66b0e0951be55283cf159d51b62e385c9077551ae2478087098151a633186730eb55146a289296a8cf016404d54658df23bb2a31c6630ce61d62a30c6a105ca4dcaa2fce6f038236c2a21c2e70e152b16a218ac507aa2a9aa2ec3b7077e06cc1b7545ba8b60bba93fc29724fe0a7aa2dc66326095166a28943ea3eb0f446364b898f0a2e248fa545785d21c2aa2ac7432861514e34c869b0b61514633286730e09513e21e8454971319145c4544d891e130aa25c5432569512634e823ea39b02c4074410382064732a23c2a507fd5116350823ca8870f5c1ef8bd6a8833f2c7d2543f8d321d62a1ec4930a7950ee24590029827304c14f543998ca01cc523451b8b8e146a609cc1301391bfe3a686fe865303d41948132a86f198412a4f9f89823e7c25f543581e214f2a19c48b273150ae8298fa30c66177c3a6859d28564feaa18c6a10eb550be29c853d09161612a16c69924b34c7492c87049b8f1e2c6e383fea857137c3cc527f80ba095237fd053106e18cc37f927ea4b7198c92d5429842a0e72a13c6bd097d509611783a4a84723140e554218e2650743de8732a83f157c389941d0f7a454aa0ec71324d1506e0038009021d475e2fa856f20a93dde3a583a49cfb3ddc73e859b1ed517fe2ff91d6a8330dbc1e05417a32248ae2fa856f091612ec261803d245522f63be88bd0f3150563a7874d18ad504e6ad94119b0a1c8c6c5540f844e0a52a06c45b0b1e175a37ec6fd0e65502e06b80dd004544ce2f9818722654d9e817869126cd5026249857ca80f0d84a034e2d8b86173c0e54de99c5a166c6f45407835205a2a02c5c30b9e07328e8c5c723a1500e0d6806aa803086c10b83bca7ff123c03553bb812a4f449dd53fd898612f434a8ff0a7f7162431687b8a7f324ec49e8022a7ef249c492802284fb1b0c13e53f5831e470a825c5570d86412a5c4c1dd171146fe0d791bea77f177c9df53f3874a0e743a18370a7e325144a38022a7df06b404281caa7db15c48b753eb8ee61db41b653e98df21b0c2ab84c9090e147a9f3c5f50ade195a9f2c209040e17243098656a7c7171432b53e18ae6195c2e285c90a6e187410153478d8a1b0c54f4f35842e4d1a065c0cb1e691d462f28750a097177482553a58dca4e92658c54f19614b8e349881086f70dec98141b18362080a87fc68525c502462f88090a1bb176c87f458b888643720aec58b02b94ca602d9328a5f302c497c52c180764b02574c5ed15d146e605b82aa8ea706dc8dc42238bc21d4a106c20d044511a601884688e8b1d14339866d0e321d1c3d253df83564222929c5ef24a5493e1cd924ea7bb0d8c83f528d8a7614e4249928ca7b719242b0888911421cda9cec35b045e08b49ce50038b1a400a8b8c621017245c2857c773215d4f660d7809910ed4e369c683a4a7af078c101512f80e644ba9eac571276541ce2269072a78f116422d866f0cce17c49e353d38e9e1d344c653d18cde199c368510d88b2117488653cf884611529e6c5ef0c7241c29e5c45908ba18ec2bc8510a793116422d866f0cce17d42bd93c7897612f49e2c0970da14f0e2bb93b2a783116433c86670be616ac838818f0eb54efe3a68870a77b25cc9d7c09927753dc67b78f530e3e3dc2487c28d04750996361890e84b309949d782591de609bc6e253bb88b2116c2fc84c0a5d349dc7d352e7a5d24b9a9dcc21d05a63bf21f8c3f10c414ede98282eea76b163c22d93a98ee6) (ReplayFast.packedGroup 6 0x2c16264848722b1212e02587a90e1a2d6c5ab874d0c5e16243c281dd033e191437c942b277e2e243fc88ad1096070426384c903ea2c145ac80f122de2d52aa4c0c100da21245f2834302ad551e0709545883e2122276c4c909d9550e2179086aa8319ac383553f8ac2153c6484cb38ac2153c659553d8ba64ff2a9dc6770e0d488e2188713244554e644b8518aa6f11e428955358aee11ac2895533868e1152843c629210d54c61a28454aa4f016401155258e9a5432a68c3db07962c228d4c6332351501e0f29406a397472c28950ffa1fe4054121537981260d0c0e8829f052a06b482e515f811a412e0c581c89f8f15e43864999808202c416f9379055d21aea6881f88d0b1d5c23b85b08853133c2b6851682bf1a14112404b88961ea420c804b0852057c1e5886b08122cea435c5f723ba06bc820816b081226645a691150c764c7c5a5865714061b0c2b2856b10d62d3a4ccc40900da412c5a5923507b62c2a0afc409009610640af8429133226761e58b3a93332f142048b508eef0f6c58a404b82be10a420c83cb0bee012c88a863b263e195c29f856b216e2d0c59f87771401012e0258419079610a40af85950e9a42dc20b85f716822c6c37c899d02d6457c7e394b701322662a5bc18b27fa52062e981d09f8f16547e38b3ea2bf18bca40886910ba1be49df86050e9a14fca7a8b3f0af615bc5008b4301ee14842de915e933b057c85b89251682249c2fb899d0a7e155c2a2855f0cae2cfc5a18a010c1e184c9f7848b23be4e6404a940708561e8c3d08023097a3b4423a9258933b1654a7a8b3f24e226661ed8b088097012c20c815f085242dca93404b82be10a42c6870d0c72063ca9293c124a61e2c27a862103ce1c340c792530a0217dc31c85750ad615e45e281f3079654c40e681ad009604444cc94b7133a1b0c07b8e4caa631c340c792530a0215e45e286390bee236402581ad0399549e1e58b44aa4b10a40af9491831e1c3431c85f724a641e434f949103912ba6539822714e110a621495248eef1b0c19f8776893b1c4c300442987ba1064a9384190852057c1ee849c915f0f445a2449daa6254bc88a8ae90c761dcc2218a8314fa27948f2862f0e9a1b0c2b2833f0e1e213c39a889b113e3f2c42e885522ce1df424e85bf115e42bc54085c92a3954c6842952b2a5f0f2c53b5349a10a17242e385c50b8615e431d84cf18764e643d1879d0c424d240f454e18eca5382a96cee322fa3b72a95c5c9215d10a61ee870d0ad615e429f91150832549c5408a7d13ca03dc243833f0d8610a43008a770e1e53c2025c1e71ffe432c23c88c500955496a92841907ba29faa92c3dd2a4954a6031810ea5074a0c073447388e62314941804ba54a012aa92c4192a4a549e2048a78aa4b106437c815f079629dc221835b07f210ac19a8ed129523ae2a91c35b0b160fe410c8ffeaa33132424386f92a31544e2f287bcaa0f05ac9f1c62f290121ae31784870bd207340e8816b00da520443584ac9ebb172c3104eef81c2145259ac46b0be2404c04084bc9487050c7ae45b981c2055a0afd50f07a6057c52185b90e9a544a2dccb3507a6057c2158a430eba16e476a87a31dde1c4c61d8409189530ee31d856b27c64532521c70d0a7e2cd41e9815f0b7244542bc856b066a10246238a3d18961b0c3bbc0f50e26121c30045b9881231220afd50f0f160f4c521815f2a461d34a83863b222a1d2c2c6870d0bde406c9e6853f0af215ac02384f50c4207940c983cb0ef61ddc61d8a3b187e2cac38985b8aa47290c1e98b352a45057e59a83d30856290ca91863b02be1d7476a87a31dde0f2c1ee8ab70e2617dc61f951d8ad6195a0afcb3507a6290ca91863b222a1e2c0f9858d0e1a17bc2bc856b2a4a52d4a5b91ed20f641c4a8e84f50d9e011c31086ad1ffe06b40af552583e604541e58c3b14761b0c07a8e4caa470f2c61e551f8af61c32521c42b07a62cd4221877323ca290c3a5874d2a3e445431d83dd0ef63b3c35586cf0cc6547438c8ac30ad654862fb8656aa3f1d2c62d870d0bde406c9e6804722721dec7674a4388861dcc8f2842b07a62cd476a875d23d651a438687190ad615cc296951f1485547623b93cc8f7b18a432646018e6a1ef4292442981ee17a43b58429034e18040fd55098e324792295c773035e479429585d6966b0f4c59a92698832102459650258b56409483c4b35aa1e10641e9950b07a61064a84870d0c721be4a8e89ff067e14fc221877323ca1c3c399889b10ba54842b79269166954864ff95090e1a13742bf852d089a547e07a8e46aa3b14fc2b986d7166a2cc4a8dc4c9090e54663619158aa2f47aca348718aa2b1acc2eb526981ee49a2a89c4091899544620c8409082a2cb2a87c44b0f515426a84841907a62cdaa84c4192a1154362ab94f4aa131d743a6950909ba0f4c59884611db611ec34a86c31dd15426a8483d308320f7453a550987a6542420c950b87962caaa84d23508320f6c583550787960f4c620550587960f4c1ee8ab6aa07191c3d455018e6e1f7445354ff97ea0f5462a54fd98a20f545f854fb8d8a1b0c5f854f388c253caa7ccc6f079e2fc2a7bc3c5149151fe0b5947ea9eb18b423086c3109d53ce2ef862d0b39539ea738620a39b0b7c8e652718bf2026411390d9271a0e948da9270a86b)) (q (ReplayFast.packedGroup 6 0xf7453b50eb8ee643aa85dc6c3220d40de1e983db07ba2a5a7c9c185280d2c160a681570ae20462485c5f9031a11ca483c3cb167d230e1b28198917b086c10b83c0909f4a6c39a465f8ef61cda2fec7a31d9916e612293fe899b25e43d24499843608641fc44638aee16e20b2c165160a118a244c0952465118e2fe804b14f61224564846329e912262fe804b02ca1ea488a8adf0d8615e424485df0e9a18bc2ca85890c8a069c3b5877d211e22ac43a84992a59118e1b985fd009605943d4911515be42142e485790c7629ec483890b091207cc1d3903715c6118c8578ad288c71b0c317874d0a96213c22f954b08c6075c2ef85890c8a1e145c48f93118622f4266889d0ed21d9c39b865f04f220ac1f05037a2de42127c9c5df0e9a18bc2c48fa30f721674263845f2a8e144a244c16509122c1698f87a890e317943d9c7f70f79132e93a8ffe891305942fe804b15ca3f1c3d441658bfa012c32287a9099605945708ca70bee16243a685df0912327c36187b318e2069c3b5877d11563f2c43a8485090e32942b986570c1e10cc29b8b5701e2075c0fe47b38bee46fc5f98b570f6642dcaa744898e9a18bc2fb80950912477463847b387aa314a0b2c4cb0f52012c0b287b310e21d347c9950d16093e4e3a685f70c6615ec04a8489167a0724a5b9522891302542bd85df0b1217dc32281a70ed6460c24486bd2aa52c1643887b30f5205942fb84cb00962d54a7c86f9160a107c4248bf7844e4de2582c74d0daa2fc43628ee928b23b92438c7b302ca132c3d4804b18ea21c46518f930aae1b0c37c89cd139e17dc1e78bf70126457c8e181d1030a174c0d68023206e15cc58250378aae4e64582cb05195121c602584cb0f6631d44388f93878a315a438c165012a1ea42bd85f7099621c48af953d215921c602584cb0f6631d41e78bf68f671ecca9287a902ca17dc8df84cb00962d6c5fb887107aa315a438d0b72a891ece3d4816500961ecc2fb91bf035e42b45f886f910e20f546284871a16e4104a3f8c848f6705940d784cb009642b46514489812a1df435e90ad0ba649820b2c7a90c66132c2fe804b0c8a242c4838a7b15ca1d342ef86f92a1a2b7c2fa86d70af6183430786110c2653d43d98ac9034e1dac2448ad302ca2b8c2a288710d7a1b148c18097153921c62ef874d0c661df445e88ad106e3e8c2ff81ef217505962bd85f503e6122c7c98535020e1e8c3d09127037605941fe47b38f52132c02585fd15ca1d34a868adf0ee61b5c30986110df21624484890d0c661ecc57184c917122b4c221835b23ca100c89a83b68f671dcc36b860f0c1a15ec2fa848b206e449c29a871711621e8c04591d7097a1a5402186d112f2055c1af8289076d132e3d485fd0096132c57087b318a621c480dc3c518e121c63d98c530bde46fc1ea8bf28f674fd45e28bf3079e31c2265c04b0bfa1ea43d9870d0a7e15ec2b984cb2956538ca7c86f90d86406c0c6949510e1406e2f7901b23da21c2a7ccc6f078a3142a71c70d0af614fc9fa818f24a6117ca7c930910ae23048d454ab8bde2f148df870d0af653f436185732aaa53fa438cee928a23b923d9c70d0a7e15ec2b98adf2a322b8a265c6330bde1d2c3a7901b279a117c3d9818f18a2132c62a47b38c662b7c57184cb8df217a436184c929c512263b581a70e9a543437c85df0b1218dc0eb86450f0a52ac2178b8910e222f43fc87b303fa132c264817102f61afc02b8488aaa7423c455845f10ea121425e5549961a0f3c59e5523883a30e2a7ac41d15754d2634d869920e145162a58f9d890e03fc24e484b90ce1ffc0fa45fd833e012c3d4884b03ae17f484285790b9217bc1e883d707be4d24a7a8f9d226242e40609144a9eb315c8578c74a69315e40eb819f26923e748988411083e55229a4d0850bde44540f98ca318ae31d464593491952488e2a5848701fe488a892c4311d9d17f642581d70f52067c02585fd1f3a44c43a690b9083e0f7c060806d10d221247e581f501e205340a783430a7e15ec5f994f517e117f6425804b07a20f5c1ef9125139e315c63a8bf7083e21242fe8227068655141ad939b28b20bdc06e84432a4555162088c8aa24b0f7c1eb83d110961ea4025870d0a7e15ec2b995532aae5514aad955d1392271c6298bf3224a31c2aaec6c307ae0f44aae94db18aa110c3b984c9090e4794387851eaabb2c14aac8c72aab73144637955986b6110c3b983f9076e44d48f255578de61be437d89c9138e314c5f98c711092089c1a1858b0bfa0bdc06e8ffeaaa71ea438685731096012caa795530d8655542088c88aaab1be4386853f1609554e386857b2aa31044642554f8822321aaa6c85d298944961ad858b0bfa089c892839ca1d7110c2c5835b21d64792aa5c6f30df614540708848a2b31a6c383484b8f52067c02581f3109618ec84291150af2170c2e285ef22b21d345aa86c32a5a152c5ac84cf18763edc3ce80f10c4207540fa87f91f46088c1e88b2f167a45bea959348a28b01b44349145029d456684285ef16b5212e0258b57009645645ad874d0f52212c5a483d7165e0f4459e916f0dae184c2c5516fa2de155c5aa515980961ea4386853f0af615cc8ac8b56aa37089c1a182f6a2df53d45aa484b8f52212c2b9857b0a7e012c5ab804b22b31be45aa951b16b1) (q (ReplayFast.packedGroup 6 0x44ce10a821705292e7e5cf8095068a118c10a82170ce219a410d8fa703920a540c786d124ee0964374838112c12e7ea8f8095068a118c2fc8b9f002e19bc00e867527664eec9ea853f27ea46fc7d381c921ee46bc0ce816b2782522430894c326222c1438c80c10f4a108c965892d03ba44caa61c9bf0816263a988c943078a251a899c917126e530c49c4b9f812a44cc5cf940b035a42b2965c62b266a1fbc442864e9903225c11e8697098131f60eb85e50c564b2a5cfc095068a055c2b8857b0a7e0534899858d08c63e9c0e490f7033a06b40d7818f031a4c4401180b9016e2e7a62fc5e522c12e7ea4480f108aa0bcc211879f2b8a1bcca38862104aa188c14e86bd173e317c57a841d1721317e62f81d727223204a618c7c98bf2d0c5a08b3b03ba530a5cfcb9f0bca192c4418fcb10ba0f1462f93912b8e2cb262fcb99283a2e6a5cfcc5f078a2e7a62fcc5f078a2ce262fc1d703fa1ff4450872f0e26107462f539183ae4e42ae9d0d32b9b4b4c09948a38822228c2e381ab087e081449089232b95228e3d388a3035610fc10295cd082224844918b3916562cdc314876b0e9a573c59885f92b95573e2f286c30c92222e445877cab9b06ac21f82050c3e1e9430c8613207649bc2f994230bae1acc80984111241572e0e881cd00b200e4988515b80761a5c11e4b338b2616340cc48a3a0ca077c9ef81ab0876078410494a500c6085c45195cb0046573401c81d10bee573c9ef9065035610ec0f081df0412529403182171146572c01195cd007246bc023803f02d6566c30f861d0c26420c599915b16621044623515ba2b631342088b3696672cccae8c4111891420e289851921061e92ae7cc4f08222ce2ae6d06503c2077c0d5843b04124f7ca528063042e228cae5802323a207241dd808d06de19b47f655cb8cf2003c1b7819923a20eea451c1ab0876082483281df27be529403182170c26508c9e088a2a84717cc0c69422ab93037c0ab55c783ba069c21781fca90f0e6ca4355c5a4aa0114a3c823d05e6198cae1c0b70561383686594de9c0b383470255c1888a078ca73c78b29cd56fe2da85bd095956f694e930d036a082a0dfc5eb0b7a06fc25645ad8be616b2239c5f108e50aa69f386d4848b10d4add835b07f20edc1ce839f048e091486587570eaa0aa433e55bb886a084a0c0c1ef030156e637286e107fd56de29a85390926043aadac6b5068a0d1c7e795b380220942ad8c02d03de033a783c0a701a1383616382d305a238a2702ce0d059a0b5c7024e0d9e0e0b2c70655af9d3239942cd8e8e980f1adc60346ed8dda0ab287bc1ab1f4d3e6e2b48f9aa1a7189c2ae864e8a4713242a380f90a4643dc86955ad82c2064a897c565225d56ae04c91d6aabf158caaf55a98ee61e929f0c10927c2183c30985370ba6080a8f8c4c90a8e03dc31a80c903ae07d442587f90ffa20dc3ec91f0ab4f06ac1044681804a1a0427495a5894611928e4c3b32391568e1709448ab431b9480c559fa09e41a4a895219a4320e82acec1d108aa01741438250ab3706bc7d3808f11315666315864caaeb05ac0e091a4a9270edc336876f292555ae0dc83baa91f21747e5956aa56f1ff495b88630b661492a3ec0150036043aa0ec545283949062ed9240a7df176caba43678ede0d9a9cec4f928f9402e2fc93ee8363077c0d846ef8dde523a803c3b307d6401c80582b0a3b317a48ec4213842a4e72001c21300054b6622d92d8a57b163495e46c98bd21b228b3c5dd22cd47562f491d48fcb17843f2505b8932416a8acd1590a25565e26886f0a28f02dca94484b81ee212c2914fbb81ee15448a3864f0846220c3d28fcb10ba1c3c7dd51478aa2193c8a38882ab2b1a843b055938d8e4f6aac8cfa520d2193aac7c6972b1b011411f558b8b4e562aa1ec4cf2879562e8778518a28f21747e580f703f607e42de9146ab130264ac354dba9b62aec1e28ac8a86715c4a1951cd80824732ac3c5f924ee073aac2c2270739458e8b191f8a43348641ce55838ace19429c4c0c12711560626793ecaaff1b0c397557d8a3214542678582a853086ca14557b861607eaabcc4cf0a7155de1ee8ac6aaeb18942ce4f5d899e3d7429e51858aa203dc42e8fcb0c1218148c2557388f216aaab8d039203e16a2ab7c22705dd55a638787329f7755a42a88fbaaad703dcab5514980e645228bac4cf0ad2558428b870f22e955b607a87132ad73eecab4c5bd0a49559e07a912ea15742ac3be55658e9a1df2ab1c431210d47e60ee91f8aac3133c2b491deaabf01cc09a555d8aa2189c32588831f962174aadc4c901ee461295bc7fd1f96218c44192b6a3f303d48fc555787be55561e88bde82d30d940b447f78fee192a7cec54b1f39554e36193da90cb18ac4329334a15342a42d0554f812a072284cc5cf035a4262aa6c4910bad066e0cd8f86a037406c629554b878a2cf2aa3c5d327fa011c25e553d967a0f14597552daa9a220a8d7c5c7235d548e35e872eaa3306a40c281caa9ff05dc2d054fd8862318aa7cc3d118ed53d605980eca7f707bc27744e189c24feaa71c0970686118a7cec32b1f3952de23c85b0a9571a6c7f85495a92a2a741ea8abaa92b0f5c1ef8bd2a8ff0f445ed5459808a0662a03c0e1157d4ffe3448220a4670f2c1ee8ad0a2df502c0a651078796) (ReplayFast.packedGroup 6 0x5914b235691868e0942b47c5e50fed5a3630b85d6ad17032471d555fab9a192a969d2d32abd3fbe0cf8feead131a6433e51119f4e17e48885565ac8237e22eec5dd0d865592b43c11f1b1d2a560c78a94a1bf43c486f56858e8a0db282ec29520ba0a7ab41c2551b915a061e98b18acff06748634a398abe28e2b3ed30b265a589ab3dc6c3232559e61e58848acef063c2d750f582d6470c87a5675870a3a42515c35b145640a2b39c5e52ce3069cb3750e9887243a2b37c0f522c159b63d38848acd70324932566988122c72aa3d51f222a17dc2bd809503a2551c0e456678e9658bab2dc7a71092596c20c8a72acb71e9c1ee8848aa6b0f4458d540d83ae54d486050958bd64252952d65b22d207228d6c75d1dd1453e952924c9fdf17ac03991ac98631b0c5c54c079fde301a51cc1d701ea503251bc021001e064c8a74555986228e42aa8a36a1ef1d0c87b56659d4609d474253ada75a0e7ab31c66d0eea0dbc1dd47f78c56075c3fb566181ea28c2341c02b0d05503619b80c910d506ee00b802103765032b2fc43d077d59760fa88830b6b16d4325565b808e11f2b2cc3311d79595e1279357049a19bc0038faaa55303349548236acab1b7c8774201840202d4b29d5b7022936ae0e08daaaca31dec6ff564f8332064cb26c5f320e14036019900cac9718f49545649802203929b7c15b26dd40ae056902aac7b58f46f782c31bf5591e74382c31d29591616982bd1d69243e01d890eac870b041688e86ac830b04759563f9dda1dec772563d85ae0b0475a563b856e37ba15dc2bb2c730acc3855637856603aab1ac49701390aee159963501d60aeab1ad635059e0b1475456359d6a0ae475f42bb9be237ec15d8deeac67457c01156319fa616bab17c18f29bd58b638d8ee0ac573a74744825d1b4d58a645c9354a553012495456278ea6187c8cf5625a2ae175ab11c565240e03d43e987d71f9620e4adf81faac431dcc1df561f868e024c0a6561d890e1534292561bab122902b0ccd5507563512b0bc71f0e52361ab0ac7951abd167e0bb859e8343013c0d081c2ac271d348ae55f3a13e11143c585d52be6081aa7fc63129fd58460c8847281cf00440734c2f88be30bab07c63b0ad6144ab06c63102ee07c28d2d1a502d6070c3bd81be811b02340e7560b82d64302b04d5cd0c9d54d6a5587ec94db089c53651ef833a073259ac42b23dd0586237861d0c2615dc81c953525960584ad680d9166a432a237c61d0c2615dc23780df0a253f9635083f9072e3f92af8c1ab2be1521e3509486814b0e5405255a58436085c1db46838d06569279bc1e30f1611141ff4dcd9e6e128c6e64f0b89463c2aa63c24f26b6531ab03c6910e09581631e846b0a21580e04c8fa6ac030d6c21a902907f20e7caffcfdd08a9447e362911eabfb3a7c1888ed2abf716042d48582abf3086c10c8402aa831b5414981c8aa3b06bc1df81d1039a01749aa449d81f2127205cc0b90225511e6f8811d1b4d495e2158427084a2e82266d08109993f5e7eb80d2917306b445c42d585aa1a2492b53418cc25502990d46321dd4a763a68406a14f1d343a78b9ca13306a484c509382124c2a80ac1e104053dfe147909294db0d049d0829700ba4a72531c085011e29360118fff288d29162a9948e943714cc08a4a0980524d0480a8f7e93ef1a2416a93208ef317a42a688390ef243e22dbc1af0775101e2038a630b6e1e9c53648e78c7654722dbc40714c616dc4fb93df1436239c52685e5214e28224fbc8e7149a0f444fb48e791ce291420e8a0891cf101c53185b7086a417c1ad902911ce06bc515c3bb0eea5672473c5b7080e298c21a835b11ce27dcafc839f042628aaafcd5f922f719848bd55f98ee616dc1ad840714c610d41dd81b907f240a4a31858b03ce094422a8341055d28ae1ef8a2aabef228439a832708a9558e2e395ca94b30774ab147b98e86524a2dbca5908222822203d5f707ba0f4c4fb8a45216e29642038a088a4f1fe43fe87b910c616dc29355f787962932afac56b2af157ce8b887a4abe317dcad3d5f12b4d01a60348250abe3572c10242f185420bc2af7c1ad010a3e9aaf6c2330e060bc406dc0db01c6008aa29c4990f161dcc1ff8fe91ffd211e22b8846a367514c2d890790a1a17c48d955eb8d623fb29c0c58f0b22185430b9380abd30e1c1c48e70abcf12c423d470985661c221a4c2b306910f961f283e91d59579636d82a2abc71a5c7f15287abc63b049438e50abc7578c185831d1d39578e72283051c81578607280af0405577e0088009013d5776170936aabb704846f855d98022002404d4efd9dfa0b5c1618e02abaf06dcad4861f041557562fc90130046021425e555b836e1dcc8cf83bf0e2e3fb2a55c85d1f96075caad53e18ae64f82974c1ad020a080a965c0950bf218f423590390aee242c25e8187202603648b651e9839a47a40e4417f82b605fa87bc3991f0113565b784d50a792fde009801902252e7e0b081e8960b51c48174463868a02547d381a925d206b45fb93bb2816053487b81c9173e118c5828009016e066417682f3046652aca3892ca97ef02540e48fa7035e06a45cf85f917ee4de41148198ab8b0f3c57a53d58c4a189c3158b66a7671be45bd52e9973e02541a284630cd219c400691331fe24b2e04a86d125d1))))) (q (q (q (ReplayFast.packedGroup 6 0x94e129841d131d094e21c90b72a664bd20a0c7a7023225540078679004205040ca8253122e09949888f2e84cb19e40078021032a094c48b92430cce1d642a082650cce19bc36888f10d8a3ba22a0c253001e00840ca92430cf2199c3ac909d074a089c132841f11e509964ad89592111094e92193d304a6099420e898c84cb25648454253922a244c0cd88fa8377089c8da41418f4e255422c800f08ba19d422d801d028206ec2f8825327a252241a0829301ca12f42c0928f2bf618f4ac5425392aa17c43d38459001e117433a845b003a005c26084bb0136160494795fb0c7a52241a080e52b1506ee47681f3002e0074088891108b2003c04e94b50b0606ec6d68edd1c964ee476b41bb9222153c96a414192aa10e49d788ed03e6116422d866f002e09942f893c7028213040a58097289e094c0dd87a1250d09964aa843904ca4fc42e3915c82db05b43534265922223b44aa81190f4e099421c874b023225549f887650ee615042f2888b10f91506476811903ae244448a89d525aa269c0cf871324b9099696d897504c9148633a86672795046622c8549127e04643a5874d279a24f208cd0a10f5a244447689550232152449f86050b8203fc49b89330a82121c475819f0992116400e91770a4221b443394f30ffe24f40fa81fb24a64f3451b81d508464a8a2e0c119126e24443d689330a82121c4768549127e1814475819f0bda07cc321800f003a005c08888cb013a03dc03991770ef232fc2e047ad8a9224fc08c893711da07cc4888675003a199c00b870527921be408888cb01ee393a302c9370cea19e433396930c0a1d6438294648c0b11643a5874f0e9a248cb3b893c8a93244408c88ed126e1794a96944a82332554476891108ba163c86a893f0a9223aca89819f11063f2c08c88cb2a1230b431e81d50f16188208cd0d5127e24442a790d5127e23b42a481f31222007400b8605126615dc08c80ff1c951816a89888310ba3f2c475819f0f59152686a893f0c5223b4488800f0cf2008400e8667002e47143ac93f90e9a54249e189330a924c4c441888510ba414c07f8933090e149429086050f324bdca5a871f1ee6290c7315509802e0074010800f27f21d3433c86670eb223b40f989110222232c882c0f71ca543563d390a1926226fe02588ec936b031c0994975833e03fc62f4955936a244447689550f4e24b44df854f0bca18a432588831f9626c446f81d7083e25d41a28455289e108c89d89929363153c2f286290c96220c42e8fcb2ad925564da88ed009626aa476c9b512aa26c448290d511d9422e1eb898ea1130f444d3495591da416447689550baa19d433784452a11255647689b1211642244aa508b93620f2c1ee8900936323b486789b1136a26fc4da87a72d3a26aa4d8c8ed2a0626d484593df214226c42fc95d70c2606ac48893c1137a153c8829142a14326d484593df122224b42a4848703561794315864b1106217421f90a0a11726d4845890521ab43541e88992ad2341c41cd85aaa91f0e541cb85b0a11710dc84593f18cea19bca8453af8cde199ca9986d08283116422d84bb02821302988c74d12b54a8e1cc9531248d457622c8675003a41c49489531055d265e22c800f0042064ca5f85ae92b70f444d2495982ee45724aac90d07a20f744cb4953a0fa253e2ea909e922f0d6c90c48ed922e19d44da894f0cde254c4768719001e008400e801729e20f449f8495392a61ea44da894f087224444ad854f0bca18ac325888710aa4a8ca7891e50eca256436193af12a925662f2845926221df43a5874d2cee25629d7c6bd0d8a4ebc4a04953936a253c0078021003a005c3d3895307960f741e993f111da42dc4a153cba7965a44a4756a781fe39724cfc99f119d5a960eb81f8ad471bec75f56a18f4e2722b4ec419125959768349332a1f31b1c87c548f88b211742bc863b0a25485e0cf81d7242d4ade31581d70aa203dc95b948f2cb926d64da83e3001e19e4010801d0cce005c208840f0816247c491969d2d42442c9da93f90eb217e43a694b525ee3ba2b50c8eb07c6103c48f840b12465a74b4f83df12355a7e1a0944ead3b003c33c8021003a199c00b93f7079e246c11392e527e61d640c783d111d55a6e1a08454ad2f1d344f1569181c21c1ab09ce411c860c4472855d7887e44da4b7c6c30d8a25ba9dcc0f709462392797c74d12253bfe79782c71dfd488e79482c71df1480e35e93ae936b10244da499f933e23c28e2c63d2781442e2c7845b0be64ea286ac6750cde1c64b134efd8e9a273a4efc3d1132d27760ee922293a7111caeb49cba0a6442a4dac4111261267e039807112dd261e1f28ec292e34ee477e4939a38a30a2488d69b127226d448889cb0796267c85b83d3130d255e2f985aa92235a4422c86790cce1e9c4ef86410bca24e4b4b8883110a221c7d18855240627743ac85890e9a584c86a90b927de261c48883a127be0d6c4ab899f0ed60f3c0d3877d10ea25c435e849b2b12274a901c939240610744c35203a4065a6eb4d8910a4075a44b4b88831f9624e49ef93c112ae480c0eb8f85133d5a6eb4883d1133e5a6695194f0ad2f24e43d3887d13bd584e3d389df0bca05acb0956958bca584ab49c639278159de2f99676ad2324e44dac4111369591e33780172d21456e148915aac8b) (ReplayFast.packedGroup 6 0x349a346c68d044935c61f486190c2e0a841a984011a0e0ae405482a1064e03041b981ef163a0bb41138b0b065e0cb4ad89359084135be10b8d711ade1ad4681c5910b1e462a661c28326a530ce17c869d1a161ad433e4893805e09b410f481b892e1b4a36ec6dd08be030434b8d230c2a163430683270572206c28c88931a06334c2748fab047630cc022859b19853eae06082f29a07030469182b9064e0bcc86a48939036348c14282f90f2a353a40dcd2305721b7410a858d0b9e170c850881b050a089c449816b0b36073c55982f91f55224e69182b905fe089c1428d230c32185c2e685cf1a3635448338395080235a41f4914890371b7469182152142206c449839505fe346a449c6dd042a428469182b922ba1a2c22b80a90c32185c2008697042a16442c785cd0b9e0bfc6b483e90e76224c36c867d0d620ef46a883ab17b1224e17f821105460bf440b82f91a06224c6a886a51fd9457610a90a104f20bfc66a50d584f2257240dc74b0b36170c2e7816b039e16341d081ef05f62c54541858d04f2333413083cd198e0ecc5a246dd9a4602a410a936b05220acc8ae82e721421b7440d8d231fe70bfc699481b806207bc40d8fd71fe5206e27294a11ab11b7610a915d21424dac17382b305221a2c22b8d23015208448bb84e5240635746868d590dba0e5425b8d5521aa0fa439d86a510360a8a901cd2305fe480a913c2ff1a45480e10a90a1052252846c05177842a4574850936b05ce0acc148803b0062117c69180a901820dcc30a860d24060e548bb8513096e435435892270f9a209492e82ff1ad235441f49302a4bb35741888d44a44f034408d809f00b2349408f8cf2a407346c17f8d0ca2ef08548ae90a126d60b9c1488d230c32185c1ca840122ee0fa46aa82ff1ad145de159868b006202a430a85cb0daa125c25b84650a6a20ec4228c97102a1f4415180d10dba154c6c0515da6d60acc148803b0182348c179917722ba13a4159868b00621b6c8f8c465230b125c36a515d8182183422f86150a32348c30c86170b1a17342e78d19072a10048ae8d67077a353c1f483ab18d6319c23084e518ca12dc6bf51778c1a030422f86150a3216342e1816b0b3645dc0f78b6709ca35fc0a584b723d2028a8bbc59b006213a436d8468a2bb0a449a7514987563042574c1c115d1450613083ab17b5446e2e785c303a144362c685cb0b8613042618501236d44162c6859328b1435634886d2a1431aac85050a98d2a12f2606c74d181942862c8858f0d22446a845c6df0e3142260238194a0ab00fc5995037807230b2806c0370b1e164c0569526999b34440e08ccc9f57331c0e08d0a9e5f34340e08cc89e5b170c3104e299c520b5c1618e129c5338a41608f2c9e3b0b241678d40869b0acc1a64ef189d235ca731c3db07962dca100c535040214ba6eec4e71aed371e00b801d021d371683491f8941317e404c90548a5f172c29786208d53004c00c810e8cb71aa450443f38cb60a8a1f8c3f307e132fe012812b00f130b60b18194982737a47114a438cc6198430d84cf0e3256a251bc1e32089277e2518ddc936b0cec4da4955866a0cdc47142d5805e0b520c0c02d0301235619b8954806b00d446a49598bb625624edc1af2c41167e2f0859e93ab0b84913438387064dba4e8c6df20e926fe2f094fe8b731a2c80641b9837216e24d3c2e52755269617592d689b702f426d499ba21a03da4c7c5e9229126368df9378800b115c002497d8aa655b24bac5df215114ae221852a92df001c609495b8a8a50824aac0f9283d24e607c94d8922f079c6e349158c5a4502489d037292916e604385b892231cd494d920c91e718ac49c48ed8aba574a474c1ab260e44623c6c03723cd0d9e3c6836691cb070403d46db8db602a441d8845102a1f44151841101a523563478a35041922a6b158261111709b4742486d8c7a55ca1fdc86d07f609ec13c8dc490db098413482671bb1219e433825b04c209a4782486790ce09b413a8f1c90cf3bc413d8ef28fff18842e782048f5b0864004801d016e3eaa0f0d1b903c11de676f84e91dad18163449326840f4bec103871f0e463b92103cebf0e363af2047c5f9011e072a0f0c20703c20aaa2e0c1b7294915262a48ea705fe3a6a2a4c30505f23ada2a0c74d177d0dae315939084cb10dc084927884a715e49f241198332008c0d688a8822349bc1b58ec281ef03dca8180f7022226fc48689df2d322552088c11901ee044420c89d082232444476811901ee07cc33c801d0cce005cb49875902ca044420c89cf11c61d34882414186b64e6c15740f78282255433a866f0cce10e407b94892a66591c9dd86d112de1c647738ea306363b3a07bc11904a621f44418fcb0c5625543c5814111da075c0f98911003a005c08885410a92066c07b8407078a442c46e40f781ee09922a4c8d51f7630b43b981a712f9150643e888710aa221482988831f9618ac2f2878b03ae42dc2a092b72aba3eec61691850eca069c4cd90ab238a1d344d245418bca116446e83cf0ed6233c2a095cf0efa480c47245418e961d34b3b840684a71e9c0a088ed0232075c4aa81f31222007400b8253022223a407b8265131e42dc4d3876b034e30b48f887fb13b621548e289e32d2e177c2ee877d079e275435e93bc84cb0dcc3a794bf1ca5)) (q (ReplayFast.packedGroup 6 0x1b742308a750c524f6c37d8b19079e2cac619c43d0d1d21fe6e29512906b1e9c36ec3a3165e1e2c2058b4888c30e8c23083d7165e1e9c59c417982f22d6a230c78b07ae2cb42308a5915e5118623086dc8f770774aa146dd87ae0f44595468f8f0e1e2c0d7903f08aa3e44a4b8341068a004c00581cd295a07222c7c6950d2641c2273d2d30c5621fa230c61f0ea50e8e3c59510860317cc81242d5a2b21c2a164c389070e2202137c4e71de235fa0e7c1cf0e3e1cac6c041cf9b161c946bf40d58b9a173c1dd40cf8602073c0678d23043216442c785cb0b9a0354372826f05920b5480386bb2d120e9216ac5910b1a50fc1d142c9839e185c2e687a4857316442c6875884df035434885910b1a1d6418083a481ab0dcc137830105aa0b2415c821f10121f3c0e7832701820bdc23086dd0182183430a858d0e3e1cac68d8d8103de1a3c59180d50a3204a498a8cd48dbb0c9c06082f705aa163468c8d8b03de1c946bf86dd262a0c1466984dd0252035236ec58d164e16446cd887888c3073c23094108d1f163426e84e91af20c1634a95e685730c040e78d4305721c8c69f42b986020ae40e787ba85730c040e78d43019e348c15c86b1060a34da164c2c90602033c6918f1d0566073c6a195a110690c0616586dd060209bc0e780cf1a460c9c4ae82e10d1e504a36ec301039e1b746198d870e52362a619c6dd0602073c193871f28252ba61828d688dbb089c1178301039e033c69185910b1a172c2e686a50d761d640678d23064e0e8480382cb08a21b723d8c7b11b0921e668c8d8d0b3635da3d8c77b1b191a3e1808461839e585a180c0c10d1e1ec413781cf059621e466784e703de0c046bb8ae905221182574ccd31c5a2ba2230c58d162a13a42308d7f096e2c3a43cc2cb0182183434786150f62146413781cf10f207bc68d871f1a3121e65888227164509be130826e8f77350c38f8d40860313a438f8d7884df0c041378d4f039e1c7c6a8426f84de1a3e067827193aa348a137c30104ae163469b82c904e209bc6a68cc7262a352434784e52942352a347c3731a6e342c016868f044a202442191f08603073c18087bb04da095caf58d43106b0c2c67a42b9843216442c782b88f770c04136827b1a7d0c060678d230602095c0e78279043256cc3dd8cd51fda0c2c66047bb8b1e164c01d87ba90631e546c447b18c2a163430691b7104612c428b46a5843216442c786e50d3a19f2180c2790d620c0413d8cd08603033c691803b0b1e164c10c805d004602dc358830104f633fa180c6b1039e09ec1858d8685731b9487341cf85960ae40678d230dd608642c8858f039e1ad433e822f04661a849ad909d258d073e15c80cf1a461bac10c85910b1e073c33e822f04661a5c449895c839f0ae40678d2306e61aac68183e3039e342c6a68d6d03de00b441a87cf200a33dc8bc82e11865073e68186ab11261a9415c80cf1a46163c0e7917912ba33c422881ef109256ec58d830106060eac67e83eb19f5073e44980cf1a4608641b9858f0b260b841138231054a008c02687b100b2073c0f78d170e5234620e7c5c30b9e073c2e68a71060233341f583bd16120eac68781c119951ec61f18cf11a7a07bc41888350f621f3c180820f10f20e9c1f58d089a071aac44982b9019e348c2e685cf266e4b1c17082271a0633c40f7830319fe34541cb83bd1a1133c61818cf09a132c241d5830319f5340e6a68c338e52353a449c26104f6353243ccd11201233f215cc0cf1a461bac10c832701820ae415983a505ee30cc68186b5052e219c43c839d019e348c1b983e306b60fac6b788931a1234dc69d81ef075e2c226b7c807106635b41808d3d1a2135b66858d3d88a2344e0f7842090f30c9c0678d2304320e9415c80c105ee340c35a82b305aa0dcc99b8879112620243e78cf3060640140f78d0a999f34642748d1290f333d41818d368573033c69186eb04320c9c1ce83a5258e0d6c43c8c3305960ae2619c5910b1e481215cc29710ce2572067cd7104363fcc2c8858f019e0ae41cb8ccf0dbe30ca667cd1d0f2a346215ccff3057202a4150832701820dcc68483a505da224c40088152caa3464af283e70f463442067c2b906e6033c68f889310121f3c15c80a9066e56c2067c0c1019e35c410d8ff305420c9c2c8858f0b1a0e5c667822704660bcc36f90a10cfa1ad40f78d151b1235341308b150b3635d427f91b69a2b1dec69a4ccf9fe60ae419384510f461b7622a884885ab00bc0168d08819f35c47f980cf05aa345410d90a10e5a345a16acd150e563462067c1ef0572030430682a1064e033c17986150a2e2c8c6b883730b1a35b416a8397236e139c6be8d830dba35ca273c4e51bb90b5601682b90152163416a812d09ca139cad88d411aee36143e69315100a334c137821e85ab16346be8d7f1a7a0b5427481291ae64c546674d6d85f60ae4060860d05420c9c06782f30c2a145c5918d711f561af46b88ff30e1e0ae4193827b074a257414b829f00ba0ecc6b784e71ad90ece1d9913c9f571af4591858d164e172c2e18397236e12ec590877b08c235ea067cd2d1ae23fcc0f780a9005a04b415c80cf0f9a20140608fab0e5a086c85086df06e63fd44498d3e9f57086c85086df05420c9c2c8858f05da08cc33e86b50e5a0be46a64d719ae2) (q (ReplayFast.packedGroup 6 0x497c5108a1f1452108c1ad902929261a3ca78866112f114c61a283410a6210445104531a0b2136e1e88a1e86ff159c2b28bf886eb0dd41bf838507123a2ca438ec88223114c088437f870e399a088c34102220dfc26d8b71207a416454b83d1179d136e1a0837f068a28741938b0701ea258c4af844b0c6e1e9c5eb85672c12179462f80c501861fdc0cf81a503461ebc41783e088ef1be4513437f82220d041bf926f20b211dc16c83f9255a290a23bc11106fe416493787f3255a28da1bfc11106820dfc5218b81179611dc2d2875c88ef0d04088837f148611dc5c08bcb0dd2366c1a28cd105ba0b6c15283f707ea377426d9529070a3a3c74a8e3f09d2289c07a8b7a89b70e1468f8e850c42136c18c831b1c7e14c474b4ddd870a37aa668c37f02222e046cd83851d0e33441868e8499a304441bf8b811b360e147438cd1062638fa668c111068a54a405a8cd107fd2f2e1c283871cc92e061a08d87148757a43f9816305b2225c02292912c9d11de088834108ee1fcc17282e705b2225c6ee929123460ffa3f9c389070a3a6223bc11106fe1d0c52183f528622f2c521861306820dfc3a18167255a04440f3861d0c32075424c834501820ba407187a727d653c4a5f875d23d61d6ca3487191ffe22c423b84930a22175c29f85f30fe60f5c53847f38c6e38f43f987ef0fb222143278a2d24ca2e0271ec38703e1377630e861305ca54e26c3c2d91fc9290e1bf874302220d1466883ff05ba0b6c3d3875d0eb6163431e84770c4242fc28a8a4321ee4a3a668c78b02212f2e94b82f486ff04441fc82dd05b20b6c1bf838119a242f43c5903117960ff2668c11107f20b641c0837f02d617041a283410f160ff40ea87a723d61a3c1db8d8112c235a46688d869ad32c445bd968f17bd334686988850fde43044c3c3c5161125862b3855b144d1a3e12782510ee655aa1bbce9106ee3b12088c34506821a3c088423d8cca08f22e0c3751d850f964c383e507ce3aaa088ca1d12c22f446b485c1179e37745b8965719a204422e0cd6917a217045b88ddd8f4e2f5c2b38d8a9ad32f442168431179e17045b8468f86820d142058a211ad217045ba87a701ea2fbc3a795130ace223c3ee920700da0f5c54d89db207e1a3c0e495a9203e4cb47294d9b870a3a326c5c0f503ba59740fc45c1a4de06dc10485c12cc63fb26c3ca0d0866287a6c0cb8108662f8a6bfc1ef1c7935e613982791e0935b61ad839f0d3a0fe410982e121bd25ae0cf905722c22194443811d244125a66b881ab2bae10fc10489691236246458b8b090c521dac1e28b07152a572c58a85f90e9a573c58749699ae235e44b4896b17b20f145e8496b835610fc1048d6d114525a60d58a950c6e10fc10495d708222f644b5896917da1dacae5874d0bf2573c5f34d7988222fba6b8cd711aeb2dd42088aee9ae335c46ba8bef214a2c2a6bacd751aef104458b4d75ab3e35c26b9d399162535c6584841117b135be7d189be9adb102c6b4c3c517b1354622a959d068e17cc36a91ac9a9b4b140e445b58fa61f647e588890b6a07d26a1c6c30aca1cd26a0c71d0e4a3afa69fc197185a0e7a69ec2af23fe0ab40f386209a7717542e3814b03a134de92b8d37085a10cc5d74d37a9fa2e8a68dc2ad122e0aba5ffc56717f215345ff4d17a19640e268ad3cd1fb6537a51bc445146d3446343803108c9343e05b8112824b04946d68e4b02463aea092c125024e04bc6cb41259b4e04947224d0b9d7636b40948df69a1334247e48a9c9a133f24a3f4d038d3a0b9c48784ff05ce208c7e9828f098533f631e90be99ef18f489641699ffe22c40b447798ef237da67ac5f109161e1cab0856912f2535c30d8611262d33c62b0957499ab0f4451d4cd187563a7a667d0a90da933368f3800725010bc606082f09997001c8cc4c338ada14d2230c247077d05d60be817515c90e8e004918086031184208846107461e2c180841d188920d61e88ad28603118431b878b0c3e186c3bf8611106a1e9c62786410bca30ccaeb8b9303ae5664442888f1f46414c3ee841f180a0c04626874d24821674a15879903de117c62486f30a22146429f80e124ca28f2180c78b0c3e575c5c981d70bca56644418fcb199a1e1c3088301292e332a666c423087a44ec61b4ccb8bca1e2c30f95d7172656640eb88831f9640fc660cf85186d30ce3c58835157230cc5c9878b0c3e0f443a98c3698671e2c41a84610f4e313c55c9057110a3e8c85c8c4d11063f2c3c3861b0c22075c0cf910918be108c078879d198240941e89497186e430c6194cc1833e317c078905711063f2c3c5861b0b8a30ce29e9217189520d620e84618f1620d459684610dbb0f1459d446198661e2c41a8b2d0dba118453c87870c2210f481f949706021d746608b4b29d60f545854cc18e9e1b0c1c38e8098671e2c41a8b2d0dba118453c8787078a2cec21e89db207e525c66581c90bf20a2c36a4835881620d459c85e50c3e1b742308a752bae2bcc314892312421e1c3c48cc118662cc48c88099246a4444595853f241130ce36e88351672187c2308a752bae2bcc314864911063f2c2078b191866413c5954c338dba11846198a7499832c1c36e846114ea330459885f919960f3c5954ccb8f0e1e2c21e81af207e525c0e64cc1960e0cc436288351672) (ReplayFast.packedGroup 6 0x4c603384530f4e04441a28341064e071485b878b219e160436a81311b024bf47674131a19e17941258f871106223c4448fcb0fba2284b4a816b0392474403695df23ca529c38786251f4a03d40988b088c4b3ef45e441319afe04c22c0c5ed09323e4caf78a630b0207222f6c97312ce246cb3989408b0312647c9816b031616044b98a4c8b031794b4a824b97c22dfcb388b14838b1e9c229896913b606bc0e3824b0bf23e9c8209345038a14ce30b95a884971b541258bed16162fbc5ba8be70c4a1d342b380f52b9e16fc63e424b882209f48928aee838f589c996820880cf1e9c0888345068228b44fd951311063f2c2088a21216e433c50f91131419006e3d3845302220d141a083270de60b9c16e801b00ce0e940b581c7235e063c1258a2d2d2a101a125c18f02d6092c2998bef180242dc79b874d1b023b52299d5132d2a22245f688a123ca159cab441c782220b9c03383a500360b7437987a708a60d141a083270a62071c125c24b1aed139e387962684971e143149513110a222482988a10f321dec0eac5670e6d071e0b586f303aa092c0e38bef15361c3c38985671f065a545f5888517da55842f88b0517d22c2c6178f9e84973cdcb00824b154e11ce5438a712ce62a62125c24b05730f445f1424b8bda0f445b9896b1611075636a81d51b6a1dec6d741d58de607544cf807317ce35b41e88bdc83ab2a9c54f80bf8c52554a033c01b05ba1bcc3d3845302220d141a083270d32019c387931d017e14c40ea821b0e860e643ac90390b02071c79b835b26b6092c4cf897916fa04549478bff1c95092e6d48da5061a368a0eac3f907ca071e3d78bee817f07241cc83f9207e25a2033c6990036114c08885330eb2019c04dc18f0391019e1a0811108a61e9c00d86990572019c05f82dd05d20b9c1a2853101360e641fc83e517b20f4454d409b817e1a6429987590e9650a40e3878b1e6e479494883ff0b8e17542e8877103aa16ac817845908be19f4380809b08e6130c7ff853f00d603c412584e716e60f4454344e783ea067c0d38a9884971fe47e5883720a6220c99991a917f9026e23f858506fe506c04d41c7a7e649bc6b840bf8d3214cc3ac95a50ee60edcad483bf285a0e6430885c90ba640e42d586d508b245aa033c6990a661d6416e82e905ce04441a2834100ce2f1405f853080cf531c033824d0f16168c00993f2817f085c34c85330eb20c9c3b996272b5253c4a16861b0c3e1e2479a866f04961ae40e380bf01e2045467a84e70b0319c42c08da907ce3692338c41114e116060398411161d139e5f78a9b17ce139c58541c7842e54a468b853d0b062ffc04dcdad1bee0474725401b88a604441a283410036026c34c85330eb2071c10b935126a601745e2866f28e2028caec8d16838f026c34c8453003614cc3ac82dd05ce04441a28341038e16044ed818f152a47440d491e527e51606aec9467294e002c01c8f372c4e4fca0e3c1c70b023a7c18f8e408b03071c18e96128a671e1c39f87a48137006c16e82e905ce1e9c2298111068a0d041d2839f02c600e410d809b0b8e17342e8879b0ee61db403392e51e6e4a441ff89170c3a529c29e80f7038e14cc0c78a630b06472c5338ecd06363a82299c11105ba0b9c3b982e9068217342e38067073e0e941a28531185a57ec2998ded1c8204847504533863a391c1868e42838f3adc753830f1ca1026e1d291e50f4a185c3c392e5013607164ed81af038e1adc9a9401b85ba0b9c2298111068a0d043d0879d268a19c44ed801b074a071c0e285331172175c9aa848d224e422a299c5910c320ffc972401b82220ba41a0834505ce0b743388453268a276c36f879d0f421e9ca168699057214cc00d85811f2e23340e39628919b4e3c2f9863d1199160638c85810cda1d642f9863d031e233646291e88037006400d801d09a6577c7d08a631ae114ce229934506820d1408882e705ba19c44ed879d0f4214cc00c801b003a02d4aef8a632bae17e49f99329224e0452299c05908a64d144ed87a1294e044c9378f37035614cc9f981c70bad19c636f879d0f42114c05195d9013650b434c85811f2e529ca33926f1e6e556c01c93f28b0303dc38c866d0ce212343ac8d1700b6400a04dd5d901460e941cf81630072086c809809b00b6400c96e447788a60d0469484771da20b74a388ead119a171c3b987a100ce57f223bc7a708a60d141a08477105e2044368866b0d621dc474f91e50f4a186c2c086f917f9160676989611d9a1604a1795c3111b0c44756482f8d261ee63ca8ed488ef114c08887a7068a0d0476787f708ee1ee436188ce88ef11dc694882f0e363b3476985810b0a1e849368e470df22a842fc80f5224e06ac9d947b9837a114c3fb8ecf08ee1e9c41785a50e363b34ad28ed30b02161444687150f7219f43ac85f125b1233e15982330d3e3a3476586f90069233692c902f0d321fda446c82f08a63b3438b8580905f159c2af8bfc8fef3b3c3bd8ed48f5f159c6e145a58df2555a291c7130a4514c61a2834113d20d041a285310f4e28b2298c345068227ec2f383450682233c46681110c5614c44b0854f0ac228a45128f9701e2193444188851f963e8c8b28a0d021a042c68b90b9080d14c631585e7068a0d0446788cd0222192c4418fcb0a62283444687f7242e)))) (q (q (ReplayFast.packedGroup 6 0x2bae2f3819f21da45845758307063e42ec63c4aeb8bce067c8b0921701e23e5c63f47b78dee1eda559c56727292a9e28082f6954b0f443d9cadb0f662a0c20c8ae48f672b3c3d98a9f886e078c5418acf0f1628dcade83cf154a299c20f8ab294cf0d041138a6d236a40dc14a47b39506191c54981d724861eca521ca4307a20f5c6204a4395860f145674a3587922d12516cadb07ae3132515d4f106b628a6a27834103892766219801a93af275c57589d907ae316a4ecca29194e28ac64c843913b22fec1e7824b18f527665148ca704ae28ac64c89d715d610e422a83d100ce43a463d49d793ae316c20e8b6693af27645e08a2b1932275c65c951311063f2c85b8b67222631ea4ecc9d9193228ae2088b6693b327648678aea93b3078c1eb8c5b0b160f4463d49d793ae1e9c65349d793b20f2c4eb8c7a93b30f7457549d793ae012c5e049d793ae276444c8a29194d22662fb91dd113200e48584a2988322d9a513c56501ea559c512cfcd22c9267e4cf82d305ae382a4cfce3b05a23c524b9cdaf04e63a4a136cd791bb209b46df496ba6ee38124b4c43b2231259eaaa8aa092cb3f7cb4849638c7217bc8f6858f1a2925862f5807721f1257e2f79451269234524a0c71327d1072e2fb81ab039514be31d90be817301942e586210a5e02e248dd269123505e63a78c0c82eb05d40bc8a7a923731142088b2e91df49d426780ec91cb184c20048b9a4460af445c48cf857a3c9a076c007002203b2466cf2b0582389a45cd223056e3c0a417c82f057a0b1c754482f9d120adc74347f788b6117429a80f68f730d847fc47af88be509a3cbd2450475007e2fd8c06801b003400f819528511e3692882cb056e387a3a4ce29056e0b341658e1c86d319ec3b7802306d21d223c3c66d0eea50620ccc013000e06623bcd5a521261db607b9118856b1bec3ad82b51d7d1d6e37d8eb4856b0ad474a465f806e1e34af045c1a29e41c2234c01900160392110c009257d087601d823682bf3b9476c849f1dbd006e21c801b1da21ee421c821d1d1a057c3b6822108aa0d04140828d249e3a7c6d48e690392070455490e9072e2aac1d58ec2844310e410e8e8d06e651542e0421d82be095c21c87790872197c767801b1da21a240af82570eda0f8c3ca87970f4e3b54349821d04421154400880905260d1c14487eb10861f146d48e9f005201443c3875b21d21ebc1cc84688f5f36a473481c911ca07045558ab50f271dacae747878e721d0c7fb8ec28cbf10e400d8ed10cbe1ee23bcc06708a9197e21c801b1da21a240af82570eda112c1f1821d04421154400880710120d041a388151066210c21087791be6197c6898e688ef334a41f1871b1da640d47568f372522579448b80ab01ca506c723465f88721e9c0af8455068e0d0400d8ed10eda1e2c23487430732416c6078a2f17061c9c32f44698872006c7688d290f160fe485e8d3d2592518c6f985950b4e11a4765421d843a366a0afc43900363b443bc8eb902be10e400d8ed1105e1dc23bcc4390ef23a343b6878700ce25723c3c27504b609cc7678e9f269e36a23bcc43900363b44a44877905b23f943dc47798872006c768876d0f2a3b54350877125d63b3a0afc7291d9d006e21c815f00363a3417384548037057c21c87791d9e006c22a477188721b44408877123c9006e00d902704b63a7a3bcc43902be115413a801a82bf1db421c8d290f161c2c26e87791d1a1e1c372923f1a7a1c1c83a90ef1be6140c284867f1d9e3b54017874f1d9a3b2c0af849f14691e1e21c8ead0f0e2744b2a84390fed1e1e21c878b29e23b4c18883171d3e4c34723477988721e2c34e89d50e0e3ab436f94f11da60c4417f8e9f1d720a04a63476d88721bec768876d13aa1db421c86fb1da20acc6948ead0ef20b046f9477988721e2c02089a52a664a448f9476d88723a343b682bd1d591db621c8e8d0df63b4491f82d11be50446358935302211cfe21e89da8d1f0f7c0334671acca09a412d8e928cbf03d41b54625839a06a49f945a58ace483c7c145818ace57347c145318e3637e223bcdfd063637b21bfd05f035e28aa15cc63b2a4104460d78fa70da9019e3d3834100ce04445539513110e2154442905311062074229837f02622a643b588ef2cae1794314801b064e0ae453884771d3e10b43c98795153642ac93c8f3701e20a841904477954e544c4438855110a414c441881d0ed617943148453064e0ebc20887930f2a2a6c85592791e6e03c4150832285733b441d78ea482230d04088801b00ce114c1bf81310a620c9c15c83d112ca595ca898567110a221c4448fa310aa20e44508581131e2f74312847717be16948a9831b1d491896584841121722f645f08a3708e716a41cc903885730d043d3845306fe04c415c437f80ce14c43d3834106fe11cc2f6c2b9154d11ce23983d116e603d40cf8c5f161116063ca865e86ff114c1a08111049635d403385310f4e0d041bf8d7717dd0dfe07a85e52b06220c7e591f91536459458541c5838a0eda125d02929e20d6c0e2c6b50d1d04c63b981b7038e0efa033c4530f4e04441a0806702622f140c78a95039250a40d581a90bda07144b4878b14c507160888131152a06ac0c781c90be62f14033801b0f4e0d141a091e9006e00f443684770b0a0dfc6c087791ad1) (ReplayFast.packedGroup 6 0x53c487490af122e1bac0e288b1028256eca16839d007e48f2515c55b0df230020f6c34517d5071e0f68b51038e102c59b41c783da2d4454181c7115e1e14541801f13ae18cc921843d0ee6156c37c92b1110a2224207905311422c9c3cc874b145606dc17883bb080e0d741ef8b15044e0e9419b819500722d9c39b4a2ba486007c4eb92b111063f2c5418c2b160107b6516841115b607b41e88a2a83db104400f89d7038e2b6c82b8885248607b420f8c230df2156c82988370c660bc420380c911220f7c2ff816b17da1e641138f76981b1be42ad88891142220c7e590ed22ca3006183831f0e6528b62088a2c9457104463541ed8c66181c0ed8adb20ae156c37c8885106e07b427841c7838e327200fc7a7003d26e6078961e803f137400f89b9193a28ac6008c6111860f1464148c391863182600d3df17860dfc5ffc9d919050dfe21a837e97f7320c1e18c60945726e426e801f193a28ac82c807a9457137400f8a2b18c20f5c5764a2b9372137400f8c9d178610e400d84331456320a5f5c43b08a92da62a5957e913310ecad2889893b70f4460b49b98f4e26e224ec6c3090e0cdc24e49b989ba007c0e3c41116d901ee57683d11905007e4eb801f00f6071c5a289b913b6071c5a28bcf160217945f58407127624f431483c5166e2fec324864b16c2153c2fc80952a9e2da4a8c818b02063e5a5fdc8831f96571c20783cf01e22c9c58a80e12c3d2fae900958297c3159cac84bcf927624f41f181ab087e44dc104861f078a2cdcae585c70bf21e945b0870f266e158498786c3111222841e7840f0e6a55fc58a8b27064e1bccab749db950622bc0e3d503038e101c190c40f164e0bc61a2944e838f071c43f8b00838f24ec49e81c725661d4c985909308de03c45b48cb316c21c4c2439231261d071e0db843d0ee624ec49e840705e22a0c89b89db2c4e44ac0e3926f041240ec30e8fe91a9a4fe408980c32572011c296851285e3159c0db8629087a1dcc49d893d07c63e0c4418887111e207442a88390fba103c593840b166e597c1dd824106ba0d7c1ef8b1506823fa4113833705e22da45e78b61131e1e54aa942f1866e159c38980f91b8604cc19086f305e12f3e7cb956112f24cdcaf64bc98c5648da5b8c6110c36144a4ded353039126ee8e186d4936f371443e407b8822007e00f807b16a226dc4dd8b5b07a642dc59b49bb936e4f7c21a8b010bca26ec20383370ace03d4ac18883111e222440e87dd11424994a7889db01821c3c12093930e66447c1908b270de62c54150834105e526ee21a81af09122d8436190b70c522cdc3a795cf07aa1d9458a965f048e35424dbcb45136e26e61e58b5a936f2d149ef8b010bca26242038fa520d2560a4c4cb45079e2c54062c347291101ee4c4801f0c8e275c03d87a8818706ac81d963280f701ec5da89bd137218ac2f280c30c96220c444885d114226dc635959b19261b0cb138b71018926de0d589bd13720f3c5f6843f2bae580c104861f19260f14ae586c3189a171c8af87a5256603163879193080d030e2b385610a9e101c649909b193501ee03d8419191501ee4dd89b70c5606f48528c6b035e10f43b9903f2cbe1794a898883110e223c444885d10aa1f744508bc9080e03d420f83370ace317c6119609026a16fc0d181a5018a030c03687ab0f8201ec6268a290d7a1b149d08bec80f71d3c1ea95cf00f52f264de89b90912324c36185610ec6326c2b68edd02220a2c14491c302aa055c0b180df02051d8e07f8762970341645df49899312540a29ec53d01ed262600f8b81131242dc9ef898b883a2e724c4cb81086a0dfc5c08bc1080e230c21a862b1316262443e94f113b603d42b3833711061c3c1208c5f2c12370c40e81a3034a031406380c306421a9c40b95e4978310d424488c318b221f4a7886c30ac2222438795f691871d7421a87f32bd240fc02288c2970326849ef843917560f3c5bf969b083e2e325b3c6bd27412c16a9983cf16fd268e5d583c51739268685287b390fa2224450888f0fba221c42a85e5087226844d1862b037a1ecc203833701ea159c8b081352c1216fc0d181a5004a030c3d587c114521b0c362807a94531cdc3ca877c8f6711541a28b04803f1ecc00f8b5114522a0c1ee8b5a945310d454194f114522bae1eb8b36803f2bac00f8b6716fb0f746454b71888e06dc4de89b90ea6589c10491190e1e03c4084846f1936324ca9f914a96cf1ecc82c801f15d60f742f38bbf033e45840b280f5080d007e57587b30c8e275c5b389b9137a2dc40db8b7d0ee6597c00f840720ae223c3ee83370ace4c2c07885a50b0226d403880c118462fb41a08fbe803f1dcc0db92b321261d4c2378619003d2df65b38a2c96e32d9c57589d7176a415c44488a111063f2c0cf85e722c203c48769217063e0c1c64d8f972176324a5b3c7b320b21ecc21a8b67145728ac8744b6795d6275c5b387b282db05cc0b64b67a0ae220c7e583d7173a459407890ed11122284a78870f242e0c1c62e8f9721763162575c7b315b62bac82c8ae500962a4a575c7b315b6290e21a94f1083a2b0c514c35b145243a23d9c9d714861ecca814aa581b243f23d9c7b3154a0f446354aa58f662a942f387bd111222844418fcb168a10e43c5946f15d62eac0f18a372b7a299c582c41f182d)) (q (ReplayFast.packedGroup 6 0x16b264cc009193132ce83d8fde995b064431e94b6994f311cb018bd0993b0f2cabb4b81830a2e02192c7130649326e2b291669933134c8e5449d8aa61272649ce5f1cba45eca31871889db13b49294c83a4760ffa63fd173094d151e2a3940c8fef1fdc9464131888e04c263dc7732cbd31e62a394aa98eb13a46884c6b872e51522cfc6310b3d2d6e0068b5a978717cc5e14c618bd24692531c49914c531762219452931f15944c74c5b888e556a62cc5652acd15362a68fee989b48e4a2381232d0d31060d58a948497110c1254c2f81664a0a611c1e30f1643248b894f0982f078caf94bff8b1e1b3a5fdc19110d92fde2bc86390b1a133c29794cf03ca2a94a9b8ffe97db0d6c8914bcf8eea553229dc1030a7514f622d845d0a792f361a1916e978706344364bc187f2498c1ff4bb597ee3e3a2a1c54324d6466c32748b7a12222da238c4710b5d24ee37c893a97571c049794b9d9fd61c1a5c0c1ab20c24f8407b8b80971b190c8e94b81979a008c0c581ca96ff07bcaaf4aed95da0e7a5bec1ad00fa07425b6c17d02ee27b2095c1c3025658325b3d5ef00452d862b584cf264a094424886b522992c16113939b15db438c1ce4aeb8ad64532034c5d70d6e01a2567c1c301e259fa561c5791ddd2a7e2fb93b5035e1dcca0084472be10dae2fb836a95271c0c99c408d831602323b1c54b0ec52a0e38789cc94cf18ec2b5912c948706dc857476d82121db2516c773088e4e9a4e6c9cd20f92896355929f1021273622285d5218d26263368988934725e408a49a180da588a192c0f90aa60c9409a8735048201b4a69498b829614524c4c6730e3125862a589609277156c39948c38e2603e4b0e401f8832007a06ac5bf18be0c1c479401f803e003406a8bbf219e551206ac00d01aa05942038337127631d43b59113038e1fec3fe89d710aa228446185e90d8624f62b28a289277003400f9545216e107462b4523866e148a071c0e3213d007e49d801f127a0f2c567493d87ba24ee006801f18ea0f4457248c3a22a328a32ad561091643844bc43c38bfa3b8200fc00d2a06106400f40e38b92421200fc655001a2b9465688c3080e007c4eb80c90abe107462b835b146e0f0c5df401f880e1dcc00689cd003e2efc0db832103c63f442c580e3032e1d7462b941502ea39fa00fc00d15ca007c20348c382ca2e0244cd4c510df465c90b4655801a10445be8ada81c718ec4e789cd0aca154c6518ca90bea122cab08f97224e042c08685930b22008c4bc80e329ae44b2190c447036e1dcc2ba87532c4e082430c86b30caa175a06ac00d0f51007e88a8a271945003606a800d06422c049ef8b51003e2d143d38bcf16d9007e06a801f13ae1be4319800d06422c0449d893d1132566c5b68b612aa60c9c5f5432181aa0c845a2886f003e275c20386330f4e2f845b64321864221bc00f89d7080e1be400f89d70abe03543d394f116da1c3c19b8dc290df0c8406a8989001a035400f89d70df210d4244837f08aa2d8459b875d068e0d14361874f0daa1c2c7bd432181aa2d441908407003e275c2af80d50862362c3d38b6c864303545a880d506422d14006801f13ae1be431987a716da156c2f292b1081e220c4448b271f96228423195c716c21eceaa9830b2afd0c8606a83208edf1dbc1dd46078bf20254a7640d59186003406a93df003e275c4d0840701921574869888f0fba181c932898a8c0f268c06a800d003e275c46189a1080e434c4429053106e157406493df0c6a1ecc5d586f9079e107c2f285ff09e22dfc5c687990c0e089c43747b39186035400f89d71342101c4d1800d21a6220c7e58fa50f65268e06a90b70019268646180d5001a4f7c5128a2d134628b400680d51342230a516c0d5001a230c5e08a25a7be0dfc5128bab08722c12512c37f1341278e04c905c931b4aac17748ed835a0742461c00d01aa230c9ef87a717fe2f0a461c0d5001a1e9c85b88c281ab007c4eb841101aa00343d38c9d0ab606ac31a843f0412179407892b111062174476840701920cdcb0448ed81e20424a0e8c9a8b6b0224825436b844e263206ac0d5003e275c31a800d06d6101c0648411176a157c51c80f524ca10cc3ea85b518d61fbc64e960b21610dae2088bb506d61e9c64e436b803e275c37c8635001a156c852864f18d6222424488a1192655fcaa9830906160daa073c00701cd22be3948edc9123157c06483c381ea289493241c7886628e206ac1d703b62ed2006c7a7001a2a0c457800d1506007c31f81c7127624f400f80d515d501ee06488ec801b2244006841d15850036448807b038e003400f89d70c6a2fec82b8883110a222442e883720a622841e184070192157437c83370bfe1cdc4edc77b0f310f0e21b927904ca03c44ed83c3283a31724edd41d18fd224603d81c7001a276c54f486f8e9621bc44849db838e003403d841f13b610dc0f1878b146e56f4533946e80f7071c82c800d80f6003454981d713c62b3c92190a293c7003452181c693c3186c30e83fc801b071c00f863f00f600344eb83d120ae222445085e713c22eaa006c3d720ae222445085e7003e275c0068b9d13c343b40cf8a2b22c1003621c906d21d2003415282a7049603540a08667297501ee03d8aed003e18fc0e389e313c20f5c63080d5886a0d6c06a906d0ee6) (q (ReplayFast.packedGroup 6 0x20e442a88851f46179c21f914909b6089c208835d07a2236446e8a471e6e1e2c51b8ffd054e29b41b1806d0d7a464452585612b7e12b40e185bb02d63ddc3be435d887e089c1a08773036e290cad283bb1fd2118446f835d06be42e44f4801f0eae50940c890cb21c63eb405682ec93d319f484095a90dd61b7c17744db83da231c8a4813109b523268a58a46918f10fc46395330822400c20f8a32918f07b446388c909b70f7c26d48c983da231c87488c907be2882464c3df081e2572463c43f1f22400c208840d87be0f445ec41ed881a10fc0f6841113d2089ca9988c9118e27c44f785e510fa078c79b878b146e3ff43b58887054e0a94536836310aa464435e877d0e960e9401c909493d310340f689e9229310fca9841ed881a290c0f6841113e1103621f9159081a4524a99900313e1452621f90031cc72b1c1e78a9a881b456421f8e632a6610348a4500392a6400c79b5159a1d23e4473189f09f2328b421f95332cf9398e20789ea8fbf18dc3ef4e1d9cc63872573d23315cd32c60578cb09d735414a6d4b01827a3e42477c8ef1e69257e0068b0083270a0c75c41198232064a32ac5690ca91b6e31c895e8c4b41043124201840214e2088c11126e10b1616286da8a87189c2a143698cf20da2681cd03236d196e12e865aa29f1064a68514b879e28828a4c95d079e2aaa89fc41f155944f619b81d4a247159c19b913693d327bc1e789e89ffb10dc113834120ba3ff4891513b81e222d47fe51378e6a1ccc35e86f3053e4e2417b51258066211a891c1b5218d44462b3856114a5442631580c70ace557a883c3dd14f143f637d8ed0a1f70f4463750f9899e15b42149275154943ce0d595a6a1cf31dc20c8b4695b71d3456d465f8356197c8c481c8822703dc08980632b4a558c1df4779887616d43bc4f5188f255f273bce771ea2166c7b050e3843248b47d649118a9e1c4c48850e18df64e7a061c773088e34447f480c2a1bf063c3424cb98e961d3465c4d4d835e10f481d8d4d026143561e78b46a1a705ac0c793bf001932e665c800ca193573c5294cad8e961d34656800ca18b425c59050b1a68240ba855cf85158d42a636f95a888e317c423846858c7a1a1284bc56500e6215441c87e7215133c667881c1212e573a854cc61131d428ea928b5a8fbf1e140ed87de9cdb32f40678cc8804f009c73641758b2a10640bb81748ab301cc2ac509d83ba2d2284dd1a122fd017e02f8fb69b3712046cd48c58bde231404e805b00be3ee284ad19d1d9142162f08177038541ee1e58b1a977f1b0cb1149c7883224da49ac9c7083224d2580cbbf08322c02838c41915ed41a652884191405419e50b841913f1417e5dc841915f5412e52e8419140d40f61eb8a72a06f17a4862502787ae314a804d00913e540962af8565193d40865528514a03f075cb5281f50846484a809c16516ed40460b28a90a0130f5c51f454d8d8615324b0c6c721e62582803c1d7175d40163319284916f163445b5003a2f249e268bd4331a2d3fde0b28af89feb12745ac4ff38af257227f7d1eb0e313f9620c952e9fb717dc8ee4fd78832441a196c41906593f364ff8223080d3f2644f87369a13067443b426384c634227dfc5f723193ef620c804b14dd3eae00f8b5a9f4f012c5784f7b8dca0b747bd87069f43067c2f391609ccf141c7334f9f8dca0b8434e879695cf53e45734cb188d207a2657ccaf19613e4617580ad23293e0e14295e29ef71984331936d04a13cd600396489e570acc15746058c0a01449b44f1d81620b7c9174cb78d5632da782c2b301c908e62d7800c846f08e411b866324893bc630891a282eb05d455d4eef8c26473a76ad62520410936127824d0cc2001c11d4e5f849a093c008937c93f713a472f4333a63e2d5a196c333065a27ea2c7c63d0b1d3b2e15982ac90231a5c4084ec9a2ae082a761c2970d6a49fa3a3c3f70e8e0dc275cc03b26fd3ad645883bc9d3f009403c4e998e9a0032294c52907e2570a2bfc4970afd11fe24b847e9d1b046c0874e6d838205fa15fc2bf1cd93a2e16c86eb0f2d39fe3758e689cdb00bc8084e6985b6487a733c14905d203aa532c56714c9399634e82e7121d397e0188fd708c929962ad856114c939761d78242996f14b47d9435185660d4265ac337066a2812658ccb1196a155c65b4e4393e62b7c03a8a9c94c3390c07a80ff14c1390e50b80f917790ac637286ef01de0ac271ec3271c7939063a68b5a9c7b1cdc36280669beb1be45dd4b1f8df62c7a61ac6fb0df230d26f2cde51bea166c6ff46658cca19cc3834e299ce21dec7364e1d96ee0f3c5d144a980e617ac41c87e7095137762fb91fa9b8b1d346454db58832285c0648bba9b53064cad694829b371454289861d173922de9a48b9c843b087411b80450391033606688b7046d362e1408970899715b426784cb217d1b8e37191de9b03058c95c49b9818226e26bcc3451aed30be2c68c2e9aef10d422a4d7582ca29226b6c5ef11cd01de6b48a2300ee29726b4c07300e22fc26a8c4cf2c09320e7d78c82895312a484a4d298be64f04ae54775819228fa230c77508c1345e458943a9a2b1d2c3a685ad003d2916522855321f5344e06485fe811f062c0474d11830a0d7489f4cf581d618f495e497792ee0bda668c58d291a50242eb4cb98c7a) (ReplayFast.packedGroup 6 0x263417b41df8c921584363884e8227540c086c411022604349ef852d03be152400685a5078a26422d2c1ab2bae184c21f8d29041115260be83c50ea2159c52341df882204349ef81ab03be260454a840c83bf104408681ab087e0824aeb861302264f7c0ef8c372a261dac1e7888710aa34a465385dd0019077e2968411021a06ac21f820901e2575c0ef861302264f7c54a800d0a92169487985f90ed61154193862b1a2a4324a899695111e05ac0f787dd237607222d2c67906e25a540b592188a93043421f8455064e179429684110356082407895d70c26044c9ef8a4713262f242b391091a2a43cc4438c110bf2215441c80670d923192296c411021a10fc31585490ed614f41e293df130206ac104810901ee4f7c29688e9189600342a791430e9a05acae79103188d152608681ab087e082408480f70822044c9ef899118d214b4474854f186e00340be87508a7b06ac54a840d0a5b06ac10485b50ed904662a490768027001c009811889b70cac48843238e361ca419144378e363d5a206c21b0cd2085433d8759073d0996336917b25c9044e08681ab08764194ad290630412187c098919f1a52095c387800d081a3e1c44488a10226066c9ef81ab1146329c2b3967a8227103408681ab08760824832861f233e04c481d93a308c20994089852d0e7e018c7c693df03a648d4ad290631a5203c430c8beb22be030c193853d0502199c03d87070cbe366c4b8897a881b04349d190650c3e467c21d81ab0262118413295a520c60824694800d246a1cfc03187730c3a40ec93793df081a0dbc7ea929d086e19e41b4817d1a9a490495c80471f46420c4428a65241910de9ef88a31479103608693a320ca187c8cf843b035604c423082652b4a4f7c061841111bd09960d5843b041241949ef877920664aea086d503021a0f5c206410d8bf61c3c2069057110a3e8c85c800d0b7604342d288891142136c180826507a2078c21f8a37086e11e419b9153187917ee4a984da8b77043420685a504ca33522d2d05909b710341eb840d021a0f7c26d858180ce150e21f84548a7b0d0409844db883e104460244d580e20cf42d2440d883a103223cc58d19f910de5da9684881b13545e488891142223c3ee888710aa159c23c81e309b6043418084372b7a57e447d8ab7083e17943b583cf066e2aa454b83411e6e1034152822914523b2435e80f1116a0a7226ac4db04ca043426a89ec89b7416423c44d5878a27ba23cc41d09a911be22f930884cb191c3d484db07ae0434237843f09b649bc29e81e312a6427c13292790e1e17242e780f10b0211e41e88c3d0a8630fa2c0d229001914f608684db08de14961e88411186d11be086843f0602191c3b987532256589c82c930b21261c3c23780f1083a14942a195d08a4b104462544db883a136a23cc63d0dce3fbc949446fa12603dc0db88bd12d24c2c082861d0c3241649378aa508de1acc2eb85fb08f2146484186df0f0e4aea26dc10d087e179431584db156e13544a9826524f21c3c56080f10a9e192c441885d283a14941e78abf090e2a5c20f8abd29c62aa226ac10d09a9136e086905909ab104455c44c58832104456944ad88324cba23ac4192aa111ce20c841118c50d7e7ef897686bb1bb4963919e821b0434a81429786be1dba0f6cfd3291d04361ae81ed0ace4ccc44788890fba228414b8341044e04345218337081b44ec5419136821b07b419b843f03da0d7408682970682159c99988850822103411385e71112228444787dd110e1f9c7d1811b0c8e44ec89b8f8f0e1e4fcc29e816b21720f4400f899103221c4c634847325a2070c633819d287a3eb2239c43f2516264429e8227068201b4a1c93a120ba0a5426295610be21b340da84d519a11036113856726662224450888f0fba0cdc2b391370e1e56a44e9878901e2570c8f18580852f04340f6835d087e0a5c79b82a5066e159c99988851f4642e400f88870fce0f7c1258a371112228444787dd081a01cc23a80f100f60f445ef847317b911d60f184990236431c4e685c90e1e454c39a92d907a23b245fd8bde881b179c2b381370b4a07bc5674297882204340f6835d0d1e10342b39333110a3e8c08d8773036e28b41ef90b9003e0cdc2c680690be21b540518be70d8601cc6ec410d83da0d740868411068210fc23a8337044e0d042b393331112228444787dd110e215408d843f226e44ec38789cd158e1dac2f2871315b228a435e829712de29b430d94b888eb089c2b393331112228444787dd0ee606dc5f695a507760d7c2308411120a27a489183370cc61c3c9db89d3152603c403d8ad6821b07b419b85e50c5610440f6856706ba4ccc44787dd111222840988e63146e0d8c79b82a5087e12644438855021a2a643b58a290d7a4d1c23a80c903de2a84b4a8473003d11d647881e32c1204dc07880f900da082c76489cd154649dc23a8978821b179451b83610f16159c99988891142221c42a843f0d8a0f3c88f873712021c3c38986f90f4a27345668acb0baa1d9408690e3195a1df21aec1ed08220d745e48887111222844428fa3087e107c85c801f095a400c20f83d1182112b621f877321d206dc1dd8337095a1c3c38987a518421844a1d9097183912b685d9153183a11cc60f435d887e400c89f41ed918e07b482b88870fce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ac22f876c83ef107c00685db0c56044c326888710aa1e2c21c81f7034a5a541e7816b0ede2de20fbcb8b034b1dac2ee417d883e176c315864d1112228444787dd110a20dc3c58113128e2e14b4a90dd066e05ac22f817d1752068c5d285f90916298c03d84bd0ad22e9a0d1c8891142221c42a85dd29c242ea0bec3370ace12742d28911174a01b40bdc6bd2b0d05e6089841f12ba0f3c5c2407b8ace18ac06486f9127601ec278870f286905a619e9214809f05ec0bc804f12fe00342ed862b01aa193444787dd110e215407a816922c105ee00685db0c56035432688831f9647e40bcc04f001a104437741698b7e06940d185670e9a43742ee877d24ca1b04002404f809e04de06b800d01aa176c315864d110a223c3ee8fa30ace481c03680f3aa0e0722027c00d0bb618ac326888710aa035c089841f08222e1cb4a816b009e2e843b583cf0bba2dd49388bb0809f003406a811301ae176c315864d08225a540b8817b02d61d3444787dd110e20e442a841903de0cdc0d783a70ace25244a681bd026e5824036804f01e63ea43d58bb110561b241f0412b82ee1fe43fd87ef0fce04aa06bc00d01aa035c7c3969503de223c3ee856724c9035e3668113001a035c54590a712b1035e006862b0bb619344428fa30ed2035ca4483410ea5035e7d190b90226107c54440d581ae003494e9047001a14ec06b929d0eba05a40bc85db0b12190486e95132d2a117c441888702d6215406a8a3b034e1dac1e788750efa287435e849b2c35035600681f70a76035c94e81690eba05e421a88d32a26221c42a88d129e21c3c44488a12d2a05c40bd816b0bb61cc450e94eb148217742b080d5217505e60cb8b6d1ce105a6089819b1421035e006819b001a5a5406b853b001a05ac0e4809502d1035e006969501ae003433d8f8711063f2c0eb853b02ee3e1455b40d7801a14ec06b848902f205f40b4417981ae07dc6bc800d0cf614ec2ed886511025224a78873f068e56d410e964302f105a63ae816b23861d3436a826b1dd1035e00682c9001a5a5429d819703ee1d7421a800d0cf63e1c44488a1110e21542ed817b02e205dca78874d21ba1c3c20f8aa9068a07bc3b28aa90ee623ec47b88f511f20e9c1f184190e622a5c1f08fe9105620b43f58803104e083406b8e331c1e38bc18382fb04520d946f1922d1c3d035e06e80d702d2502a3b2c93b280e37a233dc67b0ef207dc08987650f0f0d14a444765878a106c5c2467b8a761de408992a7001a1e1c31590a72b9e19ec23187648f0f066c0898a8b07a22e423bcc1f71af214ec20e81130ecb107c5c146b3883a2a2a29dc00d0d663e1c4418fcb03ee444c21c81f70a7600343b286b31f0e1e2c44488a1110e21542ed88d711b61d34b4a841f02d605ec0b88a310e62287c3b7c1bb14d91cc636287310ef91ace00681f70a761d9435990511f46044c3158a130ed61d34ae78a1927c605ac1e78a0d24e2107c5074765a16e1ace3b7876503ae3e1c35988851f4610cc85c89ee8ed30d6c21a90290f0e41b23b2c11313ce25643a5960107a2284a29dc1f7001a176c29d8f8711063f2c3b2876903f3075c0fc4769801a14ec7c388831f96075c7c2877908721e2c00d94c708aa0d14193800d0c565a5420f816b12ba553caa086c5182a3a8c18d81de8ecb07dc062800d0a763e1c4418fcb03ae3e143bc853b001a3e1c4428fa3217210e40068f871112228444388550bb623f447f8a990d8a1d34b4a877d02f605c4398c7650b7e1da43b391e522c21c3c19880fd01f61edc3984787abfe2bb229dc0c50f0e3e4c2da8779001a044c315853b29120d141e78607883e257229dc945128e2dcc30384390e1e1c4c22a91e51752174469d853a8f0f1de400680c50ea71e1c089874d12b21d4a3c3c113151a0f7c5b94779801a1dbe315824b06b6176c32688851f462c1487441f9a38654cc0b5842310ca26e40fc4607928e251436283311222077c5d48ba502063e5c3034753879e2a1a359d0ed241627ba0fbc76f001a10440fb87530d663e1c4418fcb03ae1074660476f801a10440fb87530eba107451e8489083a311c3a696950d8605ac4dd8ee88d67044c50a8b9302fa0f143a88ba10ac21aca3a9c41d24522ae2377c11303362e4a0fbc00d082207dc7c3888710aa176c31586ef0e9a5a5486e816b08be1d4c4648a470ed643243b6c77d0d7a56223a9c00d082207dc7c388870dde5a540b581c9208201b42fc8a532222459a377c00d0dde3e1c44381130c8e5a540b591c32a9e07246b8806d079e31942b091668ddf00347c388870912513c1a2841f183a5a542b086e7a382459a0fbc6cd001a10447c388851f4607dc85c89f083ef075c0068f871112228444387e7110a3e8c3f788831f96176c20f86e7068a07dc0bb895921da067c8b2960d03861e5407880c100da054429f8c0083ef3e1c4428fa3083e1b9c44488a1110e21544418fcb0bb65a540b581f7044e4e349c7945a83ef2b6c0eb8a9b0d8a1df42df8c5f03ee03c4198831f01fe42ec49d8ad915aa560456b46e7a1722ab2366c00d0822044c9148a8e8d6712245d8467b972e0f145d2466d8d8a596232fc0f127da15c43778f4705fa3cca046c5f310ee0234961461b8732402a2fdc49d190916ee81d91f70411169619b80f90269152610d90f08a5b) (ReplayFast.packedGroup 6 0x5f68e1809301e22df40c38bcc82db31241e28c6682d3013c0d185f302f204dc2c681af2a26220c447885d0fba05a41808773087a4ea4ad484850e1e42340be816d224e2994b35819a834704dc0bc816910fa107444488a111063f2c0df8ab882f310440bc41a181ea31f20bcc1c30346013c0c785f303ae04dc31581a12a26220c4428fcb0fde107c0bc82c903ee157406481f88593107c3f781d70c5628cc065855d03f3430437c8191a0a620dc2ff8f99032107de4648a47044e526c3b593f30e9606a4a7490c882f3013c0c785f30c56553c54a8625033a3f7c614967708461d2c22a834502f106860e181a3026e18ac63385e52a260f3c4418be91f9607e40d041c383462f140274173831e17cca7781af0b1a442c3b9843d0e7e22fc14b86b704a2330c9ec83a50eae05ca0d1c411034621f44418fcb0386444c56341c390fa04dc0d18c0d10fa220c7e5911318cd068e0d1843d0ee6013c315887d110622247e5885d083e22840e18aad0ab61be4a628ad9059203d44f8834503ed0b262f2862b22c25a940ce943b15aa55fc184955283ef300432f87b315a9070e43e88891142068c4418fcb037f43b45159164812315c424580911a2d068e09b9513111222844418fcb15ae179c0cf916101e243b44d9843d2b4a1dcc027831f242e0c1c07a8c972176295464793ed1a2e183cb0841a194aa2f846334191906e05ac2d7845f27f505b620e8c4a82d31074624413782d2064409b816d083a0c04027863d0c562f2444788890fba22840d08be1186d06862b38773087a3eecad48c4b0e1e0cdc93290bb018245d4623416982d2064609b8113082205c20b4c9b702d904de0b6804f0c7a04dc2f985ad031e16ac8e2874b2072117c208816910fa221c027858d0be6437c0c7863d0b5a1d5481c81730b56117c3a5862b0ace4c245f08c6482f330443c98c1c82e750a421e877327521cfca7788bf0d72133424a416982262ec443e85670d864754443413782da104409b816902e62b1c7318567227e17940d38341279e23ca0b4c411026e05b4a27816902e7179c0cf966e82d305b42b38bc9227e220c447888900ce3f2c42e87dd1142447c07a897d0e1e05a456c956115a904de0898a8f083e2e1c09b834107a2513c5d0416d8bca05ccacc8887082205b402781790322066e20e8a3c832317cc31e8cb9031e40e42d58a53222211ba0bcc179032210742f2959911063f2c0eb8cc08323013c2f9858d02f905e62f2959911063f2c0278bc30be6437c0c781f90c4a47bc11d8c29068a4f3a0b9c41102da044c50a8113009e252c9658bb10be618ac32486c30ac2221c42a883923b2063c0b8c41d172505b60df8411009e06441eb816d0a4a0c0443e88831f96459407890ed0846222445095a90e1e05e40b9817082f316a47cb951682db06440df841102da05e41e88a4682f3067c43e88870fce20e444287ef0bca013c31e81130c56191c0d0817907be35c41a383d103364cd40e1841f018201b4608951b044e4e8438194b10529068643e88831f964594078819f110e1f9c44287ef0bca013c0898647207215dc0b5933503860f7c060806d1ae20d1c0a8417987a231920b6c1bf0322104443e8887107222143f788831f96013c31e862b02da513c193817914a60f7c0cd955300ce4cd416b8a3282f345940788f97242e295a0b6d0ed0846067c43e88870fce179402781a102f205b20d0d0ed10fa220c7e591651112228418f8173860e42ea0b6c87d11063f2c8b2819f21da221c3f388850fde1794027863d09ba16340b6933507be070c0d0841f004a3a7c3e58f0682db05b420f8c1d01c20d148b29217063e0c4c1838c911c56384c214879d056105b68b280a7018205cc4d789ad01e2137490b80fd192205b4267856d085255e43e686df05aa0acc7834191837e10444f88191083a2ae20c8c1d710fa220c7e590ab009e10f40c881a315a9064621e8903120a21f444488a1110e20e442a888310ba013c31e86c30ac207dc0c8818905921d8c56c42c9899e15b487c8103223a14e20fbc6c31206241434291d90b8a172414b876315b215b490e41bf822610445478a15037e0f445d041bf82260f5c5c9804f087a06fc2f8903908d616a42bb839907be430c9398b74837f044c1eb8b9310fa221c3f388390bca013c31e862b17620f7c3618561037e066c5ba81c3068e01b420f8b8701c2546ca0793a10e06091c36741798be240e423585a90aee05ac0bc41a38be240e423585a90aee1d5c1cc90c3076e12ec25e86b12789066e2b086c30bca33c20bec1af0e7e1dcc8df806882f3070c1cc806d219905c620e8c4682bb089c1a0900b13c504de1ef8b7481af213c326404f801a066c027407b82e20572027c137001a176c31580d5009e05e432688891142221441b80d70236044c4a18567083e0cdc5c184390f165a5486e81a308be2e5c2fc817d091601ec5cc8f970ad21aa453184bc82fb044c3158b9b01f22dfa0bcc13702f105ee19b81a282f300342ed862b01aa044c027864d111222844438855110a20dc06b90b708723e4c0be81f70bf205e419b817b091601ecb4a874d21ba1dac1e7816b08be1df493886bd1f362dea0bdc78b08723e4c2ed80f714c65a543a690dd0ed605ac22f817b0ef905e62ed862b0c9a221c42a81792d2a1d3486e876b0453)) (q (ReplayFast.packedGroup 6 0x6e3d3801a82bb020c476401b847a006c1a0944f03760d9409b815d082214ea0aec1bb06ca04dc164801b02ba10440c78c6d0ed606820aec069044e0d04a4d815d2916104424d806d176e2efc64a449b8822296a164c1bb06ca0b22238c3a502c60e7a216cb3b07a229e219ecfcd13c906ee00d969f037608f621f969b003506ee1b281bb047a0cf421683d115e910b621683d1168d06ee00d847115ea1dac1e28af3044e06842f981ba88e3006c1a08471085a2d1c03485250ed6089c0d0818f293605745b1948b0d862682238ca0b1402567c50141a1801a18bc0d0442daa26220c7e58fa5093506ee0c786248343089c1a0800d04ca1d3493f86bd034206ea1b2c01b068252220d0c16b12e901a62168bb7085a10cc63640678ace4cca00dc01b00d2019ca27406980d21e9c0d0836507be04dc3d383cd88222b721b2c7a703420f7c00d824b00d21e9c5628069003604c412583650d6506860d0801b026201a41ef823c867b280c4fc8a59141508f64f28a79150a21fc53741a1803601a43d394f106621c3c1ef89e50b562a1200dc7a70036019ca4485431ae1035e09b8470803701a400d8075079e04dc0d04075879e035a00dc01b00d201d408983cf034101d6034801b079e01d40d0c3df15a101d60d083df1519006e0348439003649e40788075079e29dc26a8b4680eb28041e889e48037006c03a80d787be29da03ac433079a29ba034c06900ce513c11e40698f4e08f4098823d087a01a420880d680d308f406b87730e7e0444034951d04fa17cc767800d0c5e10c458189f915f601d43248c9b110d01a639f95ef0bf24d0c299806881af08f406b833d026e1cfc3628bb714b6044407a8ecf1c9a451c9968eb3062a3b9a19ecb531406544c44488a1110e20e442a88851f46179449486c50ace0cf439b87350dee1bd437c870f169a56a4180817319720034440877d27de1b243888767224908f63d380d7047a16046b8423d81ae08f42ff83cf168e2bd44928a01124e158c21f90f28ac718a42f285f30bf2003459f80750ac6192c8b388868bff035c0f985ff0c571e9c6b845ff8f4e035c11e90d50bfe0f3c43f8b3a893747e459d42c9826e13c211ec137034710441e78c6c81af035c2c685f300d2035c21c878b0c56531c24c845500ce068c33881bf27a21b540c3818d16cd068e6c381a30479035e06b8d7706fe53c439f9345268606660cc81c881af126ca44832700ce00349ef84390f161e9c31594c701ae013c97a864d079e1b1420e80f518863e4c1648a63294e1b54726464d879e293a06bc5ff079e18bc2ef8b472d2a05ac8e891e50ace1c3c06b449ba912019c326804f27be1e9c24d464da7be5712320c78b1ffe0ffa315c4390f1607da30ec5c52901181e20586dc885b10b42188bac8ab7156c58845ff879e280206bc6c501ad16ae31485e50d8a159c06b45a5882231b229dd1f515b914965a9840b167113c620e8411189d133630e86130a260bac288449b879e2eb21dac4ff154d07de00e81f6847b17cc1da823c83ef0044004801903ed12565a383d1150911c64c38b0688df2f5c1e28be2885318cc3cc43e1a52a3fe494943b5912e521ca2285ab00164ab485e423d8be6225cb2685af217a063411e8f8086cb013c0d081f98be61634034c1af0ee601a439f41a1826e10e4b4d81370f1610e40b6804f063e006ca44806706ca332c6d480450072002c0d081f9298e19c4219900f0ee21a4c55b836d07010686a7893430ce24b8c3f983b529e21dcc02786d50ee228942f8943b0916333c0ce853f03410ed61ef89ec86cb019c3c58439037e0ed4a6386711b0e0d921dac77329e2071421491eb28d2361c38c8bcb0ce20ed49a2943b07c110a62c695e906ca19c41da8069268a17c41f0c26b12e50d9644b82d9252216c218fc787026d09b6362826c83473e4c0c785f30b5a59dc1d283a10c221164118819b201607da0b6c16d009e075c09b81a302e60c7c438804f2a26223c3ee841f1462159c07a920718be01b4684431f82e61e2c21c818f0be616d48e1954f08aa5504a6381c30eae08ec338860683870e940bc83a0834705b409b81a300ce013c0c78341037e10e43c58173298e013c3628a9500363a8c0ce831918bd06fe36a87710cc2070a0b6c1bf02da04dc18f83650036107c2198aaa86cb3e840eb9087083e10ccb30431f837e05b409b804f0c5607e421c878b08aa019c1a094c70592028c036836513ea0c7a1b2c5a920721d5c1cd87710ce10c7e327888f0fba0f3c90389ee859310e422a834100ce0c7c133827304fe3a141648ea2863f368c134825b1b5e3684164c2330ee107e609b868f291107de24c8a4c83871dc48168470837f04dc21c9533026e05b40d1801b068a107c4ae843307be2aaa0d1d489026d066e1ca8cb30b5d06463aa93dc82f30e54b1841718a2248fc289416d826e05a6a2790e90682092a09bc41102d204dc0898170826f044c0b481371766544c442883720a6107c5c3816d1742013c089862b0ab61be41e78b7507a22a3c0c7949b23861d2c50a8d130f3105b608981692a26222445081371766107c5c3855b0df238f4a274169882205e40eb8137009e18ac0d185f302d2544c44287ef02da107c20e81bf0ab61be40cd80c9032243020dfc04f0be626044c18c05186e0f3c0d38bd118be) (q (ReplayFast.packedGroup 6 0x220c4428fcb1f46032c539822316321da48fc8b1c8197019c027801b019a27f421e903f001a03ac58c835b019503aeb4a816b1f0e102c1ea8b1d12ba53ac0bd8b20819b019c00685db009e18a40668f87110a3e8c3b480eb0e9a3e1c44488a1110a414c7d1862911024fbc019840f12521bec2b3833b0f32075437f95530f021e0c35f86c1108d03ae2078a02819b019c006804f019a3e1c44288891f46228419e843d060256a43878ab2819b10f418095a90e1e0ee4033804f001a1d347c38889114222040b594eb08362cc437d842e819718a400d8137163a2bc44fe85e522c5024620d81be80cf18a400d8091021a10ec0db80cb0f1e019c2f281312a6627f42b3864b110e05cc3b991a714e60cdc0668b230df22354aa98b2528762c82066c63d2ae24312033c01b0122032c3c781b708760334a998c7b06ba019c38580eb1b161d22033c0cb0122469c0b9843b019a54cc00d878f021a18f4ab88067110e103c53c8a03212e2d2a065c091021a006c0b48b19019605e62058b1c82d302440db843b003603340658773060231ec8d38fe906ba2fac0db843b00360a04937906320760dbc7ea866506d225c401f94bc819b04c404840cba0b2024600d8345019a0f8406680cb068a006c0bc834702d204dc21e87732b4a06cc0cd870b07460794a89888310ba103c57b8b4d298a24b40488b4e83cb06cc18f89650f7a184444495a911421c3c20786fb085e2d2a0d9c6290bb217c43de888311123f2c450840f0df629e41848af6833718f43b98fe92b4a07941d1822f2d221164235819b076e0eec12381b321022a9487c95a91f661d220f2c8b72692187c854870682f303340b48137003610f40bc85f128da146c13e81fd03ca1c2c1d181ed0c2256a4963934301da1d220f2c0cd02d205e42f8813704fa07f421e946d003618f40f681e483fb04dc314834082f303340b4843d003607f4385849508c60bc430895a902f20712231c46312e1125696386ed2b51118e9bb964482f30e5c0bc419b872e066a1d1c96b056907f606580cd02d21dcc21e81370c52006c31e81fd04fa0bc40f28341864e1bec2078329a7b62d2a0f2c0cd02d204dc00d81e485e33f4cb4841fdaae211ac2bb90c3076e0eec91284ba83cb1b5413e92ef26ee4bc2066c34500360ca41a08329068a0794065846306520d1406681e589e206fe2078b2c819b0ca41a28629003603342f894f10e1e0bc41eb81fc819b10d4ad2832901960d1400d80cd03ca53c46bb96452b6a3f3c1d181bf179619c4583432981960ca41a38d77026d118e21a9532880742442e0432980360d1420f895d07aa51ea0f2c70b0c7a265c3329341252e4d2494a92930cfa3ebc0f286e50805032e1a2801b01960ca41f0c169026e2c7457883cd94b229ca194c0cb068a006c1948341a07a2c62194c3b9019610f41a2801b026e0ca422a82810a360d02194c01b068a032c1948137077210f422a83410be20f345548b83144e30221a0c32706520c04ad4870f07c20d0443e8463111210742ae88a125321cca1f0c30119ea265c1948647092a0c0467a95a90b1a18f448b83e11f9e59547a88c5c892b15542c2910108c50d062d491eb28d259541a0871888c7302c1eb8ab0865327ac1eb8a2e81970d14314801b08c605a4a278137064e019c441888f11123f2c42e87dd11421bec2078a7914062bdc2b3830912fa370c1948b4f0e1e55840654463868a107c0338889114210f418095a90e1e1154193841b13fe159c9c943b9887a006c1dc442dac864b3a1e6c7f30b462f2a1a2c43d0e7e16342f993a90d7206bcace43398df60cecaa9431f8bce178c53e40678c52019a178cb19160e2cc419c81de80cf019c93e89e483332a141ef8b1682fb1ad49a193530331006e00d914902f909967d187ef2c1a13842cf41dd83ae2abc92f41a397560bda0bec01b068a513c0be41a18ae24f1a0bec7a703ba0bc426a817d07a216920bec4d505e205f43d381dd03461e9c1328ad10ed60682132c01b068a118c13241a1803606849fa83cc8347135417887a703ba068c6b842f18f4e077418f801a83bb0774178801a83bb077421684948a67133c619442d80360d14a27842c89af1584a8988872d2a07048b34309833e30ac5a586c3085e4f6c184957a885b077426a951311063f2c2168a7715ea30ac59d442d91063f2c1e8842d209e29ba0eec17d00360d1423184552912513c3d182651ae2006c1a2944f03ba4352132c22727ea09920eec01b068a513c26b8af50a664fd40ee44d780360d14a2785b508c614cc9fa8a95013635c413e86d5033a174c0d681a9079e2cfc59d93f7066215844ee8f53168615b426b931a8a670034314801b068a513c2318533167e19242b088870dce450a299c76b03420772292cb3b0f262d2a0bec7a700360d14a27817c89e3102c1eb8a78885f1584abf41fd87aa29c20bec17d09aa530c09b8533124505f626a852502fa13c20eec3cf1ae105f600d813715e62cac59689210c52069c0ee876b085e1eec53a846316621924ae788830e9a0f3c7e5800d1ae207f42f9817c8a4b135429984f189e21492299c1370c0d13563c3801a81f303d407c8afe89371a1c4fd40e781ce52621b2d44111550d062b48d50859351f46e389a284cb099493f86cf2992516a11ec9e102e20fe20ddc0872899) (ReplayFast.packedGroup 6 0x19d433786670e0a007400786cf01ca27144e485570d861be40108f6e81cb1064333866f003a003c36780170cea1c1419c80f7126e1be44998fc5004315cc3d4400f801e068407b401d8672003c00e96930f51007633380170cea1c1419c800f08b2007407292531efa0ca417a83dd139241344984017801e03dc6b680e4801f003c17981bf0832112c07286790cce1d6407b867508b61c1429081d515d60b2417182e90f463cdc0748cb51e961094496400f85e6039407b8459001e266c00b94b527a24f24a6e8291052614b200bc1bf01ca266c20c866701ee486c49980e513360d040df8419001e008400e801701d254349fc4341938e06fa179c1bf082e03ca0dfc1bf1d323bf40dfc0e50cf2199c3ac80f70cea116c17985210592266c0ea8aeb0f4e1c1c91f87a3037e0ba479b8f4b1e620f9c4d542f385e65a8407242f38cce137433a870501ca19e43ac80f708b20ce417986f92792537490d895527a20a4c7b043398f4e0392179c9cf2a4a2712072c0e50f5103a60078021003a005c3a693f881cb0cf449f801b01e61bec072801b0cea199c383800f003a0abc0748223068e0bca074c0e508ba116c07b92e10cea006c00e86670e0e0abc079800f0cde005ca27832b21c20ad412a823b1e3e54cc18887a31ebd039600d86750cce1c1c19e80f3001e007407480e50c5203dc22c85150ad2232c19c893281d3006c33a86670e0e007400780e901e60abcb1e433d8036107c07942c981ee19e422d866715d60b247db42f384760bca19dc2650ff10ca6486841911d50c7e07a8e4e8613527c2cd8daa85eb232c20c88e285e719d400e82af02d9088e3a481e585e603ca0eac0f708b21174b0741bf92aa05ce00d832b01e505b617a897101e705cc0b680f3083a0794607417382da03cc20c88490226019c0b98b85078a2e0a0b9c0f308322124033816d02e610746014173a14a03ca0b6c1e5037e05b460c817307a22ad20b6c17301e605b408990a507a22a220b6c0f3022606fc5c2841902da21220b9c1e5037e03cc20c884902e63064089816d170905ce0b9841101e505ce3b580f3083221240f2822302e60c7c9ef8309064e43441a381d50bca05b43de8a0f0136221c4448567013221544508c311451075620c81d510910c7e20c8849026e3092184c0f308325224424422381e6106442481e50b2a013c61284191092165402781d5a7be2e3c20c89d9109106fe0798309037e03cc20c884900ce104461241bf81e61064874884881e707541118a73037e019c58d80f3063e10e458e83cf12ba470c0b5878508160ca458c93f521a605cc39391428653088c53981bf01e6019c58d831f079e25748e1816b08722c743b586290f0a102c58c93f521a605cc3ca8974863f06fc0338b1b21a206fca9980f28447088c0df41d583ca2ca20dfc84907ba2124b408a7307962c6c85b966881e706fc59481d51092019c58d89fd01e62c8c2ae85e5256a220c7e5831f1f4a2bc218fc1bf1652075442485e513fa03cc591855d256a1be444488a1110a414c313843f20062c7489e878513b503ce07981d5837e543a079c31f164206fc59480f32ac21c3c2b4884900ce2c6c2f289fd0ace1944444833711420f3c39a895d0d7a28240ea431f837e2ca4424806716360f44539884900ce2c6c3b58629078a2c6465c95ce81e703cc53981bf07ba2ca453988490447019ca9a41bf837e3e9cb3641bf923a1e9c42481bf16363f44b3441bf8f4e59e2079c0f32cda102458e8415163242dc83d40f3964a27f459480f313622bc2079d50f13fa2c940d588490f4e2ca42f2855100ce2c6c21f85bb078a194458c8885152a3e8c07981be83cb07941118af106131064b364223acb61e9c8678849083259a20fec639212d0796025966c83ab0f4453941bf801a21220b9c00d1092106459340b9864e05cc0bc4065817202d4032810e836710645b2419b930a1064490417d92da106448c417b82f63d4c7ac871d1eb505ee0bd87270e423d7a0bdc4371ea905e67b887250e563de20b9c7230e5a3dd20b7c16f05a60b446fd416f9bd60b5c74a4169856e379c2cd8e16821b0b2c1608e750b363c9a07ece0304ea386a07dd6a3056e1d6a075c0eb058e0b4c75f40eb9d120b3474a40cb85823c92061cdf1058e37aa033c0cb0186019c027801b01f62c7407e8b191f222bc41e6801b1f222bc421e800d09124e8c39f95330daa03ac975874d08623da207ec0cb00ce013c00d817901f7006c87480c30196006c033804f001a2c6481e801b09122c842b090f50ea1032e0618f91087a030c08d8067001a013c314801b019604347c39695110622143a690dd1f96414c22b840f125229e457b84d707be067c37d8b4b16161e641a380970c121dfc0fa95a901e24b1c07e80fb02de3662086c43d00ce006c874875d009e032c0cb80c308aa0d1caf48a7507be2c1a065c43d0186019c006804f0c52006c244903f0e7e032c22a8495064e0d1c36a827d0e9a03340758f43081e0b0c19440eba2f60e644de40cd860205f4ad440cb81861cfc21e8067003643a4a788455068e05f2061c067001a013c00d80cb087606dc066891d123e27f482c8b1d0ace4834205888f16321f740618a7304122fac0788327026a0704b4a40c3818604c2065c067001a176c0278629003603344fe8af11f0e)))) (q (q (ReplayFast.packedGroup 6 0x44cc00d80f300fa1154044809b003a16d49fa87a70f3e02f4052841f002902960ab814d044615dc9a0968300c6372200ac00f0036004c1a38093223603cc03e808908aa026c899801d0b6a4fd43d3879f017a00343d192b32386061455280d9173e13ec1d19597249e0294117907f0cfa092400a829d0d7a03145a984db169d031600d840f01e502f6385863f29ea088a04dc013068e513a044d3772372053203ec0c50025005e1ba87f321ee2f2a009c017002610fc21c843d0c55004e00d801701e61e9c06a80bd0f4e115400d870b01e61e2c24c80cd298e004c2da809b035a57bc5be807d01da00542e285c7039215f4657806b23ca0b248bc839507f1004e05e849908aa006c385821d002608840048089216646bc01f81c2817b035c21c80bd019b07e412580cd0e7d02f606b8439017a12643c5801b298e09342da8111013606b45be807d0b8a171c03591e5028604ec8bc8eef07fd044612685b501ae10e43c594c70932006c9a0824f00d22754088424f96fa01f400a85c721164792088c00f0036035c379824d1f2616d421c80bd09320c9c98f801701e63ffc0348023154a56e438390ef21be044404a814b1932188c127841f162d093e0279553161d093605e80d70f1610e400d821d002609343328bc11fc200640f39266849b10e424c801b0442002404480df235e070e1dc91e481af02f498f8017003603cc22980d581aa019c2078bee81ab005c6b8853d01ae11ba05ed31f002e522422a944f087e35c204dc00f0442026c05e8145039218740b5818500461e9c12640bd801e026c0068221068e005c00d80bd02d6061401181c30c3a0934aa3931f254a0cf458880d5163e2c3c29f8573122a1324589424d868e006c079841f001a005c58b91430a7e153c6b941c3868e005c00d80f3012a052c0e1931f084a208c164833d161e158458b41c3829602540068347002e45a419e80d596222c3c37c9318817b00341a38017003603cc08d81c92a9e052c177882304764dac21286a10f4e02f406a824d04fa10bc73e40bd817a30d473e40bd97f2155c5fe409b801e08841a38017003603cc3d3809b18822f142f9818f152a02540a581451ae2070c2e981a91ffe1d5c011936127320e74164816d0e8e32bc31e80bc8443003c1a3801b043a08840a281c9049e061c01180b106b9093e0a281c90f4e05ac00d8347043a005c0068d810eba0e04b4a8bd6849b03542ad4221803603cc1a3821d02dd0446372911b0392006c9918fe110f6053c2818221073e0dfc3a38d3c81fb19a4a9d4017802e093c12b801b01fa16d404d81c9030a093436a94af022217e485695ef0ba60abc9bd82572946006c079834504e6099c70082d720ea3bd21a2c2572946006c079834505a20b5c83a8dc0868b364412d8d92855f003c0a48aa527f9093636280fd0b6a005c1278257003603cc12692ed0476198c34e82af04ce377c16b82c31b2a39a46e742af9e460b5c1618e111cd23c6a126c24f08a6005c07e81c9235e095c00d80f3049a0abc72f935726b60d1477d8e55062e3c5a1a2c2bd06890abe00b80fd0036095c12791af0392114c126809b035e0dfc1dd839908a6003400d84951d66006c07982bd0e9a3c62156c2ad1e2a0af47a042ad85a60b0c77d424d872a16dc12640fd855a1b1407e42ad87c2095c36a84892946403c127801b1efe005c0798453039242b47c085cf086e25c480c91ff055a0abc0a793ed03ce42f42bb94e6886f006c83a43e184ae528c127801b1efe0f84734835c81fb005c12780fd002e006c0798437057a0b4c1398ddf247e373a21bc01b04ae087474940fd84ae006c079821d133e03f416082d11df636fc7bd82671de5005e1278017086e025412b86d4886f399412b867100364d049a940fd84ae382c15e825b01fa3dec70840178f4e006c079824f028a05bc0078257049e006c487866126a61a847e992c12cee0514331842508a6022410a9119012a01f400b93831ffe18fc3c58d1b270a5012217c2d71c69005e00d80f31c621cfc00b8069801e190200bc00d003603cc03493d5026e103c00b42c985920b4c16b8e08884b05144c543e1a05e4d9c36a848d0a1a141c9d843d5801e4082127c01b01e6093c12b821d0b6a08ec34e80fb049e095c00d821d0b6a08ec331845508720ab2127c45504ae006c07983d50342381405882af0cc619ac3688867049e10d41d143d584ae006c9a090b110ce513c1274091883e02421d1c01b074603ca1e6c5d30b9244a21dccfcf02d90dbe37c8c7086d32eec20c8afc86bb006cb2280f2817b003c2e78621213202f40b64061801e173c0308fff1f82008a123c3b7048e07121a2c2731b9d0d062e684fa8673355c8908d0c865318f494b85b083ff49e43ff81ff1f110c566fe8def062a37ca17ac2e505024dca179c02904ba1812177c01b02de03ca164cf1105a238da15ac2d71bed0a5600d870a83ab1bec76f419b8ee6085c10d8447036e0f0207bc0f703360f4c07b892f083a26120dfc219042a13cc77b80f283430bbc15a80f281ef006c07986770432085433487072c8903a6330929e81cb111482d4021801e086491640158926041ca014013802a01f400981c8803b006c1a391c30126004c00e905d286e5632009c00f0022004a00ec29d2b1e0a5200bc74d0a49003e00b833901ee) (ReplayFast.packedGroup 6 0x14c46fd48678b8e1e92432c55d105b275428b482b9d4a20ac416825b0a363a52427d5af05a23792426ceb1057a3a42424ce9305a237e2423c41f140d20c616b8df88a6314c46fe482d9d4a099c6d8482b9d4a09a477248039e1e0b4c7b747ff9d220b4c76f47098b9e172c2c987088f970b4c7278eeb063a3a923dec7bd05860b4c77c47bd9e7a0af478847bb9b720b0c6e047b79c6e0b0479e47b3ac6e58f23d5c7ab057a3a5c3908e908f573adc3908eb08f2f0af468f4793ac6e3c1428780af0c451e3e34e804504751e36b208eb31bf20af44d28e928f130adc71340ef8aba158c07782aa8f0f1d9c5974783801a315a3c0c7a706911dfe20f8a748ef303ec3bc82cb058e0adc74392491bdd1de675482c1057a37c49248e888edf187400495a28edb14b40b7433b83ae0cec92f476981623caa3b3c4190ece012c57947678832542c82c9510880718e446240e58f1603921bcd30503410bc61348e5c8347068c20141d98f4e059203dc1d900f507b60f682f0804f0de4013421780260592031c21700c5036e10c80da8ecb010458047579e56006a176cef705d91d56a1480f68ea7086c3a18022864b0cdc19245818a962582157c499055d15262a4858085ef381417b47518c2223920e1c75703851d26650841916bd1d1e691873f856e0b0c6ad473188a24cc202fc4cf0c76017a388c5e9184d1c2e35e908e8147028c08a8a6100ee365a384c06b00391c1e1ca853a8e071054586440d881a03da380c49f094a372c15e8dbc84bf097c87f407780ee390a37fcd4f0f2a354a366c6170c2a20c436646f7883a2d52377c0590041047e08f86ef1bc204b472246ef824e576a376c55d09ae56da373c5d321b2508c0c340c38dce0b2c06146e781860b4474446dd9c6e0b34712465d852604fc1a74355902a1fac1aa8357000219741514063815a018c00e46d1997a1882366cd850c41036e35580da8cdf111433746c98a861b061ad862a822731dc0898b3c8d73157428b409d9bee0b44748405f80be426c04e405f80b2017a35bc3ab1d551ad624b80a08d670cdc4f944f78a0613da1e0c7730781047e75d8df7023e392a293c6430a4d1a3e7f5869b0e111a1620c8b3a830f061c00e467d8b0a146233dc029043d0f5659684191889094e646841916a5041634e843c82031e8c12981010cf6135c0bd8105042a0e6405e926f0092088c0a183d48cf7085433d804900761ea433b82e71fe519ee3d180bc84a71e8c12987a889a3107c33d417b8d3a0aca0bcc5150a261a74268843c817305ec05c872902f119ee20b840f16910ace159900081fb0acc07e467985664b3224ac2b309290bc615992a883470acc17840f3834603ca201c2b3080519de56180f2899b13340794675a4aa03ca007c00f01e507b615981ec876b0ed407941f783ee03ca00dc01b01e50d7e1af80f28ce3546c079466f8566400a333c2b32681199615990d6846f0acc11b465f85662f5232ac2b31e69194615993608c9b0acc9b9464b856632c2324c2b31cbd191e15986648c830acc8c442af855e03ca315d58501e5093e12780f28c4b5394079462385662e7230ec2b31fc1181e159879686d70dac0794605856623ba2ffc2b32591179e159922e8bcb0acc69e4469856611a22edc2b31a35078615981e08bb30acc83a45c185664dda2ddc2b32ca90b5615982d48b6f0acc66645b5856656822d8c2b313a116ae159902a8b4b0acc60d45a38566243a2c2c2b32121160615993ac8afb0acc7bf456d85664c822b4c2b323c1158e15986ec8abb0acc8ff455b856649322aac2b321dd154615992468a870acc875453d8566512229dc2b3293914b6159887a81db03b4079452585664d9a290d39b01e5146e159936a89e70acc9ba44f185664e0a270c2b3258d136e159917889af0acc7e744d58566479a265c2b32581122615991b888df0acc927446b85664062231c2b3206911761598fd288b70acc7f3445985663ec2225c70101e50bae17580f285cf0b9c0794231846203ca11fc2b3047d0b7e16f80f285cb0b9407942e985d203ca171c2e301e50b8617080f285b30b6407942dd85ba03ca16dc2db01e50a9e15380f2844f089c079423b856608ea1a5c2b306950aae15982aa85ef0bdc079443f8e0603ca115c22b01e508ce11980f285db0bb4079443d85661c1a1a1c34301e5037606e80f2854b0a94079443b90ae13ba070c0e101e50ee600d80f30b5e0ee221cd015003910de69182b7057a34e221acdf1059a37ea217c30903920b5c737945f1da20ea40f78a7686130b5c76340759c5207bc03a830914e10436086878c87c31e34086800c877300340b4cde5059639dc16b8c12821b04340b48c12873b10d483695ff20510e6606f80bc81b71bac011400f801e036a1c0c00f255d0236007808c86ff003c68b4375801e3b521a2c00f09950bbe0078eb4855f003c641427d801e2fda127c00f1525093600786548493003c5524103801e040a122c00f2be1058600781608443003c8ab421d801e4aca109c00f048907e600795d48387003c7064111801e48aa076c00f2815035e007941681ab003c45840cd801e084a062c00f1ffd02f60079118814b003c8c8409b801e25e2049c00f219502260078b6e80fb003c8404023801e19f200ec00f0045005642684ae8027004c049911b068e)) (q (ReplayFast.packedGroup 6 0xfc3d38347009a114c00d80670022528c73485d902dd004600d8011002648fc74982d31dc9004e424801a8023006c00885c10ed900461a3801300361e2c00b816f0c3a1b9499196390022002400c80bb0aaa1fcc0d180a104d6053c1d284f70b1a065200bc78b0aba08640a28149027639fc91f87ff0a7203bca7885c70baa17443248017098601ac657826b0f720922033c03f009a006c03381490859019e01f8347009a006c033835d0cce422c81787ab0f1a006a033c04d003610b400d8453009a00fc09d86052c8a515c07e957901be09242dd806908e2024201fc03f00ea0134229801b2c6e19542678121016239fc2e08e6908b21994ab086630cd6019ca4c86ed237a14142e985d10b960d2c31083f5077652e4367829a80cf170406692790a0a019a090c03f00ea006cb1b87a7009a04dc73381791f2e04820bcc07500361954234804d015a5264320866f03320e94048413780360134b22403f80ea0134229801b0b6e04dcb22801b08a6013403a87a7069616dc09b81792c6e11a432386671cce422c0f087a50dc20c042aa83a5073e4b9401f81ed246a006c090c121109907b600d8195109a55c409041e1ac6e17543cd83410412192a0bcc65508d258dc32f83f900d200fcb228667211647942e393eb10da4e3a09bc01b0caa58dc0588e7f0b8239a491f8fb50c8203bca7886630cd6010c2e3825510da00349c6925b0f9656ba03ac7a700ea04dc00d834b009a114c07e86470cce05e4af78099246a46bc12a829b0b6251dc0524179826e01d40bc804d0347006c21686e50c3a10f42aa80090d3616a40068d3f109d01d600d804d00ea10b20ccc0fd0b7615542b694692c4e024c9f941218242159c2b2841f16c504864238561083e282a03ac179026e013400d86e526460664284863d0bb2155400681a31092213c0b5800d00ea127cb4a874d14d237fc0908e528347006c09b81790332140c026809c833304dc00d852d0f1604dc372801b0aba0b542c1853f087a1a6c2aa86470c3a02ec2298019001205e4991852d0de6013419383fd217e11e47ae800d0e1e1ccc44e8fa30332150c599884e833300341b69507074905e614a8137803601340b740ef8f4a47942b140cd8aba07843d6845903fd019e2ae8219091202dcb2982ab1f12001c2e985351a1d0136229804f00ce0a0400d804d05863a9400d830d21f9013602680670eb6006a033c067009e0a04146828f068e095c0268453003605ec0669565062a03bc1608da481df05e426e80ef058201447568eaf05e213fc4098eb10f8a129465f40ef826e03ba0bcc2c11d3504de341883b101a0144178888c81df3a9c75b830d1da503360bd869d0a0e01043c98d2d1a5e1c8469940758ef63b6a033d443009e0d1c02687b30035013e00d834b002611740268453064e01d4066804f00ce29c437d86292b2629f42bb80ef084a14544d384be80cf114c02680cd009e019c1ef83d1161103be1a5857708ba26940bd8e650d3a05e4ab083cd029e08ec3098205270d033600d834b0f4e004c19e819880eb01342298074809f006c0278137252207b41fc4075803658e41a586fb21fa1d6cb1e83130276393a026c01b019a0d1c2788237073a068c22d845301de266422e804d25fe3f7410980750cc2198c11a801b1e56004423583470f02004c2ae8453064e259c2f68627045a47943878fb327da02840a7853f0c9e222445086fc845b171c2e685af0c7e176a03ac01b019a004c1a384f1046e0e744cc81a307ee116c22980ef08ba194474587710f4a01d42e3823884271bec41541a388a603341a380ef003613c411b83a1217a1a843038e8b0ce61d6400d81a30b8e4792077c01b002613c402280ef0476198c79580bb208903be02283951ff5033600d84e10036114c1a5828f009a473497f8fdd092a0334752831b1dd5033616b8530809b006c2ae8453009a004c1a3845d13323e7c2788237084a1464778839d0c2618f485e9385001a116c066800904761a5c03a40cd8036157428c863d001a14542bb8425068e004c79586630cd61b4c03ac0751bc9013600d8f1d019a163431e8213009a03ba109c55d0ede19f2026c58d00360d2c146828f04ae0854229822d0426090c26b804c8487163448b404d87c6006c2ae8fdd042a114c30e84590f72188400e83f5009a10bc237849508ee0c2416b83a91d4a3b947768243101e0dea24aced105ae37ca155cf890f5a0882066c01b08a60d2c39382ab019a0a348d791e485571c9c00d845306960a342b180cd235e1e92066c7270036114c78e834b051a0a3c7ee80cd0a5a0aac96f8495076e10ba24ac2ab00323b2c339849506e10336006801b08a63c741a5828d0aba03343b781970b0a146485e8a6b2bd237943bf82d728bd033600d834b042a114c11680cd072a4b7c96e80c50aa10336229801b0696033400687270c223c74146828f0aba275430f886714d60fdc3d285cd0c4213f4418486788a610bc00d461f8036184c30c861f07ea1794a3183a090cb34ac683859b1a691c9e00d84e19e3a135c05d84e106962754229879d0e4e0ff2418cde505ae58fa393c01b18d60a3cb1f883105ae5942308c01b08a63c741a5828d051e219431e89d50a2a1a8c02484810c22136c7cb89890eb258fc15a8727106118463088867098617443d2442f885e) (q (ReplayFast.packedGroup 6 0x1cfc1138081024612dc09b8d23064e1cfc00d8397009e060c1f48d611ace33ec6b184e3024e114452f4183826e348c193873f044e006c30b8619072e10042288be5065e2942091c327019e1cfc10a900d02460bf467f41238246060617e8cfa8247006c1f480ed88a209ec5f240cf856e0baa042c6170c3204dc000839700c610046918025019e0c9c027858d0b9a173c6728cdb044605e41f48451052a089c6458b4917ca05dc11c827b15a60ef467480852699018e0128137019e0004350804f0b9617340b4806319d61a9417095dd0ca20a0c035c5a50d75018e2c885cb0b86018c25d80db0e3e33b2031c4b70e5233a2012c137019e013c30c86170c2a173c3068fa9004a05a466d86d104f211440e092ff19d60b3400d82271539009630b8619026e00041cb84011a46173c7d480cf0c2a183415b8227004a339466d86d107d209e40e08a9a804b04dc69182b70462089c00d8001072e173c7d482150b26173401280ad00c60bbc1314025826e00042e185cb098212f41cb8d23056e009469182b70036185c30c840119e63314693812307d241a2012c227042a164c2e585cf01da04f4af1806a800300040128d348003000402785cb0b86269c17284c1028a58da012c00102d2013c24b80251a1a355c2dc8033108a1f1c0c087472c6e269408d817504ae025c09e8cc9269633e20c0c2eb0f2a356a0bac2150b26172c2e184bd0976146c0404025800205a469182b7004905a602792f8804b000417580248103020407640258f2a34c2000c137009e125c10a85cb0b8607b4260816902ea39b4109800119c6078485092ff244e33b2000c21306e6163406780251a1a355c2dc81ef108221145ad82430fc61f445a881810306101400082272b6201c458a421399de033c6af41758b86172c0f684c1009e05d4147852505cd07863ca8cea82d3170c2e581ed09821a5c09b804f092e07840b4804f026e170c2e581ed09821a5c1098339046e05d60ba82d904590786109833919de08dc0ba81e110f108de9d282e70582348a109c327042507b609b849703da399411b82490672084e10980cf19dd09262c68b5b04922d4420282270eed09262c68b5b1cca1144121c3e30b1a2d6c1b98ce31abe34346ab85b9005a20ec42087eb0fc60e0c0c18d5506b628d211cc0cf04f60984674932b19c108de09b81ed1cca08e4109858d003d084e19c80cf02d107b609b804f02ea089c00d858d03da275c11a8ceb019e09bc1098d5a846b08d427487951af508d63ca8cee83db04dc43c849702ea1e540f0cd7b19de00c463a84e9019e0b1419c82d91a4505d620f81e110f205d416b8cee83c3163420b8b5a82eb21e416b816999b6166c67341378b1a170c09b81ed220a092401d81750ab614f40f081690772007c3c341e1846e08d466d838d19dd05d62c8858d2b2a04dc882801b049200ec027858d03c251e404c809703fe3eac121878718a605d43ba8cda847334740f78cee83c34414124915b03c204dc0f682390e5234c2124c2490036170c2e584c10d2e16442c6875f220a1634121876710ca315a124c5c30b96130434b910503da04dc02785910b1a05e4691875f25fe05a400f8fab08262cda121c389070e347211cc58d1a1a338c19c8d5f072607bc59b42379a320e346c64235859e34341c68d5e83db16342c99459026e172c2e181ed098215f416c82e7045b348c115c49719ba34c46958d07015207bc24d421382960d3a0f6c28d0996172c2e1915b0976052c0b0c01b069d04de2e585c320aa04dc4d382e50996130209bc04f0b96170c09b801b0cf215a434b84c1012e58da09bd2490082085430b86150b22172c2e181370982320434b80a50d960a142b482df0de238b430c85910b9a1e8c157945d1d7104de924804f042a16442c685cb0b86456c80684bb028e47346919637026e08ac3af858d03da0584a0a81ff87a61d9a09bc5cb0b86456c25d8147009e47346918215201a4924a6081ed298205842c6813683db58546ad41e18c1a1864366416185fa341209bc32d2829013e0b081370aee18542e5860d0b86078428c804f098239940bc8270809f07b4147804e83db1a740bc8d230d4a1b94365860683c3058409b85770a0e0784279828f1e3a1d1a0f0c1370a0e01040b08577042a164c2e585c3098207b43a380b103c200720f6c28d009f013c1a841e1a8d626620d1c1791a4506666718ce1060633620bcc2c1056e338a0b7c5750f51058609b857500361ea209bc6150b9618342e185110a2612f425d851b05d504863b38aba8197032c0208f1d02421354691869d19e60adc69282f5061e3482065c1210f2e032a090c6fb1a61032e91f8d2280cf019c06540fd8f12386a077c0671c41033667182c719bd02ee1688f028143030c00d4091858e381a03acdbf057a373a033c2cb056e385200bc18f12ad004e1ae80170d32004400d843705da03f4b1c866700d2004c0338f8b02c215b2033c01105da0d7400b801b2c72141c45c85bb00cd004e008801b05da0d7400b96390a0e22e42aa86e10cce004c2dd84370bfe15b481c8f8b00cf4bc4396872100ce3bfa034c0130c45019e15e8f08802f005c01f839f00220bb400d843706ba58e403383ef07da13ea033c01100360d7400b8647289e4b9201fc01108a9005e00887790035004e28796388023) (ReplayFast.packedGroup 6 0xb4c15e8dd080d709a413f8db680c7026414d4057845e0c02027c301185d013606682cb05a234e2022c37900671bac36f81a0805b10448344027881610745a44025804a006c20f89e4804b27cc20c89e480430a3c1a44001800216348db802108ba0112010c0010b1a46dc2e585c300420094147828d009d00960138001009216348db82150c2a164c3068033009a00b4012829d0966021c28b80b100390096012804d8066008401380010b1a46dc35182150b22089c3b0804d053a12c40ff94151abe36343958d82809b18542c9860d0966021c007851680670084000858d236e1a8c10a859109fe00cc113844b0ec202940ff94151abe36243968d82806700044ea802c8043013400d8001004e01242c691b7042a18542c9860d005a008414e84b3010e0074058882c804300cc01040278b1a00048db85cb0b860a041428283221a130c27f8057004e006a02bc58d000246dc2e585c3050a0a0c027402580021174019828f004300940108d5a804b0b34012404f82de130a022c01b222a1ea2019c5cb0b1a170c0008d0308ba00b436586a4805b16346918747090605e2012c00108ba0c9c024858d236e1a8c10a85910b26170c3a3802d19d61404058801d0376036c0e740218002117437980490b1a46dc35182150b22164c2e18747005a338c28080b11ab200740dd80db0e3a3572000c13700020e6c01280332c2a04dc000839b00661bcc30c860d004209ec13c82610d9a1bfc3588cc30f2a335a010c033026e0084113801b00020e541cd804f0c32185c2c6845117e608d416f8d2308024e2c5f283e91ad500ce01281370042089c00d8001072a0e6c2c685cd0b9e00cc1de80451a460b846c68d5b08a24e2c13d82791b0a4d3c6694045826e00041ca8033074e0094010823307360dcc02780451abe35546ad873b07d20bac1ab8ce30f6a02a440c805385461b6438240458c2e186409b8001072a0a8420080330042089c1cd85cd0b9e0ef400d858d08a201146b580531aca09ec9c540538b9a173c1de86b11fda0602022c451003616341f480ed19161d346c493651b1900ce01281370042006c00083950736186430b858d008a348c200803305d636346ad8d6708a20fa46e24045804a04dc0108227003600041ca82e11ab6359c22880452282353a022c5cb0b864dc49a884c080670854027813700020e540108227004a00cc15081e50b96170c9b884c128e24d7a019c6170c320a84200801b0066014c449873080670a840f2801b214200cc25b805305f2011467040538c2e186415084011aaa58641f484731675011630b86190542100422882f91a8e35246a583e909ca321a019c01b0066185c30c82a108020fa4022841908a2586459d404597ca318cb0c83ab04f2331a019cd5515d2351a012c137004208cc1138001072a0e6c022804f092e085430c86170b9a173c17282d905ce348c200802500a60ef40198d6719d6353c1f483ab18ce2f641378267096e334a029c58d0b26170c3589381268a4dc48ee819480671e546bd803119dd00962e585c3097613040a581370042089c0b04021826e00041ca839b0b96170c01080530982399401282d7026e00041cd8395004200cc029c6970a9100ce09b800107361ec2012c0250df633aa010c025000200843c78027805a33ac1668ce2804317342e181370002009c2e584c1004a05e46918045009e164c117946b050600840cc802d00d61a92016c2cb05ae356a013c001008a16342c985cf0d2e08ecb018194804b0004022804f042a172c2e18025004e1d1c8e680b102ea04f40a3870909820a142794027809e172c2e189a7098212ec0a39636804b00042e585c30f1e00941478e650981009602785cb0b86009426084bb028e473415d402580021e3c02782150b96170c28d90a1050a12f497f87651a460adc6ae8d45063a33e2000c137009e186430b85cb0b9a173c2e180010d420e5c012802d09823ea4013803302d2269c3268d2308021d1c6aa8285052a3cbc1f483bd193a2b4a019c027004a013c0198ce302f20b5c69192ff1ab500ce01380010d42013c66e82d7046e34c2013c137044e006c00085cf005a3ea4012839706e6186430b803302d2518469184011a1a35546648f2f07d22b4c54d8419078e018c01340338b9e00b47d48025009e00cc16c82e11a1a355c6ad8ce31e5e13a40f78a7e8067186409b80010b9e00b47d48025072e185c691840100660b9c11540339a1a35546718f2f07d207bc53c402d804a04dc000839706e6186430b802d1cca34346ab8d550066014c11382e105d6348c2008ce307d207bc0404053800200940168e650d42013c2e585cd0ca2146c1418d450b4a357435d86a50622348a016c02500021a8401685a31ab61d1c16b816919c500b6012813700020e5c1b9804f092e006c11380531a460b640b48d0d1aae35546ad8ce303de00b42748c7516222d5c42083d90fc605fa029c497026e00040128227072e0dcc10a86190c2e161c10882a1080208aca30900d1a1a32ec6ab8d551ab633e40ad803308ae0fa434380ab2bca205c412883f0d4e209c1ac846708ca015c02983ad0e7a16642cb84df0c1607ac040c01b16922c2c1ec83c702fe018e1aa87e0806300c427482c518e9009609b8001072e085430c86170b260c9c01280631a461004042900d019e))))) (q (q (q (ReplayFast.packedGroup 6 0x17bc2c6863b13861e2c872827d07a231bc3b9835b01aa110c60383c0811b003403d905f033e2d540eb8005209605fc2bc85e102ee167c20e889510d221cc62880c11f961efc6159113242e459492f9085190a31bc0ff80f1084601b420f835b2bea07940e2407b801a0014825817f16aa038caa84071990a416487d4005801a00145dc803515be0f5c6288071190a290c87d4071801a10445aa4035801a2d548679550800b00340bf8035000a328c03885ef0c7216345aa89c30822071c6428c9f216e3e4c3c58bfb21ca31bc00e83cf035a02345f84071801a07b46284035801a2b7c01a806f87ae314201ac00d16aa03d456f91650ffa22843ec8005194605fc0f9811b0e1a14fc0cf85ef0c7216340eb8337136a499490380c1019235a40388c9f044e239c0ff81150e26212c71f8d7f0e66394426380350de61e743108e4908ea05b42d383f50a41001600680f516aa075c4e0863104262b7c0cf85e122ca1fd43fc87fb0fde3e8c3f3960d0b3e4214063868b071235a4037800518a2089c03d835315d9084e006817f0bbe2d543188595023610743a68c51038e327c2088c85216e013463783cf222610cc5f887f90ffa089c7d187d9103e22849f1859d064a05ac22f81ff04234e3c88741c7801a2d540e38475216e31ba0bcc61902f107fe006874882fb00340be87a883d71be42ab80171a2a117c984843a82fb00340f5841902fa07fc5e9420f801a098a0bec00d03d61064107800d03d612b400681eb083205f45f990cf216e2ddc8098bdb038e288a0bed11502f9083e2088be50496098a0bec00d041e05f41a7420f801a07ac20c94fb0daa2fc41078a2302fb00340f58419263e2a745f8817d095a07fc20f878b17a6038c5bb821117ea21bc3b1421181c215e431d84cf225a09f48e585130462011c9c7420f801a159419b849d1ea615ac5fa41eb801a2c340f5804b02622bba0f5c00d03d60f2c5864037806e00ec17b41ff883a003438141ed801a105437b41eb801a2c2420c8bda8247003409141e99e92374c2518f4483cb0d0c0a841e1801a11220edc0b72ca507460e882d70db907467aa82cb1c6d073e79d82bd1e1d07061ed83df14f5006e00d80e1069d06ee00f863112e9068e25a86d483331e8450d91170bad065602085aa8023004432e418d89e60b7a0c3c6930ea5042608492a0819705945dd404d831a032c1a6804d1e3a03ea065c18d2c6e032c3c5850f0166061a0c6c18d069a02820c6c18d13aa0d34061418d869a00fa0c3c5e7009b0d34026882e83071becb1b96391bf502ae05582c7059638220bfc00d0f5105861a58160804f246ca88802682e7010411f86630ed21de20b7c0110691059e1a1829e825f08849eb4119813644d2010c02105cd04362b9856f20950416372843c81fb17dc0e840ef86e20db41528231003902be3db82d70586386203ccf0b1b5901a67a4849f1e89014679482c11c4900ae07e82cb11990036008817300d20034015923f1d7e02c400d92f90bce1d5c3758ec1040e1c7480285771d7500ae0088069001a013400d400d8022006c07d829509ba01a4283850d001a20bc4d28257015e0adc7588eaf020a369409784a100563a6c14280ee805700ac02886b700f21f043e1880d107a083c32c8464820b0a44077c72d1d6502be00d801100d203ec14a85071d7611544d280af050a1e8c08c40af9d7a1c843d18ec080d3004400d80690143028416582c11d510286b1d8df080d3006c008803f13aa030a01fc03f1d7e0b2c6fd403f85ae10d2009d1b7222a208a006c00d02ce004c01f8041043602bc00e801b0022195410e81e907da1152006c03f0036004c14a80a10e0e143c8d9800d0d3a0a54286801b10ca01a201fc03f0036004c08682950a120044082864713aa1b840d1817f02ce0fb4a27837080cf019c077410d80260a540b78183072a006c0508011001a275408641838c7a523a0b7c2950026006c050853d2c9614ec2c2801107c21dbc00d40a188de1d0c1cb95950b0a0ca2026d23f01d5004e0b782950026143c00880a08027004400d801305da01341fb8562809b05bc009801105da1b9400d804d0bc9004e0b7923f00250606058916c82df00440d0816f07d600fa0b7c011074505760b785f302b901ae976827500d505fe410868e82f31e84a8a417582ea076c8034175a13a2be20b7c18d030d05a604487a482970f4c0a5415b87a6552a0a5c3d714f504f600f8b44826f3bb41c58e94824f16340f184791845048e20f841b0f0d03b64df87f12c1902ee5ab854516b102ae05d8e24810f18e4203808701562972067c02d219e00941e88a4914864022016c02d140903361e88024810f17d43a6876b0c5e069c32283d1004a0f3c5118653010d02ae31d952514bd021e2ef809923061af44ba908f02d6117c86d40858ece013e31c858d0f0e021c62a804f0dae28fc2a9911518a602ac0428b94815718d4064854718f205ac42984ec809f021c62a8c51090e152c3c3863701563f1c62984c90df253544b185e92092117c02740ab947e3144043849d18a9021e2f7863927ce239c62986f929aa1b6c4b18ee4809f1374929816b0e1a17bc9e686390b1a514437c8787010e013c62a40878f0e02145ca81650a8e28fa042c78709ba305c20883d4809f15cc9f3804f147e5354b4540818f76) (ReplayFast.packedGroup 6 0xdba190c00d21cd0c6e0068472862b00342624309801a404217ac00d20350bc6006902685df003470e42d7801a3ae216ac00d20490b3e0069066858b003449a42c3801a2b9a15dc00d1b890abe0068df4855b00346da42ab801a2982151c00d0a810a760068d74804f00340134299801a34da14ac00d122509ee006941484e30034497426f801a2382135c00d12a1098e006890884b300344ca424b801a3292124c00d18a5090e0068c70847f0034524423b801a297a11cc00d142d08de0068a22846b00345ac4233801a32a2118c00d18a908b60068ae2845700345de4221801a31ca10ec00d1955084e0068ae0841300345644205801a2d22100c00d18c507fe0068c8683fb003456941f9801a26a20f9c00d16b907b60068b3c83d700345ab41e7801a28120f2c00d14f5078e0068a3e83bb003461c41db801a2be20e3c00d174507160068bae838700345ca41b5801a2a420ccc259053205f2040c0810f7a129415640018b1a0004411417381d605cc01f4095812a00120bcc4bf000905c60068b4f083232220b2c773036e449a0aec0990009049e88a8004822f44ac36b808c816b15c424580b50ee60dfa05ac5f10116461a056c48b1f2e17d431d87170e2a1e843ce8023015a02d4896852f29ae164404d402386ea07e42c8846d004504260f1844120d5040688a808c81e713242a284870d8e147a072c4cf00fb477c0024065801a059202fc00d000a017c31d863921462d5a02fc00d000a0394502808d15f2017c59e83d114f601941b2876b0d8617a40d2877d2cce2d6a032c00d2a79017e006808d01ca1dcc02f8a7b035e2be400280f300ca2d5c37c952516b63ee400680f3092612142c68a050aca1b0c4978cb501ea1cdc44d88a51f9621448fe9037169201b422189170dcd01960068005140a1594361808d15f224bc07a8cb500af133c2b585f701de06bc046810100ae118408b94c9221d015e00684cf035e35f47a98e5927522f3c0cc834d0d52076c032849300fa10fc007805702d9040600686d5069e3d4a079c00d1fea281202fc00d000a28142b28af9037a01cc2a68b5900be003400286c316ae1be4a928b5b080636bca398db081cb00340468ff681c7152c24386c30bd21d8c7ce871310c2217441c889b094e2da422f86f30ced0236006800502fe038c03b86c3011a29ec0728b590a96127438980cf27d20f445ab8b3d2c4e3f1c19092a1131203a472087591ee5039600680e300ee023453d817f000a4f84067856500e603945ab805f8ad6017c6d640ef8f461e7c10040e5801a038c03b8005019e159465a808d14f605fc36186f92a4a1cdc5ad81fd113d0236006807701c605fc002892f0bee06ac0468b3d01ca2d64473885916ae0f3ca92817d16b605746ee40e5801a127438980cf27d20cca03bc41100ed038e2048076811b111c0db85f7011a589a06ec227053d02361048179040901de006800500f6023403b906904a603745a480e315a60f4463184e701a9038e00685f7000a038c64488e7153e321c63180c92a4a007c31c83c503d63112071c00d0bf50376006807700f6094c06e8419153e441a06ec0770832267203bc08d02fe433c03b90591fad01de006894f20fa1c3c06790cf000a01dc06a8a7a80ef00344a790cf01ba0014359907d0e1e1b0c06785650e6a227c42a88a50fb61274571871703c61e2c071806d00ee03947d5841d034a2aec5218ac881cb0034867844503c61e2c2f78639024e11e45ff8eb92b7a259414d40e3801a159464d92d115ca11e457040dd801a00144a7907d0e1e033c06ac0730aca1b0c19b8735114a227c3f4885110aa326c4c78fab0c723182063c3cf02f90236046817f088a126451b8f3703c61e2c9f080e320b219bc84f927912a602f493795bd01ba06d40848fb3131203bca3880e505ee19c409f806b02f90236006807b000a094c9f0808d1352322424386c30a9603540638c63036e111cb13906104121c3c07893e90c02321c193832b02020e6407940d5801a4f84644931f1282321a063c00d106a02369f08419169e0234b138b3b0e264fa41e88b4d263e29e2046d3e108322d3c38793e9169a4c7c883407b801a540a038c33102f901be215906e800b001420c8907001a0014037905f0832102482c8b4a80df012c002403587b605f2002c00d000a412c0378adf006a085c82f406f801a05fc5aa806f00f62ee40388ca30b1a18e42088c17190901c60068b550b1201bc64f817f000a412c03d8bb927c207fc2648643217221a43ef807080f700345aa806f193e0014825817f138622640ff807b1946104464283d718a206441e88c6f06b6162c22194f113c2079c04d94cf038501ee006806f193e2d5444c81ff033e0014825817f13861074628807b18de03541ad808d018e108c4f0858b29e2533c0f380c509ae44c41ef823100da2fc41cf83432915031e322925f018e0cea06ac00d08ea2d52046c00d083a3144221906c80f705dc2f086450c6e444c21987f906763e8c3c885a080df00345aa8637000a412c0bf863b0af201ec82f806f194605dc046841d08be314406a851302e2030407081dd081e108c2198c8520da31ba06ac1d70c6e131c26781ff01fe485c3898527018f1fe43c88d6e80df00345aa817f0bde104464280c717f601ba063c00d02fe0f5c62880052096)) (q (ReplayFast.packedGroup 6 0x184002817f0116031c01281d929960cec4a0821a818f0184027845f000a022c0bf807708320b5436181ab23aa1fec42b88c12352444c19d404f80c205fc0458077009e4c7c22f8025000a031ca6f874b01af159419b876b0d86127498487110ff6227c2428d430e1e2bac889821a818f10640c7808e809f05fc31c8419002e1074027406183be018204cc41905e2032a030c0612a3e05fa030c0c70116035c0f0878b084601dc0bf85ef0c721064012804d022628e488982c50ffa0f443ec881f1142032c485809905ea5464113818f29d20c940308f95049506ae31c84191a2a1d3c02740c7818e01da06bc17f0c72022c03b80d7053210cc3c586d702271064157833b0bde18e401282ad048223542af821b0ade38dc9a4931d0dc61c1206bc17f0c72022c20c93e70dae0454137408f878a013a045c113011a01dc1e2808b004a0cdc0bf82cf01ae06ac867810108220a9c19981712c06023c2b7885902c24a2206bc2cf00ee0f1420c822d04c6048418a817f083e035a167c08b004a05fc46a82a7222a032a153c419219e040412cc41103fd022e0bf80770832023436b8613078a0f4404590cf2206104497481f917020cca045c41904c6104404581fc83bb10440b8411387a201da06dd525000902f620c81e6815b0f440da4077815a01dc20c80ad0226077412c84110402022e9f08445146e3cdc84f8953017a1d142e980e901b6022c93041dd815a10640ee8209219e0c6a0eec419059e02b40898259037a0f5c0ee841f06360c8406bc78b088a28dc79b87b903ee0d8c15380d7041d0c8603b80ac859f009420c80ad0226088424e88d506a6001214ec575000902b61678357038e1064056820921da0c8414e8065038d0a760e38419004a28e41a940ad859e0d5c0e3841904b201ec1908351053a085c1aa8a390442090c2b7801980465584004801901590b3e00282cf038e10641a742cf86ae071c0eb8419004a03d419b807b0aca28e4b52886b0642090c3fe80c110c622841a88763059e08821abc1c703ae106421182990f1605fc1a88359000a0194012804d093a0cdc2b281f704420d74121832901920d5a1aec0250aca0cdc07a85e90c7615ac26795b70e1e350c44d88a51f9621443ed81f524ca16f40609211094d0d660bf91150832071c1ac824311220194012435982fe10640e3835105321e2c211825904120a7410b8337009a07dc1aa82210046090c19480c90abe0d5ea8092648047122c2b785f51f2e55843d0941b0d521c5438b802286ab0cdc3898a4486a3071c20c86bd0d861b14002817d06a2088414e852306a744541214351838e1064ad591d70ade0824036819f22621c3400f434f82360a720a8c151004909be1558e4680a3014416582b71c31078e25f800504de0d3c0f18dd6869f127c2528dd484df12fc1a78004812309bc0488e22869f3d4c6ec84a11e9d0b1e1638e8e869b3a4c1638ebc857b3a441638eba839f22e4978849f119e3c0203cc1cf097e00146e682bd00f102be05789a70f790d2e2ae85370a721c542e585e480eb1c0403a84a11e1a0af479c41b38366092a1a0c2350a9e07ca066c4bf01990b4e97c80fa859f471c53342a98ade001214fd1150bde163ca59426f85960b4478042478bf20012120c5ef0c7230ba11fc29f04da05f20e3caf50832071a11dc41914dd08e676f8ee10e3e3aea11bc4bf000a200c11b82d300f108de4ef8f6a843b0874252849f1b7a0b4c6ed421d843a0b4c38e8f16843b377c2508f6c83cf107c0ed41e39e9a128c7a941b1843a10645b5411f82a6047c012414d829a3134012410f835606c421c405f82c205bc0be832701c2077c002805f021e1b1c0f9870f0e2615842f182350a661214314930f2b26221c379883918fd077e88a817e821f001402f81f30c52077a05dc2350a9602ec2a78005222a07ca086c3910d19004e3868012819f099c0be40cd89460012052c2f728ea0bb2049c0ff1cb5021e8eb800480c70b9c28a402d89160012012c02503ce00b420e81e2805b0094031877302fe033c137802d009a1e2c1ad858b29e2110c0fb83f90c260a9c04390af0d823fa42e485d3048e024c08786570e32101c7db810d2a4a08ea043c02500c600b42c5861329e205fc11b81610d8a0cc475e82a91449018e012823f019a009411f802d00c60f3c11b402d804a00b2031c0250682078c11f81e7019e08e402691130ff23e8c03185210c561d2c0b5818f080e18c49cb406382fe00941a081e303ce0134113823f019e08e4219876b034e444c3fd882906a60ec412082cf06c621547c9878b04de021c68a877d0bbe17a420380050b1a58bc03180a509b2242c30d801c859f1af436180630009009616783dd00490b3e0bf8419079628040258a9f059d0d2635e86c32b560012115c5f50009086e115841915fd084e0c794ee8323086c10c849907ca24aa08cd06d29e2064408c9028819729fc20c8212801b003406541c1801a0702026c00d009900860068020810b0034042410d801a04320bac00d02e9052e006814a82b700340ad4347801a552205dc00d01750486006812086830034a7b402d801a00b2043c00d010d033e00680ce809f00340274113801a044a19ec00d0f0d028e00680a284a70034129433b801a0da219cc00d0d650cce00683d4865b00342684329801a) (q (ReplayFast.packedGroup 6 0x4562bc8024822715cc012411182860092085c1490049041e09d80248207051401240f7828e0092077c343004901fe03f802481db041c01240d981b20092074c13f0049039e31991aa813f125c04f40e3892e11ea06dc4970901035e24b847c800b130c00240d589760012064c4bd0009031e2588004817b12cc00240b58ae2001204bc097000902b625c8004814712dc002409b891e001204cc48d0009023e1c7837d1cf10236121841916810196104841914ed018611d81b480af07f420c8a78809f1a14100404da0e2071201cc22d08322a02011c22108322d0a00fc3610ea100360bf8411001900663628060802f229c39a400d8072106400f8023003201340e285730072005c20c858b0c261c34051800d0dae036c4af404d80ca007a00cc023003205c4aac80168047006420c804d0046023c1184023809a02f400f80170046107420c805704f6075c090819f0f0603b4060808d083e013a046c6f30df2299c1244057860215cc07b827d016a1b6c4b18099178e0012027c12129e21c5c38a80f70c6e10640cb87830eba05dc3f283671d0601b414a809b049e581c34e8166809b02f410b801f8072106402b801f015a009420e84190242224451381270491008e20c833307ae07f200fc057004e015c04680bd004a0cdc07a81d70bee005c0d780f7007210643b9844306020134a7881f70e1e008c06380050ade50ec893801f0eba09ec027855f1b05031e0eb85e90d86350c44d889f1f9621540fa85bf0bba1df40d5801e8047008c00286c306b902f601c8419015b10740e14057811a009401c80170832015c0e2835b015a06d422194f1217a1c3c9f380d50009015e00b80bd216e02f401280f5011a18dc00b841903f20cdc02b81ff0192157c37c92650faa46ac0d582ba80af1dcc2fb81af004a18ec2b584cf01de0efc14b8b61049a0d24002856500ad02f60468025083202f40fe8891144e049c0ff40bd8072009407a81d7002e0d6c05180bd0192031c0c186c102d643043f68fcb0ee6407a063c02502fa05841978e4501ce37c205ec0170196289c0028443217a4f9a051d52b11cd023601280390032005c20c821b02e20aac08a864503ae0234119841d0462107c056822d22ca067c3fa85e10ff21d2c3c8812b04ca1894725824b0aea028a056d0b7002d023600c8419002e023411690b7083a08c2046c0250072006410d8419055645943fe870d0fb244bc44880050aea092a045c0050dae009201cc0190072022c00b8a4303b900e600b803902fe16342f78165011900e600b817f007206dc3b9819b011a17d424591d729ba0594b4686950b22026c8cf4039815a022c00b803922a205fc05e93e1036e1d543b9808d088e28b42fa848b0416064cb46810b236a044462d4039802e05fc04580ad017a00e461691a6817b06dc2fb8d1120822f14101818b081a0e02056c17f011a184c9f3408f87ae08b2045c01720b2009a00cc01902fd01de002857b0049006600c801700ee045c0454077803201dc4a0800480ef006403b808b91aa009203bc0190c6a01dc2bd84c90e26151437c941d12b6217c42e8331106e226c0be84eb0e5e025c3d740778af6005c3b9801909ba147420c80ff0a8a10440e294f1055e110c07492591eca0c4c18c8f3d226a3c8200cc01900ee4c7c012849d024d01de00c841f0202106403b808b08220712045c019222a005c221878b0a3a53c4074841900ee09ac00c863b000a4a84361854b093a00942bc80e11c6a10740f781c31cf60d6c3dc8119211208f203bc019222a001424e80e30049006600c8017009e009408b833b042e032c85c9043242d013e3a680170832013c19d841d0fea104412480cb216e07fa027c01708322a7c2088099148607fa00cc51d0832007c2c686390032570412c40198a3a007c00c8025093a001431c858d058a005c20c811506760d5420886c503fe05f422181b929ce0314b08890b0131006616280170832045c19d8217013210440ff94f1088603a408c4017883201dc045801707a20c2403b817f0116005c1e28419042e070c05e836b05dd005e00b801f011605fc03b8025003210641e881b50866444c51c87fb0196215488a81a50009006600b8077011605fc0278005003e177c318876b00320f3c0be91130ff21fec7d188550e9a4f8c114859c80331064012801f0bbe18c43b582a300320cec15682af0abe235410d91ab115a0f3c3be8061869205f200cc41904d615d400c84190546009410d811505561c4c2a98c92809f05fc0128077002e007c1e2876b0116106436183cf093a05f4030804f053210cc02681c304365494113833b0546035c0dd845f02d60842030c025093a005c00f8077011605fca92806122261fec42a81a480c3086c19d863b099e15ac077404f893a15943618497003e177c3b5804f04360184a92833a80c31d342b58f6722fa3d8a027c565066e18c42c4864503ae069c07a91132c4621ac3fc87fb03de455200bc061000a17a436180770ed6005c0bf86390b1a022c20c8637009e075c1e7911302fa1fe43fd87fd0fde215443188a107a21df43b1826305ae1d2c11693cd29be05ac0238189011e15cc08187f703e21e7420f831501820d141a1835e811f17a4361876b0832009419c893c809f1064056401782fe18e403b8419009e005c047404f809e) (ReplayFast.packedGroup 6 0x3a8406883110f9a3b84402810d25c63b8a00dc003004a213400d816c808300c434a8003004a213474893011b5a01040d0816d1dbe010c23f80531fc604ac02e4053804a000c02081a100623ac41448ea1061a0c441e1404180624c046d680410d2a000c012884d1d223ac402a82e91bee02a402c8e4b0106408c33d8ea110020c4440a8ee100a60f9c2fe40558006009417680c3090500c600180251dba00c475d81a105da1a6c2868723263a3b82018c025000600c40b68df70d36015402080c3249639ac0f7938f067901560188025000605b476e86c30a1204b2018cedd0d8600c4022c50b025900c60018025109a0ba476f80310086030c7f84041804a3a441c8838f1dc61ba473540318d3e1e54771402580063ac4012803103aa0b047328df7134e00cc2869442806300940018eb105ca0b9c6fb8edf00820a340228edd0d2e068c76b803110361aac3588ee106223a82022c02500820a340be82e71dbe09a475093452c59010601282e71dbe0b946fb80031d6236b402c8e4b00823b7413f817d05023a8438d8ee1061a17f2020c025051e408c0678ea080673b746d680cd1dad009675d8041008a00941758edf015a000c7588055050a00ca02ac0a11d75011675d80ad00063ac4141803385f23a82001c033008a027400182dd1d763a4401d811f0cea0f8c6fb8055100e20cc1c28451001a108202ac02f070a087a001c0451d2200cc6fb8edf05ee01546d680591c96020c4fb8809108600cc6fb80551b5a016472580b7008a3a4476f868905ee027405387950dea3b8c0698ee103a60f8c0758edd0d023b5c34f817f0dd61c3440087eb10161d748bd87590d7e0dcc3a9873900063b12075c0451d2200cc04e8edf05ee01546d680d31dc21bac14486ab0f463a840bf85fd1f66061c1db83af089a299c19440d38d121c6c76e82891d4205fc32d83ab0e1a367476240a7808a3a4401982f700aa36b46fb80591c9605f4041c25d04ee3a848118edc80bb0bcc750405981e204740904055808a00cc17b8edf1bee3a44017809d00aa04ac0748e4b00b220243e786f91e0d01660228e910d1200cc6fb802f013a0e141124055808a3a441c280550066020a02ac033008a027417b8edf05263b7438d8ee1266e0c9c03680ef01e204d43ec888926661be43e9881d00b202dc7469059050e3a84150805d231e040402a82c280bb02341d78322808b00cc02282d905c23aec0128edf015a0a440504045814e00ce01980451d7601041718edf025217f422786f9006f00340f54033808a3aec02082e31dbe0b7c01b871f1dc200cc99b87951dc6028435586930f461d4c0bf8dbb217a0522022c03705b64c8c0ca87fe806f392c0698ebb006e010416f9674806f02c47258219247e3b7c069803b1d760494056804106060c2c183803705be3a847708ecd1d22017414583b3008a3b0c9ff801d1d8a0f8c1d3935d1001034e91f82db1cfe1ffc7708fdd063a3a82041ce4b023e020c16c80a7856a275476f40839bee029c0068e91013a00bc16e8edf0d12089440487cf0df2034a02ac08302ba3a4404e8219013e046c07582a5016e047c725810f050e0a4c7508edd00aa0e1412f8319074e078476640eb837a095c04e8e911bee086400e815901d639ac0b1818506ee0536006833c81d700bc1c781ef2039030e386817e804b342c01240a18e5622ba020c0c30082055407580a10a1e04b60a4817e81d748fc2da811e818703ac06182d3007d030e075812d02ad0106061804101d758e407540418186055c056815f007e05cc0a68041045e11fa0afc0c302ae4bfc34e80a1008211fc15b8eaf093e1284759851b1b49055e15e82cd056e3b7c97f8eb08187030c16682b705963b7c758923f1bed030e0618155807e03ec05884d702510536166815f1db2146c2508db08187030c096c69d020a05ec39282b71d6d030e41780c301d61b9428685d9069a127c16340ad807605f2051ceb107d23b1201dc03b04f200ec0aa82671d3900ee01d80ad0342028c336825710225284094c2391a823b043958eea815b0cc401d8ea902aa3a7433682570622405c76040a3807605546d28da705f2368a02dd4f1009900ee0aa866d04ae00ec454818d029a016c6d38d8f05960b846d880a3196e1c7c6d940a39b1e369c012812d1b59016e01d82570cda0554454818d029a099c74e8ded059604a417080251d4a32dc38f8ea6807700ec0aa805b11163a7202dc26104b63a2201dc15500b600ec69082611a49016e12b866d230a02b201dc2570cda063401d915b0d2e028c02d81610dde528408f405b8cda095c35a805b02ad028e336915b04ae063401d80a3023e1bbc0b08165801a07020b0c185035207320abc6ad103505563368f830cda1ac412b83311d1209cc9a98da6824b049408b40b5805a02d4064414984560a7432b414587b205f203dc4cf027d015e31791b0809f04540a4404d801a08141ee804f009a012c0a2404f80ae01ec1298a9f009d054e01e80470395013e02783cb0289037607780dc829f17cc109414981c200920a3c115057105160068204828700b406a413f805a14da08dc11b2c69027e08d809e8277046c2bf412b82360582012c157004904860a780248233054c012411782aa009205ac0b50049025e04b8024812b025401240e181c2009206fc0df0049)))) (q (q (ReplayFast.packedGroup 6 0x1742d88032803f0cac7ab84170019006e00180e101be158400f832d082e006c06680bb0c76195c2678c3b01da1e740628f2c803f038401f801d022e105c2b0801f00521c3498a403f803a038406c80df020e0cb420b80cd025e079c01f80bb00f6133c29b85610b8a239c014403f807e55e4061800d2d4d00fe26b85b1015d007e2b080bb005255e42d8910e803b038406c80df008a0074083810302de048c20b801f007e08bc0018561017600a4abc82b3221d00fe01f8e7f247e087411b401f882e0cb4066812f03ce0cac37d850b0a1a007c04084590696030c05d8092803f1bec00980bf00350076070832b0df6011400e850d0d863d6200ec0e101b2007c195801d03c5007e91f84d70171007607086fb008a0cb40918417019a0cac0e7801d02fa26943638f58803b036407080df00fe08bc00e80c50b260d8400f84010c4649ea022c06f012e01140bc406f81c205bc05640658c760172030c22b01910176014856101ca03e2005c00b0a29010e3558291103500560558091093e4bba007c49301da14da005c00105ed0016005800502fe01dc154829d00760f7406588d50071003638980c2801700140bf8077018e02f4000800b02fa04ac136400b82fe001414e80c7017a000414d80fd035e06b412a866103921ba492594910fe60212004c42b084e071a003d059009900160bf845f013e001427f850109fa13d408a856b000205b40038795064e14fc22f86c32612218444f87350e1e0024204804d29e212741e58022800f1b0c193853f0e6e226c452885d10a2003c0368073000e002646180c2800f102403c804d1f7e4cfc0698d01089a0fc47684005813e0c9c29f800108be0054021803d008e001c08980ef022205f436380050df218cc39b889d106e414c27591a909921d2c06194df082a038c182867f0d360032003c09f02560054021809f064e14fc000845f00ba1d2c003816d0de61b0c9848fc8800f1d2c023800108be52a4003930910ae23048d480370812013436483cb0119001e34f80e30bde011c01e800b0012001c0a68415006e1be403080730146054ca7780a11d1a4ab407a808f1cad01866e0838f1b3d017600a80470002537c1828061029a1b0c02e4061808e00041d24015813e0c9c000845f08fe035c33186690d361a7c2c686390bde41e40b580b102da005420a8409029a01340c782a5016604ec095814101821be415281410a7e01bc032842700c214a4768406181d20c7c03040e9854a04ba037c07309521fec3eb889f00de0f2485a9153038e03c454140c181960f2404640b3800211fc34d80b1002a105434f867f2272027c077811102fa1b1c00687951dd1003671d8f15001a398200ac09f006e1be400a811301de030c0be871301e5005601b86f9000211fc34d869f01ae17bc31c9079013e0c9c29f845f026e05340c780a30bd601cc3618014816311fc34f80d70bde18e483c858d0d36027c193853f0002117c060810b267602cc05880370df213bc42d87dd026e05340c78559014502c620480a58f16013204fc001076a027c34d869505ee068402180b12676044c07b8199226a081a04fc47f0086029204dc49d0185001636381b3228a1c4c19d85810396032a000c005000201d203cc49d007100ee01b88d5018500060bf803b0c76001435180490002026c06d86c3057213d403c814d0e9e18ec1808621013e06b414f8ee8813f085404f40798d46012403c88970002085481887410c42476c04fc0c5004d026e093803b800a225c351804908fe05fc0ae814d1fb603aa002c005236e00eca48817e81071114026403b844e00ea002c227000a00ee0b2817c801f12ac2d984ae800b05fc00286a30092089c0a3812701b6027c0d68a94800b0474351804900f2089c0bf808301d20a7401d80050136089c0be8251042a54641fd800f003a0b9c7ec40e982fa1a8c02480db029e0f6c074411d8c7605fa08dd14f01d1043e3e687c9100a20541f98224821b04540bf400d801a4d8a05dc00d0175017e006805e81f700340c840f9801a0d02075c00d02b503a6006834681a7003407c40d1801a3902067c00d057d033600682708187003411a40a7801a07b2051c00d03c9028600681da813b1a6c21e4099845617bc06d4083a30a049a03cc2470be6036a03ac00d02960cf202ece731d020e3c78c40598552157c0014051815627540284055899e44b421f8513007a036a029c22b01690106867804c807f01e403a817880770264002403381f6118c01f40318d56206a014c00d03e5009640d86af0d56453200dc41f082e07ca00bd1851b76199c07740038036005c01d8003004a3a44758827504b63b74750934520463b8418b8e4a8037005c0128e9104e636b200bc01b1d7605f400b80290785005e00b80031d6201040198287006101060018eb1051200c61868ea08053005c0018eb106220c5c7508e4b204600cc143812b01d1006e19a802500063a4400b8ed7109a083440388331d620e1400682fd05f60bfc17c84211c963b347708ea12392028a00bc0250006010400b81a10a1a0bb200bc003004a010426e80310d7a21347488eb1064e006c12b80ef05260a246d68ea100520e14187821f10120c443e7800d057e04cc3ee8016803700947488041003614346fb802f00063ac405484dd00621a544268fe30256) (ReplayFast.packedGroup 5 0xac31986f90abe0cfc0e380f511aa008c00c8737113622744528fcb20a61f6c59a81fb240e18240ce806d0f3221dc3a6813c8057102400583d307960534007803680431a6c9ce802b00f9002e1ee8409014a10540a6800b00423f92000c001007500de000808c8037000400d40338002581a018c00128e100be00081388057000498e4029800200da00fcfd701460f44053400b9f7a028a000c001003e15940058002804f08ac06a402587c60cb2010c109009900761f181748037305c026401787c64cda00ac52b0099004e2c5804c801f42dc026400b82fe0a74000856b01360004025849d0202086a000c10d003e0004007800b0d22005a005c00f0016000400f801b00260034061805f0a9603bc333908b1c720b041688f3f13aa3c4a009c00b0002007c00985610a9606c40a38039082e03bc0a24013801e000400f801b0026105c077401389ba05bc0be801d05ba1b1c7878f3b1c6a00bc06780a9082a1024087400f8016000400f800f002605f41ed805e802703bc37d84170186152c7e1400f8016000400f801b001e03bc14782c90a96105c061400fa30a007a005c00b0002007c00d800f0a2a33dc34a80db004a011c02480ef271a048a007c00b0002007c00d80210d22009407784170b6204149738c3b00b9002e0bf80010c76006c267851314ce1a6c005800f002630ec15980ef02fa4d0c035400b807a026432b4001800204040bf40018036007c0148015005605440008027009900060df800b087e112c044878b23ca000401884cd05c20ffa000c1bf001610fc225808923ca0004018c23f0d5636ea013c1bf001610fc22583e30cea00045b8816900020f8c0138409044e02840388031086207a2015c01b037e0054005843f089600a400f802b05da00042668b7107fe05a40268043081202842188027044e01c40348f468057006c00a817f023218ec00f801b016e1c3402a933c802b00a400d801f0056006c00f8151065a048c20b81e700660054033906d0866029a019c223007e074426d8064805700ac28a82f7007e463c351863d01b500ae00a82ed0a361b0c01540158dca27542ec809d002900a63d1879f003e1b0c00d817f0c7600fc01984cf229a144c2e584910d3600a46dd82ed0056000201fc2230d72002a019c17f028e007c00d803300a2152c06183dd007100ce0bf863b003600cc17680010a26134c01f4033887e05fc31d879f003600cc0c0803f809e4cf408c4033803e006c27c80290b1a036c01e938702a100a61f882b0803f049c0bf401d8002018a00dc01b007e007407086fb065600a47aa85b101ca007a014c0e1007e006c0938417003a)) (q (ReplayFast.packedGroup 4 0x22c895801c800b009c005870f0c720014061800127d2022a005c0270006589c02d80a10016030c264801b0c7200044a0808a8037009c31986f91f5603442c48b888017000c02d8005004e18cc37c80032c4e028402d8fab01a21624a928b89098e002a002c0270df20094386853f0552044c00286c3066e4f3439b874b113a414c007400d804e028c37c80bb01860034a6280ff02ca0f5c42e895b02fa053444d832b2a46008a001c027014e05fc3b58003003e17a436195251f5616342f78639003600940158657000a5332015c9cb001d007e0bf8003003e046c0ae8fbe8007029c05081a70c8a05fc3b580370176030c0158001000500ae013952500563eaa01bc17f006e00e4089870c8073009c0bf80370c72028431986f9014e1dac0d3855f007617a436183d1014600e43be88ab115a22cc7e5905301ce22843cc87370c12521201dc059004d00e63a5874f0b5a053201bc02702fe18cc0538fab01a2549402c876b006e02541e880a2806f014c043845f0e1500ae01384c90c661be42f486c3090e412422f93cd0e961df445588ad10ea414c301879880530aa432b860f027d000e03b8002804f00ac0144023812e037200cc02d0552009a007c785081200a437c842880170aa403e40098796002c0bf8409008210540a6800f0012) (q (ReplayFast.packedGroup 3 0x2a002c001000a012c10d400b845602d400c8097205d001e00080270df20cd475f80038002105c00180ef00690016000817f0012105c002907301f603bc1228131041d001600084090105000e004800182fe009c005870f0006001400380a1001e030c00093e9001a02547ed400f80060014007822b055200b432b860d0c264ea40098074801f009c00180050df2001c050800b0e1e155ca92957f1f5622942c685ef0e1a1f6c00a811318b2028a002c027000a3eac2ef862d0b12002c37c878501a254940078057045622ec22f801b01861c54154802d0052050c0308017002200bc01982228037009c0018939171a) (ReplayFast.packedGroup 1 0x400480010006001c19a817f000a044c75d4005804e000437c8003066a3afc018908b1d821c4c0024007804e001c018817f0aae151429f80050042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33598 : (runProg 6 (evenMask 217) (s33598,get4 s33598 0) p33598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h56 h60 h62 h64 h78 h80 h87 h120 h124 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33598 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3488,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z764,(R Z4756 u78 78),Z764,Z764⟩,⟨(R Z1517 u94 94),Z5403,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2306 45),Z6932,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z174,Z3756,Z174,Z174⟩,⟨Z1016,(R Z4914 u78 78),Z1016,Z1016⟩,⟨Z1781,Z5688,Z1781,Z1781⟩,⟨(R u49 Z2523 49),Z7285,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z328,Z4076,Z328,Z328⟩,⟨(R u23 Z1153 23),(R Z5067 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1982,Z6154,Z1982,Z1982⟩,⟨Z2770,Z7427,Z2770,Z2770⟩⟩,⟨⟨Z484,Z4426,Z484,Z484⟩,⟨(R u30 Z1314 30),Z5203,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R Z2099 u120 120),Z6662,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z4788,Z905,Z905⟩,⟨(R u30 Z1540 30),Z5457,(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6974,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z191,Z3829,Z191,Z191⟩,⟨Z1042,Z4944,Z1042,Z1042⟩,⟨Z1850,Z5754,Z1850,Z1850⟩,⟨(R u113 Z2557 113),(R (R Z7314 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z357,(R Z4138 u78 78),Z357,Z357⟩,⟨(R u23 Z1171 23),(R Z5093 u78 78),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z2018,(R (R Z6238 u16 16) u80 80),Z2018,Z2018⟩,⟨(R u56 Z2846 56),Z7553,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u43 Z521 43),Z4489,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5247,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2178,(R (R Z6764 u16 16) u80 80),Z2178,Z2178⟩,(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,Z4829,Z936,Z936⟩,⟨Z1610,Z5592,Z1610,Z1610⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7054 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z247,Z3876,Z247,Z247⟩,⟨(R u30 Z1103 30),Z4984,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1887,Z5958,Z1887,Z1887⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7340 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z386,Z4192,Z386,Z386⟩,⟨Z1238,(R Z5130 u78 78),Z1238,Z1238⟩,⟨Z2050,Z6334,Z2050,Z2050⟩,⟨(R u113 Z2924 113),Z7623,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u28 Z579 28),Z4553,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1412,Z5286,Z1412,Z1412⟩,⟨(R u43 Z2225 43),Z6789,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3683,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u28 Z994 28),Z4861,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1742,Z5638,Z1742,Z1742⟩,⟨(R u113 Z2506 113),Z7163,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z289,Z4010,Z289,Z289⟩,⟨Z1128,Z5013,Z1128,Z1128⟩,⟨Z1950,Z6046,Z1950,Z1950⟩,⟨(R u113 Z2712 113),(R (R Z7385 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4262,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1286,(R Z5159 u78 78),Z1286,Z1286⟩,⟨(R u56 Z2066 56),Z6506,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R Z2997 u126 126),Z7683,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4674,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u28 Z1434 28),Z5357,(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨(R u43 Z2246 43),(R (R Z6885 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z775 u80 80) u111 111),(R Z4762 u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u62 (R u30 Z1523 30) 62),Z5434,(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u45 Z2311 45),Z6940,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z178,Z3761,Z178,Z178⟩,⟨Z1022,Z4922,Z1022,Z1022⟩,⟨Z1807,Z5710,Z1807,Z1807⟩,⟨(R u49 Z2529 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z335,Z4082,Z335,Z335⟩,⟨(R u23 Z1157 23),(R Z5076 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1986,Z6174,Z1986,Z1986⟩,⟨(R Z2783 u120 120),Z7431,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z495,Z4445,Z495,Z495⟩,⟨(R u30 (R u28 Z1320 28) 30),Z5212,(R u30 (R u28 Z1320 28) 30),(R u30 (R u28 Z1320 28) 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6682,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z921,Z4792,Z921,Z921⟩,⟨Z1578,Z5465,Z1578,Z1578⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6978,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u1 Z200 1),Z3854,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1088,Z4953,Z1088,Z1088⟩,⟨Z1859,Z5768,Z1859,Z1859⟩,⟨(R u49 Z2588 49),(R (R Z7320 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z365,(R Z4145 u78 78),Z365,Z365⟩,⟨(R u23 Z1204 23),(R Z5097 u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2026,(R (R Z6262 u16 16) u80 80),Z2026,Z2026⟩,⟨(R u56 Z2853 56),Z7572,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4514,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u28 Z1361 28),Z5251,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨Z2202,(R (R Z6771 u16 16) u80 80),Z2202,Z2202⟩,(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3652,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z972,Z4839,Z972,Z972⟩,⟨(R Z1619 u87 87),Z5600,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R Z2456 u64 64),(R (R Z7061 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z262,Z3976,Z262,Z262⟩,⟨Z1107,Z4992,Z1107,Z1107⟩,⟨(R u45 Z1892 45),Z5982,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 Z2648 60),(R (R Z7351 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z395,Z4209,Z395,Z395⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5138 u78 78),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2054,Z6374,Z2054,Z2054⟩,⟨Z2942,Z7662,Z2942,Z2942⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4560,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u28 Z1419 28),Z5316,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u107 Z2230 107),Z6810,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 Z998 28),Z4871,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1756,Z5656,Z1756,Z1756⟩,⟨(R u113 Z2510 113),(R (R Z7180 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z296,Z4032,Z296,Z296⟩,⟨Z1137,Z5023,Z1137,Z1137⟩,⟨Z1962,Z6082,Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R (R Z7390 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z455,Z4270,Z455,Z455⟩,⟨Z1296,(R Z5172 u78 78),Z1296,Z1296⟩,⟨Z2076,Z6522,Z2076,Z2076⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7810,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R Z665 u78 78),Z4735,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 Z1471 30),Z5365,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6905,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4771,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u62 (R u30 Z1529 30) 62),Z5443,(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,⟨(R u109 Z2316 109),Z6954,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z183,Z3765,Z183,Z183⟩,⟨Z1031,Z4927,Z1031,Z1031⟩,⟨(R u107 Z1827 107),Z5718,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z348,Z4096,Z348,Z348⟩,⟨(R u23 Z1161 23),(R Z5080 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1990,Z6202,Z1990,Z1990⟩,⟨(R u56 (R u23 Z2794 23) 56),Z7475,(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨Z505,Z4470,Z505,Z505⟩,⟨(R u30 Z1325 30),Z5235,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6716,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u62 (R u30 Z3165 30) 62)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3601,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,Z4801,Z926,Z926⟩,⟨(R u23 Z1586 23),Z5473,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 Z2336 45),Z7012,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1094 u87 87),Z4958,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1875,Z5791,Z1875,Z1875⟩,⟨(R u113 Z2605 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4152 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u56 (R u23 Z1208 23) 56),(R Z5118 u78 78),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z2038,(R (R Z6278 u16 16) u80 80),Z2038,Z2038⟩,⟨(R (R u56 Z2862 56) u64 64),Z7576,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4520,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1386,Z5259,Z1386,Z1386⟩,⟨Z2206,(R (R Z6775 u16 16) u80 80),Z2206,Z2206⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3658,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z985 u87 87),Z4849,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u30 (R u28 Z1636 28) 30),Z5608,(R u30 (R u28 Z1636 28) 30),(R u30 (R u28 Z1636 28) 30)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7065 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z270,Z3997,Z270,Z270⟩,⟨(R u30 Z1112 30),Z4997,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u109 Z1924 109),Z6010,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7373 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z402,Z4214,Z402,Z402⟩,⟨(R Z1253 u120 120),(R Z5142 u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2058,Z6390,Z2058,Z2058⟩,⟨(R u60 Z2962 60),Z7669,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4572,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u60 (R u28 Z1423 28) 60),Z5341,(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R u107 Z2238 107),Z6814,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3380⟩⟩,⟨⟨⟨Z158,Z3713,Z158,Z158⟩,⟨Z1002,(R Z4905 u78 78),Z1002,Z1002⟩,⟨Z1771,Z5664,Z1771,Z1771⟩,⟨(R u113 Z2514 113),(R (R Z7186 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z300,Z4060,Z300,Z300⟩,⟨Z1144,(R Z5058 u78 78),Z1144,Z1144⟩,⟨Z1967,Z6102,Z1967,Z1967⟩,⟨Z2731,Z7399,Z2731,Z2731⟩⟩,⟨⟨Z466,Z4288,Z466,Z466⟩,⟨Z1306,Z5195,Z1306,Z1306⟩,⟨Z2082,Z6618,Z2082,Z2082⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7834,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R Z693 u16 16),Z4740,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1506,Z5373,Z1506,Z1506⟩,⟨(R u107 Z2270 107),(R (R Z6920 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3522,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4775,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u62 (R u30 Z1535 30) 62),Z5449,(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,⟨(R u109 Z2324 109),Z6965,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z187,Z3823,Z187,Z187⟩,⟨Z1038,Z4940,Z1038,Z1038⟩,⟨Z1838,Z5726,Z1838,Z1838⟩,⟨(R u113 Z2553 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4126 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1165 23),(R Z5089 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1994,Z6218,Z1994,Z1994⟩,⟨(R (R Z2836 u87 87) u120 120),Z7481,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z510 u78 78),Z4478,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1343,Z5239,Z1343,Z1343⟩,⟨Z2173,Z6735,Z2173,Z2173⟩,(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z931,Z4805,Z931,Z931⟩,⟨(R u127 Z1602 127),Z5588,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 Z2356 109),Z7024,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1098,Z4980,Z1098,Z1098⟩,⟨Z1883,Z5823,Z1883,Z1883⟩,⟨(R u113 Z2617 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z380,(R Z4164 u78 78),Z380,Z380⟩,⟨(R u56 Z1214 56),(R Z5122 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2046 u111 111),Z6302,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2893,Z7613,Z2893,Z2893⟩⟩,⟨⟨(R u107 Z558 107),Z4530,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1408 u92 92),Z5268,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2218 43),Z6780,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z990,Z4853,Z990,Z990⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5619,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2490 49),Z7158,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z277,Z4002,Z277,Z277⟩,⟨Z1122,Z5005,Z1122,Z1122⟩,⟨(R u109 Z1936 109),Z6030,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2681,(R (R Z7379 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z406,Z4232,Z406,Z406⟩,⟨Z1279,(R Z5150 u78 78),Z1279,Z1279⟩,⟨Z2062,Z6470,Z2062,Z2062⟩,⟨(R (R Z2993 u124 124) u126 126),Z7678,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u45 Z625 45),Z4628,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u28 Z1430 28),Z5352,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨Z2242,Z6824,Z2242,Z2242⟩,Z3395⟩⟩,⟨⟨⟨Z164,Z3719,Z164,Z164⟩,⟨(R u28 Z1006 28),(R Z4910 u78 78),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1775,Z5674,Z1775,Z1775⟩,⟨(R u113 Z2518 113),Z7244,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u23 Z310 23),Z4071,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1149 23),(R Z5063 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1975,Z6122,Z1975,Z1975⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7417,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z475,Z4332,Z475,Z475⟩,⟨(R u28 Z1310 28),Z5199,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2090,Z6642,Z2090,Z2090⟩,⟨(R u60 (R u28 Z3061 28) 60),Z7843,(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4751 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1513 u94 94),Z5385,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2277 107),(R (R Z6927 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3489,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z772 u80 80) u111 111),(R Z4757 u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1518,Z5431,Z1518,Z1518⟩,⟨(R u45 Z2307 45),Z6933,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z175,Z3758,Z175,Z175⟩,⟨Z1018,(R Z4915 u78 78),Z1018,Z1018⟩,⟨Z1782,Z5693,Z1782,Z1782⟩,⟨(R u49 Z2525 49),Z7288,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z330,Z4078,Z330,Z330⟩,⟨(R u23 Z1154 23),(R Z5068 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1983,Z6158,Z1983,Z1983⟩,⟨Z2779,Z7428,Z2779,Z2779⟩⟩,⟨⟨Z485,Z4428,Z485,Z485⟩,⟨Z1317,Z5209,Z1317,Z1317⟩,⟨(R Z2100 u120 120),Z6666,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z906,Z4789,Z906,Z906⟩,⟨Z1572,Z5458,Z1572,Z1572⟩,⟨Z2329,Z6975,Z2329,Z2329⟩⟩,⟨⟨Z192,Z3830,Z192,Z192⟩,⟨Z1067,Z4945,Z1067,Z1067⟩,⟨Z1853,Z5755,Z1853,Z1853⟩,⟨(R u113 Z2558 113),(R (R Z7315 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z359,(R Z4140 u78 78),Z359,Z359⟩,⟨(R u23 Z1172 23),(R Z5094 u78 78),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2020,(R (R Z6242 u16 16) u80 80),Z2020,Z2020⟩,⟨(R u56 Z2847 56),Z7557,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u43 Z525 43),Z4491,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1358 u94 94),Z5248,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2197,(R (R Z6765 u16 16) u80 80),Z2197,Z2197⟩,(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z960,Z4830,Z960,Z960⟩,⟨(R u127 Z1611 127),Z5593,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7055 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z249,Z3878,Z249,Z249⟩,⟨(R u30 Z1104 30),Z4985,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1888,Z5962,Z1888,Z1888⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7345 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z389,Z4204,Z389,Z389⟩,⟨Z1239,(R Z5131 u78 78),Z1239,Z1239⟩,⟨Z2051,Z6338,Z2051,Z2051⟩,⟨(R u113 Z2928 113),Z7625,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4554,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u28 Z1416 28),Z5298,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u107 Z2226 107),Z6794,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z995,Z4862,Z995,Z995⟩,⟨Z1745,Z5653,Z1745,Z1745⟩,⟨(R u113 Z2507 113),Z7165,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z292,Z4012,Z292,Z292⟩,⟨Z1131,Z5014,Z1131,Z1131⟩,⟨Z1955,Z6054,Z1955,Z1955⟩,⟨(R u113 Z2713 113),(R (R Z7386 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4263,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1287,(R Z5160 u78 78),Z1287,Z1287⟩,⟨Z2067,Z6510,Z2067,Z2067⟩,⟨(R (R Z2998 u124 124) u126 126),Z7803,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u109 Z660 109),Z4676,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1466,Z5358,Z1466,Z1466⟩,⟨(R u43 Z2247 43),Z6899,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z776 u111 111),(R Z4763 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u62 (R u30 Z1526 30) 62),Z5435,(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u45 Z2312 45),Z6941,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z180,Z3762,Z180,Z180⟩,⟨Z1025,Z4924,Z1025,Z1025⟩,⟨(R u107 Z1815 107),Z5711,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z341,Z4083,Z341,Z341⟩,⟨(R u23 Z1158 23),(R Z5077 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1987,Z6178,Z1987,Z1987⟩,⟨(R (R Z2784 u120 120) u126 126),Z7468,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z499,Z4447,Z499,Z499⟩,⟨(R u28 Z1322 28),Z5213,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6690,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3581,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,Z4793,Z922,Z922⟩,⟨(R u23 Z1580 23),Z5466,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2333 45),Z6979,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3858,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1089 u87 87),Z4954,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1860,Z5769,Z1860,Z1860⟩,⟨(R u113 Z2602 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z366,(R Z4146 u78 78),Z366,Z366⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z5115 u78 78),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z2028,(R (R Z6266 u16 16) u80 80),Z2028,Z2028⟩,⟨(R u56 Z2856 56),Z7573,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4516,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u28 Z1362 28),Z5252,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2203,(R (R Z6772 u16 16) u80 80),Z2203,Z2203⟩,Z3317⟩⟩,⟨⟨⟨Z87,Z3653,Z87,Z87⟩,⟨Z982,Z4840,Z982,Z982⟩,⟨Z1625,Z5601,Z1625,Z1625⟩,⟨(R Z2457 u16 16),(R (R Z7062 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z263,(R Z3980 u78 78),Z263,Z263⟩,⟨(R u30 Z1109 30),Z4994,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u45 Z1899 45),Z5986,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2664,(R (R Z7370 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z398,Z4210,Z398,Z398⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5139 u78 78),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u56 Z2055 56),Z6378,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2946,Z7665,Z2946,Z2946⟩⟩,⟨⟨(R Z613 u80 80),Z4564,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 (R u28 Z1420 28) 60),Z5317,(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨(R u107 Z2232 107),Z6811,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3373⟩⟩,⟨⟨⟨Z139,Z3708,Z139,Z139⟩,⟨Z999,Z4876,Z999,Z999⟩,⟨Z1768,Z5657,Z1768,Z1768⟩,⟨(R u113 Z2511 113),(R (R Z7182 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4052 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1140,Z5030,Z1140,Z1140⟩,⟨Z1964,Z6086,Z1964,Z1964⟩,⟨(R u113 Z2720 113),(R (R Z7392 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z459,Z4272,Z459,Z459⟩,⟨Z1301,(R Z5173 u78 78),Z1301,Z1301⟩,⟨Z2077,Z6526,Z2077,Z2077⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7819,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u30 Z677 30),Z4736,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1503,Z5366,Z1503,Z1503⟩,⟨(R u43 Z2251 43),(R (R Z6917 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4772,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u30 Z1530 30),Z5444,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u109 Z2317 109),Z6959,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z184,Z3769,Z184,Z184⟩,⟨Z1034,Z4931,Z1034,Z1034⟩,⟨(R u107 Z1828 107),Z5719,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4100,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1162 23),(R Z5081 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1991,Z6206,Z1991,Z1991⟩,⟨(R u56 (R u23 Z2797 23) 56),Z7476,(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R Z506 u78 78),Z4472,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 Z1326 30),Z5236,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6717,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u62 (R u30 Z3167 30) 62)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3602,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,Z4802,Z927,Z927⟩,⟨(R u23 Z1589 23),Z5482,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7014,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u65 Z227 65),Z3862,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1095,Z4960,Z1095,Z1095⟩,⟨Z1876,Z5796,Z1876,Z1876⟩,⟨(R u113 Z2613 113),(R (R Z7327 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4156 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1209 23),(R Z5119 u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2041,(R (R Z6282 u16 16) u80 80),Z2041,Z2041⟩,⟨(R (R u56 Z2864 56) u64 64),Z7606,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4524,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1397,Z5260,Z1397,Z1397⟩,⟨(R u43 Z2212 43),(R (R Z6776 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3671,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z986,Z4850,Z986,Z986⟩,⟨(R u128 Z1660 128),Z5609,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u128 Z2475 128),(R (R Z7066 u16 16) u80 80),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z272,Z3999,Z272,Z272⟩,⟨(R u30 Z1113 30),Z5002,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u109 Z1925 109),Z6014,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2677 u120 120),(R (R Z7374 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z403 u80 80),Z4216,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1254,(R Z5143 u78 78),Z1254,Z1254⟩,⟨(R u56 Z2059 56),Z6394,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u62 Z2965 62),Z7673,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4596,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u60 (R u28 Z1426 28) 60),Z5342,(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R u107 Z2239 107),Z6821,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3392⟩⟩,⟨⟨⟨Z159,Z3715,Z159,Z159⟩,⟨(R u28 Z1003 28),(R Z4906 u78 78),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1772,Z5665,Z1772,Z1772⟩,⟨(R u113 Z2515 113),Z7197,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u23 Z303 23),Z4064,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R Z1145 u94 94),(R Z5060 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1969,(R (R Z6106 u16 16) u80 80),Z1969,Z1969⟩,⟨Z2734,Z7406,Z2734,Z2734⟩⟩,⟨⟨Z470,Z4296,Z470,Z470⟩,⟨Z1307,Z5196,Z1307,Z1307⟩,⟨Z2084,Z6630,Z2084,Z2084⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7835,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z724,Z4741,Z724,Z724⟩,⟨Z1507,Z5374,Z1507,Z1507⟩,⟨(R u107 Z2272 107),(R (R Z6924 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3525,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4778,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u62 (R u30 Z1537 30) 62),Z5454,(R u62 (R u30 Z1537 30) 62),(R u62 (R u30 Z1537 30) 62)⟩,⟨(R u109 Z2325 109),Z6966,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z188,Z3826,Z188,Z188⟩,⟨(R Z1039 u92 92),Z4941,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1840,Z5732,Z1840,Z1840⟩,⟨(R u113 Z2554 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z353,(R Z4128 u78 78),Z353,Z353⟩,⟨(R u23 Z1166 23),(R Z5090 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1995,Z6222,Z1995,Z1995⟩,⟨(R u56 Z2841 56),Z7496,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z511 u78 78),Z4484,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1353,Z5240,Z1353,Z1353⟩,⟨Z2175,Z6736,Z2175,Z2175⟩,(R u128 (R u127 Z3238 127) 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,Z4826,Z932,Z932⟩,⟨Z1604,Z5589,Z1604,Z1604⟩,⟨(R u109 Z2357 109),Z7027,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1099,Z4981,Z1099,Z1099⟩,⟨Z1884,Z5907,Z1884,Z1884⟩,⟨Z2626,(R (R Z7337 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z382,(R Z4166 u78 78),Z382,Z382⟩,⟨(R u56 Z1217 56),(R Z5127 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z2047 u111 111),Z6318,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u49 Z2902 49),Z7618,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z559,Z4531,Z559,Z559⟩,⟨(R Z1409 u92 92),Z5269,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2222 43),Z6781,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3679,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u28 Z991 28),Z4854,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5626,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2491 49),Z7159,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z283,Z4003,Z283,Z283⟩,⟨Z1124,Z5006,Z1124,Z1124⟩,⟨Z1939,Z6034,Z1939,Z1939⟩,⟨(R u49 Z2688 49),(R (R Z7381 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4236,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1281,(R Z5151 u78 78),Z1281,Z1281⟩,⟨(R u56 Z2063 56),Z6478,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7679,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u45 Z628 45),Z4632,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u60 (R u28 Z1431 28) 60),Z5353,(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u43 Z2243 43),Z6865,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3397⟩⟩,⟨⟨⟨Z165,Z3733,Z165,Z165⟩,⟨(R u28 Z1007 28),(R Z4911 u78 78),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1778,Z5681,Z1778,Z1778⟩,⟨(R u113 Z2519 113),Z7278,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u23 Z314 23),Z4072,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1150 23),(R Z5064 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1979,Z6126,Z1979,Z1979⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7418,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z477,Z4340,Z477,Z477⟩,⟨(R u28 Z1311 28),Z5200,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2093,Z6646,Z2093,Z2093⟩,⟨(R u60 (R u28 Z3067 28) 60),Z7844,(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4752 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1514 u94 94),Z5391,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R Z2294 u124 124),(R (R Z6928 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z773 u80 80) u111 111),(R Z4758 u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u30 Z1521 30),Z5432,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 Z2309 45),Z6934,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z176,Z3759,Z176,Z176⟩,⟨Z1019,(R Z4916 u78 78),Z1019,Z1019⟩,⟨Z1784,Z5708,Z1784,Z1784⟩,⟨(R u49 Z2526 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z331,Z4080,Z331,Z331⟩,⟨(R u23 Z1155 23),(R Z5073 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1984,Z6162,Z1984,Z1984⟩,⟨(R (R Z2781 u120 120) u126 126),Z7429,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z488,Z4430,Z488,Z488⟩,⟨(R u30 (R u28 Z1318 28) 30),Z5210,(R u30 (R u28 Z1318 28) 30),(R u30 (R u28 Z1318 28) 30)⟩,⟨(R Z2101 u120 120),Z6674,(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3557,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,Z4790,Z908,Z908⟩,⟨(R u23 Z1574 23),Z5459,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2330 45),Z6976,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z193,Z3831,Z193,Z193⟩,⟨Z1076,Z4946,Z1076,Z1076⟩,⟨Z1856,Z5761,Z1856,Z1856⟩,⟨Z2575,(R (R Z7316 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z360,(R Z4142 u78 78),Z360,Z360⟩,⟨(R u23 Z1173 23),(R Z5095 u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2021,(R (R Z6246 u16 16) u80 80),Z2021,Z2021⟩,⟨(R u56 Z2850 56),Z7570,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u43 Z530 43),Z4492,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5249,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2200,(R (R Z6766 u16 16) u80 80),Z2200,Z2200⟩,(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z970,Z4832,Z970,Z970⟩,⟨(R u127 Z1614 127),Z5598,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7056 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z258,Z3881,Z258,Z258⟩,⟨Z1105,Z4986,Z1105,Z1105⟩,⟨Z1889,(R (R Z5966 u16 16) u80 80),Z1889,Z1889⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7347 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z391,Z4206,Z391,Z391⟩,⟨Z1241,(R Z5132 u78 78),Z1241,Z1241⟩,⟨(R u56 Z2052 56),Z6354,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u113 Z2934 113),Z7660,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z593,Z4556,Z593,Z593⟩,⟨(R u60 (R u28 Z1417 28) 60),Z5314,(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R u107 Z2228 107),Z6801,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z996,Z4868,Z996,Z996⟩,⟨Z1754,Z5654,Z1754,Z1754⟩,⟨(R u113 Z2508 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4016,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1133,Z5015,Z1133,Z1133⟩,⟨Z1956,Z6058,Z1956,Z1956⟩,⟨(R u113 Z2714 113),(R (R Z7388 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4266,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1292,(R Z5165 u78 78),Z1292,Z1292⟩,⟨(R u56 Z2068 56),Z6514,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2999,Z7804,Z2999,Z2999⟩⟩,⟨⟨(R u109 Z663 109),(R Z4733 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 Z1467 30),Z5363,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z6901 u16 16) u80 80),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4768,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u30 Z1527 30),Z5437,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u109 Z2314 109),Z6942,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z181,Z3763,Z181,Z181⟩,⟨Z1027,Z4925,Z1027,Z1027⟩,⟨(R u107 Z1818 107),Z5712,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z344,Z4084,Z344,Z344⟩,⟨(R u23 Z1159 23),(R Z5078 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1988,Z6186,Z1988,Z1988⟩,⟨(R (R Z2786 u120 120) u126 126),Z7469,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z500,Z4448,Z500,Z500⟩,⟨(R u28 Z1323 28),Z5216,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6694,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3582,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z923,Z4794,Z923,Z923⟩,⟨(R u23 Z1583 23),Z5467,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 Z2334 45),Z6980,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3859,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1090 u87 87),Z4955,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1862,Z5774,Z1862,Z1862⟩,⟨(R u113 Z2603 113),(R (R Z7324 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z369,(R Z4148 u78 78),Z369,Z369⟩,⟨(R u23 Z1206 23),(R Z5116 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2032,(R (R Z6270 u16 16) u80 80),Z2032,Z2032⟩,⟨(R u56 Z2859 56),Z7574,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4517,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 Z1364 28),Z5253,(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨Z2204,(R (R Z6773 u16 16) u80 80),Z2204,Z2204⟩,Z3319⟩⟩,⟨⟨⟨Z88,Z3654,Z88,Z88⟩,⟨(R Z983 u87 87),Z4843,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u30 (R u28 Z1626 28) 30),Z5602,(R u30 (R u28 Z1626 28) 30),(R u30 (R u28 Z1626 28) 30)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7063 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z267,Z3986,Z267,Z267⟩,⟨(R u30 Z1110 30),Z4995,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u45 Z1904 45),Z5998,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2670,(R (R Z7371 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R Z400 u80 80),Z4211,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5140 u78 78),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2056,Z6382,Z2056,Z2056⟩,⟨(R u62 (R u60 Z2958 60) 62),Z7667,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4566,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u28 Z1421 28),Z5322,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u107 Z2233 107),Z6812,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3375⟩⟩,⟨⟨⟨Z141,Z3710,Z141,Z141⟩,⟨(R u28 Z1000 28),Z4889,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1769,Z5658,Z1769,Z1769⟩,⟨(R u113 Z2512 113),(R (R Z7183 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4056,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1142 u94 94),Z5042,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1965,Z6090,Z1965,Z1965⟩,⟨(R u113 Z2725 113),(R (R Z7393 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z460,Z4274,Z460,Z460⟩,⟨Z1304,(R Z5178 u78 78),Z1304,Z1304⟩,⟨Z2079,Z6606,Z2079,Z2079⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7823,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u30 Z679 30),Z4738,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1504,Z5367,Z1504,Z1504⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6918 u16 16) u80 80),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3517,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4773,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u62 (R u30 Z1532 30) 62),Z5445,(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u109 Z2322 109),Z6963,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z185,Z3773,Z185,Z185⟩,⟨(R Z1036 u92 92),Z4937,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1833,Z5720,Z1833,Z1833⟩,⟨(R u113 Z2551 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4104,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1163 23),(R Z5082 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1992,Z6210,Z1992,Z1992⟩,⟨(R u127 Z2827 127),Z7479,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R Z507 u78 78),Z4474,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1341,Z5237,Z1341,Z1341⟩,⟨Z2155,Z6726,Z2155,Z2155⟩,(R u62 (R u30 Z3176 30) 62)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3603,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z929,Z4803,Z929,Z929⟩,⟨Z1599,Z5483,Z1599,Z1599⟩,⟨(R u45 Z2338 45),Z7022,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3863,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1096,Z4961,Z1096,Z1096⟩,⟨Z1879,Z5797,Z1879,Z1879⟩,⟨(R u113 Z2614 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4158 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 (R u23 Z1210 23) 56),(R Z5120 u78 78),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨(R Z2043 u111 111),(R (R Z6286 u16 16) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7608,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4528,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1400,Z5262,Z1400,Z1400⟩,⟨(R u43 Z2214 43),(R (R Z6777 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z988 u87 87),Z4851,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z5610,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u128 Z2478 128),Z7077,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z273,Z4000,Z273,Z273⟩,⟨Z1114,Z5003,Z1114,Z1114⟩,⟨(R u109 Z1930 109),Z6018,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7375 u16 16) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z404 u80 80),Z4220,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1275,(R Z5148 u78 78),Z1275,Z1275⟩,⟨Z2060,Z6450,Z2060,Z2060⟩,⟨Z2982,Z7674,Z2982,Z2982⟩⟩,⟨⟨Z618,Z4604,Z618,Z618⟩,⟨(R u60 (R u28 Z1428 28) 60),Z5343,(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u107 Z2240 107),Z6822,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3393⟩⟩,⟨⟨⟨Z160,Z3716,Z160,Z160⟩,⟨(R u28 Z1004 28),(R Z4908 u78 78),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1773,Z5666,Z1773,Z1773⟩,⟨(R u113 Z2516 113),Z7215,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u23 Z308 23),Z4069,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R Z1146 u94 94),(R Z5061 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1970,Z6110,Z1970,Z1970⟩,⟨(R u62 (R u56 Z2736 56) 62),Z7407,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z471,Z4328,Z471,Z471⟩,⟨(R u30 (R u28 Z1308 28) 30),Z5197,(R u30 (R u28 Z1308 28) 30),(R u30 (R u28 Z1308 28) 30)⟩,⟨Z2086,Z6634,Z2086,Z2086⟩,⟨(R u107 Z3045 107),Z7837,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z746 u16 16),Z4743,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1509,Z5375,Z1509,Z1509⟩,⟨(R u107 Z2273 107),(R (R Z6925 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3536,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z883,Z4786,Z883,Z883⟩,⟨(R u62 (R u30 Z1538 30) 62),Z5455,(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨(R u109 Z2326 109),Z6967,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z189,Z3827,Z189,Z189⟩,⟨(R Z1040 u92 92),Z4942,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1841,Z5738,Z1841,Z1841⟩,⟨(R u113 Z2555 113),(R (R Z7308 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z354,(R Z4130 u78 78),Z354,Z354⟩,⟨(R u23 Z1167 23),(R Z5091 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1996,Z6226,Z1996,Z1996⟩,⟨(R u56 Z2843 56),Z7507,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z512,Z4486,Z512,Z512⟩,⟨(R (R Z1354 u92 92) u94 94),Z5241,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2176,Z6740,Z2176,Z2176⟩,(R u128 (R u127 Z3239 127) 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z933,Z4827,Z933,Z933⟩,⟨(R u127 Z1605 127),Z5590,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 Z2360 109),(R (R Z7037 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1100 30),Z4982,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1885,Z5954,Z1885,Z1885⟩,⟨Z2628,(R (R Z7338 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z383,(R Z4168 u78 78),Z383,Z383⟩,⟨(R u56 Z1220 56),(R Z5128 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z2048 u111 111),Z6326,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u49 Z2911 49),Z7619,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z565,Z4532,Z565,Z565⟩,⟨(R Z1410 u92 92),Z5270,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2223 43),Z6786,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,Z4859,Z992,Z992⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5632,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2499 49),Z7160,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z285,Z4004,Z285,Z285⟩,⟨Z1125,Z5007,Z1125,Z1125⟩,⟨Z1943,(R (R Z6038 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u49 Z2694 49),(R (R Z7383 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z429,Z4254,Z429,Z429⟩,⟨Z1283,(R Z5152 u78 78),Z1283,Z1283⟩,⟨Z2064,Z6482,Z2064,Z2064⟩,⟨(R (R Z2995 u124 124) u126 126),Z7680,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4652,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u60 (R u28 Z1432 28) 60),Z5354,(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R u43 Z2244 43),Z6870,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3399⟩⟩,⟨⟨⟨Z172,Z3735,Z172,Z172⟩,⟨Z1008,(R Z4912 u78 78),Z1008,Z1008⟩,⟨Z1779,Z5682,Z1779,Z1779⟩,⟨(R u113 Z2521 113),Z7279,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u23 Z317 23),Z4073,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1151 23),(R Z5065 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1980,Z6138,Z1980,Z1980⟩,⟨(R u56 Z2750 56),Z7419,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z478,Z4424,Z478,Z478⟩,⟨(R u30 Z1312 30),Z5201,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R Z2096 u120 120),Z6654,(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z750,(R Z4753 u78 78),Z750,Z750⟩,⟨(R Z1515 u94 94),Z5392,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2299 45),(R (R Z6929 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3493,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R Z4759 u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u30 Z1522 30),Z5433,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2310 45),Z6939,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z177,Z3760,Z177,Z177⟩,⟨Z1021,Z4921,Z1021,Z1021⟩,⟨(R u43 Z1789 43),Z5709,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z333,Z4081,Z333,Z333⟩,⟨(R u23 Z1156 23),(R Z5075 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1985,(R (R Z6170 u16 16) u80 80),Z1985,Z1985⟩,⟨(R (R Z2782 u120 120) u126 126),Z7430,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z489,Z4444,Z489,Z489⟩,⟨(R u30 (R u28 Z1319 28) 30),Z5211,(R u30 (R u28 Z1319 28) 30),(R u30 (R u28 Z1319 28) 30)⟩,⟨Z2102,Z6678,Z2102,Z2102⟩,(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3559,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z920,Z4791,Z920,Z920⟩,⟨(R u23 Z1577 23),Z5464,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2331 45),Z6977,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3832,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1077,Z4947,Z1077,Z1077⟩,⟨Z1858,Z5762,Z1858,Z1858⟩,⟨(R u49 Z2579 49),(R (R Z7317 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z363,(R Z4144 u78 78),Z363,Z363⟩,⟨Z1201,(R Z5096 u78 78),Z1201,Z1201⟩,⟨Z2022,(R (R Z6250 u16 16) u80 80),Z2022,Z2022⟩,⟨(R u56 Z2852 56),Z7571,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4496,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1360,Z5250,Z1360,Z1360⟩,⟨Z2201,(R (R Z6767 u16 16) u80 80),Z2201,Z2201⟩,(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,Z4838,Z971,Z971⟩,⟨(R u127 Z1617 127),Z5599,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨Z2435,(R (R Z7060 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z261,Z3974,Z261,Z261⟩,⟨(R u30 Z1106 30),Z4991,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1890,Z5974,Z1890,Z1890⟩,⟨(R u56 Z2647 56),(R (R Z7349 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z392,Z4208,Z392,Z392⟩,⟨Z1244,(R Z5133 u78 78),Z1244,Z1244⟩,⟨Z2053,Z6358,Z2053,Z2053⟩,⟨(R u113 Z2937 113),Z7661,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z606,Z4558,Z606,Z606⟩,⟨(R u28 Z1418 28),Z5315,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u107 Z2229 107),Z6806,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u28 Z997 28),Z4869,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1755,Z5655,Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R (R Z7177 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4028,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1134,Z5016,Z1134,Z1134⟩,⟨Z1959,Z6074,Z1959,Z1959⟩,⟨(R u113 Z2718 113),(R (R Z7389 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4268,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1293,(R Z5166 u78 78),Z1293,Z1293⟩,⟨(R u56 Z2069 56),Z6518,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u60 (R u43 Z3002 43) 60),Z7806,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u109 Z664 109),Z4734,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1468 30),Z5364,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2249 43),Z6904,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4769,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 (R u30 Z1528 30) 62),Z5438,(R u62 (R u30 Z1528 30) 62),(R u62 (R u30 Z1528 30) 62)⟩,⟨(R u109 Z2315 109),Z6944,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z182,Z3764,Z182,Z182⟩,⟨Z1028,Z4926,Z1028,Z1028⟩,⟨(R u107 Z1819 107),Z5717,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z347 u87 87),Z4088,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1160 23),(R Z5079 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1989,Z6190,Z1989,Z1989⟩,⟨Z2787,Z7474,Z2787,Z2787⟩⟩,⟨⟨Z501,Z4452,Z501,Z501⟩,⟨(R u30 Z1324 30),Z5217,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6715 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3585,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z924,Z4800,Z924,Z924⟩,⟨Z1584,Z5468,Z1584,Z1584⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6990,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u65 Z225 65),Z3860,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1091 u87 87),Z4956,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1863,Z5789,Z1863,Z1863⟩,⟨(R u113 Z2604 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z372,(R Z4150 u78 78),Z372,Z372⟩,⟨(R u23 Z1207 23),(R Z5117 u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2035,(R (R Z6274 u16 16) u80 80),Z2035,Z2035⟩,⟨(R (R u56 Z2861 56) u64 64),Z7575,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4519,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u28 Z1365 28),Z5258,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2205,(R (R Z6774 u16 16) u80 80),Z2205,Z2205⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3656,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z984 u87 87),Z4844,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u30 Z1627 30),Z5603,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7064 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z268,Z3988,Z268,Z268⟩,⟨Z1111,Z4996,Z1111,Z1111⟩,⟨(R u109 Z1918 109),Z6006,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7372 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4212,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5141 u78 78),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u56 Z2057 56),Z6386,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7668,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R Z615 u92 92),Z4568,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u60 (R u28 Z1422 28) 60),Z5340,(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R u107 Z2234 107),Z6813,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3378⟩⟩,⟨⟨⟨Z146,Z3712,Z146,Z146⟩,⟨Z1001,(R Z4904 u78 78),Z1001,Z1001⟩,⟨Z1770,Z5663,Z1770,Z1770⟩,⟨(R u113 Z2513 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4058,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1143 u94 94),(R Z5057 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1966,Z6094,Z1966,Z1966⟩,⟨(R u113 Z2726 113),(R (R Z7395 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z463,Z4280,Z463,Z463⟩,⟨Z1305,Z5193,Z1305,Z1305⟩,⟨Z2080,Z6614,Z2080,Z2080⟩,⟨(R u107 Z3041 107),Z7833,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u30 Z688 30),Z4739,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1505,Z5368,Z1505,Z1505⟩,⟨(R u107 Z2269 107),(R (R Z6919 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4774,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u62 (R u30 Z1534 30) 62),Z5448,(R u62 (R u30 Z1534 30) 62),(R u62 (R u30 Z1534 30) 62)⟩,⟨(R u109 Z2323 109),Z6964,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z186,Z3774,Z186,Z186⟩,⟨(R Z1037 u92 92),Z4939,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1837,Z5725,Z1837,Z1837⟩,⟨(R u113 Z2552 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4124 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1164 23),(R Z5083 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1993,Z6214,Z1993,Z1993⟩,⟨(R u127 Z2830 127),Z7480,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R Z508 u78 78),Z4476,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1342,Z5238,Z1342,Z1342⟩,⟨Z2170,(R (R Z6732 u16 16) u80 80),Z2170,Z2170⟩,(R u62 (R u30 Z3178 30) 62)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z930,Z4804,Z930,Z930⟩,⟨Z1601,Z5587,Z1601,Z1601⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7023,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1097 30),Z4979,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1882,Z5818,Z1882,Z1882⟩,⟨(R u113 Z2616 113),(R (R Z7329 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4160 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z5121 u78 78),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨(R Z2044 u111 111),Z6294,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7612,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4529,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1407 u92 92),Z5263,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2216 43),Z6779,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3674,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z989,Z4852,Z989,Z989⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5611,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2483 u80 80) u111 111),Z7078,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z276,Z4001,Z276,Z276⟩,⟨(R u30 Z1115 30),Z5004,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u109 Z1931 109),Z6022,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7377 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z405 u80 80),Z4228,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1276,(R Z5149 u78 78),Z1276,Z1276⟩,⟨(R u56 Z2061 56),Z6466,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2992,Z7675,Z2992,Z2992⟩⟩,⟨⟨(R u45 Z622 45),Z4626,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u60 (R u28 Z1429 28) 60),Z5347,(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R (R u107 Z2241 107) u111 111),Z6823,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3394⟩⟩,⟨⟨⟨Z161,Z3718,Z161,Z161⟩,⟨Z1005,(R Z4909 u78 78),Z1005,Z1005⟩,⟨Z1774,Z5667,Z1774,Z1774⟩,⟨(R u113 Z2517 113),Z7234,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z309,Z4070,Z309,Z309⟩,⟨(R Z1147 u94 94),(R Z5062 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1972,Z6114,Z1972,Z1972⟩,⟨(R u62 (R u56 Z2745 56) 62),Z7411,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z472,Z4330,Z472,Z472⟩,⟨(R u28 Z1309 28),Z5198,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2088,Z6638,Z2088,Z2088⟩,⟨(R u60 (R u28 Z3056 28) 60),Z7838,(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4745,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1510,Z5376,Z1510,Z1510⟩,⟨(R u107 Z2275 107),(R (R Z6926 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3540,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z904,Z4787,Z904,Z904⟩,⟨(R u62 (R u30 Z1539 30) 62),Z5456,(R u62 (R u30 Z1539 30) 62),(R u62 (R u30 Z1539 30) 62)⟩,⟨(R u109 Z2327 109),Z6969,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z190,Z3828,Z190,Z190⟩,⟨(R Z1041 u92 92),Z4943,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1849,Z5753,Z1849,Z1849⟩,⟨(R u113 Z2556 113),(R (R Z7312 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z356,(R Z4132 u78 78),Z356,Z356⟩,⟨(R u23 Z1168 23),(R Z5092 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2017,(R (R Z6234 u16 16) u80 80),Z2017,Z2017⟩,⟨(R u56 Z2844 56),Z7508,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u43 Z519 43),Z4488,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5242,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2177,Z6760,Z2177,Z2177⟩,(R u128 (R u127 Z3241 127) 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z934,Z4828,Z934,Z934⟩,⟨(R u127 Z1608 127),Z5591,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z7053 u16 16) u80 80),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z244,Z3875,Z244,Z244⟩,⟨Z1101,Z4983,Z1101,Z1101⟩,⟨Z1886,Z5957,Z1886,Z1886⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7339 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z385,(R Z4172 u78 78),Z385,Z385⟩,⟨(R u56 Z1221 56),(R Z5129 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2049,Z6330,Z2049,Z2049⟩,⟨(R u113 Z2921 113),Z7620,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u28 Z573 28),Z4536,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R Z1411 u92 92),Z5271,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2224 43),Z6788,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3682,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,Z4860,Z993,Z993⟩,⟨Z1731,Z5633,Z1731,Z1731⟩,⟨(R u49 Z2505 49),Z7161,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z286,Z4008,Z286,Z286⟩,⟨Z1127,Z5012,Z1127,Z1127⟩,⟨Z1949,Z6042,Z1949,Z1949⟩,⟨(R u113 Z2708 113),(R (R Z7384 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4261,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1284,(R Z5158 u78 78),Z1284,Z1284⟩,⟨(R u56 Z2065 56),Z6486,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R Z2996 u124 124),Z7682,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u109 Z657 109),Z4656,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u60 (R u28 Z1433 28) 60),Z5355,(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6874,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3403⟩⟩,⟨⟨⟨Z173,Z3737,Z173,Z173⟩,⟨(R u28 Z1009 28),(R Z4913 u78 78),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1780,Z5687,Z1780,Z1780⟩,⟨Z2522,Z7281,Z2522,Z2522⟩⟩,⟨⟨(R u23 Z320 23),Z4075,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1152 23),(R Z5066 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1981,Z6150,Z1981,Z1981⟩,⟨(R u62 Z2754 62),Z7420,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z480,Z4425,Z480,Z480⟩,⟨(R u30 Z1313 30),Z5202,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R Z2098 u120 120),Z6658,(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z3105⟩,⟨⟨Z761,(R Z4755 u78 78),Z761,Z761⟩,⟨(R Z1516 u94 94),Z5398,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2300 45),(R (R Z6930 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3467⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33598 ok33598)
