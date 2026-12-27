import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s30709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878304191582781456) (lf 57349) (lf 57349)) (node (lf 1044928033423917192) (lf 131954281480304) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912858300615) (lf 109964048302152) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856700463) (lf 97866467393556) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 110511187370117) (lf 1080958479508570156) (lf 110511187370117) (lf 110511187370117)) (node (lf 34637770743847) (lf 954849988058906654) (lf 34637770743847) (lf 34637770743847)) (node (lf 134704738771093) (lf 1826876) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056519836713138) (lf 15570108476) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398543) (lf 1080987068958376032) (lf 44533509398543) (lf 44533509398543)) (node (lf 33539064487979) (lf 1144046258022760560) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056395) (lf 7674611221371986198536) (lf 2056395) (lf 2056395)) (node (lf 3227913) (lf 1153018272770555942) (lf 3227913) (lf 3227913))) (node (node (lf 10671579275) (lf 8855446040869469945872) (lf 10671579275) (lf 10671579275)) (node (lf 8412670170696942895236) (lf 927851479636181038) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 8560081960708442816524) (lf 16443547813) (lf 16443547813)) (node (lf 3424597) (lf 1153052358302613552) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7158066364012550996100) (lf 109964250251336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 1008922874964869204) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750412365) (lf 1080980471687282772) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 96768029491236) (lf 1974385) (lf 1974385))) (node (node (lf 10403029131) (lf 13087719500) (lf 10403029131) (lf 10403029131)) (node (lf 1369155862660497424) (lf 1080958479844114476) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1777875) (lf 134154580017202) (lf 1777875) (lf 1777875)) (node (lf 206716105719896) (lf 130855843250256) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 114908697043081) (lf 7822131135164449013776) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094124077) (lf 7379535393577343860780) (lf 4094124077) (lf 4094124077)) (node (lf 1040479) (lf 140746615652360) (lf 1040479) (lf 1040479)) (node (lf 3195173) (lf 855777391849996330) (lf 3195173) (lf 3195173))) (node (node (lf 10551960982613777399822) (lf 102265856917562) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 99135164195684672269221896) (lf 1144016572148334650) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7584161865) (lf 8781587004781436207116) (lf 7584161865) (lf 7584161865)) (node (lf 3228003) (lf 140750642249788) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13221666949) (lf 107214598815774) (lf 13221666949) (lf 13221666949)) (node (lf 59927477755949) (lf 819749700784979998) (lf 59927477755949) (lf 59927477755949)) (node (lf 53331750363153) (lf 1008922871206674508) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363565) (lf 130853024677926) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 95117487743115) (lf 109964049014856) (lf 95117487743115) (lf 95117487743115)) (node (lf 102816619585683) (lf 131953610522736) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510288981) (lf 6493884492663606050824) (lf 6510288981) (lf 6510288981)) (node (lf 2089087) (lf 7674611236765148987428) (lf 2089087) (lf 2089087))) (node (node (lf 14295408787) (lf 105562780319760) (lf 14295408787) (lf 14295408787)) (node (lf 105015911309471) (lf 927836086473424940) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214564909264) (lf 90169349013516) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3359023) (lf 8707908131370195288106) (lf 3359023) (lf 3359023))) (node (node (lf 1351717) (lf 1144008873553674284) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769540) (lf 131953610063948) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 127552879132686) (lf 7315742763) (lf 7315742763)) (node (lf 3441009) (lf 7674728344649111994430) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1122313) (lf 131954482937968) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 1080963976731164702) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080978823360086160) (lf 1004392886252634124) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419314353) (lf 107763951239216) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 113809185431687) (lf 1080973874818842696) (lf 113809185431687) (lf 113809185431687)) (node (lf 303125) (lf 927851485676027976) (lf 303125) (lf 303125)) (node (lf 680011) (lf 127552476479496) (lf 680011) (lf 680011)) (node (lf 9445881518900173848766) (lf 1071946878650122276) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 6715326495144419672198) (lf 1144019868133081104) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 565315) (lf 116560447045678) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 738667308729532428) (lf 1990819) (lf 1990819)) (node (lf 3408201) (lf 1153025970023153712) (lf 3408201) (lf 3408201))) (node (node (lf 819747502366670982) (lf 116560447602772) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535388872717) (lf 1144019870951653434) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 1044913185855340558) (lf 62129722466349) (lf 62129722466349)) (node (lf 3473789) (lf 8781713142954398154832) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1138821) (lf 107212048007184) (lf 1138821) (lf 1138821)) (node (lf 32438747504683) (lf 954873082366558280) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912858267791) (lf 1080973874617516104) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735787) (lf 17181081620) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 110512261243017) (lf 12215148590) (lf 110512261243017) (lf 110512261243017)) (node (lf 61027123585067) (lf 8855392005370522796062) (lf 61027123585067) (lf 61027123585067)) (node (lf 8117540287063797563540) (lf 15839518828) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134706416615636) (lf 2097212) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 44533509398537) (lf 83572547764240) (lf 44533509398537) (lf 44533509398537)) (node (lf 94905178124558541550600218) (lf 94563100639276) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 792708305234821128) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 1071947978161750054) (lf 3244301) (lf 3244301))) (node (node (lf 10403094669) (lf 100066162573342) (lf 10403094669) (lf 10403094669)) (node (lf 13893181639) (lf 131948912148526) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 855760899175579660) (lf 7449944167) (lf 7449944167)) (node (lf 3473751) (lf 134152364458034) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4630585349) (lf 116558433779747) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 1144037460855996512) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434569) (lf 1144046259633373296) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 107763145932836) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13624270987) (lf 139651064447102) (lf 13624270987) (lf 13624270987)) (node (lf 106114751766673) (lf 12886278190) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777815) (lf 17181696060) (lf 1777815) (lf 1777815)) (node (lf 8523833403) (lf 130857453863016) (lf 8523833403) (lf 8523833403))) (node (node (lf 936828446616682632) (lf 837761899331797008) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1564735) (lf 8855274919476792344620) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 8707745983091911983112) (lf 2089183) (lf 2089183)) (node (lf 3162407) (lf 1062942977796046890) (lf 3162407) (lf 3162407))) (node (node (lf 999886538786652302) (lf 123156577845344) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128106595147973) (lf 116561118937172) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388489) (lf 1153051256375050252) (lf 132506789388489) (lf 132506789388489)) (node (lf 3228009) (lf 134154377887804) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2617368583) (lf 900827138461597726) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 774706002426953758) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085573321) (lf 1144037459110920268) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192074449) (lf 11408998442) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11611021453) (lf 113262583898190) (lf 11611021453) (lf 11611021453)) (node (lf 1089973376620322978) (lf 954865386858905658) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 794713) (lf 1152998479547695112) (lf 794713) (lf 794713)) (node (lf 14093884494345342271550) (lf 1153014974101405732) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14295408773) (lf 954863186225037328) (lf 14295408773) (lf 14295408773)) (node (lf 864796144299327646) (lf 1144008871808434220) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925349) (lf 97865930522636) (lf 1925349) (lf 1925349)) (node (lf 3359035) (lf 1099009162371514410) (lf 3359035) (lf 3359035))) (node (node (lf 774711505958748292) (lf 109961363914798) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8560262142083443769480) (lf 1008922876978135124) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 17181032462) (lf 15906726091) (lf 15906726091)) (node (lf 3359091) (lf 1099008064202047550) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1188989885118226438) (lf 107214598930476) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1062946280693907620) (lf 8264979101420431556638) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 696403) (lf 1062965519932293132) (lf 696403) (lf 696403)) (node (lf 9445818464107210014896) (lf 130853695766576) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 711647915559436422) (lf 116561319460940) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 135802505322675) (lf 1144024267790205000) (lf 135802505322675) (lf 135802505322675)) (node (lf 104576584825608356753915930) (lf 17180983304) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358772929) (lf 7674728330355460833316) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 972861642219094152) (lf 8265042144118633463824) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1613893) (lf 927843783054671918) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1153011673955860492) (lf 7047258149) (lf 7047258149)) (node (lf 3375437) (lf 1153029268558086192) (lf 3375437) (lf 3375437))) (node (node (lf 97318121824421) (lf 105565599760442) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344237589254090412032012) (lf 9371846811632964010042) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873069) (lf 140747018305550) (lf 132507057873069) (lf 132507057873069)) (node (lf 3383707) (lf 140753864622160) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 1144021517400522768) (lf 1138823) (lf 1138823)) (node (lf 90068884532266470469812234) (lf 113259898847308) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532684431) (lf 123158187999308) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735759) (lf 1098976175545794580) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7379454317793297612932) (lf 13087801390) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 91277957880799342247591950) (lf 9372026940224896368670) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 974937) (lf 2097363) (lf 974937) (lf 974937)) (node (lf 1040503) (lf 17181425726) (lf 1040503) (lf 1040503))) (node (node (lf 10035389090457605750792) (lf 900803498022076432) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 138001528610987) (lf 900819992575541292) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241820749) (lf 8707655911099364409352) (lf 6241820749) (lf 6241820749)) (node (lf 3457297) (lf 792726996932493354) (lf 3457297) (lf 3457297))) (node (node (lf 14765211796) (lf 86871619764254) (lf 14765211796) (lf 14765211796)) (node (lf 13893165191) (lf 1144030862041055278) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 1062926485121630220) (lf 16577798375) (lf 16577798375)) (node (lf 3375457) (lf 882809985133166652) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9463472261) (lf 123155503644739) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964965) (lf 100066833711134) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434513) (lf 1080973869248512072) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695729) (lf 130852890460196) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1155085) (lf 900827140340645946) (lf 1155085) (lf 1155085)) (node (lf 132504104607913) (lf 123156577386542) (lf 132504104607913) (lf 132504104607913)) (node (lf 1827015) (lf 134154580164676) (lf 1827015) (lf 1827015)) (node (lf 16846315707) (lf 16376496236) (lf 16846315707) (lf 16846315707))) (node (node (lf 936845489248239752) (lf 954855489643642896) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 69823216607263) (lf 927847087897952300) (lf 69823216607263) (lf 69823216607263)) (node (lf 12986944728738600517712) (lf 1153049057083326472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162411) (lf 8707718980185845383210) (lf 3162411) (lf 3162411))) (node (node (lf 8191210140077751713934) (lf 100067102097452) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 119311039013061) (lf 927851486615552072) (lf 119311039013061) (lf 119311039013061)) (node (lf 1080992019110461640) (lf 91268994875406) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3244397) (lf 134155988697148) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11208302727) (lf 1080971123556745246) (lf 11208302727) (lf 11208302727)) (node (lf 90673421238059478307602444) (lf 8855211861385427648542) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 123709085573265) (lf 8855446074954330406990) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507191877809) (lf 127554758180906) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 25840603766799) (lf 123158188548192) (lf 25840603766799) (lf 25840603766799)) (node (lf 499763) (lf 109964049055816) (lf 499763) (lf 499763)) (node (lf 14564368537) (lf 90169080578056) (lf 14564368537) (lf 14564368537)) (node (lf 141304358953199) (lf 8707655926492527198244) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10671562903) (lf 864793392700669968) (lf 10671562903) (lf 10671562903)) (node (lf 1144019321196298398) (lf 8855392013067104190508) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1925351) (lf 114358605185036) (lf 1925351) (lf 1925351)) (node (lf 3244351) (lf 882802288551755824) (lf 3244351) (lf 3244351))) (node (node (lf 1026915284114751620) (lf 123155503644718) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7181279307) (lf 1144037462869262432) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 1153011674090078222) (lf 16040943787) (lf 16040943787)) (node (lf 3449251) (lf 1098992671441682500) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110510650499207) (lf 900814494413422636) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941189349415) (lf 927847086958428190) (lf 26941189349415) (lf 26941189349415)) (node (lf 1990867) (lf 950373880114577422) (lf 1990867) (lf 1990867)) (node (lf 9445818463007429755056) (lf 104465550524466) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 927828394321764486) (lf 954876381639639118) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 855784546461073558) (lf 139649252048972) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056413) (lf 7231862342004387381256) (lf 2056413) (lf 2056413)) (node (lf 141304291655872) (lf 1098992669294198820) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 118757524668552) (lf 954842291477512208) (lf 118757524668552) (lf 118757524668552)) (node (lf 97926681115941660810297348) (lf 109964048269358) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 765688906493804556) (lf 15906709733) (lf 15906709733)) (node (lf 3359055) (lf 1153035865627951152) (lf 3359055) (lf 3359055))) (node (node (lf 128104984289447) (lf 1008908581313708090) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695823) (lf 1080966172667117626) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152620) (lf 8707800029585975410702) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3506559) (lf 1153052362060709992) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335435) (lf 13087473710) (lf 1335435) (lf 1335435)) (node (lf 837764100167843978) (lf 139648178307148) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8781650092566125265038) (lf 1008919579114340430) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080995317913796814) (lf 1099008061383475220) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1006739467) (lf 123158389325870) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688721) (lf 105564660367404) (lf 62125695688721) (lf 62125695688721)) (node (lf 974919) (lf 134154579902500) (lf 974919) (lf 974919)) (node (lf 17114783927) (lf 16376168516) (lf 17114783927) (lf 17114783927))) (node (node (lf 97316511015049) (lf 1080947483117223952) (lf 97316511015049) (lf 97316511015049)) (node (lf 1126004372998078634) (lf 1008906383632629804) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843421) (lf 936823494652952584) (lf 1843421) (lf 1843421)) (node (lf 3473695) (lf 8707655929791062081578) (lf 3473695) (lf 3473695))) (node (node (lf 1302559) (lf 1080950782188978206) (lf 1302559) (lf 1302559)) (node (lf 44535120437257) (lf 102266795819066) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 1153025967607234572) (lf 16577781927) (lf 16577781927)) (node (lf 3490145) (lf 936856480001851452) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000375941) (lf 139651064201342) (lf 10000375941) (lf 10000375941)) (node (lf 33538393350181) (lf 1008898686111711262) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192781) (lf 8855446071655795523656) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 96768163708966) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9887797121270329483274) (lf 954870335869190202) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1080969475564863656) (lf 12886393000) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1630359) (lf 134156258009196) (lf 1630359) (lf 1630359)) (node (lf 208915397443644) (lf 2097396) (lf 208915397443644) (lf 208915397443644))) (node (node (lf 12013723795) (lf 774698305845559312) (lf 12013723795) (lf 12013723795)) (node (lf 140200686117051) (lf 1144019870012129324) (lf 140200686117051) (lf 140200686117051)) (node (lf 9445746397716005191888) (lf 6051171644292049518604) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3309867) (lf 1153029268155433002) (lf 3309867) (lf 3309867))) (node (node (lf 1351843) (lf 94568201158700) (lf 1351843) (lf 1351843)) (node (lf 119310502109321) (lf 1144024268729729096) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992019110232232) (lf 9529950222) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3285391) (lf 140753326932028) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 13087801512) (lf 13355835527) (lf 13355835527)) (node (lf 95119232770189) (lf 1008893184392413214) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178546321) (lf 9127485448) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347153) (lf 17181261866) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 81605370723237347941498886) (lf 139651064529022) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4094058517) (lf 123158188589152) (lf 4094058517) (lf 4094058517)) (node (lf 1008925627771322520) (lf 97865662087176) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 140204310388927) (lf 1098976176619536420) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12282159251) (lf 927847086018904080) (lf 12282159251) (lf 12282159251)) (node (lf 17181450430) (lf 102266795671598) (lf 17181450430) (lf 17181450430)) (node (lf 1990891) (lf 16375709708) (lf 1990891) (lf 1990891)) (node (lf 3195205) (lf 134152230240304) (lf 3195205) (lf 3195205))) (node (node (lf 10847144907794593103878) (lf 12886392984) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053955576127045770) (lf 927847088837476410) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 792711603769704462) (lf 1941613) (lf 1941613)) (node (lf 3375485) (lf 8707908152260916215888) (lf 3375485) (lf 3375485)))) (node (node (node (lf 84122371432581) (lf 927848737165393964) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941189316623) (lf 1144019869072605214) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762089264516544363790356) (lf 14161313828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846332147) (lf 17181327410) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175854093) (lf 1144027568137027662) (lf 26939175854093) (lf 26939175854093)) (node (lf 1107989974220062870) (lf 1008922876038611028) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826971) (lf 747672308961034248) (lf 1826971) (lf 1826971)) (node (lf 3350935) (lf 1099008062457217060) (lf 3350935) (lf 3350935))) (node (node (lf 1269907) (lf 8265069165716397735952) (lf 1269907) (lf 1269907)) (node (lf 125907571875973) (lf 123158187999278) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443613413) (lf 1153014972490792972) (lf 16443613413) (lf 16443613413)) (node (lf 3490127) (lf 8781713125362212110384) (lf 3490127) (lf 3490127))) (node (node (lf 128104984289417) (lf 12886147148) (lf 128104984289417) (lf 128104984289417)) (node (lf 100948774286038799349235726) (lf 9371900854828492554298) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 1153051256509267982) (lf 1957999) (lf 1957999)) (node (lf 92369916657680) (lf 140753864867950) (lf 92369916657680) (lf 92369916657680)))))) (node (node (node (node (node (lf 90117) (lf 105564056190992) (lf 90117) (lf 90117)) (node (lf 1044931881915957384) (lf 139650862874750) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 131405666967755) (lf 927851487286640712) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438094895) (lf 9932603412) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 92919001391241) (lf 1080971124496269356) (lf 92919001391241) (lf 92919001391241)) (node (lf 25841409253391) (lf 1080950779504328734) (lf 25841409253391) (lf 25841409253391)) (node (lf 134705007206549) (lf 14161576004) (lf 134705007206549) (lf 134705007206549)) (node (lf 134706416615636) (lf 15838576700) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 26939175837705) (lf 1144046259834699888) (lf 26939175837705) (lf 26939175837705)) (node (lf 34638576115755) (lf 100067101229100) (lf 34638576115755) (lf 34638576115755)) (node (lf 1663131) (lf 8560054936911655288840) (lf 1663131) (lf 1663131)) (node (lf 3293449) (lf 882796790993616934) (lf 3293449) (lf 3293449))) (node (node (lf 12550660251) (lf 92369581178910) (lf 12550660251) (lf 12550660251)) (node (lf 1026937276495052932) (lf 1080973869248479278) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 8707655913298387664908) (lf 15369543845) (lf 15369543845)) (node (lf 3473749) (lf 140753864359984) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1089541) (lf 10939990092) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 1080980469002928212) (lf 1417261) (lf 1417261)) (node (lf 62127843434573) (lf 1144030866470584404) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946281) (lf 97867541135396) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476770955) (lf 123158390030432) (lf 11476770955) (lf 11476770955)) (node (lf 106114751766697) (lf 1144008874627416108) (lf 106114751766697) (lf 106114751766697)) (node (lf 1827033) (lf 129757338239036) (lf 1827033) (lf 1827033)) (node (lf 2056315) (lf 16376266832) (lf 2056315) (lf 2056315))) (node (node (lf 114910844559501) (lf 8855148803294062952464) (lf 114910844559501) (lf 114910844559501)) (node (lf 499771) (lf 837764093791649836) (lf 499771) (lf 499771)) (node (lf 778271) (lf 7231979435594699227144) (lf 778271) (lf 778271)) (node (lf 3227941) (lf 882798990016872490) (lf 3227941) (lf 3227941))) (node (node (lf 10551960982613777367054) (lf 12886278296) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99135754527527676485877768) (lf 109964049170504) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282160193960349040712) (lf 8707908114877520871436) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309923) (lf 1044949469739221052) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13221798021) (lf 878304192522305566) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 6862963501421172195358) (lf 59926672416781) (lf 59926672416781)) (node (lf 62127843385361) (lf 1080980466318344268) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192107217) (lf 17181229094) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11610988683) (lf 109964250579016) (lf 11610988683) (lf 11610988683)) (node (lf 133603213631667) (lf 139650191917182) (lf 133603213631667) (lf 133603213631667)) (node (lf 5973385289) (lf 630578718649188360) (lf 5973385289) (lf 5973385289)) (node (lf 14093884496544902529118) (lf 8560054952304818077732) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10268876933) (lf 837769595913191440) (lf 10268876933) (lf 10268876933)) (node (lf 140200551866551) (lf 954857684640301100) (lf 140200551866551) (lf 140200551866551)) (node (lf 876647) (lf 91268860657676) (lf 876647) (lf 876647)) (node (lf 3178801) (lf 8781713122063677227050) (lf 3178801) (lf 3178801))) (node (node (lf 10773348923200854310916) (lf 12215058478) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7969930299079227113608) (lf 139650191573068) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 129751902421006) (lf 7449960491) (lf 7449960491)) (node (lf 3457393) (lf 8560172060188781084734) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9740205138888510980100) (lf 94568939110444) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 1144014371514466334) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898670224) (lf 122604942229516) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132506789224625) (lf 114361021104176) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 113810124972175) (lf 1144024269602144328) (lf 113810124972175) (lf 113810124972175)) (node (lf 4093943829) (lf 954873083440300104) (lf 4093943829) (lf 4093943829)) (node (lf 1007691) (lf 129751499767816) (lf 1007691) (lf 1007691)) (node (lf 9408965512754617893054) (lf 134151424933924) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 84122774184073) (lf 900799095412162576) (lf 84122774184073) (lf 84122774184073)) (node (lf 1614019) (lf 123157516910638) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 7674584201973245181964) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424585) (lf 7674728336952530599984) (lf 3424585) (lf 3424585))) (node (node (lf 1035927981128999074) (lf 123157517369440) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 59928820162573) (lf 900822185156345914) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693645) (lf 1062927584633257998) (lf 7315693645) (lf 7315693645)) (node (lf 3506557) (lf 1099008065410007120) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204357) (lf 927848735286345744) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 1008916277895102536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131405666967695) (lf 1144024269400817736) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192090831) (lf 6493992585651732906004) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 6198790635083801870468) (lf 13087719470) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61026049810447) (lf 9371900839435329765406) (lf 61026049810447) (lf 61026049810447)) (node (lf 9003002018649834406036) (lf 15973638254) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134706416615636) (lf 114361960628286) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10035389073414974177288) (lf 100065759854608) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105015911276715) (lf 954857684640055340) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321749) (lf 7231916385199915925512) (lf 6510321749) (lf 6510321749)) (node (lf 3293453) (lf 140748628918310) (lf 3293453) (lf 3293453))) (node (node (lf 14832279693) (lf 837756402310529054) (lf 14832279693) (lf 14832279693)) (node (lf 15503794375) (lf 139646433067054) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 882782497342455820) (lf 7047274535) (lf 7047274535)) (node (lf 3359067) (lf 8707718984583891894322) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483134469) (lf 116558433779779) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416811) (lf 1144046256949018736) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523123217) (lf 927851479636213832) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856913457) (lf 114360215797796) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11476885643) (lf 105565599850554) (lf 11476885643) (lf 11476885643)) (node (lf 132504104607917) (lf 109962437656622) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728711) (lf 140750239719486) (lf 1728711) (lf 1728711)) (node (lf 17114816755) (lf 16376463464) (lf 17114816755) (lf 17114816755))) (node (node (lf 7674638247921714299016) (lf 105564391735312) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 34638576082975) (lf 9371783753541599313964) (lf 34638576082975) (lf 34638576082975)) (node (lf 1826975) (lf 8707800026287440527368) (lf 1826975) (lf 1826975)) (node (lf 3211559) (lf 1071950177185005610) (lf 3211559) (lf 3211559))) (node (node (lf 999903581552459926) (lf 131952670867568) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 110514274869385) (lf 123158188703840) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388457) (lf 1153052355886694412) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309929) (lf 140751447654460) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2617434119) (lf 107212987531294) (lf 2617434119) (lf 2617434119)) (node (lf 59927477723149) (lf 7600833264370896437278) (lf 59927477723149) (lf 59927477723149)) (node (lf 132505178595529) (lf 1144046255204073548) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074417) (lf 104465013653546) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11610988677) (lf 113262785462350) (lf 11610988677) (lf 11610988677)) (node (lf 1089971177395601554) (lf 1008908582387449914) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729161) (lf 78074452492296) (lf 729161) (lf 729161)) (node (lf 115457101795695841518534718) (lf 792723698397610020) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 954846693886673028) (lf 1008906381753581584) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1144019871287689398) (lf 8855364991469339918380) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1990885) (lf 9395732492) (lf 1990885) (lf 1990885)) (node (lf 3391803) (lf 140753864310826) (lf 3391803) (lf 3391803))) (node (node (lf 1026915284316102818) (lf 10201169966) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8560262142083443753096) (lf 1080980471016194132) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 738668408241160206) (lf 15906726059) (lf 15906726059)) (node (lf 3252619) (lf 1099009163713691710) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188989885118226436) (lf 878304193461829676) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1062946280693907596) (lf 9371783745845017919518) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 942163) (lf 1062972117002059788) (lf 942163) (lf 942163)) (node (lf 8892402629997261095088) (lf 16376004656) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7600770206283894702214) (lf 123158389325900) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 135801968418983) (lf 113260972589132) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827037) (lf 6272631650169745866760) (lf 1827037) (lf 1827037)) (node (lf 141303419248833) (lf 8560172045895129923620) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 118757524684948) (lf 8855337954478412857360) (lf 118757524684948) (lf 118757524684948)) (node (lf 46734412161093) (lf 954865381221548078) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 747674507984289804) (lf 7315693637) (lf 7315693637)) (node (lf 3391821) (lf 8560226095687728234544) (lf 3391821) (lf 3391821))) (node (node (lf 92919941079177) (lf 900822190256619578) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827885064449117683724) (lf 927843783054819386) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057823917) (lf 1153025967741452302) (lf 132507057823917) (lf 132507057823917)) (node (lf 3408255) (lf 8781713156148537688168) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204359) (lf 107212988153886) (lf 1204359) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 116558433779788) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8781650092566125297862) (lf 131954281152588) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452495) (lf 134150351192084) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7379454317793767399558) (lf 109964249595950) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1450033) (lf 94569274654764) (lf 1450033) (lf 1450033)) (node (lf 729111) (lf 2097375) (lf 729111) (lf 729111)) (node (lf 17114783987) (lf 114362363281476) (lf 17114783987) (lf 17114783987))) (node (node (lf 79724190736521) (lf 83572548010000) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816351084699) (lf 100067101474860) (lf 102816351084699) (lf 102816351084699)) (node (lf 761941) (lf 1153018270757289992) (lf 761941) (lf 761941)) (node (lf 3522833) (lf 7010555475006696325162) (lf 3522833) (lf 3522833))) (node (node (lf 14765211788) (lf 927828394858102814) (lf 14765211788) (lf 14765211788)) (node (lf 8486430125394151096454) (lf 1080987063388209198) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 1071933684510588940) (lf 15638257863) (lf 15638257863)) (node (lf 3408225) (lf 1062953972912341052) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000343173) (lf 123158389784672) (lf 10000343173) (lf 10000343173)) (node (lf 33538124898317) (lf 837761900271321118) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750395977) (lf 8855365006862502707272) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722499121) (lf 16375906340) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 42334217707533) (lf 102265520750650) (lf 42334217707533) (lf 42334217707533)) (node (lf 132503030800529) (lf 131952670539822) (lf 132503030800529) (lf 132503030800529)) (node (lf 2023647) (lf 140751649931332) (lf 2023647) (lf 2023647)) (node (lf 16846250171) (lf 17181802604) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659219) (lf 1008898685172187152) (lf 10134659219) (lf 10134659219)) (node (lf 1432213954964701230) (lf 954868685662224428) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1585320401457348696) (lf 1099008060578168840) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195179) (lf 1098982774092054570) (lf 3195179) (lf 3195179))) (node (node (lf 303139) (lf 837764098891923500) (lf 303139) (lf 303139)) (node (lf 128107132035269) (lf 954873084379824200) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992019110461608) (lf 93468018163726) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3309933) (lf 140753058463804) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13355786375) (lf 1144021518340046878) (lf 13355786375) (lf 13355786375)) (node (lf 97318390292645) (lf 9371720695450234617886) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595473) (lf 8855446078252865290324) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419347177) (lf 129753781469226) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 43432789811215) (lf 123158390112352) (lf 43432789811215) (lf 43432789811215)) (node (lf 417829) (lf 12886278220) (lf 417829) (lf 417829)) (node (lf 15101272265) (lf 91268592222216) (lf 15101272265) (lf 15101272265)) (node (lf 141304358953151) (lf 1098975077107892260) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10268893319) (lf 7822257235954015617040) (lf 10268893319) (lf 10268893319)) (node (lf 141300197744817) (lf 9371900847131911159852) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990887) (lf 127552744914956) (lf 1990887) (lf 1990887)) (node (lf 3277119) (lf 936845484885508144) (lf 3277119) (lf 3277119))) (node (node (lf 1368103) (lf 131951596797998) (lf 1368103) (lf 1368103)) (node (lf 5167996939) (lf 1144046258962284656) (lf 5167996939) (lf 5167996939)) (node (lf 16846250155) (lf 747675607495917582) (lf 16846250155) (lf 16846250155)) (node (lf 3506553) (lf 8707908145663846449220) (lf 3506553) (lf 3506553)))) (node (node (node (lf 92919001325703) (lf 900827139401121836) (lf 92919001325703) (lf 92919001325703)) (node (lf 34637904994347) (lf 954868684722700318) (lf 34637904994347) (lf 34637904994347)) (node (lf 1728659) (lf 140747018493966) (lf 1728659) (lf 1728659)) (node (lf 1990771) (lf 114361155321906) (lf 1990771) (lf 1990771))) (node (node (lf 927828394254614662) (lf 954876383787122766) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1107989974220161190) (lf 1008919577503727694) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810587) (lf 8560027915313891016712) (lf 1810587) (lf 1810587)) (node (lf 1157564758318907584) (lf 8707908128071660404772) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1269787) (lf 1008885487811264528) (lf 1269787) (lf 1269787)) (node (lf 97926681115943859833552900) (lf 12885524526) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 7674611223571009454092) (lf 16443580645) (lf 16443580645)) (node (lf 3408207) (lf 8707908134668730171440) (lf 3408207) (lf 3408207))) (node (node (lf 97318121808009) (lf 1080966175351767098) (lf 97318121808009) (lf 97318121808009)) (node (lf 61028331806735) (lf 1144016568389828666) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957302050988) (lf 8781587005880947834894) (lf 131957302050988) (lf 131957302050988)) (node (lf 3539327) (lf 140753864818792) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1597579) (lf 107214867202106) (lf 1597579) (lf 1597579)) (node (lf 1053944578930204834) (lf 1008919576429985870) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8781650092016033906830) (lf 1080977173152399438) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788374734) (lf 140753864130580) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 2885787659) (lf 131954482479150) (lf 2885787659) (lf 2885787659)) (node (lf 62125695672337) (lf 900814494748966956) (lf 62125695672337) (lf 62125695672337)) (node (lf 581655) (lf 140751649669156) (lf 581655) (lf 581655)) (node (lf 16577781943) (lf 17181474884) (lf 16577781943) (lf 16577781943))) (node (node (lf 114908697059465) (lf 1143997877900525584) (lf 114908697059465) (lf 114908697059465)) (node (lf 1126004372998078618) (lf 1080963977670688812) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810645) (lf 1044909887320457224) (lf 1810645) (lf 1810645)) (node (lf 3490079) (lf 1098975077510545450) (lf 3490079) (lf 3490079))) (node (node (lf 34636696838159) (lf 1144001176972279838) (lf 34636696838159) (lf 34636696838159)) (node (lf 57729259970569) (lf 954865387798429754) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 8707745985290935238668) (lf 15503777959) (lf 15503777959)) (node (lf 3514795) (lf 1044942872669356092) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 774708756708950046) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 1080956280149770270) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395921) (lf 954876376337989708) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488242360368) (lf 11140562982) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9887797121270128132100) (lf 1008913531397734458) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1080961228892078224) (lf 109963377967176) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 2023575) (lf 140753327775852) (lf 2023575) (lf 2023575)) (node (lf 208915397312572) (lf 747687702123823140) (lf 208915397312572) (lf 208915397312572))) (node (node (lf 7748434236364146507923) (lf 7822194185559232315408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691372703) (lf 900814488574951468) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013431976714764496) (lf 639588116927201292) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326251) (lf 8560226092389193351210) (lf 3326251) (lf 3326251))) (node (node (lf 1368227) (lf 954857689203769388) (lf 1368227) (lf 1368227)) (node (lf 128106595131529) (lf 113261912113228) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992018976014504) (lf 104463134605326) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3342703) (lf 134156391399484) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11208417415) (lf 109964250382408) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 105565331374110) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353681) (lf 14161084424) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419347121) (lf 97868346441776) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 87420906365067) (lf 109964249628744) (lf 87420906365067) (lf 87420906365067)) (node (lf 3422855189) (lf 131954281611376) (lf 3422855189) (lf 3422855189)) (node (lf 761931) (lf 9127297032) (lf 761931) (lf 761931)) (node (lf 9445881521099734106334) (lf 936838887815741476) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10671546503) (lf 954868683783176208) (lf 10671546503) (lf 10671546503)) (node (lf 140750441922736) (lf 12886392878) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925315) (lf 17181016076) (lf 1925315) (lf 1925315)) (node (lf 3227973) (lf 140749300006960) (lf 3227973) (lf 3227973))) (node (node (lf 1324114368157466630) (lf 109963377836104) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 44535388921925) (lf 954868686601748538) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742797) (lf 1153018271159943182) (lf 7315742797) (lf 7315742797)) (node (lf 3391869) (lf 8781695128555888640080) (lf 3391869) (lf 3391869)))) (node (node (node (lf 92918464454789) (lf 954857689941966892) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026184060967) (lf 900806791993557022) (lf 61026184060967) (lf 61026184060967)) (node (lf 12544200349672429731860) (lf 14966620196) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16443662515) (lf 12751192124) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361898509) (lf 1008922877850550356) (lf 44531361898509) (lf 44531361898509)) (node (lf 1531963) (lf 1144030864859971668) (lf 1531963) (lf 1531963)) (node (lf 1728715) (lf 6494019600652427411464) (lf 1728715) (lf 1728715)) (node (lf 3514795) (lf 1153051257985663012) (lf 3514795) (lf 3514795))) (node (node (lf 1269899) (lf 8855364976076177129488) (lf 1269899) (lf 1269899)) (node (lf 1026937276696404162) (lf 131954281152558) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906676933) (lf 792710504258076684) (lf 15906676933) (lf 15906676933)) (node (lf 3244369) (lf 1099008063262523440) (lf 3244369) (lf 3244369))) (node (node (lf 792726454291169416) (lf 113262583808078) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100949364644900102929465358) (lf 8855446063959214129210) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574823) (lf 1099009160492466190) (lf 69826572574823) (lf 69826572574823)) (lf 774708755769425936))))) (node (node (node (node (node (lf 90119) (lf 107215269789712) (lf 90119) (lf 90119)) (node (lf 1044931881915941000) (lf 109961363947592) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912858300559) (lf 954873085050912840) (lf 114912858300559) (lf 114912858300559)) (node (lf 110621361578709332567834670) (lf 114359142055956) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 110511187435657) (lf 1144008874291871788) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026049810471) (lf 1144001175227039774) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704470204565) (lf 14161674320) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443654372) (lf 15972810812) (lf 16443654372) (lf 16443654372))) (node (node (lf 44531361882121) (lf 711652313672171536) (lf 44531361882121) (lf 44531361882121)) (node (lf 67623924949035) (lf 105564659367980) (lf 67623924949035) (lf 67623924949035)) (node (lf 2056347) (lf 8707628889501600137224) (lf 2056347) (lf 2056347)) (node (lf 3326217) (lf 936839987327369254) (lf 3326217) (lf 3326217))) (node (node (lf 12550627475) (lf 774706007527227422) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 1144024264971190318) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 1153018271025725452) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490133) (lf 1062947375842558002) (lf 3490133) (lf 3490133)))) (node (node (node (lf 872488965) (lf 13087473740) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 1144030863786229844) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523155985) (lf 1080987068757049440) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856946257) (lf 11006345252) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13624254603) (lf 131953610481776) (lf 13624254603) (lf 13624254603)) (node (lf 97318390276241) (lf 12215189550) (lf 97318390276241) (lf 97318390276241)) (node (lf 1777863) (lf 16376291388) (lf 1777863) (lf 1777863)) (node (lf 1040507) (lf 17181573200) (lf 1040507) (lf 1040507))) (node (node (lf 114910844559497) (lf 9371657637358869921808) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094124077) (lf 7822257251347178405932) (lf 4094124077) (lf 4094124077)) (node (lf 1843423) (lf 8560145008904202862600) (lf 1843423) (lf 1843423)) (node (lf 3309861) (lf 936842186350624810) (lf 3309861) (lf 3309861))) (node (node (lf 86441664369572064459407374) (lf 11275534412) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99135754527527676485861384) (lf 12886392908) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404873) (lf 1153049057351761932) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178857) (lf 1062963868517138492) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1006706695) (lf 105564056305694) (lf 1006706695) (lf 1006706695)) (node (lf 33538124849165) (lf 864785697058684958) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192721) (lf 1144030862041055308) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107185) (lf 96768432144426) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9731940485) (lf 12886237260) (lf 9731940485) (lf 9731940485)) (node (lf 133603213598867) (lf 900822191330361402) (lf 133603213598867) (lf 133603213598867)) (node (lf 729173) (lf 7231754255613330292744) (lf 729173) (lf 729173)) (node (lf 14093884496544902398014) (lf 8707628904894762926116) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14295441557) (lf 105565331259408) (lf 14295441557) (lf 14295441557)) (node (lf 140200551866527) (lf 1008900880974053420) (lf 140200551866527) (lf 140200551866527)) (node (lf 106994141370981130044981282) (lf 93467883945996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211569) (lf 1099008062859870250) (lf 3211569) (lf 3211569))) (node (node (lf 95119098552453) (lf 102264782405678) (lf 95119098552453) (lf 95119098552453)) (node (lf 8560226109437932765320) (lf 1008919578443251790) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 130851414065166) (lf 16040960235) (lf 16040960235)) (node (lf 3482023) (lf 8560226103384309628990) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205138888510980100) (lf 107213926809644) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 864793393640194078) (lf 130303739076749) (lf 130303739076749)) (node (lf 8855446076609906933904) (lf 950367282910494732) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419117745) (lf 127555160834096) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 113810124955787) (lf 113262784528460) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015642841255) (lf 1008916278968844360) (lf 105015642841255) (lf 105015642841255)) (node (lf 614427) (lf 130851011411976) (lf 614427) (lf 614427)) (node (lf 141304358904033) (lf 140748494700580) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 119307280490633) (lf 7600959357463881646096) (lf 119307280490633) (lf 119307280490633)) (node (lf 1630403) (lf 139650191573038) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 8560027917512914272268) (lf 7315726437) (lf 7315726437)) (node (lf 3457353) (lf 8560172052492199690288) (lf 3457353) (lf 3457353))) (node (node (lf 1035920284480454790) (lf 131953610391664) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928551661581) (lf 7600959380553625829434) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 1071934784022216718) (lf 7315497005) (lf 7315497005)) (node (lf 3539325) (lf 1153051260938453072) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335429) (lf 1008913528579162128) (lf 1335429) (lf 1335429)) (node (lf 90068884532267570048622626) (lf 1080973871933161544) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 131405532717255) (lf 113262583201868) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735783) (lf 1098968478964285460) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7379382255801213173892) (lf 107214866432046) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 34637770711055) (lf 8855446048566051340318) (lf 34637770711055) (lf 34637770711055)) (node (lf 9003002017000365523092) (lf 1999059) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443539668) (lf 129755123646526) (lf 16443539668) (lf 16443539668))) (node (node (lf 82209907429028706310520840) (lf 837753103238774800) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 138001528610995) (lf 1008900880973807660) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510321741) (lf 7674638242969750470664) (lf 6510321741) (lf 6510321741)) (node (lf 3293455) (lf 1099009162103078950) (lf 3293455) (lf 3293455))) (node (node (lf 10335977612) (lf 105563720712222) (lf 10335977612) (lf 10335977612)) (node (lf 13490512007) (lf 954876376337989678) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 936825693676208140) (lf 7449927719) (lf 7449927719)) (node (lf 3391835) (lf 8560226096787239862322) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630618117) (lf 116561320018004) (lf 4630618117) (lf 4630618117)) (node (lf 33538124898341) (lf 774711505488019486) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192783) (lf 954873077803089992) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 127554355527716) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13624500363) (lf 107215270133818) (lf 13624500363) (lf 13624500363)) (node (lf 132503030833297) (lf 11274911790) (lf 132503030833297) (lf 132503030833297)) (node (lf 2023635) (lf 950373883738456132) (lf 2023635) (lf 2023635)) (node (lf 17114816747) (lf 17181769832) (lf 17114816747) (lf 17114816747))) (node (node (lf 936845489248256140) (lf 900812294115098640) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 69823216705583) (lf 900825490133680172) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 1098992667415150600) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 134151827587114) (lf 3227943) (lf 3227943))) (node (node (lf 999903581552459918) (lf 139649252262014) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 114912455614601) (lf 131954281726064) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108474212521) (lf 140753864065036) (lf 128108474212521) (lf 128108474212521)) (node (lf 3342697) (lf 1062977062656868412) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9597689991) (lf 954870333990141982) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238059478307651620) (lf 7822194193255813709854) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858284177) (lf 8265096221399022469198) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419363537) (lf 107763548586026) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 774698310208405636) (lf 116561118781524) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1089973376418857106) (lf 1080966176425508922) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15101272277) (lf 639585917903945736) (lf 15101272277) (lf 15101272277)) (node (lf 141304358985967) (lf 7674638258362913259556) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1237015) (lf 1080963975791640592) (lf 1237015) (lf 1237015)) (node (lf 1144019871287689374) (lf 9371873825534146887724) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1876163) (lf 104463000387596) (lf 1876163) (lf 1876163)) (node (lf 3473723) (lf 1098976177424842800) (lf 3473723) (lf 3473723))) (node (node (lf 8412490009117514285188) (lf 113259898847278) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 1144030865799495764) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 8560027918612425900046) (lf 16846282987) (lf 16846282987)) (node (lf 3408249) (lf 140753864474686) (lf 3408249) (lf 3408249)))) (node (node (node (lf 84122371432583) (lf 105564660326444) (lf 84122371432583) (lf 84122371432583)) (node (lf 1062944631225090188) (lf 900825489194156062) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1745107) (lf 134154579705868) (lf 1745107) (lf 1745107)) (node (lf 9445818464107209818288) (lf 17181311024) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 927820697673220230) (lf 131954482479180) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015642742935) (lf 123156577386572) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810643) (lf 6493992579054663139336) (lf 1810643) (lf 1810643)) (node (lf 141304291786976) (lf 8560226089090658467876) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 972861642219094152) (lf 9371846788543219826704) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 46734143692805) (lf 1008908577555300398) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315693605) (lf 1153012773467504652) (lf 7315693605) (lf 7315693605)) (node (lf 3457357) (lf 8707800048277673082928) (lf 3457357) (lf 3457357))) (node (node (lf 128104447402149) (lf 102264782553146) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947084) (lf 954865381221695546) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957302051044) (lf 1098986070747938830) (lf 131957302051044) (lf 131957302051044)) (node (lf 3441023) (lf 1099008067020619880) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597575) (lf 94568939978796) (lf 1597575) (lf 1597575)) (node (lf 102815948431499) (lf 123155503644748) (lf 102815948431499) (lf 102815948431499)) (node (lf 8191291231262545068174) (lf 139650862661708) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017742) (lf 1098982772615659540) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7379454317793767399556) (lf 13086851118) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941189365777) (lf 100067102228524) (lf 26941189365777) (lf 26941189365777)) (node (lf 679959) (lf 122606552842276) (lf 679959) (lf 679959)) (node (lf 16577880247) (lf 127556503011396) (lf 16577880247) (lf 16577880247))) (node (node (lf 97316511015053) (lf 954846693550620688) (lf 97316511015053) (lf 97316511015053)) (node (lf 138001260109995) (lf 927841590339813420) (lf 138001260109995) (lf 138001260109995)) (node (lf 761933) (lf 1153019370268934152) (lf 761933) (lf 761933)) (node (lf 3359007) (lf 7674638261661448142890) (lf 3359007) (lf 3359007))) (node (node (lf 120956615032972) (lf 954849992622374942) (lf 120956615032972) (lf 120956615032972)) (node (lf 1646665) (lf 1144037459110920238) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 134149814321164) (lf 15638257831) (lf 15638257831)) (node (lf 3440993) (lf 134153169780796) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074084997) (lf 131952335323248) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723179) (lf 105564391850014) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843418185) (lf 8265096218100487585864) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 17181212708) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9887652990688889487364) (lf 107214866579514) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132504104607889) (lf 139649252048942) (lf 132504104607889) (lf 132504104607889)) (node (lf 1826967) (lf 1062965524495695952) (lf 1826967) (lf 1826967)) (node (lf 1144052310303654074) (lf 16376512622) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10403094675) (lf 819749699845455888) (lf 10403094675) (lf 10403094675)) (node (lf 106115691405495) (lf 1008911881190768684) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457348688) (lf 1153051256106614792) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244331) (lf 7674728333653995716650) (lf 3244331) (lf 3244331))) (node (node (lf 319523) (lf 105564660236332) (lf 319523) (lf 319523)) (node (lf 114912455598217) (lf 1008916279908368456) (lf 114912455598217) (lf 114912455598217)) (node (lf 8855486620552901755048) (lf 96766553096206) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342701) (lf 1071986461069115452) (lf 3342701) (lf 3342701)))) (node (node (node (lf 10134610055) (lf 11275624494) (lf 10134610055) (lf 10134610055)) (node (lf 97318390292621) (lf 105563719843870) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353737) (lf 9371954912317672259668) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 130853293113386) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 43433863553039) (lf 131954281570416) (lf 43433863553039) (lf 43433863553039)) (node (lf 417813) (lf 113262583939150) (lf 417813) (lf 417813)) (node (lf 15101272217) (lf 93467615510536) (lf 15101272217) (lf 15101272217)) (node (lf 141304358887615) (lf 1153018272636338212) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12282175639) (lf 900825488254631952) (lf 12282175639) (lf 12282175639)) (node (lf 12953567408) (lf 9371954890327439704108) (lf 12953567408) (lf 12953567408)) (node (lf 1892547) (lf 129751768203276) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 1044931877553012784) (lf 3350935) (lf 3350935))) (node (node (lf 1324083581831888902) (lf 139648178307118) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 15772278987) (lf 900825491073204282) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 1098969578073276430) (lf 15772246187) (lf 15772246187)) (node (lf 3187075) (lf 1099009164116344900) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110511187370119) (lf 107213927055404) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941189349391) (lf 1008911880251244574) (lf 26941189349391) (lf 26941189349391)) (node (lf 1744981) (lf 140751649488910) (lf 1744981) (lf 1744981)) (node (lf 13651140118578511626290) (lf 129754318340146) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 1187857) (lf 1008919579315667022) (lf 1187857) (lf 1187857)) (node (lf 1107989974220161174) (lf 1080977171541786702) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827027) (lf 8707601867903835865096) (lf 1827027) (lf 1827027)) (node (lf 141303352131776) (lf 8781695104366632828964) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 3959676955) (lf 1080943082922934288) (lf 3959676955) (lf 3959676955)) (node (lf 125908377215173) (lf 113262583201838) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 8560054939110678544396) (lf 15638241477) (lf 15638241477)) (node (lf 3440975) (lf 8781695110963702595632) (lf 3440975) (lf 3440975))) (node (node (lf 128104984289445) (lf 1144016570135068730) (lf 128104984289445) (lf 128104984289445)) (node (lf 61028197523471) (lf 8265096210403906191418) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307833233580) (lf 1153049057485979662) (lf 130307833233580) (lf 130307833233580)) (node (lf 89620399390736) (lf 1153052362329145452) (lf 89620399390736) (lf 89620399390736))))) (node (node (node (node (lf 1335443) (lf 12886237336) (lf 1335443) (lf 1335443)) (node (lf 1053936882281627786) (lf 1080977170468044878) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1712209) (lf 1144027567935701070) (lf 1712209) (lf 1712209)) (node (lf 1144046262788341966) (lf 91270471270436) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 2885804043) (lf 139651063988270) (lf 2885804043) (lf 2885804043)) (node (lf 1369121227842879504) (lf 954857690277511212) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 974871) (lf 140752454975524) (lf 974871) (lf 974871)) (node (lf 1144050111280365750) (lf 127557308317776) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 114910844559503) (lf 6346391609265000529936) (lf 114910844559503) (lf 114910844559503)) (node (lf 1126004372998013082) (lf 1144014372453990444) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 794719) (lf 1062924286098374664) (lf 794719) (lf 794719)) (node (lf 3522847) (lf 1153018273038991402) (lf 3522847) (lf 3522847))) (node (node (lf 10551960965571011592206) (lf 94569275523116) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729796874249) (lf 1008908583326974010) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 8560226075896518934540) (lf 1908841) (lf 1908841)) (node (lf 3539297) (lf 1062957271447273532) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221601413) (lf 107212987285534) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416805) (lf 1144006674933071902) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843418129) (lf 1008919572671742028) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312604388730732592) (lf 114360350015526) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9887797121270329483268) (lf 1080971125435793466) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1080969475564863632) (lf 12215189580) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9076798002143725928598) (lf 140753327874156) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1711434935858593852) (lf 6494019616045590200356) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 1220629) (lf 8855211853688846254096) (lf 1220629) (lf 1220629)) (node (lf 140200686117047) (lf 8855337969871575646252) (lf 140200686117047) (lf 140200686117047)) (node (lf 1153045214564942040) (lf 8707502790911056789516) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391789) (lf 8707800044979138199594) (lf 3391789) (lf 3391789))) (node (node (lf 1400995) (lf 1008900884732313644) (lf 1400995) (lf 1400995)) (node (lf 119311039013001) (lf 116560447045708) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925227) (lf 107761669537806) (lf 1925227) (lf 1925227)) (node (lf 3375473) (lf 140753461166140) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13356032135) (lf 13087604812) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125901) (lf 954863187164561438) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080987069898670280) (lf 140751649439752) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057660081) (lf 11811651632) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 113809185431691) (lf 954873085252239432) (lf 113809185431691) (lf 113809185431691)) (node (lf 499749) (lf 139650863005822) (lf 499749) (lf 499749)) (node (lf 1007709) (lf 104462731952136) (lf 1007709) (lf 1007709)) (node (lf 9445881521099733975230) (lf 1044925280483246116) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12282224791) (lf 1008911879311720464) (lf 12282224791) (lf 12282224791)) (node (lf 140750441922736) (lf 109963377180718) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925283) (lf 6272631652368769122316) (lf 1925283) (lf 1925283)) (node (lf 3293509) (lf 8707718983484380266544) (lf 3293509) (lf 3293509))) (node (node (lf 100616656707719) (lf 12215058508) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928551710789) (lf 1008911882130292794) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584194637) (lf 1153019370671587342) (lf 7584194637) (lf 7584194637)) (node (lf 3416479) (lf 1099005866386718800) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110510650499205) (lf 954870334929666092) (lf 110510650499205) (lf 110510650499205)) (node (lf 61027123601455) (lf 8855337962174994251806) (lf 61027123601455) (lf 61027123601455)) (node (lf 134704738771141) (lf 14161362986) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880243) (lf 13153894460) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175854089) (lf 1080980471888609364) (lf 26939175854089) (lf 26939175854089)) (node (lf 34638710399027) (lf 1080987067146436704) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056403) (lf 765686707470549000) (lf 2056403) (lf 2056403)) (node (lf 3178761) (lf 140753864261668) (lf 3178761) (lf 3178761))) (node (node (lf 1532059) (lf 8855391997673941401616) (lf 1532059) (lf 1532059)) (node (lf 954873085387358340) (lf 139650862661678) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676901) (lf 7231916387398939181068) (lf 15906676901) (lf 15906676901)) (node (lf 3375445) (lf 1153051258790969392) (lf 3375445) (lf 3375445))) (node (node (lf 1044931881915957412) (lf 116561118691412) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100949364644900102929432590) (lf 9371954898024021098554) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574799) (lf 140753864081422) (lf 69826572574799) (lf 69826572574799)) (lf 878296495001272336))))) (node (node (node (node (node (lf 1106053) (lf 900827137522073616) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 927851484602286152) (lf 1400875) (lf 1400875)) (node (lf 131405666967751) (lf 1008916280579457096) (lf 131405666967751) (lf 131405666967751)) (node (lf 110620845065368920025317422) (lf 16375775252) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 110512261177481) (lf 1144021519279570988) (lf 110512261177481) (lf 110512261177481)) (node (lf 34637770743823) (lf 8265096195010743402526) (lf 34637770743823) (lf 34637770743823)) (node (lf 9003002018649834406084) (lf 15839420524) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443654356) (lf 1998908) (lf 16443654356) (lf 16443654356))) (node (node (lf 44533509398541) (lf 774702708455473168) (lf 44533509398541) (lf 44533509398541)) (node (lf 94905178124558541550665754) (lf 900814488306303020) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956932425629850) (lf 1153014972222357512) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178765) (lf 1044926379994873894) (lf 3178765) (lf 3178765))) (node (node (lf 12550627467) (lf 86871619518494) (lf 12550627467) (lf 12550627467)) (node (lf 5302198343) (lf 116553870311470) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 1153019370537369612) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 1071954575231516722) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483101701) (lf 113262785134670) (lf 2483101701) (lf 2483101701)) (node (lf 33538393350187) (lf 1080987066072694880) (lf 33538393350187) (lf 33538393350187)) (node (lf 53331750412361) (lf 1144037463540351072) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946225) (lf 104464611000356) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11476787339) (lf 131954483052656) (lf 11476787339) (lf 11476787339)) (node (lf 132503030833321) (lf 102265856147502) (lf 132503030833321) (lf 132503030833321)) (node (lf 2023641) (lf 17181597756) (lf 2023641) (lf 2023641)) (node (lf 1007675) (lf 129757942218856) (lf 1007675) (lf 1007675))) (node (node (lf 792713258540826760) (lf 92368640786448) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 499757) (lf 8264979109117012951084) (lf 499757) (lf 499757)) (node (lf 1827023) (lf 1153025967338799112) (lf 1827023) (lf 1827023)) (node (lf 3326245) (lf 1044928579018129450) (lf 3326245) (lf 3326245))) (node (node (lf 105014032031887) (lf 116559508078676) (lf 105014032031887) (lf 105014032031887)) (node (lf 114912455614661) (lf 113262584053838) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608430249) (lf 1099008060846604300) (lf 128108608430249) (lf 128108608430249)) (node (lf 3211625) (lf 1071971067906097212) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2617319431) (lf 107215269904414) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723173) (lf 7379472335485979164702) (lf 59927477723173) (lf 59927477723173)) (node (lf 101553901283135817486237712) (lf 1080987063388209228) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419363561) (lf 97867943788586) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 95117487743109) (lf 13087801420) (lf 95117487743109) (lf 95117487743109)) (node (lf 837769598262853778) (lf 102265856294970) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510288969) (lf 8707493781512778776584) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544365527102) (lf 1098971778572959780) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 117108257235077) (lf 100065222426640) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200551833759) (lf 1080958476085723180) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892581) (lf 96766418878476) (lf 1892581) (lf 1892581)) (node (lf 3244337) (lf 1153051258388316202) (lf 3244337) (lf 3244337))) (node (node (lf 125905692598437) (lf 12886147118) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560262138234951729288) (lf 1080977172481310798) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 16375726094) (lf 16846266603) (lf 16846266603)) (node (lf 3506545) (lf 1153035866567475262) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1188989884648439812) (lf 100067102187564) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 792728653582860428) (lf 7822257243650597011486) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898621072) (lf 950373879980359692) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9445818464107210014928) (lf 129754184122416) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 113810124955783) (lf 116559171977292) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015642841239) (lf 1080973873006903368) (lf 105015642841239) (lf 105015642841239)) (node (lf 1007643) (lf 16375676936) (lf 1007643) (lf 1007643)) (node (lf 141304358904001) (lf 1098982773689401380) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 84122707067016) (lf 7822320286348798918672) (lf 84122707067016) (lf 84122707067016)) (node (lf 1663171) (lf 105565598990382) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 8707601870102859120652) (lf 7047258181) (lf 7047258181)) (node (lf 3490121) (lf 8707746005082144538672) (lf 3490121) (lf 3490121))) (node (node (lf 1035927981061849222) (lf 139650191786110) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947140) (lf 7822320309438543102010) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 134149948538894) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3359103) (lf 1153052360450097232) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597573) (lf 1080971122617221136) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 1144024266716463176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405532717199) (lf 116561118134348) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192058063) (lf 1098975076034150420) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7379454313395251101828) (lf 12886237230) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026049777679) (lf 9371954882630858309662) (lf 61026049777679) (lf 61026049777679)) (node (lf 729159) (lf 2097235) (lf 729159) (lf 729159)) (node (lf 2023543) (lf 16376119358) (lf 2023543) (lf 2023543))) (node (node (lf 10035389090457605750796) (lf 105563317993488) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105015911211163) (lf 837769597792239660) (lf 105015911211163) (lf 105015911211163)) (node (lf 794717) (lf 8560081958509419560968) (lf 794717) (lf 794717)) (node (lf 3408145) (lf 1153052357631524902) (lf 3408145) (lf 3408145))) (node (node (lf 120956615032972) (lf 900806797093830686) (lf 120956615032972) (lf 120956615032972)) (node (lf 15503843527) (lf 1008922871206674478) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 1044912086343712780) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 140753864376370) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 123155503644707) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 92369580310558) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412305) (lf 1008916274136842312) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 129753378816036) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7453250302387237781643) (lf 900822190994817082) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 106114751733905) (lf 113260972589102) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728663) (lf 1062965523690389572) (lf 1728663) (lf 1728663)) (node (lf 17114816699) (lf 130857722298476) (lf 17114816699) (lf 17114816699))) (node (node (lf 936845489248256136) (lf 92368641032208) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 69823216705567) (lf 105564659613740) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944728738600517712) (lf 8707908112678497615880) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326247) (lf 140748897353770) (lf 3326247) (lf 3326247))) (node (node (lf 999903581552427150) (lf 94568200912940) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 128106595147913) (lf 109963377213512) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789159081) (lf 90169483231246) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195245) (lf 1071984262045827132) (lf 3195245) (lf 3195245)))) (node (node (node (lf 10134560903) (lf 1008913529518686238) (lf 10134560903) (lf 10134560903)) (node (lf 90673421238059478307651596) (lf 8264916051025648255006) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 132506252353743) (lf 8855392031758801862734) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419363505) (lf 114360618450986) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1171471) (lf 116561320345684) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 1144016571208810554) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14564368585) (lf 1152999579059339272) (lf 14564368585) (lf 14564368585)) (node (lf 141304358985919) (lf 8560081973902582349860) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 10268893331) (lf 1144014370574942224) (lf 10268893331) (lf 10268893331)) (node (lf 1144019871287656606) (lf 8265096202707324796972) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876131) (lf 107761535320076) (lf 1876131) (lf 1876131)) (node (lf 3522875) (lf 855780690384879664) (lf 3522875) (lf 3522875))) (node (node (lf 1026913085091496068) (lf 116558433779758) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302231115) (lf 1080987068085960800) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 8707601871202370748430) (lf 16040943819) (lf 16040943819)) (node (lf 3424633) (lf 8707800059272789360708) (lf 3424633) (lf 3424633)))) (node (node (node (lf 92918464454791) (lf 107215270019116) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062946280693858444) (lf 105563720089630) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728707) (lf 140751649472524) (lf 1728707) (lf 1728707)) (node (lf 9445818464106941382832) (lf 11945869362) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 927828394321764490) (lf 139651063988300) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 135802505322663) (lf 131952670539852) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810635) (lf 738665109706276872) (lf 1810635) (lf 1810635)) (node (lf 141304291786944) (lf 8707800041680603316260) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 118757524684936) (lf 927820693310636048) (lf 118757524684936) (lf 118757524684936)) (node (lf 97926681079912863791333380) (lf 1144016568389681198) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 6494019602851450667020) (lf 6778560549) (lf 6778560549)) (node (lf 3490125) (lf 8781587024572645507120) (lf 3490125) (lf 3490125))) (node (node (lf 97318121824393) (lf 954865385785163834) (lf 97318121824393) (lf 97318121824393)) (node (lf 100344827939109294114897932) (lf 1008908577555447866) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080994218402152620) (lf 8560226076996030562318) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3473791) (lf 1153051262549065832) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204363) (lf 107213927677996) (lf 1204363) (lf 1204363)) (node (lf 129205167038635) (lf 131951596798028) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125297806) (lf 954876383585796174) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144046262788374758) (lf 1099005862360186900) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1138699) (lf 116561319460910) (lf 1138699) (lf 1138699)) (node (lf 62125695688749) (lf 837764099965665324) (lf 62125695688749) (lf 62125695688749)) (node (lf 778263) (lf 1062972118612672548) (lf 778263) (lf 778263)) (node (lf 17114783975) (lf 129755526299716) (lf 17114783975) (lf 17114783975))) (node (node (lf 114908697059469) (lf 1008889889079164944) (lf 114908697059469) (lf 114908697059469)) (node (lf 855786745484361882) (lf 954863188104085548) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305045) (lf 882780298319200264) (lf 15101305045) (lf 15101305045)) (node (lf 3408159) (lf 8560081977201117233194) (lf 3408159) (lf 3408159))) (node (node (lf 14765162636) (lf 1008893188150919198) (lf 14765162636) (lf 14765162636)) (node (lf 57729796874309) (lf 105565600006202) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 140746884087820) (lf 16040911015) (lf 16040911015)) (node (lf 3473761) (lf 140750239547452) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221568645) (lf 131954482806896) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 927833892818894878) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388905489) (lf 9371900862525073948744) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577312605488510992464) (lf 93469628776486) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887797105876965343236) (lf 927848738104918074) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 864788446778294416) (lf 102266796572730) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 2023623) (lf 134155989573736) (lf 2023623) (lf 2023623)) (node (lf 208915397443676) (lf 17181818990) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 12013707411) (lf 864785696119160848) (lf 12013707411) (lf 12013707411)) (node (lf 106115691405471) (lf 1080969475228827692) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457315920) (lf 78074720927756) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260715) (lf 8560172049193664806954) (lf 3260715) (lf 3260715))) (node (node (lf 352291) (lf 900814493675225132) (lf 352291) (lf 352291)) (node (lf 128107668906181) (lf 1080973873946427464) (lf 128107668906181) (lf 128107668906181)) (node (lf 1049465172316979368) (lf 97866064740366) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3162479) (lf 134156257165372) (lf 3162479) (lf 3162479)))) (node (node (node (lf 11208351879) (lf 12886278307) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577771) (lf 954849988058660894) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085524113) (lf 9372026969911710318676) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507057856689) (lf 16375955498) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 43433863667727) (lf 131954483134576) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094058533) (lf 116561118822484) (lf 4094058533) (lf 4094058533)) (node (lf 14564270233) (lf 96766150443016) (lf 14564270233) (lf 14564270233)) (node (lf 140204578824383) (lf 8781451909986754379812) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10671546515) (lf 105562780565520) (lf 10671546515) (lf 10671546515)) (node (lf 140750441922736) (lf 9372026947921477763116) (lf 140750441922736) (lf 140750441922736)) (node (lf 1892515) (lf 130851279847436) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 1062946276330930224) (lf 3547567) (lf 3547567))) (node (node (lf 1324114368627269666) (lf 102266796441658) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 13893197963) (lf 105565599137850) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023324234301610) (lf 765690006005432334) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3219847) (lf 140753864523844) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110512261111943) (lf 927836092177694764) (lf 110512261111943) (lf 110512261111943)) (node (lf 61026184060971) (lf 1080969474289303582) (lf 61026184060971) (lf 61026184060971)) (node (lf 12544200349672429731908) (lf 140752454795278) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16577896691) (lf 16376021042) (lf 16577896691) (lf 16577896691))) (node (node (lf 9346855575561) (lf 1080977173353726030) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107986125593821334) (lf 1144027566325088334) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827019) (lf 1153011673687425032) (lf 1827019) (lf 1827019)) (node (lf 3252619) (lf 8781713118765142343716) (lf 3252619) (lf 3252619))) (node (node (lf 1302683) (lf 1143993478645645328) (lf 1302683) (lf 1302683)) (node (lf 117111478853765) (lf 116561118134318) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 8707628891700623392780) (lf 15638241445) (lf 15638241445)) (node (lf 3457359) (lf 1153049059767681072) (lf 3457359) (lf 3457359))) (node (node (lf 128104447385737) (lf 109964048924744) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929465414) (lf 8855392020763685584954) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131957302001836) (lf 1099008060980822030) (lf 131957302001836) (lf 131957302001836)) (node (lf 878288798419763216) (lf 140753864851564) (lf 878288798419763216) (lf 878288798419763216))))) (node (node (node (node (lf 1597587) (lf 13087801496) (lf 1597587) (lf 1597587)) (node (lf 8633913990596238000266) (lf 1144027565251346510) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535523156041) (lf 1008922877649223764) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144045712696983758) (lf 93469494558756) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9597722763) (lf 107214867447866) (lf 9597722763) (lf 9597722763)) (node (lf 1369155862660497452) (lf 1008900885806055468) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 103367511432038938879508502) (lf 134154580000816) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 974953) (lf 129756331606096) (lf 974953) (lf 974953))) (node (node (lf 97316510998665) (lf 864777999537651728) (lf 97316510998665) (lf 97316510998665)) (node (lf 1126002723126591642) (lf 864793394579718188) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778319) (lf 1071931485487333384) (lf 778319) (lf 778319)) (node (lf 3178789) (lf 8707664936990316838954) (lf 3178789) (lf 3178789))) (node (node (lf 10551960982613777399830) (lf 12215189656) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 99135754527527676485877828) (lf 1080966177365033018) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274569) (lf 8707800028486463782924) (lf 7047274569) (lf 7047274569)) (node (lf 3195235) (lf 1071964470836232252) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11074183301) (lf 100066498166814) (lf 11074183301) (lf 11074183301)) (node (lf 33538393350157) (lf 774706000413687838) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192777) (lf 1080977167783411788) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 129753513033766) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731940491) (lf 1144021520219095098) (lf 9731940491) (lf 9731940491)) (node (lf 1080969475564830864) (lf 123157517500512) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1777753) (lf 76974940848136) (lf 1777753) (lf 1777753)) (node (lf 208914457788476) (lf 765702100633337892) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 10268876947) (lf 9371720687753653223440) (lf 10268876947) (lf 10268876947)) (node (lf 140200686117023) (lf 9371846803936382615596) (lf 140200686117023) (lf 140200686117023)) (node (lf 1153045214564942032) (lf 1152999579327774732) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457325) (lf 1153035865225297962) (lf 3457325) (lf 3457325))) (node (node (lf 1466531) (lf 1080958478770372652) (lf 1466531) (lf 1466531)) (node (lf 128107132035209) (lf 123157516910668) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 114358739402766) (lf 7449976939) (lf 7449976939)) (node (lf 3408241) (lf 17181868092) (lf 3408241) (lf 3408241)))) (node (node (node (lf 7305658333200028598407) (lf 131952670957680) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390243469) (lf 1008906382693105694) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322158224) (lf 14161117196) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303419314385) (lf 104465416306736) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 87420906365063) (lf 1008916280780783688) (lf 87420906365063) (lf 87420906365063)) (node (lf 499733) (lf 109962437689416) (lf 499733) (lf 499733)) (node (lf 761883) (lf 114358336749576) (lf 761883) (lf 761883)) (node (lf 9445881521099197104318) (lf 1062939679261163556) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12282159239) (lf 1080969473349779472) (lf 12282159239) (lf 12282159239)) (node (lf 17181450416) (lf 113261912113198) (lf 17181450416) (lf 17181450416)) (node (lf 1990851) (lf 6493992581253686394892) (lf 1990851) (lf 1990851)) (node (lf 3342661) (lf 1098982774494707760) (lf 3342661) (lf 3342661))) (node (node (lf 127005875298439) (lf 113261912719438) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928820162629) (lf 1080969476168351802) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194605) (lf 882783596854083598) (lf 7584194605) (lf 7584194605)) (node (lf 3441021) (lf 1153049061915164752) (lf 3441021) (lf 3441021)))) (node (node (node (lf 92919001325701) (lf 1008913530458210348) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026184060943) (lf 9371846796239801221150) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311307415701) (lf 1728572) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846315699) (lf 13959299132) (lf 16846315699) (lf 16846315699))) (node (node (lf 44531361898505) (lf 1144030866671910996) (lf 44531361898505) (lf 44531361898505)) (node (lf 34638710399019) (lf 1144037461929738336) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728667) (lf 7231889363602151653384) (lf 1728667) (lf 1728667)) (node (lf 3211529) (lf 1098971778707177510) (lf 3211529) (lf 3211529))) (node (node (lf 10671579283) (lf 9371900831738748370960) (lf 10671579283) (lf 10671579283)) (node (lf 1026930679425286276) (lf 109956263641134) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 7674638245168773726220) (lf 16443547845) (lf 16443547845)) (node (lf 3391829) (lf 1099009162774167600) (lf 3391829) (lf 3391829))) (node (node (lf 8560081976655523119240) (lf 123158188458080) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100949364644899552838074382) (lf 9372026955618059157562) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574767) (lf 90169885884436) (lf 69826572574767) (lf 69826572574767)) (lf 107212047761424))))))
set_option maxRecDepth 524288 in
private def p30709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e40368020a23f142c88f51678a5605dc0d480df01b6046c8818168a1d31474264850f21d1418e2369062a2cb135c0b5474b8fba1d2a8b1c46906d611da8b0c0310199457e54e915d88d21314289847aa23714640bb852b02a2135480e8193223606428adc51b220d456609e84c9220e2a74879c4690a1643ca8abc6930d2e158a830c46d20c14556292845509a614e287ac50b21e9454e3f787778f8a1dda8a8c6c5221a14ca8a7c45b0a7d45362958345201544762908331223943b6197817521d9452e19a8354a29305dc88b452f898e10fc297514788e2141a8a2d0030041450e019806d2056440c05f8192a283114c20c513f89320e8a89ec385074544e62959138a277131c2208530896712cc25d9139866e402a38ec7570e3944de08d816ea26b17747fb51338a32122a898c611082544be294833f0dba14140d551198a520cfc8024715a2321c52896c40b0c3144ae35686ab0ac544a628e84330a61449e29486af068a1b8a245c46d0915121e2368486a24b1e6c3cc5123826e0b1a04ac38d0979024e04980070129448627483f90f1a1f743b9511f827a051454e8469098211ea306c6090c1a158a88ec5ff0d8d446e0b7809f009a440a889c521222544663f48790a1db148487651178a560cec0ae81aaa22b0c8c35d51138a661e443f490ed8e2a1f9c87640df82b6037a888c18101b606a2887c519032143be877877ea21b1e44885c7e90fcd44260c1852b20160c6c0ab815d0595441e0a28190a20b0d040ae900aa207050c09f8020a203057480250ff8a4a146429e50fd87120f2287dc7dd0fb543e63c2879b0fc61aea1d2c3a521ef1dfc3b0c7dd0ec11e063e88780a1eb11a426090f388f6409c80350f18fb643be3ee87eaa1db067c24e86c4a1d705440b550e98d7614cc811d0230fb5439e3cd871aa1cb055434c82f4a1c71a9435d45f78a4a17da0e1c02f03854386267851b0911437e1eb901aa1bb028c82a472980ca1ca43ea86fc8b37166c2cc84bca1b7174430b50d98d5e435e34c86dca1ab15c42d950d38ae217c2868c0ab0a0d433e3a987b90e6d43362e5821aa19715642f747b5837e1ed2864c57f0d09431e2e2826ca18b170c145809d041d430e2ca81f12121430607490bf80aa12f285ec09d0506083a85dc1bf05ca078a85cc14b216f146c0c950b5814e08721b9c36107ca0dca859c7310e3d42c60df867b059542be0df867f05951d763c7875ca15b423438f50ab837e152c16550a984aa028c10c50a784aa087a852c38d0041428e0df85510ab2079c00982cea14306fc008801703ce154c167509f899e12f2818c04120611ea63e587a8a13b17142f74187830e061401047358e6a1bdc61550938b1e191c849509b8ba6141a3d8c7cb0f610a8684082a09fff06e47ff41cf837215dc0e750998afa425e0dc81ce87070d8c1c1509580ba12f2849c6d50c2d424602b81e4a11f16040e5c1b90395413e0dc904e8f6b04dc82d46f98df21ed2846c7d50e51422e0dc80430b06073a396c58f0b651bde37b872ca113170410650878bda42162e385c90a0d420e14f90818e521f543a141df8ac600840ef856300421a6c83fc15f05f141f600b8215059941ee33d8684a0f31cac399c7d70e6541ae0f481b920f207342a3854920d541e6003800903ca154410e50778b9608720e8c1b90012074283ac1b903a12a4e58282b1152541ce1b180430b060dfa838c3630086160c1c0506f837215dc0e547318faa1cc2836c5cb0be141ae0f28011043941a625482f8a0cf40ac0ca50658f661c2e3c7870aa0c7133c830c51b0915417e384905d8f961d6a82dc67b0599416604d8237017507260dc81c8a0af06e4021858303991c8e3d887cb0e451e8637b87a10a8941562e8821ca09f0b1c164800b0a9607422fbc517099a14ea2f9c5f30a9217da615c1b700920a0c0ec49658fd21c52078c58f0b6103be077801101e110ae4b2842b209e10d420f897a92cb30ac827896b08462592615cc2b186210946194c2b887a10c46155053837e05e40be82cc8857110c21b842b187d412e8258ff2a0a310d42d08fd8a09f25bc4ba842912c54136023858b03b1412e7fb86231ff1412610181fb0aee16c2823c4a3094205ec822c0ad0a0d410e05385cb0441410615680c902591d963e287648b77149426984570a75037e06f901c8b7316ec2a385b8a07f199415f429585320a5459b503d8a4a11b426684bca03b05dc0d443b78a4e40721d4c3b7075212f281dc5d10c3140e62e9821ca06f173430a5035863e40ce35986b10ac50f2e0c08020878b0f2c25283c4a0630d8c242857f070540be0dc858303a117362e785cd0a0d40b61ea85070b9a106a815c17902f60082814c4d702dd409e3c990258fba1dfa811c7dd0f250fa61e783e8a0430f5c20d4779837206ec10046fb8df61de224bc49d092e1b1280fc525089240761c48418a0370e2429284490829406635786dea02f1abc33f82cc8c3b1744110461b8c3a154430d50158d320d32809c52302ea1aa40d090118d8a1c6c3cd87f08633086410e817d0ba605c62ea850682cf05c42548166862f0c642828316a01f16242e18606a01b15cc2d8500b830606aa804c089078d401e28e84c10a1614ca802c1770355400e05080a50a0d40062ae85491fff00fc0e84ffd826e0b2a7fdc1b30385) (ReplayFast.packedGroup 6 0x46f61f391bb8eda1e0a8d8c0df022e02fc06291b0a3730ff48a986c6a36f11e481287930a6146d61fb86370df71bec3e34761818a065a1cfc39f0ec20f9a8d9c51920cd46c680e91af82ae00828d6c32923571a448d4c6a50d89469e2ee8638a34b12a480e51a3826e39ca8d0c51b0912122c346c57f06fd1a1e346854b0d0d467e28c853aa33b0f3c1fc519b89ca0fe28ccc5691ff545062858531204e45da89dc157027544c62cb81e6a1db173430c50cd8d321b7285ec57506fd41fe0ee907ea14f429c350502f808640ba853c499073d42261e783f6a0fb01041bf502d806600dc244501382be2a8602984bc8fd3177474f47dd8a2e14e23ebc15900411f563b88768863306f418c47d189ae44c23e7c17521d91f2e293902c8f9300ec81747c5865e404a3ddc44b15411ee629391408f6f147489d41c38ade070a3d7c1bd21991eb60de90a68f3706d485e43738ad60dca3abc01920f906de0db90888343148c0d041d5836a075229bc51d0a6d07660da81d883af06d40eb420f836e083a105c1b7041508460db8210841b06dc1064213836e084a1b7c36106dd0dc61b0837087f3147c1fc447788d211da29ac51d0a691b1629086c4834b148c0d2419d8a4606720d1c52303451b1e29086c68d87148436146cb8a421b2a1ffc51f07fd0ff628f83fc87ef147c1fb43fb8a3e0fea3a7c7570e9d1d9e3cd87668e031f2c380478b8fae1e2a3acc7d70eb11c863eb87208f471f5c3d7476d8f8a1db239fc7c50e7d1c463e287108f0f1f443c3479f8fa21f3a3c4c7dd0f111dae3ee876a8e7b1f7439e46758fd219d2274c7e909d11d263f487488e831fa43a047558eaa1eea3c7c7550f591d7e3aa875e8e1b1e3c38647038f1e1c0a3a9c7b90ea51e363ea87b68ceb1f2433a45458f4615123c5c79f0a8913a63c584e88f131e34274449f8f12127a3c3c787093d465e3488a958d5205d454a41db836a076a297c51d0a5d14c628e8530a32b05dc8c9c15103551b2629086c8a227135c8895123837e448a870c46d21c143160db90c4a16b06f485a50918376424286ec1bd21b9037e29580dea03b14ac80e5043837a410a82dc1bf20b546462cb903aa07306f481c50198a524062810c5272041405e0df90168c3b06f430e437b86c60dea1c0c36307011a062388680827711cc09d41cd837207320f3c1bb03cd08660de82188a7f149429f453d8a4a14f229dc5250a7514e6292853883cb06ec0f241e38376078a0f0c1bb03c11236236848c891311b424443d986ce0f621bec36306f90dfe1b1837e882b149c20a45418a4a15021c9c365072508860de8220843706f410d421f837a087a10ec1bd0439105e29384168827149c20944198a4e106220dc52708351b8e29486e28db714a436d46df8a521b7a166c1bf05990b3e0df82ce859706fc16542c7837e0b1a164c1bf05913ff60df8ffc835f14ac0d741a98a5606a2805c52b201506ae29581aa835b14ac0d646dd8a521b72370c5290dc1430e0dd90c2a0d7094c835518f818a02fc8c6c0212206053c0b4514f8a3214948a7518b8a32149426984550a75462609e818e836314ac0d850058a5640128c3c38b0979461621c85dd1fc9460e009814aa20314a41a39100a303154c2d9517f8a3603140a4818ea2fb146c0c88193029205048bdc0bf004145d629383890979444629591108f63179c3adc7b10eb545b63f1876f8f361dba8afc7850fc51d863b0876aa2a305448a645338a3a14ca898c459010a05a425c83c8a23f15e433851158f9a1a823b1c7d10ec5444e0a8808502d11f9e3f485210fce1b12883d1130926124451650ed89921aa41979112a1af14ac1a390d6a1b302c41f6447988d211e283bc3870745415621c8b2ea02306f482a4aa38a5245d2550c38922611e163cd87848e271d5c38947718fd21dc254fc58f0c292a6e290869115352a760de9076953717fc31d86c91533442c3de47c38f8a1f0a54bc06107911f6e22583b685e70bcc3ed4a95865e28b62909010933b16841d147d3879a141a23dc51d0a1e1a948a8419f88f62a643e98a97033e2a8c374871b86463a220cfc19f0fa62a5c54c8a95229228b419783231cf5067e3e98a9715322a548a48a2d08f60cf40cf8aa321da05343f4899d0efa13548af816a833f2a6454a9149145a05d42918329067a067c551871b0d221aa43cd87f10d891f4e54c8a95229228b4291847b0a320cd40be87d303222a8c09e83590dd62a843cc8a9d220e26723ccc5130f311f4e19a85250dd24362179c7dd0f990bc617884bb05e51e66352869108d213148b6447b88f626723bfc6a7222911ee54c8a95153e11ec54b9149145a132428e850f0a661e443f490ed15460cf48ac8a9d0efe2a8437383588eff2a540aa8a9f0992147428785330f2a1f443b187990f361f4c3c987dd0efe447c0b5816709ae018454d85a1087e44fe89f86a0a02340440cf5159828a45ea23dc99d15322a7c264851d0a1e14cc3c987dd0efe2a5419a915922f2146c1618a9d0d0e11a474382df08f545660be819122b22a7a8bdc15509a205aa876c6a921d945e627884f3063545de234847aa20b14ac8825175868643628afc13d028a457a8b9c40b01dd45c60429028a2df1494375914ea2db11ec3bf87850fba1e6c3e687eb0fc61a8436186230d6d45ae81287cca2d3)) (q (ReplayFast.packedGroup 6 0x4b2e09380cf03494b260208382a58f443429852c5898a2882961c5930b2212f2960c50b22ed4afe26084c3141546ee28883ed237645da95ec22d04723c72952cefd254a3efa7ddcfa908163eea3f3c7e70a614aee2be826520e94aae74392ab1ced4ae63438eb888f30dac23c52b7a24a14c295ac69113cd4ace3488bd0a56319ec7fe52af863640e418b52ad80120872937c36b24dd4aae16b8e32a553113c29f52a784ba2a72952c2d71f1d4a8e151826ea54300e40a5529f86d63a6290cc36b24311cce3998744a53b34dc66581031b694a6e044815520514a660be8b1ea52f0ddc0a490e0a52b129429c527ba4f60f023f3c7e70f214a4e3e789b2a52316540f3528f80120232946c32b16154a2e14c85ff0c754a260538020a50f01dc01052858bba0fb2941cb5306622c2a940c6a9065a1b12183c2d5060d49fe051821ca4fb3ff41658195002e002c066527b806e0e0a93cc3670a0d49de80390e90f26409416f9176a4630ac41ab4b3786622cda911c50b0a6148263088412a3fb129420951bf8c221b826fbc29901a2044259cc32d23f92cde06881a296671754056821c96630cac0d04b2f8afa2cb601d90748a8b15143ae836e963f1abc18d4b058d4a1a4435b86a10c461b0a522c0d324620fea4dac33d22561b7249bc1cd000e0792437c75f0e4d1f562bd837e852b26d414a81450fa921b60c080e503511f564da8b1f052a145c26a8489091615fc23685252446065c2dd8377019a49a48014393872612f214ac9b5163e135487f89b50faa29140a88b33165e144458f84d510da21bc28c8177203a14ec8b38df7027a49d459989b5163e13543ea8a4502a214640bb901d10da21bc29d91671bee050c49b841d165e14443c187810eda1f0c3ef8b05052a2cb41be836b24122cdc22786e50c9a1a1c5988b390c063f5214ac9b5163e135428c853b083a462c2248b37052a2cc42ee86010c7137de0b4818f0062484a3eacb2f16661f5409e8511136a2c7c26a85190a7610746fb8b310892113c5968b37098617748bb91bf0f02138c3ef86b69bef14446fb9275898a45da939c7d90d6d37de1e789b5163e135428c853b083a1df43b88df70bba2cdc22d8455126e2cb48e4c0d323a537de3c087df0f061db44da8b1f09aa146429d841d07da1afc05883232392064a3eacb33165e14444da8b1f09aa14640cb853b016237dc24784c3165a11243ea8b309bef26d458f84d50a3214ec20e819701622ccc59785111bee2cc4224844f165a2cdc1b585dd24e311dc8dd83ee9bef26d458f84d50a3214ec20e819701622ccc0cc8b2f07e21a1c937836b165a16ec22a8937166e17cc06985dd1bee027c066800701d549be28883e9237611da3eac3cf083a2c7c2dd8455126e2cdc06985dd07f21f541f6526d8ede1fc2935c47722d745ac350525f8d4e13a23c3c7630f0e0e8c0a6925ea01b15cc80687e58aa61a123a7c74f0fc949a633c8684a4cb40b48d04b1fa4ca2c7c4da926789a2051493351a1828a13448d052678a36122c244857f2445499658f89b50a3613440a2848910da21bc1bb816700ea40ac8ad52638d5e1b8a930c4b70791497e030816ea4bb05540b7525b8712104a92cc07302a605a292bc4e307d949563cf8763214d48262ee920907cd494e0428166a4a3184436d524f879e13a2926c4a7097605a2925c03d06f9492625d816aa48f034c0d05245870e42228dbc50b098210cc1b591b6a45303840104b358a1613049144b1f963e2cb459a8b330a161304597902788660dac8138530a487020c0b3524182a2444406f9102a47f020c0b7523d87fa03f431d468185861a028e7c7630f3e473a91dc5af08b20acc1e28205008248e62c18382a0ab054480e4b1f936a2cd458f90550112067a91ac4bb02dd48ae3bb8796a0ab067c2d78b330a16130482a9229204a1e4c91a922aa46f05440b7522b965e2ccc4da84d707920e245988421245548d620e8530a0ab059c4da4b1f96662cd459b9055126e111428584c10a621e4c3b5902521f648a459785dd0d6e138c35383ed163e02c40be818ca467054c8c6523189ca0672917c38908c548b635285fd0d8612641fe5055966e26d404290552455459e0a89166a45713044da9141027a059a914c13d22ed489e02881fc83570d1c0d543a586d614441d28478a44b034c3e25223832e1224910c03d06fd487e33f8ffca43b11dc90dd15f0d6d48663b5902507de11e48c4c0b1231147be8f787eea42f0fdc8a986c2a42b039c80e5213813e0332908c5190325483e25d81aaa3b7112c8ed520d82ba4072905c3ed2413138c35b52078082063a902c04d011947e6352869123f1480e1a292018d5e1b7204ac055012947fe8128476a3fb17fc36351fb8d4a1b0a8fcc5fd0d8547de80180cc8fbb13343ee51f58ac647ce1ea860b082547c62df85650b46179c3d187a6a3df1ddc1fd51ed8d4a47ae34886c2a3d30c5428351e7830606c28f2c0330119478e0539010a3c300c406680110119477e35491dd8d221b12207c5cd081e0f628edc389082947661b591c2a3af079c0fe51d58d2211ea8e9c38707f11e2e3c587a6a3a300dc1be51cf8b4244fa8e6c5190b751f5e0af87d6a397439c0d151c982fa2c7a8e3c9650f2214ca8e2c6a50d6d470e2859007204f409c23b51c1a2a60fda8dfc36b08f2) (ReplayFast.packedGroup 6 0xdac46753f991de238c1b588fe8f5b028c3d653f781ba0f5c20a53f588a214fa90dc513243645da8d3c43d234d3b3e76782dd1ea9122628b8488870312141c046b98d72137435f53f38a323d7a9f8c4c9228132f61978b0e9953001c00880cc992b00f4635c57b070524de21b8c068b2b16540f48577126d318e10c821b00124faa630cc9518c631841238c6a993b32f46548247193932266408c89048e31ea9f7c1bf037a0c7a953c0a3254d41360da904ca7db154410e4901807624029f5c54903994fa60518218a7cf15dc01d81cca7cb42b40ea4ca38aee07dc64bc0350399325664a8249048a328a64acc950496325a9f1c59521ab194c86a53e180ae07825f0c33117c14f7e5ba80d312814f762df85e6a7b700cc04753d980a207929d7c05103c128de9d785270a5603540688a36a7af143c3e753d5955e17fc57b53d1a7a21c929e9c0b103254f4638580b4a20f1a9488353b9808e4ee29e7c54904414f360f780510b2e07920edc04703b54f2e07a80eea793149c294861aa78f170c10753c58c564f0e2c485a2a783012414793b8a77f014401053bd85561bb29ddcaa7156a0cbc51753b98b1a076214ec09d05394ede2c581d8a76b193430d53b3814e18729d8c7912447130491153af8a4e14ac51780d3155d4eb62d1878f0e5d4e7602680ea853b4e7414e53ab8c42186a859c59721213f2e859820e9eff029c02b80f29ebf135429e4f3385be0b84771427d84fa3d7c78d82891efd09f613e8fcb04ee3cca13ec27304fa3d229d4c16302c102de016836f20be02da9d3c0271ff54e962be825b0be94e8e2e5825721691c8e2b693a10e46179a98bc5890ad24c5c9d0512d8b8a165c321912ca74300ac7fd539f876a41ca9cec733041d4e6e3af8704a73303240c646c78c061b1a9cbc387084e0fe29cac4d502d50b9e25d86db0dba165c17681e6827304e417382caa72717142f653918826106c08d8466a71f013c0b19370a71b183c1c784128fa302143e881690b5212e41c183c2a4e3130c938538b898e109c2985389898e14da59cc6a91671495626585a124a90fde21685fd091e1b0c24884990a6248ac1fb448f8fde1fc43bb912507ee123c298414789a201e40a381688917051428d84d10912122c2bf917f031e02fc1bf8085246605a29c3cd7b1d9609247ab538584360884051826ea70700dc2ba83bb06fd4e062e5857d04b617c2754ceaf1cd218c4754537f8556185a9bec14509114dee3e18796a6f30ad41ad5377872a16c29bad3751eb63b541228d84a6eb4dd4772823b1b2d4dd611c823f1ad14dce9b98f271dba08947aa5373a6e6089c11c8ec2a6e73b3c1168f16a6e300cc048536f826e0b3a9b6cd5b048a38d29b0d36d26c235c41188d60a6c308dc9b0536d9b223b7c1178f28a6d74dac11982451d894dae6bb822d1acd4da611b8fa4a6cf0454091841490c318fc86a485b8b3a0054007836310c2022c1e385a110b524062be81cc91bf237c48088e10872236a480c43f086623b246fc90111be10a447a53659a8a08b46a053639db6363411d8f52a6c3092475f4ed380760722763cec71df208ac7694e1985b6386456085e115794d7e1818e58a6bb174410d535b80fe01cc010535983e607229abc57d1ffd4d5676c82e11c214d4e2be81caa6a3145c266853ca69f1b0495a534da69a10ec2228a16a69b246421c8912a697132429953498a1a14c29a3c50d087214c29a2c0e701ca00829a1c0fd1b911e2e3c585a2a68300fc0218488a67f152430c533d8a36121a99dc51b25e14ce60be8192a66b145499a533789c60fda99ac6a50bba47e4999c7eb21f61ada936c3cf0bfa0fb493686c2a66319ec997c5790d094cb6342857f09114cae27884f306394ca625c815b082a4c9e1eb8020a64b17241ec4e55899e0f22336c21d0ba2172c336427584ea09fc72a4e4184f23902991c6e7067e0d6a8e0c039007a12223b0c51b02921d82365c603070e0f3c8e086caa64305dc0c9521f863a487c18b517da05645f21e5d301035e06b40ad83caa63f455c370531d82f605e495dc07b00de00820cbc03b257506360c684f3032d4c6e04f80eca50b10f494253198d6e02cc92b53178b464c563c78726a627079c0ff53118d521f9a987ce5b1cba0c04722530d830606b2985c4a909720f1a984c39101c21052983c5590d114b6604392d8a5df4c1c97782db05b23892983ce011cde0b8c711517b818a45ea982c459026144ee0bf913aa607055c89c530182ae401297fc17703214bf62d192fb80ca1c0c3d552f98816118a1fdc3cf07f546be0ad91aea25f1ba4897520f854617ca897d20f0a7a129c254912ea41f13cc278833f241e0cfc36e449f8eca127a97bc5a11d594bd62ee86a70d794bce0bc8190a5e305f40c852718a220dac93852ef9c060b5c6ff52ed819209ba975c6a7064643a2974c0fd1b8d4b9e28990f9a1f245da972c0f308a203a2971c6ad0dc54b8610c92d2a5bf1e043ef877ea5bb179435e52db84ce410c13752d98b5e11641e252d3a5a64b6c96c8f11048a35ba96dc225047608e46b852d9845a08bc6bd52d3a5a63b2c6af82331d794b4e9698d5d047e3afa96bc225047a08e479452d5845a08c47ab52d38452089c6b04161826605828c1c00723054b4601f92cf8b0241d2966c009002e052a962c4c92589))) (q (q (ReplayFast.packedGroup 6 0xfec50e8793204a1a1c511917705be3eec6f354998a2a19d6264853308d219d43c990fb0f22148c28a81750d4e13a41eec3dd0d6d525e02881e6a63343ec3b585150bca4c62a4ad26304aa4042a49d2690d0a0b0c18d5491a0e61232a47c41d28a55236219896aa9171344a1e548981a20682a43c38d28a50c861908209061101c603883c8a90b0abc8a55483886610dc4c0548193a651fe19880d10fce51f627381a0a8f705148d0902d02d151e60be80c903251bee30094750df618e2a3bc43d0c0251d437d91a6a8eb18041fd5473800e002407450fd89a6112487e546f887a27045078a1f016651ba92bc4dd24ad51c60a0814900414a1e269844907120f041e48037250d51be2f0901b203e0f342fc83ed28d21f1e3b787c6a4d7132c288836b24d551b635082f385e61ada950c1bd2366028c0104f8b83224a840c94f8582f6030c0c94f1f9e3e3cc47c583011f253c7e7c28f2905fa3c7a7c2c30305fe3e12a35c36508de12f2a34c5e10c71031e286852e818303040638020a46712a4919546787221172763cec728ce08f41128f44a8cf3dec1188f1aa8cb053c09d5463894212bc0b55249894e4922a30c15300bd51762a7855725925172a2fc4f10a0a063aa2ec5b32615516e3298197040951660bd83d7015d515e0df81bb05ed51562568471059a0bda46ec08511ba504aa29c3c9078651462ba8382a89f146c268943ea89b0134a25c031011d0eae1d5840ea893135c9be8145076a05a21d5c4d726fa05141d5816892f310f421c842312f1511e29e853b08aa1bba035c4690a221e22034c069000201aa1d2c4350b420e92364c6c922a7454c1fd525f82ea497a0a3d37d287a051c346544582aa48faa21c4c5243520fe41f8841004151060a9807502d150fe9be8145287a15fc0c791c106fd50f60a29060a60f1524983543b8a2a13242988793287343ec3b593f1027a50d2349c6990d260b2a8dac5dd0b4210d41e783872369509e26984490a7550562ee85e514a1501e252853aa74b114429d84a50952105423cc5030351056e28884788267056c09980208e47092439152f58a2a4bd28ecc4c723b102a627780a8874b130c1d24f878b963e1a396c5730e594b562e593a4a387089496a46758982470a235c46b0ce94fd628c93f4870315fc1c048618b1e2182173c05b05cd4ea602793a8a6b300d49ac47bb814e08620d5c15d0355070e29487ba836706cc0e150a9837a42a29aac2570f5d0dce01683728cfb19f42ac85530c3219fc37145218a421e62993c151227112262668488a5db05549ca52df8832105c1c89326a13f14bc21f87970f8618f277cc6e706ad1a5e34b86932256183436f440f88da427a054c0a9081d3bc60c181a89c330d8c2af854d0a36509a47fc3cf272d0fde35483f691fb0aa446fc0c904d522e60968127010e1172435cf3d1eda089c7d2485d85524bb235fc85d0d7e0abc1af46bf90ba503c9f9836326fa157c2a6868b001e0d9c2ad801f06ca006c84b88dd11fa0ad410e86bf059621ac0be831f09e2064c08f812326ce504c46f8f8f1f520b5c77846bf90ba0d6447e82b5281e0d8c9be855f0a9a1a2c0aa833511721afc253816a91fb0d7c42ec54d001e0d9c1b2801b0aaa005442e82a901920d540c686bf229605f419b83390326079c28c86ed11fa425c13786410cb2104c079812c91fb020c101865f026121762a6800f0aaa005483a885d0106490c15781fb0d7e452c0f3485d86c64df42a6855f0d16217247dcef905ba3eda42ec54d0ab617d40cf885d064e17947db48dd8aaa15342db94150b6522e62af801f059a1afc2aa8015248621ac0f282f690d71afc2a6800f20ea490c2af801f059a4d542ad854d0bea21a470c88751df11afe435813d06c64df419388dd1172131428991770f021f7c35f85e51169237609e836326fa4b7c46e851511d123761b1937d0efe1f643f1910b224a237447d851909aa4fcc29d845122de1ba447988fd23f223fa46ec36326fa1324298841d280e237421988e8a5bf144c353943a90ff1304973486b827a0d8c9be887f10fa21ac3538323287921fe43f855b00360884007854d28720aa40648267212e020c09886590bd921fea0793f3027a0d8c9be887d10d621fc28584c125be45daa1ec51328771aec3f1878524e950e62ad801b05520324a1bc22104d550d628a86b709c60fb4a19c0b1031921d643a85dd0bca220a43ac8ed0bbe21d2936c42324d94df628d937ca8630ca41aa542f899a145c243541f86ce156c1b2855508a2507aa16c36306ca15542a684d308ae0f041e180870b6550ae9b59360a8530d8c2af854d09a2509e3428486a84b1ad42835423a71250863c99141a1f61dfa7edcfd91ed6189c7ed48e1899223f44769141236e1074a0388e0a6231a44988541f8c2e104aa0ec6170835506e0f981cca833505c48186031135505e30085fd1139505622c9406a8270d8c1b284d7078d50469859028a81f0aa41af540d83824d84123936a861f0c3c283540ba70a09a2804c4d706c60d942d79008a81314a4237836527ff1a649ff5247865e491a9bec4d126f9501e1b18365010a135c1e1540588a6500a3e8c4d70fa1500e1b38365241150060fa93e6a7ff055425e4f8784ae17c276bced705a60b447704ed79dae0b747c353fda0ea0a8c84b53fb918e) (ReplayFast.packedGroup 6 0x4adc22c92f1269a14744c552b78a1a24143c5843b131650842984fa98a1a3ea421d8905056a2fec0c680c913093ea6264853127e21e4c4dad0fb05be438a4c9c4c90a1a0cf43738699235a1b844c586110a3b1dfc95b8992840f26d4342419b8336081c28e906321c24cec1b183750a1a3ea295bc7e308424ada9a6c6950ac25272414c7d722e9147641582b509921434a41882924a227bc0c680c90a3949469a6877ea45f24643ec451d8d4a14745fd89b302ea48ba414c50d0a3a27d4512882918a548be1978bb780d61fac8d5482b856a452a103c19b040e418c870933b06ea275c264850d0efe1a1493487d90fc619dc8859125269210844ef882b245e279a415c6e724a1081e264850d0a3a081c4f0882b13ad081e15a8207031a03244f38bfb1361066e2868bb70336418c870836306ea1e2c7d4c685136a132429987910f26442c87d8c530f9e46ac4e2c3311389314e3bf89f4936b1a542b085530dce26d23c5c17d066a524a0cdcbb703361e2a415c77f105305d435384690fb21f8c274912507b71e149a483db08ed1e2e264850d0a661e4c87d877f13de248c629833d0dce48c44d0419b8d0e0cd48d683950992143429987910f261e5488590fb0f3e066c34886a521c6248c35086b70d8620ac41482d10bb6178c2c4846b0f15066e28684c90a661e4c87d90250f221dc44b2891b144a10ec8bb94b509360b7c7ca86bb1f52066c271844b07f2287aa5ac2df0d763ea4273844b033a034c50f54b38dce3ae28d6c6e715452ede2868bb720c643841ba91aca95f1dfc4eb51ad8a3611b426485330f2643ec3c8910b0efe1a1493489d70cf605f436f831b235a279a5dbc9e1176e242a3a0c9e7256a1d025dbc43b0a1a13242998793263252645db89b113ae52a6373833905560d5aa41c33d1df10c268e2832504120c22988c32d0fcd471635391c4a5bb06f413452778bd2158a834c4a720d1489e913808c8dbf14a437383390d5e40646f385070c1218441ec435b89e21b9c19c86df06b64cac15590dc8e9f1b9c19c835886131d3c184522f865e477a8e2c32525b9444e940898698a752644fa4c29a8fe27125fdc50d17a61f645efd10b286246aa5e9c5e523892ede49189e695fb1794a1d494d8bca02cc1f64741a8fe270a103c6e706720d5a0e9c1d30e82253446a8c2511ae2bf409e814524823084103895e95fb14348ca8bb715fa2eb25dbc43308763024889895e972710ec3f3494d82a244649939149232a0ca45e788a5114e2e7c5e9850d09921a4435487e7086610ec5db894d167b49048894afda20a2bf45ef474183a61d045004afd89920ca41a3931118512a363488bd2826705dc099900492d7038c80e4133835a027c099483581c606b23a0d14913c90eae1e3922f0789074e41a81d3184a13242868a770dea2eb40aa83ab1812409c610851b09a251ea1d5c3ab18521a44264874108f5248e35284c90a1a49da1d5c1550a521a641d58aa317be526461048e18d4a1f9a41ac1d314011d061988b7a8523129c90041d38a2a20d40e98a8d099229840aa91591512409c53e84d722e205ac491813d040f10ec9f841d38a2a23840aa915912d6314c26281d322e230e41b584770f021f7c3bf8bfb290a2bf20e9c96b11c24564343898103a61bb457e929b08ce30e4a418fe883a725ac47085150d32055419e82f903a643948ac8c53098a0d54a538293027a04fc8bb90170efa1e0437187410fbe17e45c9877f01a22fec148817d040e0c724b5c8e122b225ac37692b892d7132447091590d0e1a640aa833d05f243948ac851506aa529c09f8143202e1b8c2cb94a912d60abc15485f3039223ec2f28b3c92d7119ca57897d204e25aaa57c43b1d4552a60aa929b205201d40f254a78d320cf40aa818d02ce05ac26b83dc91c323843769495257152962bd92c8a92b0514a52818c91c323845e74bc78a361344a1e94290afe1a142b0848b02f205ec8b4816691c3132428a94a7292a04f409f814502862384a549349083a10845e354ab89ae0214a2984b920512f1ea558bc7295e52c61c493f6a95f2294a558bc722d2135ca56c38928a552562648515031a529406486870be652540c680c5017e03240b3924324a6047c0e482191d8e2cf65a89027167952ae5e59027176d529e2648515294e04f40a294a9269210ec4a654a98f2640948bb8bcaa94f0634a5194a5a6fa146c268943d2852456c01e857f23421a14a2085612055528e3438e079c0e528616f8e86a92b06340be86af06720c740518339249252541aa43dd80620d5417c811f03de0144047406ba1f6409428a84c508ee0f74035486b8bca21aaa4fd441205520d641a8998a93b0e248ba93f70fad526e2c08684944f04f49784835906a289aa40c41708360e2423352e3a7264b8c2f64835906a27929a6c7d91f770cbc48cd10b235520d626485150a661e443c9910b204a43ec48c813d22ee288c3bf89f3106a28ac8d5833113a520d619a817d0292146c2368837106a14a434c86af1bce498c28387d70b9a0f642068403081e12f4506848108663a8a6f3c5290d5e411418e49198a2a1324299879321f61e444b2877f13e63eec48c934d1bce28ac34894809f7752144d54de78a2a1324299879321f61dfc4f983350d32498c2fc8919269a274c99d8515099214cc3c8877101a2)) (q (ReplayFast.packedGroup 6 0x12242bf85f7083a4d443748e192676149428d846d031a06448e09221076a0e9c1d989d0a22714541f7916d0d6d2ffe35386a517fd27460c6817b019a05e4058857f06d22ed428a868520b6158433b902b097a016c4e885dd07de1db43f086b70d4e1a944fa49d193a2097c97750e993e6494451549d1840626aa246c199033617744e88bb5091a3aca864c29916c528a61948a29067a278a7e6c6a7144249ca514ca290fb21adc35386a517f928a688591ab14513ea61af818d1b2a3aca77cd3332355365613185f2891b146c2368bc51b2a17b434285c90b8e4184831848d094641cc28390532549383e16692ee93a32ed44e886ec9c1719eca4d4d958af215ec2464bc58a9615642f649d18a360644282933b0332066c4de851513e2245c3bf89e30fc20cf434c87c306aa1b8c14985f9234d26f64de84cd226612248e6857f0ec20dfa4decbb5273217cc0cc819b0bba3acc4de906321c20dd434286770ac20d8c94b8bb50dda14a48be838d081e057c4f149bd8a364bc40cc819b0bba4e6428a8a0b0f1226f42d084350fc21f0c31e829713a12ed60cc862110562bfe375935125712886291925e924713142658c3489d314542918b9d14422f240ba86a70efe11a426287d90fc613a43c2892308ee0dac5da49c595fe2e54565482b83a6066c4158996932740ac0c9482b899214344c489931056241421d85310f2643ec35c8bc51309264e4c5899313361a44286877f0fb2442c88946df88424d2223fc087247511ee2be907487ff1b9c1af419b8336074c1ff847b0992143409e89c502fa11fc485843b0a664fc43c889e112ca1b7a23fc9c51956279c35292b50992143409e85db065246ac3f387eb133e10742198421204a276c4ef917725b216bc043838913c211fc1e44cab8dce0ce49bc49c5a5d6275a23dc1d307fe271423d81d297f7028c066447b978a2fec3528691099211ec8748331064e26ba614c41d02612fee8d68335099214342ed891b087614cc3c9931913822f16155914a9437037491449c58992143450d869108f61f3c4e24a1b89921434299879321f61e24155948318a51e263bf86b913651c5e15a8ef88b3f085418e43ff8a46074c4f1859f14521b9c8d6833d0d3227c437086dd02ea27442fc86110d4614541958a1b19560f3c06b87890e2e1dcc0d2849b07fd167e2cf89f113520ac48a5459f8b3e0ad45ca914b13e12e5628a92508d73179419386b896ab160484b4b2797fa2fd48d590ef22ed2a4e32c812c94432e749288bd08e831d04197833116d91d063a08bfc936f0c8c4db4831a0c65242417c5790d051e8615a835e88d73cbc78e82391d91066e0cd846b132d1e2e28d850688d7066c23589e28bc703443e245db856a0d522cfc9170d221f1406889d088d7145429181d308d628a419e86e70d3246b437086dd13e2184435189d102ea1dfc50d832b0fb20f3c65584e888d71454418882f03a61a44352925113e205f419a882b122e2c9c4d482b10f161a1c510859f0b5e2d5454982d105be486c8bb8e151c1e385c2f185db0efa0cc414f910b08d61d1c36185890f412a4e5498f9496ab0c9c2f280b31c263edc6ca81971e65167e28a925113e21a943488a0b24d60dac2ce859f08ee1df43c0910b0fbe46ac3618bd321c61adc19882dd05be17642ed8e0a8f170cd491882b110562c9c0be851b0f1606547d48917141610dc05886a50d2214544de91e1064e1794a2d90e328da34743f1839b0ede0fba593c4cb258a1e2c5054a93866227424c1c175172a0cac4c149cf88da133c83190e1252e4d3486449b7864e2c9a4cac51b265a41823c5d06321c20dd43c549838d4e14545aa83091729248e1e683cf03862f123a0c32b1729081e1a883548337132428681d30336081c4c4898f0866476429889950f26146c87d874127324bc44c291c513151d0648284c90a1a263c21985310f2a1e7c3c990fb1326266c34891d9132a1a9498c877f0d421adc4c2898b0b3a17644c182ab17f6081450480312545081e0e9819b0e82248c28d84c90a1a26dc15a92f1040e10cc29887930ed643eca1a877f0bca4e644d942078992143441089eb0efe49443f18a0f224a1b9c4e79349040e10742b9911e936f074c0cd8741099214344db84330a621e443c9896521f61dfc549890d263226cc155948318a61a446144a93899214340e989b7086614c43ca879f0f2643ec3c8910b124605f419a8fcd0d2211ec35290e30d420cc435b86c3064e0b7416f859d0b3e17642ed8e0b05562a4a705c5f90cd6117c1f886070f1a1d0c14f8e0f1c161604a494fcd8a3605f40ca91ad12364c644e089ad05563ea60658bfb141216ac3c5922109192fee28d9073038e1e2c2464a09a44e08124dbc4c90a1a244421d85310f221e4c4b290fb0efe27ac8d68a0f0d2251fc4e44923924613242868687136e10cc8ec85310f261dac87d94350bca4e644dd49b7856a273c507818d17f603244db49cf867a1b9c8d68fcd13d60cac4e449238992143429987910f26259487d877f1f5246b4491843323b22454512869128fe273a491ca0f124628227d4c9ef23b227aa3a0c4c90a1a276c21985310f2643ec8ec89e10a364bc4a5746df88da146c36f87408a3b0b8c71a419b833626244c9899b102613242868fa9132a11b428d9297099e418c87083750d0a) (q (ReplayFast.packedGroup 6 0x2a6a3e9c35f06aa0ce4376448d86be0d5419e86ec87570ecc85e4357a8f20c620b8c48d06ae0eac34381710bba3ac40b886210d0e26a428c813d0be62f1475c86e90fa605f40c98d9504ca452c4f847d38c4217cc2ee85150fa60ca477c8afb2546510a3e9c35504ae282c77c832f0fa5282e7438e8f1cae0bfc4fa49a982e217743438eb102e2188434385190be62f14151835f06aa1ba44d4817d2296064c13289f19ffa4aaa4d4c5150bba0ca477c813d0a2a314c3f1878524ea28923e9c5230f323be41988b6a87570eac4d4448182fa1abc18e43ab86ae12340b885dd0c4204f424087d32926188437682a306aa0cf419c83aa8fa70d7c9078ff689030d5c34343ab93e21a9ca218bc886af12341d5835687cf101428343ab82e217741f38eb107ce11b428d814926a21ba42fb848102e2177428a83ab06520d4c77c87d3066a267a3e9cb55083a14545da8a0b04de1f4c3b687e118a50eae1f3846d0a3605249a886e90bee10741d5848102e2177428a8355052628a40be819301622bdc12a831d0d461adc3f087c30c7218f42d0926b284e2aac2ff8ae895ef188415d4a2996aa50d420e81710bba14545da8a0b1f0a088413687d30eda1f8495186b6941714545148b6887cf11b428d81490a4a4d4437485f7083a12040b885dd0c421454913942f06d215ec4e485ed06fe171ca13850702fa282c2ee851518a61f8c3b783e7079e2bda514cef9065e2682240c3ab0bee10749a886e90a4a052428d846d02e21774514817d032602c4240942f06d2444c35186a520060334151914b13cd27262bd85c90bd9120628d8a2902fa064c1d593510dd217dc2928141029211b40b88621244e50d44e48353066a42c462b8f851e3e09a4188850707b2509c2404f1f8b020964934831e98af50d496880cd28fe004493485470ae6475a4e4d43502e202c420e85dd0a2a0d5414982a3019a51fc04f86a30d6e1f8c3f0876f0f860fb431e83cf0b42315c77c83311392509c4e64c57a8de246a514d3510dd2133470c85f70282052428d846d02e217743108199145250bc75885f30af60a8c7c285ed06fe0d542ae83b3076a497c0104a29883a1ba40b885dd0c4214549139435176a28a419483531df22da47c28c530fc61dbc3e9943696d32ed4a1a92d128fe064c0bd821f28562702514cbb50f6a50d431092270bba0d5415192d128fe086ca158f1f1365282e77c9335065e0cc45b44481a01a28221d5c5f70a360eac240817d0326048c8a5899e890305c42ee846d0a3605249a886e9239a17dc31084810756282ca1a8b55176a2174a3f819302f6087ca15819e875705c43108149090247349a886e90bee146c23685dd0a2a0abc1aa83291df2282ca1a83ab02fa51e40c992d1024251fc102857324d1282ea17907311f50eae1579435176a0eac968947f032605ec10f92d3138112062f9922718ae50ba1d5c8fd1f0a08821abc48d02e2177431085150756278c4d484811fee17cc1518a2906ad120624681710c42489c2ee8eb3075712340b886210dda17744f1833d13520eac1aa82a329250eaea4b848d135205c431086ed13c61a6419e81490a3611b42ee903109023864505835507560bc417c81bf0f6a19ec8298de70fad0eae0f781f10755282e310922708ce282c8069050a92f12344d481710c421bb44f1833d055e0d52a49c5f31d6144fe03084cb0b4210d489f53438b9617b2874c5710b623ea62a885ec97ef172c1104bb7807e052a5cfcce910574d0c736417197ee066441581710dd23ae20b8cb9f1f5206644158171144614640be81931f16279409b8bb6973f0664415817121d2288e37582ab06bd05c67d48199105604f4a4981710dd20d6419e8339173d05c609e8fa9292606644158519165205f40c9803902960664415813d1f52524c28c8b2902fa064c01c8525003a007c2398137144615242a886b302e240d2a49cbf7033220ac3758eb8a9230c8c7434c57a39a0dfc839857b10b92ffe2f28b5697ef3ea43434b9f97961a9c5cf4bb7866a452c12a8316944706644158519165205f40c98bb717f6288a5dbc19910561464594817d032602fc10e8a23863e1a8c5114b298a2a148c5ff8bf70bca2d5c5948175176d2fde5ff944318ae2fdc1978ef897972f2ca488b1a9447288c4df94918bca510aa15c5e5285551fe28c85250312400c28380cd08a20f62a1ac5490ab21a127d4c19910564d4437586e91f5243a44f2914b054626aa9a6c5590441489e5e2932e9f53066441593510dd61ba428a8fa90bca26fa7d4ca2b13a6383e1988ef88fa7146429280b103121f4c1f64bb58cf21ad42a49268891b3ea4913848d0a3206440bc818d0bba4bc45da934d1c1e3ac29eac04d0115383e5e282651c1d4d365da934c9df31a9477c534d8be64ade2ee8eb0a19b1ba419e90cc891b3ea424692b6976f0cbc5ab8bb716a14cb613285f2a56f14649788bb521d24ad637492b8a1d3145487452a38d4e1a94567526b8fc61f843b787c307da18e41e793d4a4bf080c0ee8350a47709842f94a29866a28a2918c1fd292e0812914d32b25e13ea60cc819b0bba2ed47d48bb50332066c2ee86ed244e3ac42f98bc5031a09946ca835506720cf416492eea44f123434351c5806245b612a8bfaa23f15fc4e8c03d070526f65e2882e891b26f424684cd2266) (ReplayFast.packedGroup 6 0x4f40be819327e61bac37484d50a764734a3c8121101e16e40e483dd15d2217a078c07f292a1a1c28c92f1028605f40c9812509aa14ec20e93f30dd61ba4292829d06aa03c419481630112020c0398207238a1184881869f1f0a027c05185f30b5a1a8c0fb9455135317cc34388fb0bca2c6a351c13d02fa07f483a854b24fa0c7c3518bcb0bba510c5d98b61179a26a44a445ad83ce0e3c2cb841a853b0d4c1578275a2da487a078c4d502de054ca4a86870a324bc40a1817d032614ec9f986eb0dd214940cc80f10b76509c935931b0c364c2c2d685a703ce07ec83a932d04b2088c6738dc71d6a395c7588e6b01fa09d42df829c81e30d540b78153097212bc978814302fa064c8e2880f08c21a7c28386b301e23c7c20d40f18c2e424c2cb820280ff4fcc37586e900fe03c409e814515912ca62a685550b652c065e2869d145b151c7d449c58372425c2a6918c87bb06f49b9819e81e301fc092851909aa14ec9f986eb0dd214940b5816728c6053c0a982c701e216eca1383b5077e02049be8687221e063428291f707ba4a84815854f0aae06e42ae85ed0c2a09a458089c51dae3ccc3118e1687bb153484b92ee81e313540b5815302ce01fc28c853b031a0484a25407f824a146426a93f30dd61ba4292807f01e2058c0448073040e0f747c282a3238a440a1eec13d28de1a1c2f98b29292607cca2a42078aaa157c34e946a81e3049403f8143027a51bc28c84d527e61bac3748525033205bc07885bb07ba16b41038a2c9bcf157c2ad8367284928b63438b2920ea1de62f9945487bb054c25781430ef2504c985902b22064b240c98f851bce47da078c4d502de054c0a193f30dd61ba428c853b0a4a0f744c98a2d101e40ac881846103263e140784a2d8a9e155c2d840f1897212bc8fb80cd1bce027c0789020932715342aa85b0901f05bc0a986bf231e264a1eed3f30dd20f74103c2a3040d0f763bc84d502de054c257814327e61ba428c853b07ba081483a90010a9a379c815947f03250f763bc84d502de054c25c814327e61bac37485190a7614941578461296e1a7c0c983dd019a4ff404f82012262106a34fc36707ae440a1eec153095e15346f3910307ae141a03fd46f0d0e4fcc37586e90a321354292816b02ce518c9219259029a01fc044837d221e06340b9850523ee0a8c1aa91c5065240ac2a685550b623a6475593f90d3e1a945164125a7e61bac374851909aa14ec292815522b24bb40b7868702864a8c0be83352296064c0928d9522da0c5c18e81bf09fa140435992c307ba509c03a83ad077e12f434d9037101e3ac475a86231d55203e9f986eb0dd214640cc82bb01de3e148818903113650ac40743dd824a51349ed846107ba0044029869b019a4dfc20d52c3866a452c8b68317037e05f418e915902aa4a6c15181f303f2497c1ee80cd0b0a1a6c00d9032a5474fcc37486eb22b24bb409e92c31591404e0bd84ff02aa515ca35901322052b265808ac9098a1774951921aa83b3e148814b0196022e5456652c389aa4fcc28c853b0dd21bac9768143027e05540b791590a4a066494d944500e61184a5a91c5296e064ca4e941d0be6033496181eb0d0e51562ee88faa5875154a5c90032586379c2d854b9a8aa07f48018de720e952de0bd902b25ca30daa5ac35303de525aa4ed3f30dd64a6c28c84d50a76511423091590dd24bb40aa816f00e604f40cc91c5165250767c292e5220630de2aa83650ab60d9ca0e4ac995f62e545644ae98b422b8c3cc8ae897cf2f9c5ca8c36a9270d540cc8350a38b153c2ab81bb037216c40fe4ee7800e0332183d4930d0e0c1c75c4bfd813e26d2593c4d7011d26de0aa82f889d3148c0ba86a700d50c1ea49868709d2074c37685dd060e05f43e983390d5e0c7475882570be50c1e27481d30bba1bb4a49851502e226dc194833d17922e743538307288526de1aa8687138a04f44db82a315f2131490d86a7159526de2f989b71f6d27160b3818d1b2a23ec4c1c25f26b113a6a49868702e21b9c274898306520cd4a49851517a21a948d587eb204a43ec35d82df24ea2f224dac04d01d1260e2ed835505620aac32d89830286072447d85e5033d260e1aa8167031a471491444e98dce524c28a84e90652260c1838bfd235626d43f5430782ea1a9c3bf83230fb21d2418349838a2a260c2628c55172a2fd24c1cb270d4e494419190f918a913a6a49868706aa0aac37384e9138a05c428a8ee7253604f44918741164e49444c1549785f20bc434a82cc9dcf0554924816705f207ac3a08e1505c23b9a982c0852609524ea4a8170978f4df40a28bc6a8df05149be8167011200dc8d0543785460d7aa15c0d1066236ea935c3b50766081491cc0432471497e1be924b241f01040c651ff86fa0dec83980370aea08128ebc6430db51dce8ff8772a22700fc84b50cb8722008285ec3bf0b7141460bc82ce9e3f027c0744de78a92152c35a4c57826e0b324d4c5a11351314e839942e976b50bc33b86850a8e1a72346c4cd22661a342444b6b876a40b41bf4b698312141a1abc33902fa1abc18e846d0a36379c294835695ef02b41104a9b871a103a514c54b2195282e11c8efa87df06e40de826683bf06fc16081de87d70fac26d83ee93e3065c0ca45e38d22178a148c6e906720a4429e49a98532))))) (q (q (q (ReplayFast.packedGroup 6 0x2e8a1d2c06b02da135428c853b00fe05540b5816f027a01841fa8457288a116c1d243f580d605b470b93f300fe0fd437743a595a20e9456d43f580d605b40aa84d502de01840b58143027a385c28884c508ea146429d841d27e601fc22a844f0c9a1a1c8bb877d0f061e043b887650fbe40b41fa807315aa0dac1d083871192232c3624ad58a22131409e91770f021f7c46088c30d8b2f4c8818f8505290fd623a837d00c21314047804d15a20dac6f68fd507421b141fa89588d8b1b1456a502d92c211542278c0b0ede3072809c36b1f99385e70b816d00d64fcc37284d50a3214ec20e852500fe404c5d6849d128a115c5d150138a2213148094e1780d605b426a85190a76107403f93f30dca40b45d6849d0bba385c5d1449d8a220dac2d0849c9c2f509c70b502d82da01ac9f986e50a22131426a85190a761074292807f2027055434c940902d605bca2b813d202645dc3c187810eda1f7c81685dd28864f4c92b502d8d722b6c14a807328393f36262851108ed376e6c28d1301ee376a612c69b230d215612c8bfa84eb088c8fb416d80fe2eac03f816d00d64a6c56c416d80fe2b645d5807f10aa301c21b84cb0a2a01ac13a8bdd02da307c343836b08ee12743c085a10fbe309435c8295054e47fc7eb8fd118e71bc4326885f8d320d0c931416d8a3613440a291a1205a05b213ac8550a2a01fc17d81750efe1f644b28b7904ea522224ec4cb0939215642a807f12b905b60aa816c8917135c0a2929728824df41b1848a90ab01fc28a806b10aa04f40a28143183e49d43be87810ee21f7c35c829501922de442f84d7010a20a460c83dd184a2a5e156930490bf307c3438c0706fa4a7a42ad24315b120a61c4844d28a51f9676783c6891740ac24547c5a6fa146c2688145287a50a42bf86850ac24a5ca4f848a8ee71a44912476f8a2213141b587730d891ca6348832f0d52477437dc7ed0c7b1e7c350406b80fe01ac18345e3818a063229cc4d3089214e2272c26904ce176486c449d88ee1e0c81287650f9a429a1f4c5d507b1067621283e88223113c2fb406b8e52243c2f18a010bba1bec28c8729121e178c500819d0f8a27f426985dd087a1454291838908921dbc4f4817d138e034414c806b02221dac81283ed231249d2088c70f0f7e044454b863c80d71394271849d00d617e43df91a68edf11a42ee851509d23f343df849d0bf21dbc8d347c58bc628042ee8729121e1f1437dc9fb01a61bec4e347c58bc6067494b846d09a6207440f84490fba1bbc42f89d8893b0f341e789fb0892496a0cec729121e178c50089f70b42132c2ee843d0a2a271c06882990c7a1ef43df87c112ca43ec3cf86b70d42139c24e819c8edf0a644e345e3a3161ca42f146c5886e0f3c8e445e3921e178c4f489c70d8a280c3728aa313b11b164fb84370996145434886a506621b2c36289fb0fd6113c81285f722c627f22f1c90f0a32178c42a8a030d221f1406889c68bc714644fb890f086e1a9c0ba85150a4606644e380d10bc6280c3728ac113f603bc1e7838718e644822f1c5e3121d1ca639489c687f30e1c1e784350fb21f8c3f087710ede1d9c3e183f907da41dc31e80cf0162018414981268e5347344fb8729140210d42d085dd0996145428c87e502fa411414a82970c7a1ef43df877107ba27ec22885f7243227f23f2d1cd13ee1ca450084350b42177428a89e902ea0cac184829501921a9c0ba84cb0efe1f64a3688291346259424e8061054a4b2a394d1cd13ee132c28a872914061f944fe836b08ee1df488591ab0662271a822c51928f140de26691329f5312648444ed789a60e2422483c29d9f0d948524e1796b62e9c06886fa996f1dac87d920a8df710f414c86fa952f167454b4bcb899a47043464b6189a61464a234b1b88920e24269927b21f92c062bd857107812ba606187d6959310f405985e107d92b0637292a8938b1a6436d49a986562df246fc60116ed217e34c85190a4a45d41c4844902be1f5c29c902b07ae141c366841290ab1b948aa48298d6e51b43f184990ece0e8a407c4510bed1fe61128ee48fcb4d442fb845b0ddd1de65ed8b9518451ca6372914e8d47411418c45b18ae216c234fd04d008e1ca21bac37500410c26353851506111a7606490dc8b5b0ab446f43dd8846035ca3a43758fae077403780e10722017a183c07f13fd0a762a785610d0909d65ee832b16f105c62a387e4824b133c870906306ea3864a1a868524d2158433b9297024a05ec81581638fae2a6a092d297099e146c236818f0a0e400c41483d880ff05c403f830681e315742f6826880ff049428c84d50a764fcc03f817d25e2064c0a180f106a6048c13a40f181e2146403f92f1028604fc09e817d0326525409293f30dd61ba426a853b0a4a148c1aa829d0b5a058c10383dd1f0a2b0434e8075075a440c34f81b925b91a7634385b908c2023c57483910d3e32dc25e86a3212e151c2a5869c8d4732dc13488fb1d9e0c2c18886270a0e100c76b469f978a4a9c58082cb097a13f418f45ad8a4601fca4a80f1053a14649788143027a049426a853b27e61bac374819902de054c1ee8f85138a4b9434f85b908c216b461b8ae922063b3c3fc829910a91a7e0a1945d24662ca4a0945ad88c230dc42f910287bb1a1c0e4877913510a7628c92f10286) (ReplayFast.packedGroup 6 0x52148a585db05520f6c0cf4469824a0dd40be879906ae11a45de8c2d0a1e0cd4a42914b0bb60a4c1548c431192427c2ef8b4288d304941ba817d0f321a1c1ab850f09921b1423485310f221e4c88590fb0d722c5c15487d306aa32ac19491ab17991b1619a94852296176c15481d30b7217cc2ee83f51fd911a62198bb286eb04941ba84d7010a1f14234848da4a645c409e81430972523c9f84469810a135c28784c924a645c40a184b902aa514c20e85310f2643ec3bf8b9a86eb0d5c28784c9024a1234362871706ea2e643538323157a43e41e6c13d24850dd6234850f099205541ba86a706461dfc92890f90fb21f8c09e8a21224a490c0b583cd0a624e2c29784a5083a2bbc578920915d50dd61ba93f1027a490c563437591661afc20e843f084e2fc45f582b5158e020c921812f028604fc06e83748e2f2f8c353832321f204f49218ade8d8b143c2649027293222c4457871705524e64064813d027e4fc420e842102622f94362812c8e2f2c8435c87e30f0a457409e9243158912361ab850f024a12349338c2d17da1dfc9288bbd0fc63114892833d0a5e1c5c621448d86ae143c264812524ce269429887910f26442c87d877f0d722c945cd82a906aa1234a41832923562fe24d2c43308722ecc5f381d310470cf438b4495856a116498280c50fa10f6e57e843903a50c1e041830686af04941ab813d028a050c09f83db092a4fc48ae841d0f021f7ca55841d104623144638c01174a10fc2138c13181a2b4c04182b306ea02fc0984823883a143c26490270872108435c88c11186074c6018295055a032482081310d8b03748b44495981e125460286c51751125628784c9086614c43c887930f2a1dc488590fb0f3e1ae414a8ba901922b5c0418495054a04c4610876f160a308a24ac2ad0262049c22980cf11fe305a1edc50f092a4fc48ae87810fbe1dfc5eb86b907b610e414a81d301922a5a24ac50f09922f6c607877f0fc64494298841d086610846028c1709ae0214a564357824a494c09284c9092a0d5c411924315a5208e28784c9204e490c568435782fa1e649cc82950a1e303c1ab86b88f331f14a274495824a2f1c24a924324a62b4c1edc4690a1e13248138bd50efe13a43ec87e30f260f6c51044958a1e13245ed8c0f0efe0d5e3f19253224a44a46024125824a05b450a419b82da3042092c1250a4612544d2813d10460d5c0cd8a1714261e6450c8339227e0d520cdc1990336177421c943b134e52144f04357824a1254411817d0a3651e40c985f301622e5450b89b9064e177c7dc83570dd92e5628784c90332066c2ee84390a6232dc3c949cfa35643bc8ae49a5824a12549cc933b0d0e208c2f989a5142e26e419385df1f6d26960cc819b0bba10e47db943b064e26ea411c1990c420ad40cd914b13b912560928495134a28044fc813d104610e49f889fc934b12544fc813d0a1e132441189fd204e45749f889f70efa1e0420e842122161f7c4fd86b9052a51e427781c324b6280c2fc91ec9047207c40e850f099205f428d917f028251e414a86b90fc64494298841d086610844ec89f713f60e249fb83751345125640f850f09924e6414a89f90d721f8c89287850a62107421c84330842074c4fb89fb13b2273c4fe8fcd06d24b644d14307856604c2092c125060e2852092c495060e04920b1c5030325049628784c913da1dfc92889dd0fc628648928785067a1a645ca8a05024a1a1c509847722ba0da409e93991372058c50b85f30bbe43dc7e44163a5b22692092c6990a5220944118125252e058c008917ca27f0abc4d24b958a5e4e2c50b8a110dce46fa3c4c3250d7912564fc8307892a0c1c26485150332066c21c85310f2643ec3c482a90c421234a57449593b20c1c264851513d205d45ca877f14061f643f1869912ca44942988439086610840e989f713f60e240e18611079a140437187b914420ca40678495034942fe02c90bea267176c376835880e33b3c038512188422f6287bc32b1395438604182a502de08140fd81532521406e277901aa1b300ec051825927d60872853c06d018204b2852c54d00412ffe2ee8bfea12705d4923506381a603bc6e4502d8bf2217a7ead00307b1385e04381309bdb015c0744ac19582184422784ef09e2104c25b86da98e7107c9224ba789921de2571d18323c92b562898387099605ac0b7813d00c249d487b83a291932bbc2d08ade8f83115c2fb4163a52e058ca3847798a1e14ca3b7caa318e61bd23b3c61924c5184e3e0863a828f17dc22b84cd02aa051a203c407097916c621a849c87f310848ce43a58c82498a03fc61110bd01ae035816d09aa01fc0a2937d0a3214ec899857f16d6059a03fc3a502da01ac9f9807f07f22f6c26a85150ef21dfc3728ba90fc61f7c61081550ece1e7c56b929b180a44fc0b743f980fe0e94035816d09aa146429d86870a2a16c422b845108b641146028c1718420a5426585a10bba0fe435c45b180fe0e945d483a500fe01ac0b684d50a3214ec9f9852502aa1b14602876f0dde30842308699068616842ee9263080e184c25e8eab0b6232e23b7c41d0dca113c6118c170d221a941e78387242e180c5bb46c5a5362b5a1fac5a115c50e96035816d00fe4fcc70b86ef00fe0e94035816d09aa146429d845b08aa113c4a28ba70ede)) (q (ReplayFast.packedGroup 6 0x13241548131083a049c06781670a5a1f4c53386bf02862a5c815819306aa176428483290a621e443c9896521f6069427386b694cf132409e86bf028640ac0c985090a621e4c87d93f10efe299a3f2d32d010a135c46e87e5029e054c060918d8552049c9cc8143271646323f2c08509ae05a40a188dd265a1f1404282a909ae1f949bf8c6b078e0e34064918d024e4e2e0539188a6ff4cb49bf5387864621fa9bfc08509ae05a415480c910ba23f409f81272402029c7674a978552032447e918d014e049a3f2c7e50aee15c442e47e5810a135c0b487c52592425c3f2838b078e1694516885c8fcb021415484d702d21f14964932d019204fc54b8127231216cc05387e4a65b0aa40dc81bd0192099a994c1b9037607ea900d08b212e15dc1e35019868a060c90090190976478c0d840698ace0e6c034939b06dd082e10592e5a0f2075a96ec01b003200448be5099a13209ac0e452cb82a24462852c1b9214a425a961c67b05914b06022802501ee0192951c5650b160e7431785a28e57159c826836f0eb21caa950d2db007e426484b826b0a92495e05382209ac3495c6b04fed8a324bfa25ac16702de050c25784b502a63fb294fc52b02ee44a22f1c1430bc54a463749350a4fb05dc990921303513ea688587710c063ea4361527b8826105c1c880e8a4f3165c15482af24eb404400881e4a4d700d40e75269809209e40ec525982ee06b292bd25724b208e411d8d90a4b3495c6c18245270d495e1238249047a35ea6b0d2571ac2357c12593869ac309046b052579da2359c11f8ede8727166c1c952538ba6086a928c1512051493e286843b0a69491e28f850d249d491670d82e11df948f60bb833726064bc47c59321029204ca91ac6990dc5489607193a509de13cc20a9219897206a2144c6af0db508362e18289041948260be90b8a3ff00942b283e523ef0e6c1b751e5813a082a8ebc25b08f5473e16382c90026472e2a981e6a04f14648b74b09a6a21ba414a4b078b9642d2432c9af10ca2c0a51fc16f06aa01440f781e490cb219494d819e90cb45645858863161a142c2628b07204e2c223c3c6e906b113862fe91f9070e1fb490b84e10f0d218e296886510c62c24035911b147d428e28785348153140c0544be789822f9a340c6950d01248e264892282b7130c0ad4af789ae5102396c6470e5917562ea8af6a1430b9418590a1214608823c3c4cb0f0d4726218923c90b70d9442d51c78986473a365c41f0d9545f63b0917ca37f055c994510988d244228cdc50f28421de2345c67b0d15125e1988496834710bc0d193b0892f259424b80d128f90ff6069842f233614d419487910dc625943b885f907f943ce26082df21e5068e21781a2a33b04f487a519b885e14d40d18790a31309ac84c8266892f442c4b28331092e2cda6b0c2431ac12ede09b8bb683bf0b0c0ef449b8662126a8c3c47308e20b2a24dc6a50d8e126c3f88493224a1de224dc6c70fe2035c8e541a38ee2259406981a30342126c8cd517f89924b027d4c4211f510e8e2d083a2a2eb1134a58485580762152693c0f71a4d2e5e1958b96a2e31abc0be8529063a1a8c86e84ad24c545ae3bf8bd6a2c714348e38afca28f0cc48d551458efe2d9a89fc5e507d944a62379278a1ef08cc78e50e38a1e1af284fc4450a6d3fb681585069d173a2c4aa844518113f362d086369e5b3edc796822b1eb13f2632c91d69f6315342af86889d17110421f895e996f143c8714bf38c221bd25f8c17d03292fae81186bc97cf142c23b47898d4e177c3c44b8b97162bf45f94a45896e017a1fec3fd085e29125f2c29b28d12f8e29b8bc78f262ee687d8b7a87fb126c1fe4b7b8a1e1dfa57ec17515f92cc6293938d1643158c819914695fb03445984af1871e1ee256ac5a507892b46160813a958b45ac8bb4abd895e054c8a24abb8c062dea510c4a724691a5e34b86dc934f05f49f749a584623922478c4211d490e8e03083a291670304093438180820e02457c1dd00bd20a625284148eab1d54397479980d62bb238bc03f03911b160938131089a03ca24ac06b1409123675286d51d1511a60df81bd062d051e01f8b54824b04940a3846913f2303c8e68c01091a2e9460985a109aa05548cf84d5083a114456a8c0c891b135422d919e87430e1c20f83a0828f049423489f9028e2e92234c12507b714b403543cd81c203021bac57b0af2121a1abd0b50259066e605833116e105b621080d707f504961ab816d024a066c8b88155177d066e0cd835702da0494617926718821a1c1e6837517dd0f3628984cb0d4e0c8c87c813d24862bb21bac6c5177d066e0cd8357824a0dd40be8799079a135c042848d024a0f341ba817d0f320d5c1ed917102aa2ef21edc08509ae05f43cc850f09920f6c298879321f61ae49299171028612e40aa9453162e116415487d287b7021426b841d087210840e982b5092a4c140a1813f017e514c41488f11d9d0f36092837502fa1e64343835708d20f6c36283cd27e204f49218abc879b2ebc21f8bc11956176c5e1832923561fac8128abd079a4572362c335290a452c2ed82a90b7223247d88327033d0f6e28784c9204e0f6c36293f115fa04f49cc8b108d8b143c2649027083a10e40e98cab056a176c55d8bb90652020c77c81310bca032458843db866a) (ReplayFast.packedGroup 6 0x1c7606f917a8e331c743f987190eee034c91643718ade0dc443781b29d7b46bc25e4d018d320be2615c2af0106049a4a6c603237113761e7894c89b7132421384db272e1dc43bb87910fde14c426e91dc89b7132434884e309b61f9a164c5590591308680e8015003603b25ecc2a906a90c4e18991e8979f0a4c1aa4bc1872a0dac21b8d5124963a4a5d6c4cb24dd29862bc85ec8b9f173c1ec4931a7e6039c37746c78a1a108436348a782ee0cdc49848a593ca22944538bc1175a2f3c035911b14c12eb629681d317812b6e919816e959f122c8d04a3d959e0cac1968a3c959f28cc1988ace94ef4cac99c43af897a0ebc0b748df837e06ec17848d58ace47da3f0c1830d5e0d1418e479b8b1a170c142935e8f0b42343988c2b0a861e6a371cf350736340233cc39b1dd118ee8c38ffd0cfe141a309c089205112760a9921487cf4a6c520439f8d0e3a1a0d5c13d21f1053e09e818c81cf0f9c9cd841d27e61ba4372852d01ce04748e6845120aa0e7c33c40e78a5a4fcc9cd85190dca1ba41f380e7089206ac0a7806b093a45940a88a5a893b4a6c81f414f81ce4fcc374814e8357107409e8145029e01ac24e8613079e06aa309cc1b14e2305c2ee915128861a9c5ec449d92be247c48a85dd22a2510c353895083570a4c0d587e30fc21e143e1915d1842237c8d341ab8a2a12748a8817702a240740d59145019e51dc5d6449d8a2a01ac33c92d70bba13143bf91bb14ca02c499c414f974a4a6c56940e789aa4fcc37483e705264e6c20e86e50a3214b423088d501ce29dc30985a1029e04f40a292d7093a144c8ae87830f021f0c3ef8ba50c7640b48b5414f8a324fcc374939b083a14b4309814f25ae1274289816700c2471c3ef92f122d5184e600806b14d9053e26a851927e61ba49cd841d07ce0a4c294937d029e51ec7ea943f06d205540be83490dc617e45d185a124aa184a028c05127b524ae0a881a887cf24ac75e93f30dd21b9429693a10cf20f9c56d53a182ee06ac5d6894505322d6a56dc95705322dca1f3c06b123e0a6452a40e78a5205dc8ca81510352039436986cf07ce039ca358473220600840c7803102d129de609806b14ee05dc0d58bac92574fcc37486e509aa14649cd852d239a23544958679239a4e6c228841d073d26560a28fd502cd0e7e0928a7114de29b41e783870bba14542d884cb0b4229cc1cf836926f9235600688c1118a23548d085b1119924ae2948177232a459c36791288cf3304c0358a7685372b6c14d892a80e7054c039816e829f14649cd84d526fa38640a2948b238226543f285610cf2053ca2452d7981e01ac539524d923e01ac4ab46e3a49a517c371526589aa48da8f7cd4701ee335a82fc5290d9a400c2e685069e234fec4614ebd9e22059c0a28ebc80c71d7c38280628177417c05d51c3873602da8d9c52927fd42b60bb8847108a40aa837c15315413c467888ebd1fab146426a92649e234e6c1da937d1d793b7e7ea85069d7b1a1c7354abd846e3af20a7c51902a6053c8d9430386060a045ac414f829e2af22e6c5cd08060f62586c665057926be2ff860316950f9e0d383e690c72c3443189ae9d971354a2245919546494c9ae86da875316441d485b8947f28fc96b91c31e2128fe7658edf04563afa0c0c181035125fe0fa906e92fb04dc7fe83350599167e01081870b3d25c601381db215a3fea4b3c56d04924e824adc60301aa47bc36149538bfa10c435291a70f7a25263b8910b21121264361493b8bca17745a849318a3224869908191026700e40994915922a256c3438fbf064e24eca1b8930922b252448a868712b6254c0aa833506aa24844bf91ad10be1a644be82f90b2e28fc26b89670b423aac0f885b8924324844ad8953066a0d5436086ed056224c2490c95b12a64c9c490852d12e14e9621c85348e971fac3a58320a047408c9a44953a74a24844a992eb12e301ac4b853a5929245244ad43218d4e0c82363c603079e123c36351d58992475202ec05d03c911c623884bca73713548cf4341868246529c6c15300ea40a29c5cfb91dca08c47975247a59a460c076507f88424d2492387908a8b11a43578699063a41fc0c3436186c2151239ac7350f354dfe36a861a9dc70f7c1cc836e9db313542a044478c4a0fcc2234e4b9c8239ec17e83031c91390617e83011c9508462e0821084ff09fc7348e411b8909fe76c827f051e38e276ccdb504f636c249bc93712b938460088009011d0b6616c937f27160b5c70842d99c1a3b8c16c8ed8a717384c9bfc2e305b63e229b5c0fb1a8d4d869b0936b049608d46ae470d8c4a4f7206cc09d218a036438687388e5f1cbc39d935f83b20014107532d8a0a06c2954c6eb2551494622d86eb0a814896026931aa31b05fc0d450eb88a24892870d48b26fa15fc0a2851b09a2059c5b585f69d23051426890ea952f051499d4a879d224d7c73c4a679a420e6c7d048dd8036003c06640198032003406647e58afe48823e2c3d50835139e31586311fe906960429029029e4cb40a981a511ba030426b918c834b02140b3813d205205540a984b924a2069499687c50552135c23f90e1038a514c22b80c90d7e40ac0c985090fa6139c543806b1881139e26291770f021f7c3bf8b9c834b03243f280850f8a059c23f902902a6053492884d7265a))) (q (q (ReplayFast.packedGroup 6 0x2c860d588d70862236435485fd23d61fc48928b212146234a590c8d7035623642fe86a923d61fb43b187ef0eee1f0c4ad8b611185256e21884cb0b420e1c5ae477385f606ac59088d912b61dcc28c8525001e11bc00a90ad1bcd256e46c869111a610bc46c86a9118e0f3c4ad889096432c8446986e527e6207a590c1ab085e143c40f90092846230a1a3c34721ae057499648f99f52224247bd149114923d673d8e411ce123cea06936091cb054461043a18eca0e82465c5250a3205f4894482782a240745908c20835706ac465480b8a56060c89441ab86c606ac9be882683572df447a81ab0a1e1324479813d031a239447b874f11f21a943488b7f1016237421d82ab28621f9a5bfc6bf104d23de0d58b7d11ea23cc09e88e5031a157c2a686830ab623dc3e985ed087217747f1812308c523ce4798b7d21ea23d25bec1ab06c6157c2a6851905224bc447c813d0d0a50bc47989cf0a420ca447b8b6f8dd60d6245bc517285106ae45b81ab11e6157c2a6868506c650bc97588f48357131400f855f059a22dc28986a7064606ac23a8fb11c260b547c44b6d83ee49aa5b2d1c723b92d8e60e860116f92d662f5927684270ccc8678212939b160434548898ab22f14a05418f831e2cea19dd16b1aa5063e444833b067e2d640c78b6313aa17dc22489cc96c717dc269852b02a248dc1d683b5176a103a4e6c9cb266a27320c7c18f067622925acc18f0676229419d833f16ca222419491ab0fd640945ac915d027a3fb25accb870a3249b4a138b8c91132d64444818f067e0ca45c18b8516fe477c3f590fb06464bd25afc4c30b421a825aed1c920ed2d6619d833f16ca063c19d8329114a46ac26586910b421bea444c33711112d2e07c8cbe968f12a487f4b418a3214fa26dccd519b20c0466d418f96761bac9f98b3b0dd64d4426d81770a3243fc95484a9203a288c5a09247031d2d0604f8ee72635127e1c3849f07412cee19b833f06522cec5b791d516d92cee59d833b067e0ca45a091df16c92d0628791410fd52cf63bc849123512cee19d8b6289b7136c19d89c29117037c8be488986762d6226dc88902a20cec19f832916ca222c80e896b167a446c0678b5f16ba136c5b1488986762222590c4d5226e4e6a51fc327147d01e603c8166962b4abc10e855905952b062aa8a4b83ce41224d7c5fd129124f60e98b469103162c1054429870e10a42fe933723d521de0358b468d971a4435486ca90e31b94560471988b617da1f3c4d50dd643fa00cc93d10e200649cd841d0a32509c8e6852d110226bc58a83e7149621dc38c909300d62c8a43bc87716810f9e1f3819e935f14b43fe87fb1676446c48e4019a39a14b400c8295264e0efe59d891c803322040be8519284e47348c5939b01ce4fcc26a85250a5a292c14a92f1152e17cc34381430326237400c80cd17f602941df921f06a6218c9da8299135e39a21dfc15525360cd481481c9063a0ed41df84fd0d6616146128b209497039c5258b48967701ac49c48818a5a462c5a38881110601ac88d8a509497039c2968887110a446c43cc06b14a521de296887910ee446c0358a4a962b05440bb901d25fe064c0a19212951b4e3498d4873a31624c2438c87110e624f4296911b167524f614a92d723f2452458991f909a614648c591cd284e14ec20e9149225e14b458a8b5716962a3449e86a5079e256c4314b15a25e27048a48519162a49b634886a50bba145493680b1264147e6269935f149214648c590ff0a2a509c52894150dd2292c52991f90d4a4cca9afc52d00d626e259dcb3b148d4b5e96b8a4722922c4296bc52d167701ac59d527da6824b3a84ac1bb037207f21c9d095072549be1b58e7ca2ef144c8bb525b827a50ca92ac5530d360b3417a48d5805223528bbc4c322ed48b6239846d09fe3e2a90ac04106f947fe225925aa3ef05dc990927d007206424d2c3e30e4517c62e286450be11f2693d80ee80cf17644d2806723b91bfe20a861e80cf1bfc03382350bb2088c8b287c91cf947a62c485a30f4a4234142904c80c70114014856b07323b8c07f8062936f28844db4e37844638da847c4d1090d1bfe033822b046a26942ec822323ba459472e803b211e07cc0fa81e919b63a0471d872b050636e404f86fe8e57162c1cd80290ad61cac82685e12759423e2ec89a5211e47728ddc03b230f088c0e4508f84463b4c8b24e57844640ba033c5d9134a387c0338e569c6f15dc5964d4f806a0722437c22326b11fce1ca92208dff045406640678446423c2c092cf165a008c02180350dfe21bc8dd897f03d21fcc8c38ea71c7e162c02380670dfa076e84681da8fe708dc7268e511c6e0e6c8ff80470ebe1c1403346ff84461fcc6aa8d4f197e25fc0f4856b1aa6350c1cd858b008e019c37f87050eb21e3c1b785e10b4545968b28d4b1a8a08d46aa51dd9c3e38bc11a8e24a38f471c4d2c2471349471e729822d1d0546ee671823719a946e601a941aa343468470f82451c914686119822f1c49461e753839b1d2d45ae72882331d0145968b28e5304663a0a8b2c24b046e39228a2c2291c9143e66a582271a8940fe2ac85f49fab0e540464f359e6a3f5472982271d053f56120822b1c913cd67228e67046a3972437c86f04863ba611b8e4490df394c1148e668fe7351c6aa822b1a89) (ReplayFast.packedGroup 6 0xa440fd817d040e0d6c075851b032602c45ca882481d7081c1ad8305052207ec075800f003e06ac4748b95016248240c641ab835643d409e818d01622e5445041ab82fa003c2ad801f00360cd47c5814b26564e6410e40eb8abe15343418207033206ac00d801501d611bc42d8dc686b70a445da8206860b1afc0fd8a970522081c0cc81ab003600540758305101a202448a850f09921b0c1e786df27e21e443c9813d22161dac978818d01620fb42ee87ff03a6451c1ad8810860b157c2a68a970d0611ba148c1fb040e06ac2ad855f0aaa153429688cb16c21abc341829107ce18540358eb511da17f4477429196c207ec28c817d003e3e2a13fc20704fe01ac463427f8a5a081c2ad854d04fe1bd446b81250bda231c231918484ff14b40fd8207033206ac00d8555002a049407586c3114637246df86f10c9a199442f81e704fe22420fdc1fb0356081c148830507ba22fc21386eb1176126c446442787ba156c0fd88bf052206ac2aa88bd0dda18542fe8b610abe15343418eb487bb07ec182881b0856227a182c1fb11590a46182829103f60f7445d81ab084e22c422c88f11169109e0fd83dd1176132410381ab084e14dc3c88771106e22d21eec55f0a9a4d444f2429183f60a440fd88bd040e06ac25988bb099222d41ee86de8967134c87f4291852222f2182c207033207ec0d5801b002a03ac40080d31b910a46458899325ed081e10381fb1036081c1828833040e0a44254800f003e146470c814b25e10a4614882072272207a103c2910a560544259861f0ece135488282068ecf0a442599327060a234a30fc29122a212ce148830503f6209c45d44298eea1fb4214430585220c1425986bf11ca12ce0fd881b066e006c00a930d01da0cdc259852d10163ec430f85db0ecd187e19b81ab0ab6155490193790c3e50647fc47678ab615543b386ec901744e43fbc4a91c311b0e217842110110c160fd8291115a0c1446c84c90356231c36f86a511f21e42182c6af1016146c2af854d0d060d1429681ab06c60d948ca914d095212ec90191270dea193432383c106090a4600f800f002a006c41f884703f6210c40991ad10a60cd40d58291109e176c36187f6902706ac148884f10a210b41b1881326fa213428592230f261dac4258821079e0fb492d93f08523211c0fd884316c2146442692f1052204f442989cf0a420ca45b788509147034c42dc0d70ffd20f6210850d09221264298922b21110f763c8877107ba223241bc8ff01ae2232361c6a5085e212c361860310791b0e28683cf091e25243618791092214c2416c79d0e26042a410c5dd10951c5638a90a28ee7196c75246a98d22132435493108b6716cc19f91928b67445c5c6430586c62094410882d083e0dac7e841fb8ee616cc41b81fb0dd6453c1828a2311b90c165b0800f003e052c0c641fb914607ec26488370b66216c182850f0f9e20e2182c7730dce323c17d801f0abe0b3c73c8175033206ac2ad801b0aaa005411080f303ce39646e48e43060a0a0c83f889490b707ec41b85b30ee606ac42d82fb0ab6157c00f801b191e240c19e8221059a2a1a481c4c902ea1a9c83f850f0f9e23ba42dc85b11531e445d3485b8dce3eec41c48378b6620dc0d58b7d10b6228e5da81fa90b72d842af854d0d061dcc2d981ab0ab6155475c86e90c2a3ad442d94171205216e2fe88368b670bec1b1937d0abe007c2a68683059a39dc1688e8688df034c6e3442b8abe007c19e82cd21c907ee3b981ab03f610ac23783e7109e216c42985b30842212a42dc36308de4df40fd87730abe153434194b28b670d8c9be884d07ce213c28584c50b651b1e3758f5e8b671aa434887e7065a20f2237c813085707ec3b981ab003600548a4842b0b660ad40769259031e0cfc23745b3a64645242378b3b06a911be35388a9065a228c36388a088cb3c9478a82391d8110ae3b981770a560bec2378519225e379a0fdc77305f611bc0fd85250a3210ac8978b84885730840fdc1ab03f6213c5be885083f71dcc00d8015184a39c419f925903f60d5415780ec83f715342aa85b30ee639c419f911903f60bec00f855f22920b3c1b1800f002a2e0c045930b08ca10ac42d8fc51f1a0bf47d14b83970607ec70c82fb0ab6006c110854d0abe1a0c3b988fd10ea3ac2738c54d03f6157c3768e1913cb1a0c75c41fb8ee6452417d800f0ab6006c2aa854d002a12a488c901d0c2a079c07689e5055e39c426c808703f61bb4a0790749ce312a488c81770a5639062378e4093cb05dc295846f13ca390628d8de693cb3ec42a685550b6645242ad86ed0bda412c4f24c258ee61afc4724c21909621442ad855f0a9a2d8434185ed256d2f8e26b91b2978f213c5dac06b11d52e360a88206970b05dc6f34b838ab615342f64b7f872e39fa590c2291ab521667978f5b04563ee23b9c85903561dcc402881f1642234c5bf836325b2230c2138bc706c6488c9be88ce96ff06ac3b98805103e2c8446988d716fb10b42648be29643149426a8ecb024a211c0a880e7040d256e24492d1285d1dce3b98b2112b6039c40f4b61899a38625aec6bb21f644524adc77311ae06ac4ad86011121256e46b88d3035610c407a836306ca2d7446792230f221e543cb87710ec61f0c4ad88c3103e022426b846307852d761b1937d103d)) (q (ReplayFast.packedGroup 6 0x10f47158a2f018e387c63d8c79026e11a46d791e501a61cdc557875306661b04396817d063a140420d8a771f0a032c865472d8b2e100c44987e920662da230ace491c4a39f42b781b30e3e1cc41068e850e5a3a0430a8e3b216636e414391e48c2b0a0430a888085c32a9471282e11c052a9616e82df1bfd28f64d08a3384be094c53b49a19d0e0b747194993835e45e418b892984aa4ce23f4c5970fd106be15582a3035e097c1308253031a051c38a86ab159a4adc56348f58e2a381c82d800b16a91c5601f8c570a96425a355c8f51c961aac17f8e46835f0a8c15582a906b20c1438a8aa712522b3455b81af147a28cc37480d115962e9c222879d0e2637dc03089a1109a43944c98167246a1ed48598dc68e2b1c540d78a3d0dd22a9419592eb14712a969758ab08e2b1c5437492eb157d1c566178aa4860b39ec16e8e26834303440ba8715034106be980815d035e0c1492a9090947b28f49dd4c2f956e0cb45614c259532469a36bc5010dae106a610c6ef0a7d03fe07f8b6e97fb038c92c4beb81c604b25f2d35b02cd2f4e0a88168979f1e44927482d905a488a31bd1fb153218da5e5c8991da23c641178d82976b18943168e66972f2d6c5cb8a5a972b50bc83e9036898b0d142624b8d8c464f725c2c56b005a0dba5c1c62323e12df607f8cdf1b7e03f473140ff81fe04040848cca81ff335c07f8db496df398c66f81031aa1170e25e8b6f09fe13b408a811d0232481c23694531141083e2e18285041d2dbe08e84bd190a12f45b7811d02320f0c5be8c5b19060e641f08c0096fb12f45b7811d02320f0c1578c5b19060e641f08ade96df045462f4b3b855a0acc0cf469f804a1a7a215c42b1aa120d619f8834964f140427891fd0a751cd62c587348d5b1f5462b92aa8d57392c737460d8d561ab4306931e85230a4472d4b1f8872408c97a4ac586ea17b24f2d49b18a527165f5853093271aac357815521ca0d5480b8c5705460aa4009800b02d62c9c0b3497b8dd23d7a481c5750ae6121a480c0d50532376244ac03f039d22464488895196923fe1da91d091230f8444848f9881619349bf48f18c864e4a476c277278d23960b7814a91bb12bc250816e9197162c93448bf806e31aa45ec5691177162c2d148b7872a024a45ac27b277122c627f84ed032922b625784a1023e05ba451c65908cd2286236837c8093012414681d4888f03fc1ef84468eab16349e087550c0d22761138d909137226c7748d6f046a35ea44dcd831e3208cc7ab4899913208ec12182291d89226644c8d67044a35da44cc22b047a357244bd073028e121a44ac3e51959224e2a385490c2d22461f18cae911b11042228c308f1711b43c54015802a006c074485b90b610f421c896890b7258c2228c2e90a713bc209458584c6097c2c24819814e03a23ffc349138a0d323eac7d51e66384a3f6c013002e03a23f4c61721b6431a3eacf3305ba38323bdc3950fa91b8680a8348836f075483c81b68623170c142809b277241e4107430f86220c3a223c847073241743bd84468aab0b948e744c583062c7a063c8910dc2031c07585550896224c44a84c51132132420e850f0a621e4c8129013112e1fa4293885302ee3902370c7e9018e03ac3088891067e1b9c37084bb22311fa6262889901d6031c2aa88950a1a114c3ff844b11260d9c1b2801b002a03a420d87b70bf218443c8889d221647b235ec50f09924b1c8f64555818e209c44e80eb06ca0d9c20985f9098a22642648779221a47b2262c0eb018e21c444e869106ca0d9c22784130bf215348f687eb0fda40943cf8555112e131435088950b3a404c58d88928aab22dc40c40c7912a031c44d80eb0a322d84a1388970b62224a0c7c39b1a55031e0c785550a9a156c44d889901d60d9c1b280c7089a104c30b889508723a9436886d525c61fa2063c893031e15342ad889b01d60d9c1b285ed018e104c20d811d13260f72063c5f91136226444a80c70f2e1f0c21f85dd1f99063e44d80eb06ce0d9400d8015031e03a420d883f112a177435e418f9122063c5e788911132226c3ff844521461e5c3e187ff1136216c00d801501d2063c8ca881890b703ac1b38365083617e48d3889490a705f419b919310311af607585f90ffe2264222850f10a61e5c3e1879321f6184431c8293100a1af419c83548d7b2264287888d0d4e0c8c35e48538a6a2262402c8d711220a6440248518cae3652427c65125f1036614580d880d300a4034480b8532202a1f6c51507d90dc60178370909b055468045918d321642423c56b1dc5210e0898bfc907f30dc0754837a83e03aa054c4fb015120ce12f940087d3099448040ad815a0fa2413d40301d52086a0280ea8fa311643e8481b898a2b12409c51517a5202e06a94769003196ca2d47758a2a44fa3b3c43d17c91b7e289877e8d63145c5e546818d621a02361c51b070502ee04d80ba8c3f10dc22185e68c2b001400193e51ff5137601e8c951caa1f52259c4af0351126e210897a88df06f4004801b014e0f2a215ce9f07ca3a4a213c56d274d0fb621284dc87bb3aa41ee86270c563a9a1eece670c4639921adc4d7010205a2182c15d292d0c0e14f908103ad0a461698e2084ff3a3473a8e53060638fa103ceb71d4a189475941fb8a9646020d5d14d0976449a075c27f060a) (q (ReplayFast.packedGroup 6 0xf52509c3cf142522ce15288b283bb057c0ee82f6943b03ac2298a2e9427107c8e942ada7ee0ab2507c46d06ea421a506c41501d525ee2ee897a940f4634156405d80ba0be24e2c2491a9526b60a9806d02dd166e80d853880bb12f42cd805c9357480c1a284bb23cd18662a985590c3125ee21c86388f8f180c212915323d91d9e3b387c715910f561ea85d6929b3acc1318d5a920743c459c48e98c623a722abc5570aba1862473c03504cd225ea4084628d2f1404281831a8c1b183434b44938a1e1a9c19189c489233eec3c8909f0926124454a4523a6ea4a9c23544e1981e13842918a8089c3239c5f68897188a13849eb8c4091cf303c44b84e114262ef419a914b06b21a1c3768e0713420ac415581430391225e1cf8c0f112e2fb419c8687064e2ef45a18a3d2295225e27092eb1881148e8a48bbc89c3138454088e911ce446c50944e18332303c27089150a46225c375844f20c630ea44bcc43112e303c27089150d0e240c0248f5906462fb48a58bbc92070a645c3489798862d0c2f985df0d0e0c9c7db4523a736284a270cc0f142613549288c0f14261384622897b09e243345de44e19886284c26a85230d4a1a448e6939b185a107422885a109c230ea3f8c4970f222cf43bc87f10926439c59b46b78d6e225c76e824b1ac9225e12382491b1d1f062f288c88d6f368c77982451f5918f6137826706ea4d0a1c9d3e91ac10bb617682ef072510a63e092670a2e45bc2149291145610a428b916f0bee114431e86b728de287235bc7c1099a145c8b784290c7a1adc1c388a5288a283235bc4cd0a2e45bc2fb84290c7a1adc1e786910d4a107490b8603114a51144e946b7942e5114452463d8f8213342fb851722de11449488837158e10a431e46a180d628ea31ec6a5083a2bd44d58ae722ce0e1c51d8949156510a62fb8451083a145c8b787c112061a9434884290d42253428a88970d6e2b843ef84cb0b4218f24a6c69111922bac2fe86368d4310a448185f708a2107426687c10d4216845039335135a51145d746a18d221a9431b85fd129a145435b87df0f3e1a842658a0797625114503494d935a51145dd442992061a443e0851722de17dc22884cd0bba25345078baf08522eea507d445135b1a445088a050853132c2d08428929b177434888c915d62b7c26584298c7a10a2481c9030f8217dc2289291099a26b4a22894c935b4a4448191591359240e9488ac30f82145c8b789032522133415789e7247e020c0a982050406472c4f2494d9432283c50f91b50c02275243cc8791691240e28b84cd201a240c5ca49498662035c4a648978bfa1a9428a85dd129249ca418d341112e2d544184ac78a9e0a745ca4abf899a489c1ba8b94957b48f419b84689467183c578496b8076073a3dcc433271111e66cb8fb9046e3cba156c0e308a61ee423c800d1466232c1568645202225ac5199359007604a24b5cb65033d23d601c8033025111e63dc860b0c22038c44c845308f2153c0dc81bd12d612e40ae88f50a02140c0d693ef06960ad482085f5147e219a55bc54f0ac21a1452cc1b9037e0b62519c12f006204b2465c89905664aec09747b981c6114c20b87b90a06486223cc0e3004246fc23c9308891713cc18f446588ca122c1168a328917296476d42a1818a021426b918f0916521a13cc2790542232a55ac0470b164bf2558cd09045a33ea552caa51eb643dc6c2489986ce2262557c4ef09e602ba556cf171b0208cc7aa4aa7845208fc7934aa596423cbc11f8d7894b311941138ecc94673c941128f528ff31fe4519822d04723912519ce21044e387a3fcce251c92089472e446b88d628cc3fc8f5a94674af41138ed4945f0d941b3841301d5264e1b2836701d6114c493c413113b478c599841491330d9447a80ea8e8322643a08a59065a2a3a365cb8f18aa2fd46208c4d0d9630d244dc89b124e264c114889c9327249c794823f1aed249e1208243045635c247ac453082922663a08a689103226444040ab84321eec05581a883a3086c10c854903a1121e93e848691032f2c4408249157922066af82311add21362c08b2c8fd33a9c74b83971d3d0c1619c8e8f06720c147138e0b25311d4e0248354860b0ce40e083048e6f028c10e854916591cb619e884c83430cac0d045fb8b364f62106c2870e6e0834703800b2161012602485fb066a0a8c143872d0e6e381c170851b13991cde143897d2562152c88989a08e5b4ce4978825f2562268230ac5ff184917ee15182d489074d449f9814a85ab0a1c16a89a10f6a0b8216ac8f5050f0b54737828705ba388c0a38e7685ab0b4c16882d51d0e38940a38e02850f39bc16f8e00841b381c5aa82e0835f03948104183862e42bc18e4049835e012498091050306094c18b90b11479060e0d78049220a060c98089a105c242c490f917904aa4c82024c1af147a28cc170804909061a1a024c1af1252264c1518359035e28f451982e1256240c418282fb05520aac111861505ba387c1438e1d0502249c5598aad087a38ac0248daf22e6217c7188ab5041a17ec97240498502479483c8048850f0d640d78a3304460a8c17d8305147a0b84818861505ba387c39b8daf050e1cb239bc2a91f0a37b2396c359035e264c519822305460bec1828a3d05c240c430a82dd05562acc1548927155a) (ReplayFast.packedGroup 6 0x2e360e98a1694c7006c0088009002e167a492ca6300d62f0a41fcb8d12491fde28d91390fee2af228ece890a3a382200ac015107d3e3616592aa8b3f11a42cf4f8984863d4a503d293138127564fa8afd13a90f565ac83d5140d3dbe2ff91fa9d8b0a645544d4f8c463dba624d2a1024d2c566748e6d0206356a503c1c70ac50ab62298a070972055c1564a0781c644445034183962a060a4d7c1ab1d8a1f82144d0190511108e21189ae96c718845b14ae18c522b82112c22518912dae5b588fe90b703d442d4c3b8a2e353a457c565187517360af88ae87ab1acc1ea44f789ee17325dec1131779228609081131142031405f83bc9eaf067c1588294957f145c55f40bb846e02ea3e3c0d50f8d3cce219895497d7114c5f54f29885e3032793c22325c10d2e80e834b24b13c660778dbe864305d4190432b888210ec6004289a6ba02ac25d828886430cac1904e8f80ce3aca664c5e51b4d32ce6598cbb07ca31ba50fca1f199137f66fe80f91f051d9e2898e8e8bfb0f3c2fe87669e2f515c9df80b89dd3266c0358a189dcf135492e4ee380d6138276ec6871b8d3b468d790049d97224c1ee4b6395762d8a754ce5f1a9a040c66e432f865e3aa2762d1e3261927ae4f585b113dd0d2e0ae834a90ef21dc5284ebd933201ac50b4eb58a220672754c32d14a93a9e66b8e610736399274bcea31cd604246734e8f8a2a1382746c519200a12a429d4e7b8a261aea5d6cbad131939e628c91a50a7539de20c8417094a13bc29d4e7594e229e43018a54971f2e3c4824e279fa63bac1188f368f670f8c3d9492d887624b268bcd171c4d39c612d8b068aa3151c2a84e558afa09942fa4e53893626022a8c5510be9382e70584330842300a725c0c90be5391e212843b1831390608992249c7f09747094e31832e04c2713cfa31a320e6c7cc4e23806a425a70ec2291b1928360ab918c91430d941b38a0c8777004494743a9877600dc2da88a1271e0ea2709c0a322c13836138904c9c17301c20f8c189c0746846a54e0188762b4a33bc677293537fe12c93e8991f165c93a4bcb84460872324c64917952bd66478af4948b12ec5224a09941239726fbcf2526d236326f6c427262a4a8a6f3c39508cd2f2e2c78bca916b189c45a4aa1809e2a826f1c047195d072e66d8d4b020a39fa0e4c1cb039215249564dcba672372a6ecd1792671372e7c2861c9b5f3c1479282851f4d361667d90c090b7110c42d4d838572032415f4d7b8b06010c84b82a720e935de17d92c29ae33b841188f2a95570a2c5554d179ae23e6c1ce8d169ae30e5c1cc8d1a9a3b10dc21d8ae499df33bc68e823119f935766ae8fa49adf378c69d82491b95359e0f081e300224fb26b2c5490d850a2636d828924a5357e7d28edb049236326aecf2504623b6a6a7c4cd1061309604c80f718492bd657a8d7a9a57004400480909a034b3430e4cfb8a563af21ded1af203906c68d781b0875b0eb41de84bc999f163c2bb85b68dff4ecc2e885d50dfd31e60fe85972461282663c8db8817b282410240b98fae0bda001c0b9000602f265ac4ad09fa1b6a657c02500c932b60838cde991f323c66180f91999323e07e81031a7532160bc814a990716fc3aa4c7b821239fa3cdc7310f3522d645a827b210531e607e8cda87e30fc462fc39508c1316e1ca837e98ab4c549e240e981ea03a2616c5d10eb52b861ce91e88eb7095493f470d8e1a00bc3ad836e8f6715945708c2d0f66000c38580b898a7096486e408f809a023a626c02727a22b2a13cc63504f1312613881d98ad2162c45e87a50f4e423439081d900023fea622d37b268d310e321909c981f303c446c43b1119126e24d89748e5f09c42c585a30f1e1cba620c0c9043930ee31193c292cf22f498a8966986f094c0538318986b15f413091b8985f088c23d408f8236023a607cc0f087252320b1c4ef02c530b605e90650e1930962b283e52385306e11185f2981f25d421f896297eb15ec910419b833629b224ac495131d2fb61ca845e9797102c81d4bc1844603325dec03127a9299e5338fb2977710d44b94bb197624f7c06880d712b12ec648f8a7101aa29525d7c06b18910a8622c82a126092eb603589f8971f01ac4894b8d80d625da5c3c5cb170b1754868822096432c845454a158baa426a4cbca1500d6265a13fc06704fd174e2e986b496bb1a443528b5c9707019c741423b847638924e2ce83138a389215ec223057928260188a089697353c0e4803f02cd0dd611183749687152c81f44d189a240bc93e908e967b177c2f28a169027204c8af901286eb3584969837520d92cde9de835895772aec2ff85fd16e92aee55d8c1a965f0cdc5ec46c98c06109406a86c896432a4454285b114fd0f362298307079a2baa44cc0eb01c6226441f4af59a1203dc6ec4af1844608941148e25165e352a54dc46d1536519c25e42e785ce0802575d0a7025d16ce29585b28b9b13ec2e64abda64e2af2573ca2f25bd2b862b28b8c888f00a4223484f823a213a566c4ed24592b2e013919895930f945c248478052211a561c03d075502a627b80a8956704748b94a9588ea2f021d7c4d7075d15161a185448b9b13bc2e64a81883e2eb251ec589170528ee94e91ef01fa2d2a25bc69b096e1a548fa475587e60a3c3aa4a1f81f2333a1eac60b042e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e44075405381924a846249189025a4dc4110845d00a61f1204ac141099e3b3c70c840f28e24ea404a812681e70a8c00a80f1159a0aa41aa835f0dda1b4c19e8529011e4e6406492c523064b345e48161029a0a7426c84e1097a074c21c8385268e1e543b180f300c226745d940f3824e04c420480f285470054154835506be1bb419e80f108ea03249cc808f0a521b4c566918302c20534966829d002a4e6409e915d0f021f7c23a86df13d50a7604386c4829b4a84624812d075a4dc2078c01505520d7c04783550dda0cf49cc814501e2069436a8a5d002a4e640a2813f0d7e178c15480c907de2ecc0a68145124604fc06483ef254231242708aeb00c245a403581d3268e10e422e83f50f2a40843b1913c81e300549cc8145034a248c154835506be1bb419e808f027a03248ae90250f2603c451880830262107429b8a5e81e300549cc8145124604fc35f85e3055203241f780f1029b020c615813114361172078c13f01920fbc9508aeb083a14dc4a3408f802a0aa482287d280930124607896917762602024c88d0b71005602482a3029a288c047914905f200548a583550652118414e80f109290a764cc899b1322262c14e8986892b45249769159027a1d9c59089cf1df213842ee8a8888c3053404786c905f30cf43c342a38092023c0a68a230a5a45248a58355067a0a8c17c8ebd092a3ba426585a10e52262217cc14d1446023c8a48355067a005428c8f8525da0be48e2807285f3023c8ac814d25da04fc09e8ee702aa3ee4511914906aa0cf400a914b0a5a1854347876700d6232440d84e08547023c8a4814d14460a8c8a58355067a005428c852d284e03bc0788ebd00d6262450889cb06462402078c5191f0a288c7dc92ed25364e3409f9103214a153c0de80f08547053428c8f85011e288c292852d22921d041518b8f21c24bb40aa84d527e6039c9cd8ee70d0e04fc1a98015136a42f447f8c8d11be17ec88182f9292e4e34029869b0d2a05f499c84610f9616142b14741829a023c1aa8329067a1b22039c4d500e6440a364c52d229220fc5c792ed21c204f44e789148c2b023c7088f1712fa1c5444445b990b630e421b8c468557032c574429d8c2a2ce20a6c08f229205344cb814d011e452414e84e90556452c53494830e821d4c54744e983a6311a0a6c6c9011e4524264814d0b720ca419a84e922b2227c420877923aa1e4c5dc8a6a913f143c48889131212246c48684330d5113a628784c9113e13a449286a50d221f9c21d844114f524965458a7f23b22a12274c4c90ef247543c8879312ca40945c5843b124a06842748b90924b2fa48098bf8913f143c264891512961a9434891ab0df63be43f387eb204a11dc1cb83df12c51b260479149029a16e419483350d922a3c53489970ea746ac3f590fb22b21d9c3bf46c9811e45240a685b9066a0ca43648753108247549758a6a908313243bc91d50f2225944ea4753921a2ebc48d46c9811e05342dc833525360b5214ec621029a1bb4494414d811e0cf43a9408f853a288c28c8f85029a4c840bb81910196023a2d9c32d0d91023e4528841011e276c2d989dd0b622782420d12f0a32509c4e189df13ba49b44f3414d853a288c45289d70a3214b44928fa51f7243844f18521027a4e54978896d029a227c8cb884093c713840358a5c92db4e540a9896c93af1ba449445b396c217dc56381411f9a1182047c17709aa4fcc2d98177232641549cd926522360d4c8e2808e93872a3482a499f80d62a2a4c4c9ed00d6262a4bbc07305a925b68878ab72055185614c8614929f2bdc8ad494b92ee47644b649438982466a494c04906bd1d3e6ed8a1f01fa040c69f429d8e9e252c49487f7053a16e419489e312864bac5c9429d8a364c8406587f71f0a14ac236833f223249641aa84a9097212ec12f8e191b0a0a7480449299252252c4f149299252252c4f391d5065216e2494c9292019251e0358bbe87ff0aac1ff492989921d3c28d894b1312242c3bc89c30f22259457e89d729520ce424089290fa51d3e4a5874f0546267a3a7c74f12960d541948947066e2e644a18b93175e279a4a3c94b0e9e0d541948bcd132d1d3e024894b06aa0d7c3a7833f0dce251c4cb494ba02a405c1518355065251bc4a5894f17334acc3b38b9d0efe1f6488591a917a1253e15183550652253a5c9c50f09922e845cc86a50d222e4a4a7d2eb23aa2e824a1c94f175e250a4a5d017054640545cd894b0d0e0d7c3738ffb1eb22e725cdd01705460d7c3739015128f1a1c7dd84c9128e229422285310f2643ec3bf94a11735251e2648975128e250c1918b1e973743d45cd501785aa405654b9327041a0a8c1aa874f06522f34806cbbf00d6297a5e6d1d50d0e3a1c8798bcc841b01241068354942b28541105009a556448c3ea4e1b85be386a7fdd0c911492ebe9178b7a966f17fc9458a9923f51d3e3a787d28b732cdc1aa43af875e16e237dc6910df646aa547cbaf151d3f369a283bc9f77143428584e092eb074c4ba4fb98196050c0c64fb188b241027d4c6eb26a12bde0a2929715ed1f963f2818c98534aec6144fa5931201ac4ee4af795ee40aa7acc3231eb12fbe89192f3058d29a6534806b17dd2f3e73f86351d0127ae4f989eb13d928e6269945291cf239c8c447998f3228e25e1c497179d) (ReplayFast.packedGroup 6 0x2192150c6a50a161fac81290fb22fe0b7c35d40a1854245240508a4707261e4c81289850032055426b8b3502d50e4e80380188543006480382a1126a0e4c3c889b1264e0efa1e6c7950f3e1e4c87d879122162c121dfcb03092e2902150c86910ce028458883bf114a0ad415089b0877f1a44589801909824d1c3c8910b1ede2c0a1c9c019161e401c3c8910b1606067e34892808143006428580a10a5e1e543cf869116bd028600c850b0142067c15a839326950e8e5ef877c87272f7c3c84307a1ea0b7c65b419f833e006428583070f6e1e4424b8864860f00648ec8938833f067c00c91d902ee445c589419f803247645244199a33a0062050c0190a5a24f200cc3cd052a0e4c050813d0032273c290832906aa3d5c431833111ee294200cc3cd052a102400c8b5707ce270200cc3cd0726028409e915d204a1f343c18765077e066400c840908862d7c58e89c1093213541d1925c81430f342048519032205dc43c83cd0a3206440bb80a1033e4bb4520419f81420f3428c819102ee2612050c06b13720f341df8199060e0a543438a59031a14640c880a102f24bc400c86c725da32f437d819f0b42220c5f243bf879a132c00c4199879a0a5400c84090a32066419483bf085245bc17b811708c221dc03585a116921ca42908a271645045e28c93211d1a045c92c43bf879a14643fd87fd077e05dc490419983320f3414a851908c205dc0c8813d090e45bc23f4487879a102449f89cf072511fe1e682950a3205dc0c8813d08520bdc1e680190812273c5a485b116ad11861e682950032146448e8a49072645bc2d88a5083330f3414a819908c2409c1df4461833201ac1e6801908122d2443b85a10df5102614a83cd07ff4a4495a43cd852a2c648a483cc87eb1cb437643cd949e01ac5a243ad97e61bc21c9c2f707260eb487580eb00320e54563888a875b0c1c28b82a3120d0e4e17b83070a5a0efc2148294860f145c1c983ad28520f3441d8145129e0c1a1e6c3ad0a2e0a8a1d6c01916120eb44df8fa905290eb629685a1088627043488b3710c50e4e296806b00320e544ca89b8860f1ac40c642f785ee2d3c43e887b060e293488d89ba860f0bdc7714305868a26ba17bc29505ee29348a48b1685ef0a5458b8305122a1a1c27082f709920c1c5928323163e208c5a8430789c232ac2f9893b1d610c16182832905ee0c1c59284810d0e2c5c42f91e31b8e03445854307a51a0c1617b8295060a4bac59242f7a50647545a942ed867a120486e885e841b0a4c1068248855b216411382411e8d0aa69c582a91df608d476442a9845a091c7a342a3828a4bfa14ec29d1ed63dcc3128f74853b0a7431786291ef10a766a78f6c84933f6c31686331fd5083631586351fc106960d28d390496373a0d2c247048a34f20b9c173048e09146aa41739a82092c7174161940e26120a6c14d0472091c733414d9c42090471741359a8e352c11c8d4081e7196471840f1872628fa04ad02f090d023e8d093651c0501f671a8eb30492356a029cefd1fee09246d64015811e005402982a901e20d7c06485db0dce0fbc194807d055a452406f809501d645f45cc407d81e2023c4cb807d002a03cca4280530bb60ca49cc813d055203241f7835f0dce03c404781a5288a51bc35f813f151e29a425f83cd0d4a0c8c97386ca81e703c4047900c81e3014c00a85db06524e6409e82a901920fbc07880f302c20ab406f80eb22fa053409a416181e6014c00a85db065203c409a8161175e262a0b0c135002a014c07893990bb603cc2878329027a03240a68761028242e40b99106829b2ebc4e789ee826b03cc03e80f10a1e00549cc813d055203241f7805306be1b9c41c89f509921dfc35393870fc6289489292dd028230a429b40f380a600542ed832927320aa41af86e701e201f4047948528f2146c962847f13ce1a94287934f13ba1f9c21989da81e301f402980150552490c041932906be032435f83071856197c32c820311fa015c053910280fb01f4047ca2300a501f6047805307fe01f43cc408f80a6005415480f101924e64106914b25423ec4047407d802a0aa406483ef00a6176c9cc8337113201f2078c01500a60aa41ff8355026a03249cc86bf028a0fbc920835101e203ca09ac01505520d5419480530f420ffc0d2833502aa04d406493990d7e05141f792a1189241048a18165083a114c32c84eb09da0bb442e871505ee1a3c57d8fbb0992238209ac01505520d5419a805301924e6409e92a101724102079c01505520d54194805307fe3eec06493990bc61afc09f83ef231208548819169135a04c425f841d0a621e4448c8afa81e30054154835500a60ffc1a880c92732178c35f813f07de462409e821522d204c405cc41d27e10256597801480a70054154805317b20cfc1af81770192064c28c86ec80fb490406f917d259a03246249371254201f41de408f811e312200fc00b003e04dc05c408f9a56239c11085cb0a92388c137405380a600549cc82a901920fbc1af86e9106e14640c985030a0a025409a91cd0852023c0a5803f0066217462490e90409025628c84d5228612d2029c0f1002a0aa41aa835f0dda1b4c36a833d0a52023c9cc80c907de2b34079851b0ec24b740a08193012a014c0a68127026211740708ac114350536281931d06ca)) (q (ReplayFast.packedGroup 6 0x1ab2243c4871abd142e00a9358890f121c123824b1ac513ae1138cea89b33dcc7aa824b1b0103c600a80f1003113469f093af1ace04bc32c821c86af005400c92d31ac2172c32c8356898300545b28018896b0e542da432f865e26a453c449b8af21a2a24cc00f1da1125e00a84970031125624a8172892f3a2471a822d1cb112569aa808e890f3bbc1228d9e82e705cc4e241ef9cfe092c6a84069a53600542f98019090e1bb419e872d06aa07bc0f882af0092119c4ba8fdd1fa23f8c0348d2c890f4a6c1af82af0092119c7f4447f87361a7a217d0b5185510962ef88a487c311fc1f08487084a10bc62344879ca611fe4bc847f085a10c44b9447f92f225bc1f7c44518790f86628849b087630fa033c0671d3d08be72c8e35045e356a1b3c6af134d0d962b081b90a9e06fc34292aa86c719740cc42f7881204540918e78855b14648cf8123267109a60de81b907de4b4c00c421d84d228fc00c4053802a00642ae81bd0372153c02941f99f0a0062064c0c90031053e2a3933e81d7003c0de9288819b0e440709460818f003c908818d028640aa00dd3990031003e007836326fa207c063800f16c2006c5e340c7974e1e4c87d800f06c64df400a80190d722092029c5f5147d006e0078e190952146c2ad855f0fee446435a929e801f031c00780530abe1534341855b0036231c00a80190dd608742fa8fbf1e9608d47fb400f818e003c46340c78a9a156c06385ed00a6157c34180eb06c6003c46b814f0bba50b476b8b1b100a2ca40fc8f7a801f15342ad85ed00a6157c341800f0036005400c8875043a3edc7a282331b4e3fdc06686e9106d053e46788c30b62235a063c05301d621c42278a2f0bf2031c0a786eb119e236446191ed04e743bc809414f818e03ac029844f0abe153434183630ab63f5c7f483df1fee17d400a8f10818f462c029c0eb06ce014c15688cf118e47644618273038647fc06386f10bf2053a139c053118e157c2a686830ab617b437a913511ad053e156855f0a9a1a0c07583631fae053c7f486bd08964fe20a7c3630abe15343418fd7055a143c2ad843b07c20f7c6d68ff7254e17d40a78f4b019209cc77c881085db31144bd42ad80a6234a0a7c0530abe1534341814f05ee3e0a0a7c6f10cb2209a029c0eb00a6053c5e38177106a22620a7c053101a053c00a80190abe1534341800f0ab6006c47580cd0bea02cc6d3414f802a00642f288ea80a7053c00a855b0a9a014c2f7800f003608741b282ed055e0ab21b2c55b002a006c0a780530a9a17bc10e80190abe1a0c075800f06ce0d949b390751d8d053e02980150ab615342f7801b001e033400c821d22c9014e23f80150032157c2a6868301d6003c1b3855b0036053c8ff821d019a17d4176864f05620734029414f890e053c48a91d91011053e00a801b001e0334265850f088214c43c9849509c2053c9f84495802a4c6400c4487802a00642af854d0d06003c2ad801b100e03342fa88db0166332223fc82101d622640638a1d0bf200544c982b508a600642ad854d0bea121c23f84e111de212c46d84c907461af41988be7072e1bea23fc50f002a00642f2847f086621aa243c9930abe15343418363001e4b640e68ec688ff238c707884888c337f46d6444384420662204c17724210f9e19486dd0d322e5a156c1cd05590e4e1cb8d2486b7091c76a433f866e4caa17bc65d0c8a28ba176c0150032003c2a6907511010ab62ad801b043a0662135c89b04d60062150c2ad10b23c7411a8f7c84db3eec29a40698bc201a20d1c0671d0639245788e5c833309b4479801882c3385416f8f9481432d9c5f08a648033058417b8019152e058417b8019028a146c8ac8bef081100660b082f70142066400c89070726261409281a30a360a8499c41618032401c3c9902502c211d4a514161966a0062050c1990142221449f89c1052a058417b42958ec22b3a0b0c199014224fc4e0801908ea401c87a8793027a1dac81290fb031a02c40628b49202605843e88b3e83330a540cc80a100320bb44e08e91264e0bdc4a18b2a85db06648a492cb22320cfc0ab9259135e1eec4d982c70d5506660cc852906b605f435784430686217c24085d1052a0f9c1768163031a08743c592cc87cf0f9c00c444386b6066407a8295067212040be80191362456c17b868721ea3a1c09e82e3031a2154719435b80320d6c9758b0e88131344977435b86b6066400c829507cf529c8ac813d21ea0bda1adc01903474bac4d94199814227041f38b490f2640940cc8b3f2026499c17b41998142294c4e083e716921e4c87d876b110a221c4a782f7033206340588161014227041f3879321f6221c442894f05ee1b7c595817d032213c42779025003213045a4850d08ee0da40c680f506b6484c5fd91db063a2d3419481a286b7135c1ad8031007612e498583c30cbe14721f3c0a10032493c5a442a1867245c20b0c0190a1e02845ab8bff0872482a050c019054205841f380a105ee146c97892eb1485058620482a10d820064221850f02c1110e20480a105ee006428787cf22b22c3a204c3e701424cec17b43e787ce475400c43e78542028417b8145130a0cc443243bf865247521c9c1770a360a8c0c98191102e20540a0871c85430a5405082f71d2245244d840a1852a028400c82a1228e) (ReplayFast.packedGroup 6 0x60e11181828513088c14447998446323a0e4c22303911e261118ca88f0f088c70947818446325a3bccdcb00311d9e1118a288ecb088c621452f8a5e00623b1c94d00311d5e1118a9c8ea7088c44e474b8446249a3a0c22312b51cde111884c83a3088c0e840ab844602aa396c22321a51ca611193e88a3b147400c471784461c5a38ec223160d17c611185f08df7088c8dc46e9844647da272c4e500311b7e111897e8dbb088c596459184461642365c22316191b2611192528d8f4a8400c46c584462cca35fc223259d16b62d680188d7b411400c46a384461a8a35dc22326ad1ae611187ae8d6b088c5fd46b1a8f20062060c0c10031165611185948d43088c651469b84464f9a34ac22318c51a4e111935c8d17088c8f1468984464042342c22326a519b6111866c8d07088c3dd463d84464b4231dc22323c118de1118ffe8c53088c85a461584464372306d041003117ee11190568beb1d5c00c45f38446413a2f7c223207117ae111900084cb099400c426184c200620e2c1c5003117a6111907484b3096400c425f84be0062131c2630031097612e80188197032c00c425b84b60062129c2530031095e12b801884ab095400c4217842e0062061c0c30031073611181cc856f088c15b42b984460ae215dc2230575086611182188bc717a400c42a7854e00622f0c2230be9087e111821e84df09bc00c41c7838e00622edc5eb0031099e13380188633088c18c42a5854a006210ac21500310dd61ba863d003116e649886f48b6b0d9410d455ba9164df40a2855b0fc906060c080208b4309046d1459f802a00646b087af25a516166a382411aa9158e11a8f128ac3089c1208f4089bf42343cd432d83162da20a6c14d1d06389411e8e5c80e701cc1968b3909be1d2a039c9030f11003e00780728abf003c38e455b801e253a155c00f05550f5600783d48a9b003c9a24545801e167a29bc00f19f50ef600783bc8363003c0d844b7801e12da297c00f11651486007860c8a3b003c5ac44d1801e4aea23dc00f15b511de0078a1a88a3003c453442f801e46ba214c00f0a890fd60078abc87b7003c8bd43d9801e2cc20efc00f03bd04ce00781328797003c91943af801e51c21d1c00f250d030600780c086bf003c3eb4187801e061a1abc00f22f90d4600783ca85ef003c8d842f3801e4902170c00f22d1086e007910283f7003c8ab41dd801e44aa08bc00f20cd03ce007902a81e3003c81940cd801e40d203cc00f0ac50086007802080a7018c0298a190852014c27080cd00f2005400c85df0ece1a9434882f316bd014e03c80cd00a60dac00a80190bc210a48e6925f204e005400c85f3064e3e72029c079019a014c214852d133e168421a80150032178402984290a5a1a4403586370bfe295a066d1cd00c6281402991cd00c60f6c4c7407980a64734813852d00f229f40358c3080f301e48138063019a107c50b40cd802a00642968429204e014c0668079070e1d9c0788c4b15061a944a48b8881e30f3c809836b0bca46f2066c0f309c1014e2048117066e0bdc7f680df2292473481380150be6014c07888a11da63ffc2a38a4a80f3409c0668079002a0c9c00c40f380d62a244098a90819b47342968c33186243ac0358a7c80f310a48e6925f204e01e42288c4f24de30fa03cd02711ee005400c8429204e467c25f852d0ece03341578355065201e42708c4b07462d745bf847680f301ac2f28a8900f22a42066c6a115dd01e62898ef880d30a1c4d092b105c1018e0078015019a01e409f814502860d94031917b00d217cc07982af1696066410d81538a92156428e40f3802a0d4400c4069856a0d5a031c079028605140668015135a01b425084a30d0e018c1af806906ae06240c5815301e642142fa854b0d59054e03180cd01e201e41b280690286018c1ab80cd002a3ffc29b81dd169501a6031801100f2050c0668015003208640a98a3f00d209aa0a9c015003211ec72592e080c701e40a289ad0d0e129c25184a100da4e340a98011019a005400c82af056a08645a583af00c628a435640638d0e066408a8123242a13442908e271f5a37847d180631a3501e603c8365159e00540fd40cd802a2a5c06681fba4862d2c34387d4819b2a5c0be813f06ca0f64066842f267213c400a82b50be60abc5a580190d0e01f400a82af169614bc15a85f300320d4c376831b0d26498c808927907ea0b2c0fd867d0d6e45d4268c7c111f510be007801502fa0d941ec80cd056a17cc1578b4b027e02fc0c5917b115a26b4251831909810f662a69210819b003c54b868706be452c1b2813f0bc605f400a87d306ae02fc0c5917b22d226b446e84a3063210bc5a584d1043a033484283d90c764aaa217c00f002a0d9409f85e30fa60d5c05f916911ba062c8bd89ad09460c6454b868706be00644008425864e3cb21abc35f002a0d5c23d9001169610bc13543519ac209ac5a580eb18550776007854b01062884921813f056a315c1a881dd22f609aa1a8c00f248649043d085db0dce0d42034c015165a16042be803b03722b3c91c854d003203d429b8b4b055e01a47968015003210947bd82271e89109600a84250031153600784d5233e26b4090918e8a6f005439b452f802a00640cc92d3056a17ca290c5211de608b47a04521848e08d4761451d8d12))) (q (q (ReplayFast.packedGroup 6 0x8ee11d87d486a73c9470e8f5286a30f1464a84dd071a0d5a15ac80d047213ac67642afa54e0aba0c1c1830fa90abe0d192a7032e125a0e8c67b0405068e00580690029060e4be92aa80d3205c0d1400b8016060c1a983a08017060c00581d1002a01a4394866280d30abc15a801500d2306c0b94069985a217c03441d180160054047800b03060ad400a8e4b16c9060e005801503a2060c1a886e71b2a2d92178c415082e0e3c32786168307074400a8729030600540e880a307c21b1461682f10ffa1994a4087891e3d0f8600a83510dce0bc40e8800b08de4a9c1f0446f86a600541a886e700162d9400a876709024cbc356435183a2002c1a8801509821d6c394817d014617bc3628c890f164c1c4d043e188c60f84420435185e2196c37642f18dd607440058519002a365435a84c08577023c00a427fa60215341a841d184fe00540e88c1a84ff0054005817283a3002c00a80638cb605ca005c00b0562196c031801523760742031c01505620722005c00b0093212c61780148017018c0f4804906a6005415d800b245217cc13f400b80c60abc024801505e2005c0058bc122c90bc600a806303d20d4c17882bb009248a4166854b0dba459215dc06303d207cc1a980150c7a00fc15d82f120d204dc92e8e57267a052a15dc04906a6005415d87ef062d0aee1a98049002a018c0f4912304fd07468b2801480c70054425918680930d4c00a804900c60abc86c8695031a11bc6ec4049a5aa41ac1a98015057621540f9818d10b2012409f81d10c6e42ac6ec404990aa08640c686c508de37643498683112e01240f782190d061b143498049112e3a7a10cc5190432484242cc01505e241a492e846f807e04dc90481d0876f402c237842e84334ce40bd8218809310741f083b7009121360e6884b807e00ec0c648499dda091c7ec48419c563a7c1238e7e8ba712bc25584730ba520fe6ae883f046a091c760483f9e7a08b4777483b99d608d467a48399b3e08cc79e48378afa00fc0e64835906a35d41258f40906b08d41198da290533d0c7da822d1ded1ad6394817d0d69209e362830f0d910d8e1b18510904b089c6c04823846a36a2364c6c50d92434410c48218b96147a0d2c1a51add207e00b800b1781206e0cb86bb0319205e79a8817047e08e41138e1f032e351240bce45046608b46a381971c410cde19b846a902b00c401c81668fdf18dc2a58ffc8d731d5c00491d68cc71ae40b943f58cc61954137433f86621fc219bc2a1032e2a920c1d303229205dc00a83f5066e0cfc23781828fd703cc0c847df81462f2a3e3c0ad264a087235ac191032600e435a477d868a4c323bbc50d2749007e00b801e8edb4264288467fa70a087217cc02905f1159e1598566862b19fc18a467b83761f7a28fcbcb002914469698266837f06fc33d8078893f147c24f43a180a644ca0cec78307421e0c3b6877d0ee20dac288819d01ee284a137cd6104dd122e278848a8e33153c0dc855d0bc228fa374c71905450fb61b2817712564b341de42a38546146400a86eb168e1ba2151c8131fda04f420482a307da273c194836502650fb61f68c1501ce27e21f6d18b1fda102401c8813054611d41be83ed0eee10dc1b587c7183a113c3438fd08f8f21c407389fa8eef302c4388c0287db0a8c20480b123162a0460580e713ed0a8e28c83ed0eee4d4415186e514051dde61180e713f90fb67f684090072462c3e384e1119a04cc19491ab0fd61fbc3b5877707da305c227939b13f91f1e7f684090072462c28c85f70546113c1b28133065246ac3f587ef0ed61ddc4fd89f907db1f1c1f680c3077a033c5098b70902710247f6880302660ca428c918b12aa02c409e8813122a0a8c487481392ae2a044e7895910e22582408cc0b139e3012406cab119d9202613586bb25a5174e02f8020862b0c542e948079ab23a8c0838e6a900b0134075480189de20a207cc0f9100234dc0838db4900304049b547fd8d8a1a2493d427384e646aa3fdc7f708251d2e362831909561d2a3fbc4a5233d1f9606581c504dd08ee09b92aa826b1f9409a823f04751f9609a8e5d048a38823f1cd9f048235fa3efc09f00ae00822e7c187063d15d66ad8eb3048639b227bc67109ee19a2201c4030b9d0ea62ba83a88c5b39fc6a882451c551486290862d0c663fd2290cfe50c4e3f9a077c9b501de0f5c8ff83ba874b07ec1d285208faf3bfc13d8f4885b70b6c71547d38286086c837847a880f149c20347d189be1c7a16dce0505b639ca07cce631aa203e46df47cd926e10ec79947cb8f96257421e84e88f9710ec21c895e8f8342142bd85e08f77032459d81308acf116470b4059829211b41d783bd00b214da2b1c56511750cd62bb86df0dba09aa14ec29d066a3d741138f30866b09042b1429d9f263c841158f4e849310bc0d4420d853a08343188248861300ec01a812a85f3159c1cd8ab482eb28044528b8d02ea0be451541759402005450b88f71332274c198833513e605d4184433591ee266445289d30662005460d8b3d066a0c9c7c943059fda10240ae901d0282052404f903d00b200820e9c1d31825088e11183048f6f088c84e42ab84462d0a00cc2ab0031025611180948f5f4b6c00c43d587aa00623d0ca63003115162a28018802b005400c4551844615423cdc2232425) (ReplayFast.packedGroup 6 0x8442858b6483bb15442f081dd0c121b6a2b0cdf71072092c11a8d728a4319e466f451f9fca3f7c3188f7087270e4c66f8fc107363f121c9c3931a460e747e1439387320e4a28bc1bd0e31142e413801486070c0c09744f5847e331a26ac241049633021d0cf15046635fa0d1c3a1154e2ab2005c4f50346028c00580151042053401d84d50a3d13f627e850b047e08cc722450ba28a397227ed0f91a8d13d600a800b009213ae2758e831cce08fc6aa44eb89d6092c2c244eb9cba090c6a544d58a9217a2256d053032204dc7c5423799fe08dc66244939c8e3042237cd9f1b3a188c6d043db9b8237143118dc2873f0e440c343038d1619aa174c0df02ee0ef450683db155e064a13ec54d0779099e3eb827704e23c3204ac281036d01462908f7d1f0218947b8401b8a32149406486b1032613fc282805101ce212c28c80c90326014413481790036003c0798267012a052a133c45b0f760134306416f865248d45cb40e784ce2e1c13740c7865e0282028c5190d620a9416a400fa7e64e6c26a80e70a3224c4439845b08de196422789950982003c028868702de215499c8977018d05be9558493194a0b7464c405189aa1464292818d0322518c9248167102a05ba007c93108de4fcc9cd86590982135428c852504d62054007819128c649240b78166801f21cc4ca86871d0e24c42378873132a1a1c735939b126211bc9f98659098201443268873132a1a1c13e8519060607e40078aa880a324c443989950d0e04f423793f327361964260826b102a497c32f84d50a320ca40288061073e11ec2568e9905d207e41cd856080a321cc4ca86871d0e24c443989950d0e4fcc9cd865f05d2014475542e9926221cc4ca868708de4fcc9cd86590982135428c85251ef6327c78d823505a207e47a6800f0fa60ba455c4051a73624c422d8873132a1a1c23793f30cb213041358815089e0a8c275830317620142181c2411d6101464988873132a1a1c23793f327361964260844f0c9a116c15186210a3207e4007939d00a237ec6ea858904f60c0a275c4d50a3234cc23d824103f113060dc81bd043912b6439899501ce20421cfc873132a0e7a249c5190a4a09bc10e8189015a0c542834245848a35fa1e6c52d24990c1e18389151006156c4874307879a2574803879321f60c1c4b043cd8a5a0f34498890e8887146c003814905590f364ae881324990dd64af83cd06ea255a1e6c6f512be257428784c9079a4d1c4ab43cd879a2584551894486eb17744a8862100e624c44ae87cb0992124a156c18d0322470407940958bee145c2dd876106ca0d5c0088abf012a004c346855b099a48241ba826b269a279204ac4cd0a2e0ab40918095285e2e54839854908850256a1a82210332025415288308957347424384331265128628c8bf0843f152410f449780761e6a243cae5125a2b7a116ccef1076091c1168d0488df4e6c33293f288cf199432d848688bb372407d8d5a88a308ec7c643e1994e326c1238cba86bb00f48b643599db6199477243559ae220a219ecd6b1b26320c6c843399c022b62192c00b0d950c861cd87a70f561d6438188d50166378a176c0150f1214643f542ab890605e4908424f84663962126c67f041317442e2821c80e7243c104891b12121fd400a824d122e2bfc0ba8073121a11445c7424d802a0c9c104891b121232dc3ec910b228e242c8a48904841308244879149121508261048015121d0826484820905260a5c48781750dce0d7419e890a8413082419383e1121d0826482890905562434190874d0e921cfc3ec890f121a08240ba8aff16f6245a104c90d064a242410485df049e093405881c10b3d0aae357890f0672242c8669235235a245c2fc817509920bb4489421186b2002c1aa4183809a00820b7caa101e500b625784a1005a05bc566402d8a1600b412f886f005a00ec236847311ba052c0c1402d805a13fc908402d842200b423684fb055641c42708497095611bc22e84a1095a12bc27a84670b86106c1d682ab08da41c4659449788da13842378665196511be4488c6518d20f7c633421189fe13b410889f086db07d415c402d805a0db40cb88b086db00b4108c6bb04c100b62368473042200b4458825f06da1b746528549046a1d6c63e402d805a11b44e68cb886db1cdc12f4211807e052c27f84ed11ba260c0c9402d990e11b423984af0942125c01f88e5092e11bc0f9871703e613040a3846d055641c41298c7d005a0db41b584eb042231b2275c1471949084604d90590e0e1cc41088301194113060a3846d055641c46584497916211be27f84ed092e064412f85eb08dd125e2608c7d04be00ec24b86bf1971125e12f8235092d130612f803b037241ac05187ad0d06152437d85d2892f097c01d86bf194911be27f84fd0eb60c7a15dc68504c102ee2369238805b32c4636802d07ca02ec56442b181860082157c0af00410aae15584ff09da064a155c183007611b423984af0296184c23684730076052c0dc84ab09da12848dd920103f201d410d418389fe13b40c840498562172c00a8049055e0aac2f0857903050abe157800b06b10abe00a82af009204d2158c01505620abc40482af03190ac600a82bb0afa21341588c1a85770abc15d43e180163a221d0cd75104a363a1c7c55d0bc109167a982451d99)) (q (ReplayFast.packedGroup 6 0xe445b681308723198429f431da2aa191c2278389082616bc4b585030b5e22540ca40cd8372033416283d4806b113c01a86530c7e150429f84a510a50aae005834d018e0e4a05ec00b063e0c74161834e806b113c01a8b40811b174420b4035806a19040b1844f0ff500d6320865b006a43f42278bf5011a4a9c15a8e550b921fea046c0350cb60994005800f040a268a01ac00b089e00d401880bd0c820aac1c8800f01190e4601a80bd0c820e442ed87db16361ba44214391889e0aac018863b0f361f6a155c1131ced02f601a844f0fba0e4405e8b1b037209941f4863b055613449fb84a50a810e46227854f0bb60aac0c1859b27ea18ea01ac44f0d76148c2ed83910fba2c6c01a851d0776024c153866f0a22187457184a08a3b113c76c40358a46176c22783910d7606e461a866f0c1e1474005844f006a1f7458d83cd0546003c90286b50d0e1a044ec43918016148c2ed86bb089e196c32082690d7a00d40078519011a1f6c58d91ff009a0f5c1d78116811b0234902839108311af632d86410a461aec22785111cee013482183bf1031148e22786bd0a8214fc25284ef23e6104c2f0857d0a451af6227865b0c8239dc35e857d0e3a144235ec44f0d791aee22786bb0afa183435ec5e10fee47ca35dc00b27ea196c1348641089e144400d85cb17961c74004801715cd148e3228522817b113c05e81130a82200429f40bd8016113c3ee8b1b0c76098c007844f0fba2c6c05e80928d6b002c438834d018e113c7b08deb02023f1a31dd39b0c75093e1278d5a8d63395c28846938ca6148a31bc00b0de117ae2f58e57134117ae0608e57206217a60c892ef02f205f482d42118a36084224dc51b0316065c977849b0fa9030606086930182146c2f485eb260e1cdc3ad8b648bd717a40c58e068bd317a4060851b031a45940b985eb0c7a395c43786df1d622f2c9669411024a18dc7558ce71d3230946ac45e981821a54358884b0bd215243149165022a125a358c695018205cc5b281150c521ab6a1a850a8d2b0304349cc1b0cb6170a060c0c10aa305342a884ea818301a440d92a7026902be0108187018208540574085810a0492346c00b056e094a15ac2b50cfb0f1409246639d5a3a941cb8e9a86bf0d7c1a740898112049231bcccb1b7a0e6c6e044c5952609ba22fca670cb2345a1dfc6bd05450cae061849883371264065818c82671abc1a284c517fa19f488441258016066c605868d0cc61a94092851b180a401c3c990fb21ea0b7c73d412580161a34331819b181604940bb88c1032606441df81328337002c092910117450496005869303361a54092807f17450496005868d0cc604944aa832b14da18dc22f80d31e311a56005868d0cc6049474590a30f2e1f0c604819b0d2625546008b71053225ec8168ba28337002c605812512aa29b4346866316e2066c3f84693801629b45ea812512aa1a343318b7115fa2594454412580160494536468d8016003c4fb467980162a8c03f86f48cc7002c60342b181960ac215ec00b057918de0058c028c27194c32a861288cb00c401a826e856b11949b9839d056a345a30bc17d20a1184e7d08d2107323eaa0e7c84b039d124e005849308763ca2306c00b00350ae600582b887eb0fd43dd4609837206f41c78b648be7002c4d145f180162ae22cfd2fb115d11e62cf84791d0501c62678070871f153c1c7434980160d222f7c4f10a0a064a1adc71700f9005629185ef06b60054772435b86b6282a2f7cf5b06b63df22e9c3e91e69174605387c8891736a46fc80f71a69090e2459338847b08fc1218e82802b08f4741400b801600542e1c3271d1116ee26a8d108b3f167c7c48d8c8b3f092c3f144799eda08fc6cf435b84820d6a119c23308f112ae327937e812b0bfc04a446b88d60e6468382271a2509e6080827888d73da41138f38881f3dc41138f3e879b2bfc15183cc85930b2492b43e19d763c2478283e11ad50fce7708fa71f5e37b468f43e18b7e269217ac35f05e903ee10d946481b3002c3774001a18a1ce4385809907e603ec05a800101b1069e05381a7061e28521c0c39507010ab68399239055a103a1bfc2a108d6171472a4245a6c6091411c823f1ac50d465ee912117ad0a2e06485f1023e045409180c506ca392c42885e10cb60d442e585c906fe105c1938f2f1bd23ef468b8fab05160fcc5c042a9817e032419b86dd07c20aa464e8bcb09e61b142f7878b065a4c1c3ea433781920d942a483370eb60acc8dd8b65023e045409182b30a921d6c06486450cae15ec1a883271e5e37a47de8d1715550cde19b8549017e310219bc3370191121e2558487125e11045764585820a1eca2a8c03b0bd215243ef806880e30d5c0a0801100e1142e0b9814d0a1645b45b2450b82e600e43ea44f389e613fc0be86c8846708cc7a3824b1af108ce119882289d310f421d84e889cf0e5483e41838062027c0c144ad823e0ada241c4831fe23fbc3138f768907139c7be86230c623e021b6c36d04c10ffe2a7855d0bda1302176c519101e12b2156c4a724c10126024800e8557453c40f421183f20ebc1564185831a32140c94053802e1b1436485ef030a141a024c00b002a0124108803f07fe014c241881f05550846024836507fe014c42582ed03190126024800b0a323d7c56680150a4a) (q (ReplayFast.packedGroup 6 0x2ac185818b2275070e30480c8833711640924181941a06020c3c5f7247105b60b682b70bf6354c091811f078a04940c3819b07323a520cdc16d056e354c0918e9c830f05b415b8d53023e33820b6c25f1aa5001619987510dee075c0ea8543000a084a088cdbb01ee3532054c39b024901fe13793430a2101de03b812480e70444365807f0dba0c1c035852d084202a43d986b30dd20e240e184fb17c601ca03fc6dd02221b2c035851502221b2c183852d09920dd49a486e90f221e4c3b890fb0efe1b9c42f807f072217e40b686b2822705dc0c884f1068a0d9c11187a1033504463749101060d03be1c48124819b134c09240599fda102428c852508da13349a886cf0da6400c02c40c78c6e3a22054c7ad0dda1b7422286ee806b085c10a81de805b06ec003801100ae06c200dc44f006a006c01680a9079a03348cf80c70c1a12943628412819b087408f8198811b462c092402d805a023406380a90799031e306869d043102a6024852d01ea0a8c3b7408d805a113c2928519011a18348cf874b164e411a046c519089e00b4151808d0a0601240888193032239dc8c18f1e805b113c2fb801b006a0664227802d249600f41c48a38805b1a1c00d8035005a066402480cb00a708ec0a587d4805b3b5c092801b006a08b400d803503320874227850b107e04541ce83991cee192c713401b8a3206e401a8871089e149400d8053005a031c066825f0cd60a8c30580a908223c7c421805521fa0ab409282ab02fa0f640e3800e819b00d400d80c700a601241518113030e43f402680ef103203320c3c0c700a60a8ca398049240a41cc09280c70546006c227887126720aaa089c0c705460124029801b089e21c43ee853924721fb4a398125240a0aac0a584a0819b193c13540c78c1a00b6029801b089e06e401a802d01c2031c01d811502260c0c07981910c7a1092063c02d00a6006c01a844f017a0acc08c85fb21fa14ec09284a5018e47cc314402d80a6006c01a844f092e02f415b81f321fa113c01a801b00a6125c05e82b703e600b4292812520e630dc063cd170ac220d41cb839d046e34a205ec66b0d1609aa029c01b089e06e401a8053018e19ac30580cd017a0bb401d8c530f122f040c383d707b2160421242ed817a0f34066801b006a113c063866b0c1609ac07f875317960e2402483ba817b003c00d8035089e031c335805310e204b418481b918a604bc875808300de061c29d84a5082a14042e780bd05d9033602983bf0199002e00584ac86a3002c1a8436d80160db23ddc00b1d8905be005816e8673002c19c430780160c1a1bac00b06e916e600585b88f67002c3e647ad80161f2a0e9c00b03a50a6e005829a865f002c19743e780160f9a050c00b01410eb600583ac8697002c1a547ab80162d8a3cdc00b1ce91dbe0058bac8ecf002c70547618016360a3acc00b15751d360058c208e93002c5cb474180161ffa370c00b0dc11cfe005876e8e73002c56c47378016223a398c00b10891c6600588568e17002c46842b780160ada15fc00b057d1c0e005881c8dff002c60a46fb80162b4a37ac00b18191bce0058a6e8de3002c5d246ef8016304a376c00b18211bae00588c48dd3002c4a246e78016254236ec00b12ad1b2e005891e8d93002c60b46bf8016307235ec00b16e91aee00589fa8d6b002c53846b380162562351c00b18311a5e0058c228d03002c5ed4677801627f2323c00b175118fe0058c1e8c77002c37a45d1801628d22e4c00b15ad16de0058adc8b5b002c4fc459b801627fa2c9c00b13b115de0058a028a83002c5eb453f801627a2291c00b17b9147600588aa88ef002c379434d80160d3220cc00b16cd105e0058b72881b002c55443a380162dda1cfc00b16f10e4e0058b5a8723002c4a0435f8016271a1a7c00b14e90cd60058a5a863b002c53942f18016299214ec00b14a909d60058a78837f002c4c641618016309a078c00b1755033600d8035089e031c335860b00a606e400781c7038a033420a839f07b1033600580cd00a6006c01a844f018e19ac30781b9001e0f540e380f1038a182c438850307ae103405e8c5302c21a1c340834f06360b1446588070799013e027805b0405058600581b9172a19dc0df903d06be1a5a066c00f038e006c01a844f018e19ac30780530372476c86f83a31636140c0a080cd18a61282007c00b001e17ca063c053089e21c4063829d02c20bc412982a71876002c007817d04ea2fc2178c00b02c2113c4388053053a031c839802d0a4a1d04007817d09421a8c13acbb7063d0586227887100a60a7401685250076097c0b08274853b1404359841505e24a520b0c44f229e193c73b405380a6113c0b0864f0a7d05862278e76818f4554327901e80a7006c227803510e219ac307805304d6501c37f4053806a113c4388dff00a6002c73c80c7069a0a72029d18b001641cc092801b006a113c6ff8871001e16b473c80c70bee0aac1a6868715c6058200dc44f063a006c02983cd066a07dc0fa8b7c866b15dc2db8ccf0b261062029c01b063a15dc2278a330b6e0acc0fb812e8037113c00d86470a7d006e227801b0a7612940b184128037006c227809f0bee0a8c3f687c90a06002c0078f8a8037002c0dc80350a4a0e4401d847700a60cd400d405388e6014c12c4391889e) (ReplayFast.packedGroup 6 0x194091832480cb3a0c11880bd0bd600a41168f2f032e3c943308219022a0af2014c02900ca306a014c02902e5019601480bd008a0194332807c80cb00a402280bd0bd6065c330807c808b17ac03280bc805317ac05e80450052019632e8657032d00a62f580bd034600a436f81968053107405e8293038201142ec81cb04a21cf43df8cdb03be35ac02385eb1b1600a407a811d1a76087c6c781a50736019437e908d278218e20e5c0bd19b6077c02281cb06da17ac05e81970afa0af407a811d1bbe37846e98f870eca11fc6eb82851bc9072e66d80450afa077c2f581cb044a065c0ed87651c7608a414782831e5508a607b869f0675076e2f581da844b011410fc36d0179072e9c0804599b6077c2f581cb017a3a0c0cb821f1d12076c0228d8b1e063e6c15e8047004a049407a811d089a1a7c2cf8ddf051a3e7c2558f90808b049415e80f5023a11340228ac90ebe1c141128de31ba50896564875f0e0a4b02022c0291a76363c6b580450e56167c1468d930956362210fc5eb0396065c05e86510cca3a0c0ef8cdb043e3e847d98d971e163ef419088ae839702f40b281cb0179077e05e906b170602f40f485eb0572165432e8196839707d415c400f83d2003a0d1c2bd017b154405e81a3192a11b45fa803d1836145c0e581df09ba194c2d7869b0029077e05e855103462fd422c81de839715ec36184b1071a03cc3e041c3878e04920d1c551017a072c72581cb0aa202f40e1812508b22b540d192d9032e435400a41cb8396154405e81df183615420efc65903bd072e0398e7f19b6042472e41a3832e4b6434d40bd89d602f4288822520e6089409280bd055a068c0e582c3073608a2112c29b044a116460d429b85360ab605e82ad183508a6661822919f90b0e6c582291e450ab63298aa48537065c35880bd98360a6c11280bd055a1164092801520e6070a156c12b0d1619ba05ec29b044a196405e429b8b96089438e812b0caa1cb2112c07309d62bd438e84fc83bf01cc7ad8d21002a03f424b8de883b7336c740839b1cf9072e68481df1ea9009e1158026834b362c17c8d8e817b04ac38e80bc804f1594397400f82ca009c0d28197001e0adc72b8200801f05940078027034a3a2432d8e830c9e188415381cb1cfe0e5424341cb839633e468d8d1f1a3222bc51e87a507c6137c661825519f9072e0e58f091e0a3c1c45785850f4e35ac390825f084e3aea0e5ce8100e6158c3d287a7211a1c848268427039636bc3468eda8397072c2b2825f04aa0fcc5708ebe834b009c0b2841d0cca19743288fb31a423c2c7418fbd0b160694153821f115e076c3d2421f8bd6299a0d2ce830aca162c69082b7034a25c41ac41a584a6097c79783111b2d009e0b28b3b0566009c33281230cba116403e81250bf6299a013c2b3167603d40b28621032e17ec0d28fb31a423c2c7d58ee5073a15a40138ab4834b0acc59d81970bf603d431082170c9e196c0cc84670d6e318427981a50c5206340c9854900821b0a0d2ce8307c215940e681a5073a0cf40128ab4801f003c04641cd99f2347c68c8c831999003e0e681650cca065c1ca90730402003a0e6c165009214648aa8125039a41cc10085f2839b299c0b2c6611d11039e2f980e7044a18dc0c6821f006605140e6868702ca0a6c13482ad00e6201c32c864d04de1c5c84b854b05aa14a40c6813f2672217c10a84ed05961f4c3698dd8855b08940c6821f0066073409f8805053609a40b1806d098a1c5c05782d4844b06340a28687043e00cc0e6813f100a09a411284611f7e17c416e82d100e63bf47c782e10e2a0b0c2fa429b831a039c31d85f3028a4ae207cc12d01f201ca143c82f2555087e09381cd043e063414386830d8d0a1e1858286843f049c10f80570be226dc2f9421f824e07340538269031a086c2f941cd8eda212c2884127824e0a6a073d21109fe07340be85190a4a141410f80e6853728ec039421f831a212c0a390971096012428c8583285e06120e6c17d02f60634793884b106e073410f826a844b4dd441b857483af1a6406c4093941e3252018c21703ae0fa40398e5d1c4a00c45048cdb18f6009c32c829b04ba39240498e810ad2466438f8727211a1e343c78e0d1c7644b4742862b04ee4f141f8900e8127085c0eb8e5d00e600c466d8c7b0cb20a6c12e8e4901960fa471283ab1cfa06cc38f886127c63a1426f8e3a8063085c0eb8e5d00e6024c32980311b72040485e8e7e8063194c01885b927a9024e1568217044a049404981d50092228a156c217044a39f41f48e251d0215a40eb8e5d072a0ab40d987270f1e4f1474285c50c82298474342ad83ae1e1c15542259d0200c41f48e2503ae39740398bf5117e38fc1ca83b51c9239fc5e78225020238ec6dc81bb0ab64f5210bc21701920aac15692a702990ab606480c5230d0aae2e987f8846f15ac1ef87b1108d086679184471bad07ee0fd8636842f048c08f80c5017e03243b08c8118fe196c3308b830632065c6b2875a8303004404f8180842717742d641df87363d420ebc2b704c5075673f8e7d072e3a020e1c61308bd069e0608190832f0f1468b8124815702fc06f81c3018a12641de855f022a038c45082f7085e0d5c06480ab032e1d5c3fc40ab815648e471b83c5024a0c9c68b40ab88e614ac3e3821d034e))))) (q (q (q (ReplayFast.packedGroup 6 0x47e08f807282430484039407b80f601ca140c2a500e501be037807281c3038403940c5818a01ca05fc0bf00e501b6036807281bb03740394119823201ca01fc03f00e5002e0058072806b0c2c01a40058502001211ac37f1549025611a8094857b140c27b418f831e3a020b7c16f1cfd0676261819c804f18c4013424f849e3a2207dc17901f50aee23483a4857330b43bc418180120602155c2ab09f902460de83b6803f0f9c048401d803a007a006c00d0885048e091835c854700fc15142b5872a0dea159c39506f904961e48124855b0f0409242a98786049214dc37702490a562258124851b0ecc092428b876a0492144c44d02490a1e1d38124850b16bc0924087810e0492141c5a7024909462d28124848f0de4092423d8b52049211cc3b1024908ce1dc812480eb01d4092408181020492118c4cf024908be1c68124845b0e2c0924229a79243b2112c1b907a9087e1b2847a82eb01240ba4219852a01ca10bc48100c60d0c7fe415982b22b420f8c6210c75077e092845700e5076e22a81248107020c03941cd9b32349c6f541cb839639a207fc0ff025704ac03941cb99ca040c6ab41c986a60e8411f82271ae5070666b8b6f020a351a0d6d2a7056906963718397073a33fa0d1cf3b1e6e0e646814029878a04940d181a5005234320d2c397073a342a0d1c3c5024a3dac68783991ec9054e0a9800e832f08e4714418f9c5a08e4732416f9c5608e4731411182223372099c0f708dd038e0718133047a3d420b2c4d9047a16846c741538b76135427a413381c608f41258f66823711ac00740f1881e3eaa071cd7d1b3609046c540a9878a02a206fd19104d5036e2248124815714b43b7407d82de024201fc0ab007e002c03e9101031a09a41798592807f00fc055818d03720bcc03e91010b2500fe055807d007e05dc0c9851b01b604cc0a9925681b701f488080ab02ee064c28d818d03321f845e2936f050d00fe0bb80ab242217bc03e901d097600fc31d86da807f036c0cb807d02ee06b41a2892b0156064c28d818d0daa053c01f93931a02066206dc07d02ee06b480e84b90156058c20d86d501b6037c01fc07d015606340dc803f05d20a2412940df82ee02ac03e81ad02c6407425c841b0daa036c495818e81b702ac0b1901d0972105408d8126815f005435c857480fb02ac0bb81930a361a1c055807d001609a40c680af05e605dc0c9851b176e484431b8fbf05a23e3a057c0ab00fa002c0b28567031a09a41798beb027a05dc0c9851b0a12484413785110bb202bc2629043220a191c95f80f124361d9c35286fe815f02ac03e800b04d206340b180df002a036c506834b024e00cc05740db8156002c00a851104de09a40b2818d01be036c8219105254a04dc7fe84d10aa60fd4989407d815605dc908807d0326146c07186870c3611dc0e987ab1ff101f60bb80ab0326146c0c6807d007e0fb203ec177015617bc1a593ef125628349088477031a058c06f807d015e00cc29785f2832f05dc0559211117205920c7c07d054a17ca03ecc1b00f9046e0bb80ab0326146c0c6803302360fb2078c125257e45dc81287930a6203c20b9cce725d239aa0b6d2a70555059605580e68183135c09240a19cda3a9431a8eac80cb3a7c75086271cc5018e0be831e80172cec032865b0016459459d82b303922cec005806300c901c618582d88017019433286610c9e196c59d82b3022a085c00580a1037a42a43ad854900e10286032865b16760acc32786610cca045410b800b0bf62d92047c1e305ca4aaa005c00b01620f1409280c101424364047816c8183002c1e281250162059486c816d0dc608d40604165878a049442480c1048e1482060c18f1f9d0286050839d072e33c41238d28814302841238eeb1dea33cc2238dcc814334bc1cc8fd2811f0e741cb8d29046a33fa038c0c502fa48841c186c300e20642032cb3b01420194047834d01220c9c7cb40a1814203047478b3a8183028459d82b30552072403e40a181422cec95380c1267102f69b68e8881430acc15d8b3b045e0cdc1454091865e0282047cb3b056617c42c88327001e047c1198c35045d019659d82b30156063438b8065012202ac990851b167606643418629220a1564983845080cb02ac0c68b3b0566019434282f3011d024659d82b301221a1405e4091856602ac0c68b3b012219941ad4091967602ac159901d0252415406f818d11ea02440b984b9095217ec35083c0817b02ac32e81290232047c32e865b16760acc05e84a90972054411785cb0eae34ac58085e0817b3bc424a408f8cba2cec0478119141a05dc0c680332171023e09493a3011d01962a7855d04d20e3c59d85ec808b414c0c940299ec60e6c7b5400f8bd602f401480451066065c09182bd017a011401485eb1066065c091800f056d011605e8029008a30b4032864b170615c43db4065817a00a402285eb032e048c32882bc808b02f401485eb00ca065c0918045254e1ab43ad4065817a01940b282bc80cb02f40148115024601140d181f1254e3a0c03281cd1a3e189468c4065808a02f4014812303461d6c2de92a71d0607c408a85eb1d0a01947cc8ddf1e0618943aa41a3842e3a22032ce83022a048c73f84471b7101160328045017a0af40228e4b005101967128029017a3a0c1aa82311e5e) (ReplayFast.packedGroup 6 0x8dc74d8eb9206204c204bc5c304be38d4061811502ea0a9c74480971b92210c5de8e41055204c61718e08812f3acc2e182551cb2170412f8e350ada04540ba803b02623adc33390c527061cec74d86f90c3e025a098c64b279a3ab439a8e42822b2d0401d810b888a10f437640f9840e30b474740a9810e01ca04bc56d07be1c3204ac0311cd901ee62d866280cf15cc75c403b82da00ec03d809500ce1dcc91d409580f602540f9825f031a051c751409580f6098474f803b1c9e39fc66f80a91d3a025c0c38ea521160a9c0f481751c7a188c0238ea1012a123423b40a980f607d40e7409d848601b204bce9d19be02a4749407b9cc600c403d814d04ca3a7c66f8027038a00ec7278e7f012e07b471e8271008e0b7c1688ea31c0a39cc3da82fb036d025e0a6812f1cc6009c73f82030cf60b7c16891a31c0901ee7318031004e07140dc803b1c9e39fc0f581f71c7a3a74138858b05be0b447518e051ce604dc3da82fb0416025c04e8021009a36fa01dc07b02da188401d80f904a6096c731814d1d3e009c0fb810a81f300ec0f793811d3d01ee01d8d5102ea01ec6df80f9001603dc66f811504a607cc0984115807601ec07c862d04ae3a9474f81751aa238ac327816e80f705d401d8d511cfe01ec73193a31d3e092c1298e2b022a05be75085bf0e46063421590311d4504563278ea480f7029c0ba803b1cfe0a4c0138031029a013408a93b300f603b43078ea50c8209bc2328225100a0b141688e7280f700ec149814d0062009c73f807b02de071c16882df1d4639cc7028035256105be149817504de190475241158526009c018803b029a05b4051c25b03ee083201dc19702de028c12a93a3022a210401d82d882df36fc0cb816f031d065e73f8e630062096416e8e2a831f09540c7906b254e21020c7c2551c7a4a9c74f88411066260c74e8cdf0e5617ac749416fa54e095461688411d4241ac1478e3c82db38ac16e8e7e829b2dbc039410b8c6623a2050c03104ba0834104867f08ca009c03b8065015a0eb405040ad8d5e18da050c0ad037a03cc051802108e6042c15684a30141042e056847309620286196815918f10196050867102e900c60188069254e1c7407c40318062009c2758f3501461a24032820d02030a140ba4031804e040401887f9029a172c60d85e10b56042a018c55102024b542be84fd0076316c0b68227006105b67268397073239443508cd4820339fc0b78241044e3a7c96a8e4e80630754350800e804f009c08087f9029a172c2f08027020205bc0a680310ae2042e2bd818f03aa0e5c0cb41018062039c05880c90e320402018c02700621304073822b0196030c0b680cd01621ce437d8339249e38ac3ce8713081a09e408580cf01a20ef42e84279819a1ce437d924f0f26409419c8e7f00c20b8c8bf8e971c0a0dc42e484851d2500c6073822b004e05b406680b10bb20974018817505321ce437d83390eee14347158e4f0f261dac27283eb07a20f4c7e581b28063039c018822b0196009c0b685db04f2325436182ab062f0c8c03642aba5e212144d0427984f238ac7528e930ca619040d9856f1d3a31547504279819a0ce2115c02702da033419c816e82db039c0b680c8804f039c1f480271d3e08ac066833901924364155422b87d23a7c11580c9086e1bea115c3e90d3617ec3f440278372039c013822b01921a6c2fd824103a908ae05881018df62a542e4855b0be5009e07380270202032406681cf06723a72066c519019a14ea080c69b04823a02013c0e707d2167410680270202032405f86890555040607383e90b3a083408082ab0f3209043458e7f1c7609e46dc410184b2393c0848101067233541998db2804f039c1f4859d041a08ac01380c9062e38f408481010672334c6d8833380922ef218bd0b30b2e0c5a013c5c1004d01960328bb51cd218cc757432f90be01b2192ccbf19ae32b40394321a93639aa0e0c1c100e50c5e9ec812f96fa04ba0b6c16d02990b0e1618174841b0834335817486131aac18b806c806300c474442f18a320bc2183c51324390bde01b82b285e3033417b40dd83be17da036c53f00da0124291406d8a7e14742ad86810a8201b418382f1027a063406580c3079603740b442f18a3a156c87a868080db14742ad868121ea04f42a0818d0162018418482f100da10ec41680d108310c2603690551d22033c34090070f261e7481287130a8210ec1848061021602c459a818c861315047488681200e1e4c81281a7a2fe04f48ec80c117a503768ec80c08173066c0ba406d80da06340a1813d06ca086402485230d02069c2a080dd236e086c060822f0172074a06ec18d027a148c9f8841d06a203740944307864e003a0d3c2190d0201242918085236e1502036c365019202fc0628327001e01b410d80f3034d0c0e060808502d10be614a80ef05590bde0ef853a855312742da41d3824a5144154417582ea074a179c0cd21fd03d607a8fd485db03d462f42e981ea2fb2170c0f51bcd022e07a808a85b303d45e042d581ea118a076c0f501d90afe07a88b6856f03d415f413181ea0ada039c13100e504a60948072825b04b4039412f825e01ca144c28900e5066e0cd8072810f021c0394085810a01ca064c0c900e50b0e2298072823b04740394115822a01ca152c45b00e5)) (q (ReplayFast.packedGroup 6 0x4e4c56289c90b8e011404a822f00ee173420d80ff05960b54031803f00da0d24040409581e60aba022c231178a0844118822f00ee015409293390326011403684f902ee2a6c37080818c762a1a03dc02f0bc6014413092d52472160c0218c5b04621b0c84580bb0372084499c819300ee13e40bb807b024d014691c85830086316c06e8409005e0984118908b037208440c3807701b64f2c093402f8b06010c62d9239005e0374845802f050209ac07c81b90086160c3619239022a316c04080eb01c2015c1018283050a0a3431d903b00a205d2040d08b01f200bc1408126805f03e40dc80430b061b0c91c811518b608c484580bb020635ec12981f503d2042408b802f28b203bc01085cd148a14dc083402f82ea06e416a8095024a00bc66f822f01e608a40404117822e4c849e54117822a08c429380ef0a9a0494559840504224ce42f785d700f5042602185830d8606e4845923918b603e408181f5022a07e408441158026050408b4109881208c4010822f024a036c9e585cd020f4ce4082c3490e920442081c00501f348e42c1804318b608c484581b900ee084203dc05700da42fc37081fb00f62a1a06fc06f00e50206099808081970a540ba40bd868a01b205bd30f09b603f45048db3060236da005c00b02e902d61a1806c815b19f40d281a2814340140ae91950b25026e04d8e88813b0ba432f81c28137073417e8ddd1b0e03dc68a4099a3064b340764097815a0c6a04ac17509d210c41f74091854e071c13740819be637bc3118df080eb020403a8020806300c472e408b8afa1e02043c6bb0c020d7a033c0410309012e03e8741039900be1168124804b0bec3d740058056039c017800501162c52002c0e7000a00ac0ba8067039600bc025808709d60f740e381c5012238e46a38e67036a163401285bf075639841f2856b012a0d843398320812b4ddc0b88e6a8123040c3138d54810f4e040438103244e3562043c4fd010d022e32f8202810f391471c83111a8d019e025802b00ce190c2be939280f7004c02a9497058d019e01581270816012c073826b09d64ecc0e293cb012223e458a402f8056049c58a802f0816193489680de805f039c02581ed000a072c0158b15005e19640ba8067024e39c472e8e45010e01ec987809c810f3aa417f8a7700d901ee02b82e5145a079a033c1030c56354a017c12700ae039c02581ed000a00ac134826b09d60f7405381c7038a05d401080ed01d20a54980815702fe316c75390a1005e04ea032c4830cd205d2025c04b1c4209bc72e82d71cd64cc472d404b81ce09bc00281031a96350416b8d5926623522002c06719ae336c65f823f0056049c025825b19aa026c0028ce100f6334c89681cb04ee18ac4768733053d001665f8cd719b608fc025825b19aa026c01581ed19a609c458a800503961634972820e800b1954093840b11f2171454f8ea90d820bfc002404b99d2338c1358cd70056049c02586490cbe072c31381748097338c1358cd719b632fc11f81c518b200ac67085650c6205d432680650396334c13d858d0b7e021c23a829f0e8e1d0c3a287a90dee41743c687a3115e4edc1b986070c0a179c26586910096127a043c68719cd01ee6708cd719b632fc11f802b04b6335467482710136162c11f81270cb205d431581cb11f23aa417f820a80cf09bc6688cdb05ae339c9988cd880cb049c0538cdb04d2015c07680e905a209fc8508cd8805f00ac093826f0206352c6aa802f0406015c075813705a23522017c1ed0c92350c45a8d56805700ec19281c1021201ca013c03b008e000e00180cd0076009c142802a8007000c013c0cd067200ea001c0cb0006004c03b81d1025d000e0019095004e48e41188210804f033401d8027005705d427484450dd9009e001867d03d6022484a82b1019a00ec01382f90925009e25382310d0e381c00e859280074254066803b040a01dc15880031c5a388431a8175092608ec01382f904621a1a013c2330422447a001c0cb212a081403b80f3056207f4066823b00060974106824d2262009c160903101420a42013cc7902b20932001c21d09360b740c8813705a639ba000c03b16823a240008e6d012a009c01581071ab600bc0328265000500be736810919d207dc9c18e351d3606cc2b7802f0e4a1d74023836f050a13a2023c43708821bb2015c0011cda009c04a8c931d1203240c685ef02c609a4039812d0066013404380f30f160bdc33181f700070b7471a400180f6002c0008ce9000600ac6ad8129004a4e8c72c824f01360a0413080b51c6a1c243838c4d0e023ab42b890c31c86137c0238caf1d6e163c25a402b80163652001c07b001605d400180f90191000e01d807b1d6600046748e891ab6063412583e300061c2482e88471d3640c475c400180f6002c0ba8c931d1200ec08f81191ab606346e480990002081c759862f04960f8c75682810b1e0ea474d856b016e019c25a4001823e356c08c8dc9013230d471a80bd0056095c05a8e590e0e000475b93cd0f0a390a03dc03b0b8604540ba808b0bb2195c322826104c6176c3b18ead1d6e38d40c6810519d200cc03d93168117170c08a8175054e00ec04b8d5b031a11740828ce900660134045813f01d606645aa8eb8812f3acc2e181151d1200ec12f82551c6a39642e0809719d2) (ReplayFast.packedGroup 6 0x1c123857f0a8e00ac008828b000600b4017826f0122199484886211c6a356c75989671c8500be001800d0056005c003857f048e153c2a48043065600bc95540438006003414580110056005c003857f048e00b414a80b1019e10741b48293054e043c38787110ed61e5c1368af315da3ad457c402d8a9e05dc01680c3049100be10e830b0cfd00b62a3862104de02443288665009e122c01181e5011e00b2011c0231ada36ac69f828f03b1008e4b393171e1d001e00682950c4200ac008828d0516000c4e8838304de001c00480230ca20a9c33280ed0086013c8cc87270f1e22f401785690b4616247fa402f8aca168c457858703ca3c3a00bc01105aa005c017404f9ba233dc07b8d68802f05dc006854f048e005c25784730a9a06a200bc63b001a091c2bf854f0a960a2c0bb802b00220a3414382390006013c02f8893068e26ac0318017059e4a92031c5370db206c202fc003001a08e41458287051a0044015863b0afe091c027854f02ee06bc124404f8a9e152c20580e500ca14dc15b804f248a3ff4952404f84020bbc050402fa59227440c6402b805600bc00682950c75012e1b282110b9a0412017c02f294a32540c6402f801a00ac14a857b050e00bc2f685c50f8900be017800d00560a5400882b705160a3411c80030402015c0dd8210805f003414d846d00560a540ba85270af60044146828b0006012c12e851b173e00bc027867b02f2421a027c1ff0f763c747bb8d131daa3c047c087d11595012e006802b052a15ec001807e80570034145801105aa197432c828d00062e7c0258363014e03b402b802a80970044001800d05160a3416a865d0cb2012c6358b9f2796027c74880ed00ae07fc2f9404b800e002401e80ed0e9d00de72f8cdd01fa36ea01ac21d192a1442017c04f109e190c10e40138af623c2008c00d0512066c1458239000600fc064818d008200bc00882810a223dfc09340118192004492e85f2802306340f081e30022004c02d8599043e052c85c84f9153500be00680c9031a0a34143828b000600ac140811d006a3a2401781990be606f4a30821b042a0c5a01ac00d033618ea017c003001a0a2c14680c900560a040c694a5028a17ca015c1ff01cd0036001800d01920634020877b033200bc0fc933904421524015402f8a360aca015c00d019201c200dc63b25490036006800300960ba400d802f0a3600ac01a80c30fe6152c2ed857f0a360874561817d08da149c01b830f0626025c9524037857a18dc39f8450806b000c1378bf10af6139a017c003005e0ad42ed826e8057006c025800300561fcc2a485db0cfd00ae00d804b000609bc1b1857b0bc6196462d803724ae1d3a00dc04b0cba19443328063006a146c00d857f070211f43f98c5b032a517c5b58007001205dc0154035800600bc01a81988037018c025865d0006017c0cc801b00e3483c62d401b8a36006a02fc04b00c601b4332805f0006048c3f98a870a96315c3ea40638006018c3f9857f1341018e02586650006019c15a857f00c5019e0be90b680c70acc020924480bf012c32e800300be146c01782b3056a066400480410a9215fc038822080bf012c328866500c6197400682e90a4e000c03384fb0a0210141eb805f142a1d040cc803d0fe6153c1de405f8096194433280630cba000c02f8199032a0c2c1c092a480bf003402582e90ca219940338501134e0f5c200840500c60a9c0018123005e1fcc18f85470a9615fc85d948b057e04e4922805f075d019e03185270006064c01787f30f1615fc033830d2549019e38d806c80c714140be81770e81014651b8c7680970034170404598de317407b8c74803715240fc8220801b006c2bd8c5b056a133400640439b4a37d407b8d308037006c1c0857f0fe60632015c0e90095006e28c8049003600bc015403585660ad400493ce805f00f4159402b80ce063200dc4cd20c2010462d854b003600ac0a08003005e048c9a8803501b21abc10b4035859a4aaa017c4cd20c2010462d85490a32000c0cc81f926720882015c66526a1006e28c8525000609bc10e803d18b60acc2a4857f08da1334830818926a200ac00d86e51dbe0c54955402b800609bc01e82b3099a316c2bf906126a206242368ac30a3205d4022800304de00f462d8ac31d9605d2013c429042a00d41a182f48007160c0218c5b000600ac12f80c9005e0234013939f02e600bc2c1804318b6422c36192390056000c12f808d004e0a1c9cf81b90462032410885cd0026096481890b125e202dc036402784be009c064402fa116160c0218c5b00060a14015825f247208c40dc802f273e084402b8202805f0a1411881b9042208bc03b8124800700bc31d8002808b417c1ee4003805e000c0ba802b04be0324132848300a2013c02240518216147a027c40b05a90116017800302ea00ac0648265009e0144022810b273e3f92028c6310c663f7c6fa939f01fa34c2027c02f02ea00ac12f80c902163dc49cf882b1a2501166fc80fd1a6900be2c1804318b603342c1908b008648e462d802b04ca097c0ba8003046206e4143935101b20844027903d0da20f72001c02b0b06010c62d828d04be000c064402b8b06010c62d802f04c20114146938300550116028802f04c24b540dc80430b061b0c91c811518b608c4845807b178a))) (q (q (ReplayFast.packedGroup 6 0x10ec0df81a106bd0056024808d0155004e2388078801f002c00b803700fe02f402580810055002e00580130b25002e0058019003a007c0078121064e00c2007c00b01ee086400e8c951036005404d8041001d007e06b8018803b002c07b821901ce06340418143101201cc05780b900820acc00f40198092002c07b8219007e004c06480e7031a020c09e8073083a02e40728fbb098e14c43c9902522fe191a009c019082e002c07b8025043201241d1839f003a18dc8ec8012804b0d7c00cc00b004a009c00c8025001601a40458615065d006601a8025007e1bcc00580f701d21bfc37683310d4a143c02180bf018a18dc34884c9002600543f385ad083a086400c80510566046a021c00b004f13ac27e92d50269009601f80350de603240c6813d004a03a437f86ed0a1e1f3c87a80710a361382012c0c9031a04f400580e701ee00fc012826b04de02443f2802701a6015419180e50d4e21fc2d6821909c100d6033801d8d32002c07b803f00860324073818d027a0094135826f01221f9401382c30172034c07291b70f721e443b8801d024e033c50986bb04321b2200ec18d010601bc0f580f30039009e039812d0146029c0268026804b03242f7818d0016039c34c80f7008a00d402d808f00e6037c0968083006603cc01281eb003b007485c4043807e002c04a804301ca02a406b8041254e01b206bc00b0aa102a60058f350016206c3fc406d815210cc03640958d32002c07b80150b220a842be809480cf00fc00580e901d6019c0c680c9017e039431b87b908661e443b8910b01e20b0c06b86b5228e1afa078c05101e103ae07486370027002c05c80a9019202fc00a8051054208d43428101002502a605480e680cf04f4074803f01f203ac072850d0f7210cc8db8791221603ec13a831d0d52019a07dd1470aed0396072834e81d7002c07480f701f2039c01f82190286020c1598073058618dc34380eb1fae0dac36440f98016032405f818b0c6e39b47448c911926089c18c8e5881ef145c064826881eb108428683cf0c0620f424791fa81d7107c1c380d70ee21e443dc834f02c21a944a440d7942631cc06b879a810b03bc0608303010a050c0e940e9807e02d602480aa804f1a64013408f816a023a007c1ad001d039603586ec80db072412292d508f100ae015806c803f007c0ba4019803205d2033c06700d9009e013806c81c7188417040e18c420bb204ec09d02e9037631082d481b308f40ba4091812205d206ac2f902e9034e15281748177454403640b7822601b2056c67900d9026e3498174812f0bec164409583ba05d2049c62107fd023e0ba82bb00d90236151817481170bec39440818f4201b203fc22300d901f6310875880f712dc0ba4071a67201b2032c6210e99018e17d855480bf1884843405d868201b202dcfc902e9015e8f9817480ab1cfc03640538c4226f2028c66d02e9013e551806c809b0bec30e404b8d5e01b2022c5e302e9010e3728174808319640ba40378c2205d201ac5db02e900be0be806c805b188406c402ba29a1df402a80ec8053035406886b48047060c02680fb01e9007e0a980e30aea0e6c32f8164801f04ac38e800e8033020c3508018801f003c014822701590066338808b0029004e3378174802309440ba400d801a08e400385190a7a076c00980d9001a001c06d82390a3214f47f680a1008205dc20481f9002214941438acd0035004e009800d0472001c28c853d03f2077c06d81db0a4a0a3414380030046007c0a782b9033227442368018803f05d400f802f01a2034c35e4023804605d2009c00d0472001c28c853d03f2076c0ef80db0a4a0a1c145800300562fdc016803508da283c282801307fe0844021817700fa00da021c15f03ae12f201bd3cb069200da017c29d0de6202c35a402d801a08e4003852503b6146406d802b03be0a1c14582b704c610240c693cb00965292015c17d01264ce2011c7c707ba09bc126861b029e05f4366878b13a1007e9e583da8033146429e81f90a4a155c30d8619080612ac15c86d10d9a066425e85070032185c184401b8d9e1b4c76f855d0a6d005e0d5806c802301240034009a20a01b2003c0031342001c28d8003090a17a2003c00900061a1c003803d00a5002600389d10a9e152c061803d0d0e00341458239079605a492e8ffd0035001e0218003005609bc343801700220034146828b0472151c0048621052a001c32882a70cca00bc9e58051009e122c022802303ca42ec0f1805b05d60172004c54b0a92000c015819900220b5400f85270012517c4588bf1170900262a5801f000600ac2a4819900124ce492b40098a96007c99c854b001a004416a8003005609bc15b801718ae002200fc00d00220b54001802b04de0adc1238199002e0a1c14584ef09e2063402b841b112600b4088805f0c76007a02fcdd9026e15142e68ffc805b000c01581990d0e005c008800d051a0a1c145823900be00b202bc00d0022005c146828b0006029c07480570401017e185801a80874b240c6400980da0a34143828b047206642ea841b0c3a00241c18893005a18ec04d402d8dc21b5436b804505ce101a00dc0070006006a003c017002200341458003052a001c9e5857f02e619949524017801a0a3400b80070afe00b4755402f8cca3fca016c00d002e) (ReplayFast.packedGroup 5 0xae04c83ec800f1a54015800680cf4cf4a178067046101362bc804508da013201ec00d007a0b62036ce1b1f7d01a628c80c900e1000e942800280cf038c001406581c2000a031c0dd00050186043800280bf084c001405d8bfa000a02dc0930005015e211800280ab01f400140538922000a028c0650005013602f8002809716c4001404792a6000a022c0530005010e405800280830fdc001403b960a000a01bd11d000500d69d5800280630a5c001402d8bfe000a015c5df000500a62ee8002804f10d400140258872000a011c43d0005007e2228002803b18e40014019887e000a00ac1f10005004e2168002801f0a64001400b805a000a003c3271d05000e00a800b0006001c00786c100260064060844100760ba400886371d120b7c7044019801e004c25f80070006002c34880188027003c34880070992004c001800b0033143c35285ad08761f9c19480a08027000c7488019064601740a882df02d600440094019801e1b0400a80c6802f05dc29584b30659004e00380150016124c9f886468023054443682a8801f00442bb8007001616b421d850d00061324298879321f61dfc007401180063a440088697000e002c37f843b24461e4c81281a723b202242db4011800602ec74886872921001e00a859b0006005400380c1246e022439c40079d22005431f870b0dda4154005836b000e04f40a1813f02b615340ce86a2800f005400580471d2218fc38586ed232a0ca482a80cf02a206340b380b1030220540308023150209cc80986a302c21e0c01b9101016e1c441cf80971aee018c133810c8007005c00a80e50016000c00a84c9000e3eec299879112ca004420b833f15fa1bfc3788699015a012c1fe86f48023000c0038fbb00220e8c33a8393001610ec01d801500250046001800b087600ec26480071f7614cc3c88965002a2bf4008801380261a1c31b8eb88027005402a40118016000c00380d1087600ec00e80cb27963b72003c4c90016156c8ad87370dd6458c017400380224df4a45857f0032000c00a8007028a002c379843b20f60b6a008c01f0f264094379831d202645745f3813d06d20cd40608019003e1e443b8800b0de610ec14e8731002a055400886b5279600a407a83f907f609d41c285f9236611cc4588cb518e2030c03a809c8023149c06a80cb01de0364008805700f6004a00cc01f0f2643ec3b5800b0de610ec05987750bca138c00c401f8016493c379401d8016493c3c990252026191a00cc32721c5005e00a800b002e166c0df85770b5a2f0c1af4017802e002c00a80190b5a10ec01d80550b25006600a8996802f00542cd800b0b5a)) (q (ReplayFast.packedGroup 4 0x5040a480130e0600240028053001e06fc35d815d10da09f200cc0130b25005628d8013001200140c8818d02f605dc0df80530b3617dc01e84888027001c0248000801f001c28683cf0081002601f80090156001c004803f037e001428a87cf0b3500263608049000a0c8c0634003801a000c35d40058022001c004803f000a009c024806906be017c0df8031005a007454c91468013001c0028027002201241af805f0d4a00b4007801d0f7a442c2c98037001206fa002c0070026001400680008027001c1788000800b001c002804906be010c35d40058d8218dc00380230d82018c02a80351fcd000e00386a50a2a0bc428c83cf008e017402b829303f21da402d800301620634908800501ce05e40198077004100460008006801b036c06640078de2003437585ad009208640aa86ed09c2001c064818d027a4fc420e80190026021437a400d801a01242d6400d8dda007c2878015099214d43c887930f2a442c87d879f0efe00ec378804f0dfd000600080e5001a3a442cd400d8002039401f8023002a1a1c7f4806300da00442cd40018002005438d4001802a00a40178025192600047598695001a011433b851b009a064c03380c8808b456c0228eb8804b145401285350f2600a4a1c406f898600a4013836b24e20c1c05886a700e1) (q (ReplayFast.packedGroup 3 0xe003806b000e000400180490aee0024024800501420034005836500b1002e003804b0ced001600880050169002602481be800b004428c852502ee3fb420480390142001400490ff0d9e002c80e8017095e12e4052801a801700440508005001243fc36a86d3081200fc292809f01da42fc645801100920182004cfed081200e401f8049099a00aa002c03f0a320144005806505e5000e00380050012008c009800f0cee000c2cd92230f22442c0cf835e8007001c28c8013001e19dc0378002801f004c007876f000e004c007859b003200540a081490e0600240028305241a0d7c347854d0b661aea007c019002a) (ReplayFast.packedGroup 0 0x1c001852d0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30709 : (runProg 6 (evenMask 217) (s30709,get4 s30709 0) p30709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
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
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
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
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h60 h62 h64 h78 h80 h87 h90 h94 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u26 Z1417 26) 28) 60)
  have u32 := (R u60 (R u28 (R u26 Z1426 26) 28) 60)
  have u20 := (R u60 (R u28 (R u26 Z1428 26) 28) 60)
  have u12 := (R u60 (R u28 (R u26 Z1429 26) 28) 60)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u62 (R u60 (R u26 Z2959 26) 60) 62)
  have good : Claims4 f s30709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4008,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1039 u92 92),(R (R Z5017 u12 12) u32 32),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2023,(R (R Z5753 u32 32) u102 102),Z2023,Z2023⟩,⟨Z2797,(R (R Z7177 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z182,Z4354,Z182,Z182⟩,⟨Z1159,(R Z5286 u102 102),Z1159,Z1159⟩,⟨Z2197,(R (R (R Z6260 u16 16) u80 80) u94 94),Z2197,Z2197⟩,⟨Z2942,(R (R (R Z7365 u16 16) u80 80) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z363,Z4696,Z363,Z363⟩,⟨Z1471,(R Z5414 u20 20),Z1471,Z1471⟩,⟨(R u109 Z2325 109),Z6812,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3353,(R Z7511 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u109 Z659 109),Z4894,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1781,(R Z5552 u87 87),Z1781,Z1781⟩,⟨(R u113 Z2557 113),Z6977,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3710,(R Z7686 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4088 u12 12),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1094 u87 87),(R Z5042 u12 12),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2051,(R Z5775 u32 32),Z2051,Z2051⟩,⟨Z2840,(R (R Z7295 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4484 u27 27) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1226 u20 20) u32 32),(R Z5323 u20 20),(R (R Z1226 u20 20) u32 32),(R (R Z1226 u20 20) u32 32)⟩,⟨(R u107 Z2226 107),(R Z6526 u58 58),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R Z7385 u16 16) u80 80),(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩⟩,⟨⟨Z392,Z4778,Z392,Z392⟩,⟨(R u26 Z1524 26),Z5455,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6855 u64 64) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3489,(R Z7597 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4941 u12 12) u20 20),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1859,(R Z5662 u27 27),Z1859,Z1859⟩,⟨(R u60 Z2645 60),Z7024,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3769,(R (R Z7781 u64 64) u94 94),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4208 u27 27),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1110,(R Z5210 u27 27),Z1110,Z1110⟩,⟨Z2067,(R Z5823 u102 102),Z2067,Z2067⟩,⟨Z2868,(R (R Z7317 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z276,(R Z4554 u32 32),Z276,Z276⟩,⟨Z1292,(R (R Z5359 u20 20) u27 27),Z1292,Z1292⟩,⟨(R u43 Z2243 43),Z6719,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3211,Z7417,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4816 u32 32) u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1610,(R Z5481 u102 102),Z1610,Z1610⟩,⟨(R Z2486 u80 80),(R (R Z6917 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3536,Z7623,Z3536,Z3536⟩⟩,⟨⟨Z883,(R Z4965 u12 12),Z883,Z883⟩,⟨Z1884,(R (R Z5683 u27 27) u102 102),Z1884,Z1884⟩,⟨(R u49 Z2688 49),(R (R Z7063 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3828,Z7797,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z141,(R Z4300 u20 20),Z141,Z141⟩,⟨Z1134,(R Z5254 u27 27),Z1134,Z1134⟩,⟨(R Z2098 u102 102),Z6044,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2884,(R (R Z7336 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨Z333,Z4608,Z333,Z333⟩,⟨(R u28 (R u26 Z1321 26) 28),(R Z5383 u20 20),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u45 Z2306 45),(R (R Z6774 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3262,(R Z7458 u94 94),Z3262,Z3262⟩⟩,⟨⟨Z559,(R Z4867 u32 32),Z559,Z559⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5526 u27 27) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6937 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3653,(R Z7666 u64 64),Z3653,Z3653⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z4996 u12 12) u27 27),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1956,(R Z5716 u32 32),Z1956,Z1956⟩,⟨Z2750,(R Z7140 u94 94),Z2750,Z2750⟩,⟨Z3877,Z7837,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4020 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1044,(R Z5023 u12 12),Z1044,Z1044⟩,⟨Z2029,(R Z5757 u32 32),Z2029,Z2029⟩,⟨Z2815,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z187,(R (R Z4374 u27 27) u87 87),Z187,Z187⟩,⟨Z1163,Z5299,Z1163,Z1163⟩,⟨Z2203,(R (R Z6280 u16 16) u80 80),Z2203,Z2203⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z372,(R (R Z4737 u12 12) u87 87),Z372,Z372⟩,⟨Z1490,(R (R Z5423 u87 87) u102 102),Z1490,Z1490⟩,⟨Z2329,(R Z6820 u94 94),Z2329,Z2329⟩,⟨Z3375,(R Z7536 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4925 u12 12) u27 27),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u107 Z1815 107),(R (R Z5562 u87 87) u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),(R Z7001 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3721,(R (R Z7703 u58 58) u94 94),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4097 u12 12),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1098,(R Z5050 u12 12),Z1098,Z1098⟩,⟨Z2055,(R Z5785 u32 32),Z2055,Z2055⟩,⟨Z2846,(R (R Z7300 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z233 65),(R Z4512 u27 27),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1241,(R (R (R Z5330 u20 20) u32 32) u87 87),Z1241,Z1241⟩,⟨(R u107 Z2230 107),(R (R Z6600 u64 64) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3121 45),(R (R Z7389 u16 16) u80 80),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4788 u20 20),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1572,Z5460,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6865,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3498,(R Z7601 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4947 u12 12) u20 20),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1866,(R (R Z5666 u27 27) u32 32),Z1866,Z1866⟩,⟨Z2666,(R Z7033 u64 64),Z2666,Z2666⟩,⟨Z3795,(R (R Z7785 u58 58) u94 94),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4220,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,(R Z5214 u102 102),Z1114,Z1114⟩,⟨Z2080,(R Z5831 u102 102),Z2080,Z2080⟩,⟨Z2872,(R (R (R Z7323 u16 16) u80 80) u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u78 Z287 78),(R Z4562 u32 32),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1302 u90 90),(R Z5367 u20 20),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6730 u64 64),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R Z3236 u64 64),(R Z7422 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4843 u27 27),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1619 u87 87),(R Z5487 u102 102),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2507 113),(R (R Z6921 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3589,(R Z7630 u58 58),Z3589,Z3589⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4970 u12 12) u87 87),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1888,(R Z5693 u27 27),Z1888,Z1888⟩,⟨(R u113 Z2713 113),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3833,(R Z7813 u58 58),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4324 u27 27),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1143 u94 94),Z5263,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6086,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2888,(R (R Z7340 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨(R Z347 u87 87),(R Z4628 u102 102),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1399,(R Z5389 u20 20),Z1399,Z1399⟩,⟨(R u45 Z2312 45),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3300,Z7468,Z3300,Z3300⟩⟩,⟨⟨(R Z613 u80 80),Z4871,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1731,(R Z5535 u87 87),Z1731,Z1731⟩,⟨(R u49 Z2526 49),(R Z6945 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3671,(R Z7672 u64 64),Z3671,Z3671⟩⟩,⟨⟨Z1016,(R (R Z5002 u12 12) u32 32),Z1016,Z1016⟩,⟨Z1965,Z5724,Z1965,Z1965⟩,⟨Z2764,(R (R Z7144 u64 64) u94 94),Z2764,Z2764⟩,⟨Z3881,(R (R Z7842 u58 58) u64 64),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4048,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1067,(R (R Z5029 u12 12) u102 102),Z1067,Z1067⟩,⟨Z2041,(R (R Z5763 u32 32) u102 102),Z2041,Z2041⟩,⟨Z2821,(R Z7246 u58 58),Z2821,Z2821⟩⟩,⟨⟨Z191,(R (R Z4384 u32 32) u87 87),Z191,Z191⟩,⟨Z1171,Z5309,Z1171,Z1171⟩,⟨(R u43 Z2213 43),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4742 u12 12),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1507,(R Z5445 u27 27),Z1507,Z1507⟩,⟨(R u45 Z2334 45),Z6825,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3395,(R Z7569 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R Z4929 u12 12) u102 102),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u107 Z1828 107),(R Z5576 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R Z7005 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3758,(R Z7769 u94 94),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4103 u12 12),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1102,(R (R Z5196 u20 20) u27 27),Z1102,Z1102⟩,⟨Z2059,(R Z5792 u102 102),Z2059,Z2059⟩,⟨Z2853,(R (R Z7304 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z247,Z4520,Z247,Z247⟩,⟨Z1245,(R (R Z5335 u20 20) u87 87),Z1245,Z1245⟩,⟨(R u107 Z2235 107),(R Z6646 u58 58),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3150 109),(R (R (R Z7393 u16 16) u58 58) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4793 u20 20),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1592,(R Z5466 u32 32),Z1592,Z1592⟩,⟨(R Z2457 u16 16),(R Z6877 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3517,Z7608,Z3517,Z3517⟩⟩,⟨⟨Z776,(R (R Z4954 u12 12) u27 27),Z776,Z776⟩,⟨Z1874,(R Z5673 u27 27),Z1874,Z1874⟩,⟨(R Z2675 u124 124),(R (R Z7054 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3813,(R (R Z7789 u58 58) u94 94),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4240,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1121,Z5218,Z1121,Z1121⟩,⟨Z2084,Z5843,Z2084,Z2084⟩,⟨Z2876,(R (R Z7327 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨Z308,(R Z4570 u32 32),Z308,Z308⟩,⟨(R u28 (R u26 Z1308 26) 28),(R (R Z5373 u20 20) u32 32),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨(R u107 Z2272 107),(R (R Z6764 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3242,Z7430,Z3242,Z3242⟩⟩,⟨⟨(R u107 Z545 107),(R Z4849 u32 32),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1624 u87 87),Z5495,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2511 113),(R (R Z6926 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3609,(R Z7653 u94 94),Z3609,Z3609⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4974 u12 12) u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u45 Z1898 45),(R Z5701 u27 27),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2720 113),(R Z7081 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3861,(R Z7821 u58 58),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z174,Z4334,Z174,Z174⟩,⟨Z1149,(R Z5270 u32 32),Z1149,Z1149⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6146,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2892,(R (R Z7345 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R Z351 u87 87),Z4650,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1407 u92 92),(R (R Z5396 u20 20) u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2316 109),Z6786,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7477 u58 58),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4877 u102 102),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1755,(R (R Z5542 u32 32) u87 87),Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R Z6962 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3680,(R Z7677 u64 64),Z3680,Z3680⟩⟩,⟨⟨Z1022,(R Z5007 u12 12),Z1022,Z1022⟩,⟨Z1996,(R Z5728 u102 102),Z1996,Z1996⟩,⟨(R Z2783 u102 102),Z7159,(R Z2783 u102 102),(R Z2783 u102 102)⟩,⟨Z3885,(R Z7847 u64 64),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4068 u12 12) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1089 u87 87),(R (R Z5035 u12 12) u102 102),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2047,(R Z5769 u32 32),Z2047,Z2047⟩,⟨(R Z2836 u87 87),(R Z7288 u58 58),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4404 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1211,(R (R Z5317 u20 20) u32 32),Z1211,Z1211⟩,⟨(R u43 Z2222 43),(R Z6342 u58 58),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3044 107),(R (R (R Z7381 u16 16) u58 58) u80 80),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z385,(R Z4747 u12 12),Z385,Z385⟩,⟨(R Z1514 u94 94),(R Z5449 u27 27),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6850 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3464,Z7574,Z3464,Z3464⟩⟩,⟨⟨Z724,(R Z4933 u12 12),Z724,Z724⟩,⟨Z1850,(R (R Z5655 u27 27) u102 102),Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R Z7015 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3762,(R Z7776 u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4120 u12 12),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1106,(R Z5203 u20 20),Z1106,Z1106⟩,⟨Z2063,Z5807,Z2063,Z2063⟩,⟨(R Z2864 u64 64),(R (R Z7308 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z271 u14 14),Z4532,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1249 u87 87),(R (R (R Z5353 u20 20) u27 27) u32 32),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2239 107),(R Z6694 u58 58),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R (R (R Z7397 u16 16) u58 58) u64 64) u80 80),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4805 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1602,(R Z5472 u32 32),Z1602,Z1602⟩,⟨Z2482,Z6886,Z2482,Z2482⟩,⟨Z3524,(R Z7617 u64 64),Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4958 u12 12) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1878,(R Z5679 u27 27),Z1878,Z1878⟩,⟨(R Z2679 u124 124),(R (R (R Z7059 u16 16) u80 80) u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3823,(R (R Z7793 u64 64) u94 94),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4276 u20 20) u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1127,(R Z5230 u87 87),Z1127,Z1127⟩,⟨Z2094,(R (R Z5965 u16 16) u80 80),Z2094,Z2094⟩,⟨Z2880,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2880,Z2880⟩⟩,⟨⟨Z323,(R Z4588 u32 32),Z323,Z323⟩,⟨(R u26 Z1313 26),(R (R Z5377 u20 20) u32 32),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2294 u124 124),(R (R Z6768 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3255,(R Z7442 u58 58),Z3255,Z3255⟩⟩,⟨⟨(R u107 Z554 107),(R Z4861 u32 32),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R Z5521 u27 27) u87 87),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2515 113),(R (R (R Z6930 u16 16) u58 58) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3633,(R (R Z7658 u58 58) u94 94),Z3633,Z3633⟩⟩,⟨⟨(R Z959 u20 20),(R (R (R Z4992 u12 12) u27 27) u32 32),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1939 u102 102),(R Z5710 u32 32),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2734,(R Z7109 u94 94),Z2734,Z2734⟩,⟨Z3873,Z7833,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z178,Z4344,Z178,Z178⟩,⟨Z1154,(R Z5276 u32 32),Z1154,Z1154⟩,⟨Z2177,(R (R Z6234 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u113 Z2924 113),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z356,Z4672,Z356,Z356⟩,⟨(R Z1411 u92 92),(R Z5403 u20 20),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2321 109),(R Z6797 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3328,(R Z7484 u58 58),Z3328,Z3328⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4884,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1773,(R (R Z5546 u32 32) u87 87),Z1773,Z1773⟩,⟨(R u113 Z2553 113),(R Z6970 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3686,Z7682,Z3686,Z3686⟩⟩,⟨⟨Z1034,(R (R (R Z5013 u12 12) u32 32) u102 102),Z1034,Z1034⟩,⟨Z2018,Z5742,Z2018,Z2018⟩,⟨Z2787,(R Z7169 u64 64),Z2787,Z2787⟩,⟨(R Z3986 u20 20),(R (R Z7852 u58 58) u64 64),(R Z3986 u20 20),(R Z3986 u20 20)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4010 u32 32),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1040 u92 92),(R (R Z5020 u12 12) u32 32),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2025,(R Z5754 u32 32),Z2025,Z2025⟩,⟨Z2807,(R (R (R Z7179 u16 16) u80 80) u94 94),Z2807,Z2807⟩⟩,⟨⟨Z184,Z4356,Z184,Z184⟩,⟨Z1160,(R Z5288 u102 102),Z1160,Z1160⟩,⟨Z2200,(R (R Z6266 u16 16) u80 80),Z2200,Z2200⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (R Z7366 u16 16) u80 80) u94 94),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z365,Z4720,Z365,Z365⟩,⟨Z1477,(R (R Z5419 u27 27) u87 87),Z1477,Z1477⟩,⟨(R u109 Z2326 109),Z6813,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3357,(R Z7532 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4921 u12 12) u20 20),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1782 u102 102),(R Z5555 u87 87),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2558 113),Z6978,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3712,(R (R Z7687 u58 58) u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4090 u12 12) u102 102),Z35,Z35⟩,⟨Z1095,(R Z5043 u12 12),Z1095,Z1095⟩,⟨Z2052,(R Z5778 u32 32),Z2052,Z2052⟩,⟨Z2841,(R (R Z7296 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z226 65),(R Z4496 u27 27),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1238,(R Z5326 u20 20),Z1238,Z1238⟩,⟨(R u107 Z2227 107),(R Z6588 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3105,(R (R (R Z7386 u16 16) u58 58) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z395,Z4780,Z395,Z395⟩,⟨(R u62 (R u26 Z1526 26) 62),(R Z5456 u102 102),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6856,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3491,(R Z7598 u94 94),Z3491,Z3491⟩⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4942 u12 12) u20 20) u32 32),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1862,(R (R Z5663 u27 27) u32 32),Z1862,Z1862⟩,⟨(R Z2651 u20 20),Z7027,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3773,(R Z7782 u94 94),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4212,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1111,Z5211,Z1111,Z1111⟩,⟨Z2068,(R Z5824 u102 102),Z2068,Z2068⟩,⟨Z2869,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z281 78),(R Z4556 u32 32),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1293,(R (R Z5362 u20 20) u27 27),Z1293,Z1293⟩,⟨(R u43 Z2244 43),(R Z6722 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3232 u64 64),Z7418,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4838 u27 27),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1611,(R Z5482 u102 102),Z1611,Z1611⟩,⟨(R u49 Z2495 49),(R (R Z6918 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3545,Z7627,Z3545,Z3545⟩⟩,⟨⟨(R Z906 u20 20),(R (R (R Z4967 u12 12) u27 27) u87 87),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1885,(R (R Z5686 u27 27) u102 102),Z1885,Z1885⟩,⟨(R u49 Z2694 49),(R (R Z7064 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3829,Z7798,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4314 u87 87),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1137,(R Z5257 u27 27),Z1137,Z1137⟩,⟨(R Z2099 u102 102),(R Z6068 u94 94),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2885,(R (R Z7337 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨Z335,Z4620,Z335,Z335⟩,⟨(R u26 Z1324 26),(R Z5384 u20 20),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u45 Z2309 45),(R (R Z6775 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3263,(R (R Z7459 u58 58) u94 94),Z3263,Z3263⟩⟩,⟨⟨Z593,(R Z4868 u102 102),Z593,Z593⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5527 u27 27) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),Z6940,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3654,Z7667,Z3654,Z3654⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z4997 u12 12) u27 27),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1959,(R Z5717 u102 102),Z1959,Z1959⟩,⟨(R u62 Z2751 62),(R Z7141 u94 94),(R u62 Z2751 62),(R u62 Z2751 62)⟩,⟨Z3878,(R Z7838 u58 58),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4024,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1063,(R Z5024 u12 12),Z1063,Z1063⟩,⟨Z2032,(R Z5760 u32 32),Z2032,Z2032⟩,⟨Z2816,Z7190,Z2816,Z2816⟩⟩,⟨⟨Z188,(R (R Z4376 u27 27) u87 87),Z188,Z188⟩,⟨Z1164,Z5302,Z1164,Z1164⟩,⟨Z2204,(R (R Z6282 u16 16) u80 80),Z2204,Z2204⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7371 u16 16) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4739 u12 12) u27 27),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1503,(R Z5425 u87 87),Z1503,Z1503⟩,⟨(R u45 Z2330 45),Z6822,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3378,(R (R Z7538 u64 64) u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z715 78),(R Z4926 u12 12),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u107 Z1818 107),(R (R Z5565 u87 87) u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),(R Z7002 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3733,Z7708,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4099 u12 12),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1099,(R Z5053 u12 12),Z1099,Z1099⟩,⟨Z2056,(R Z5789 u102 102),Z2056,Z2056⟩,⟨Z2847,(R (R Z7301 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z237 65),(R Z4514 u32 32),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1242,(R (R Z5331 u20 20) u87 87),Z1242,Z1242⟩,⟨(R u107 Z2232 107),(R Z6625 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3143 109),(R (R (R Z7390 u16 16) u58 58) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z402,(R (R Z4789 u20 20) u32 32),Z402,Z402⟩,⟨Z1586,Z5463,Z1586,Z1586⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6870,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3500,(R Z7602 u94 94),Z3500,Z3500⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4948 u12 12) u20 20),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1867,(R (R Z5667 u27 27) u32 32),Z1867,Z1867⟩,⟨Z2667,(R Z7035 u64 64),Z2667,Z2667⟩,⟨Z3799,(R (R Z7786 u64 64) u94 94),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4224 u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1115,Z5215,Z1115,Z1115⟩,⟨Z2081,(R Z5834 u102 102),Z2081,Z2081⟩,⟨Z2873,(R (R Z7324 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R u78 Z290 78),(R Z4564 u32 32),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1304 u90 90),(R Z5368 u20 20),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z6732 u16 16) u80 80),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3237,(R Z7425 u94 94),Z3237,Z3237⟩⟩,⟨⟨(R Z509 u90 90),(R Z4844 u27 27),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1620 u87 87),Z5490,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2508 113),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3591,(R (R Z7632 u58 58) u64 64),Z3591,Z3591⟩⟩,⟨⟨(R Z931 u90 90),(R (R (R Z4971 u12 12) u87 87) u102 102),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1889,(R Z5694 u27 27),Z1889,Z1889⟩,⟨(R u113 Z2714 113),(R Z7073 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3854,(R Z7815 u58 58),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4328,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1145 u94 94),Z5267,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6088,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2889,(R (R (R Z7341 u16 16) u58 58) u80 80),Z2889,Z2889⟩⟩,⟨⟨Z348,(R Z4632 u102 102),Z348,Z348⟩,⟨Z1401,(R (R Z5390 u20 20) u102 102),Z1401,Z1401⟩,⟨(R u109 Z2313 109),Z6780,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3310,Z7469,Z3310,Z3310⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4872,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1742,(R Z5536 u87 87),Z1742,Z1742⟩,⟨(R u49 Z2528 49),(R Z6950 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3672,Z7673,Z3672,Z3672⟩⟩,⟨⟨Z1018,(R Z5003 u12 12),Z1018,Z1018⟩,⟨Z1966,(R Z5725 u102 102),Z1966,Z1966⟩,⟨Z2773,(R Z7151 u64 64),Z2773,Z2773⟩,⟨Z3882,Z7843,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4056 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1068,(R (R Z5030 u12 12) u102 102),Z1068,Z1068⟩,⟨Z2043,(R (R Z5764 u32 32) u102 102),Z2043,Z2043⟩,⟨Z2830,(R (R Z7263 u58 58) u94 94),Z2830,Z2830⟩⟩,⟨⟨Z192,(R Z4388 u87 87),Z192,Z192⟩,⟨Z1201,(R (R Z5313 u20 20) u87 87),Z1201,Z1201⟩,⟨(R u43 Z2214 43),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3037 107),(R (R Z7377 u16 16) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z380,(R (R Z4743 u12 12) u102 102),Z380,Z380⟩,⟨Z1509,(R (R Z5446 u27 27) u102 102),Z1509,Z1509⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6828 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3399,Z7570,Z3399,Z3399⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R Z4930 u12 12),(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨Z1833,(R Z5577 u87 87),Z1833,Z1833⟩,⟨(R u113 Z2604 113),(R Z7006 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3759,(R Z7772 u94 94),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4104 u12 12),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,(R Z5197 u20 20),Z1103,Z1103⟩,⟨Z2060,Z5798,Z2060,Z2060⟩,⟨Z2856,(R (R (R Z7305 u16 16) u58 58) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z263,(R Z4522 u102 102),Z263,Z263⟩,⟨Z1246,(R (R Z5336 u20 20) u87 87),Z1246,Z1246⟩,⟨(R u107 Z2236 107),(R Z6650 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3151 109),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4794 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1594 u27 27) u32 32),(R Z5467 u32 32),(R (R Z1594 u27 27) u32 32),(R (R Z1594 u27 27) u32 32)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6879 u58 58),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3519,(R Z7610 u58 58),Z3519,Z3519⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4955 u12 12),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1875,(R Z5674 u27 27),Z1875,Z1875⟩,⟨(R Z2676 u124 124),(R (R Z7055 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3816,(R (R Z7790 u64 64) u94 94),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4252,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1122,Z5221,Z1122,Z1122⟩,⟨Z2085,Z5853,Z2085,Z2085⟩,⟨Z2877,(R (R Z7328 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z309,(R Z4572 u32 32),Z309,Z309⟩,⟨(R u28 (R u26 Z1309 26) 28),(R (R (R Z5374 u20 20) u32 32) u102 102),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R u107 Z2273 107),(R (R Z6765 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3244,(R Z7432 u58 58),Z3244,Z3244⟩⟩,⟨⟨(R u107 Z547 107),Z4853,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1660,Z5498,Z1660,Z1660⟩,⟨(R u113 Z2512 113),(R (R Z6927 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3610,(R Z7654 u94 94),Z3610,Z3610⟩⟩,⟨⟨Z936,(R (R Z4975 u12 12) u87 87),Z936,Z936⟩,⟨(R u45 Z1899 45),(R Z5704 u27 27),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2725 113),(R Z7086 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3863,Z7823,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z175,Z4336,Z175,Z175⟩,⟨Z1150,(R Z5271 u32 32),Z1150,Z1150⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6165 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2893,(R (R Z7347 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z352 u87 87),Z4652,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1408 u92 92),(R Z5398 u20 20),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2317 109),Z6788,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3315 u124 124),Z7479,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z618,(R Z4878 u102 102),Z618,Z618⟩,⟨Z1756,(R (R (R Z5543 u32 32) u87 87) u102 102),Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z6965,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3682,Z7678,Z3682,Z3682⟩⟩,⟨⟨Z1027,(R Z5008 u12 12),Z1027,Z1027⟩,⟨Z2006,(R Z5731 u102 102),Z2006,Z2006⟩,⟨(R (R Z2784 u102 102) u126 126),Z7160,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩,⟨Z3886,(R (R Z7848 u58 58) u64 64),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4080 u12 12),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1090 u87 87),(R Z5037 u12 12),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2048,(R Z5770 u32 32),Z2048,Z2048⟩,⟨(R Z2837 u87 87),(R (R Z7292 u58 58) u64 64),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4408 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1217,(R Z5318 u20 20),Z1217,Z1217⟩,⟨(R u43 Z2223 43),(R Z6346 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3045 107),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z386,(R Z4750 u12 12),Z386,Z386⟩,⟨(R Z1515 u94 94),(R Z5450 u27 27),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6851 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3465,(R Z7576 u58 58),Z3465,Z3465⟩⟩,⟨⟨Z741,(R Z4936 u12 12),Z741,Z741⟩,⟨Z1853,(R Z5657 u27 27),Z1853,Z1853⟩,⟨(R u113 Z2617 113),Z7018,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3763,(R Z7777 u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4194,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,(R Z5204 u20 20),Z1107,Z1107⟩,⟨Z2064,(R Z5817 u102 102),Z2064,Z2064⟩,⟨(R Z2865 u64 64),(R (R (R Z7311 u16 16) u80 80) u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z272 u14 14),Z4536,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1250 u87 87),(R (R Z5354 u20 20) u27 27),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2240 107),(R Z6698 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u62 (R Z3181 u58 58) 62) u64 64),(R Z7402 u94 94),(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩⟩,⟨⟨Z455,Z4807,Z455,Z455⟩,⟨Z1604,(R Z5473 u102 102),Z1604,Z1604⟩,⟨(R Z2483 u80 80),(R Z6892 u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3525,Z7618,Z3525,Z3525⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4960 u12 12),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1879,(R (R Z5680 u27 27) u102 102),Z1879,Z1879⟩,⟨(R Z2680 u124 124),(R (R Z7060 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3825,(R (R Z7794 u58 58) u94 94),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4280 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,(R (R Z5248 u27 27) u32 32),Z1128,Z1128⟩,⟨Z2095,(R (R Z5966 u16 16) u80 80),Z2095,Z2095⟩,⟨Z2881,(R (R Z7332 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨Z328,(R Z4592 u102 102),Z328,Z328⟩,⟨(R u26 Z1315 26),(R (R Z5378 u20 20) u32 32),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 Z2299 45),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3258,(R Z7455 u94 94),Z3258,Z3258⟩⟩,⟨⟨(R u107 Z556 107),(R Z4862 u32 32),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R (R Z5522 u27 27) u32 32) u87 87),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2516 113),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3635,(R (R Z7659 u64 64) u94 94),Z3635,Z3635⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R Z4993 u12 12) u27 27),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1944,(R Z5711 u32 32),Z1944,Z1944⟩,⟨(R u62 Z2742 62),(R Z7117 u64 64),(R u62 Z2742 62),(R u62 Z2742 62)⟩,⟨Z3874,Z7834,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z179,Z4346,Z179,Z179⟩,⟨Z1155,(R Z5277 u102 102),Z1155,Z1155⟩,⟨(R Z2178 u58 58),(R (R Z6236 u16 16) u80 80),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R u113 Z2928 113),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z357,Z4676,Z357,Z357⟩,⟨Z1466,(R Z5407 u20 20),Z1466,Z1466⟩,⟨(R u109 Z2322 109),Z6806,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3337,(R Z7485 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4885,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1778 u102 102),(R (R Z5547 u32 32) u87 87),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2554 113),(R Z6973 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3691,(R Z7683 u58 58),Z3691,Z3691⟩⟩,⟨⟨(R Z1036 u92 92),(R (R Z5014 u12 12) u32 32),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2020,Z5743,Z2020,Z2020⟩,⟨Z2792,(R Z7170 u58 58),Z2792,Z2792⟩,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4012 u32 32),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1041 u92 92),(R (R Z5021 u12 12) u102 102),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2026,(R Z5755 u32 32),Z2026,Z2026⟩,⟨Z2809,(R (R Z7182 u16 16) u80 80),Z2809,Z2809⟩⟩,⟨⟨Z185,Z4366,Z185,Z185⟩,⟨Z1161,(R Z5291 u102 102),Z1161,Z1161⟩,⟨Z2201,(R (R Z6270 u16 16) u80 80),Z2201,Z2201⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z7367 u16 16) u80 80) u94 94),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z366,(R Z4734 u12 12),Z366,Z366⟩,⟨Z1484,(R (R Z5421 u32 32) u87 87),Z1484,Z1484⟩,⟨(R u109 Z2327 109),Z6814,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3359,(R Z7533 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u109 Z663 109),(R Z4922 u12 12),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1784,(R Z5558 u87 87),Z1784,Z1784⟩,⟨Z2574,(R Z6981 u64 64),Z2574,Z2574⟩,⟨Z3713,(R Z7701 u94 94),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4092 u12 12) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1096,(R Z5046 u12 12),Z1096,Z1096⟩,⟨Z2053,(R Z5779 u32 32),Z2053,Z2053⟩,⟨Z2843,(R (R (R Z7298 u16 16) u80 80) u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z227 65),(R Z4498 u27 27),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1239,(R (R (R Z5328 u20 20) u27 27) u87 87),Z1239,Z1239⟩,⟨(R u107 Z2228 107),(R (R Z6594 u58 58) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z398,Z4783,Z398,Z398⟩,⟨(R u62 Z1528 62),Z5458,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6858,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3495,(R Z7599 u94 94),Z3495,Z3495⟩⟩,⟨⟨Z750,(R (R (R Z4944 u12 12) u20 20) u102 102),Z750,Z750⟩,⟨Z1863,(R (R (R Z5664 u27 27) u32 32) u102 102),Z1863,Z1863⟩,⟨Z2660,(R Z7030 u64 64),Z2660,Z2660⟩,⟨Z3793,(R Z7783 u94 94),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4214 u32 32),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1112,(R Z5212 u32 32),Z1112,Z1112⟩,⟨Z2069,(R Z5827 u102 102),Z2069,Z2069⟩,⟨Z2870,(R (R Z7320 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z4558 u32 32) u102 102),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1299,(R Z5364 u20 20),Z1299,Z1299⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6724,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R Z3234 u64 64),Z7419,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4839 u27 27) u32 32),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1614,(R Z5483 u102 102),Z1614,Z1614⟩,⟨(R u49 Z2505 49),(R (R Z6919 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3546,(R Z7628 u58 58),Z3546,Z3546⟩⟩,⟨⟨Z921,(R (R Z4968 u12 12) u87 87),Z921,Z921⟩,⟨Z1886,(R Z5688 u27 27),Z1886,Z1886⟩,⟨(R u113 Z2708 113),(R (R Z7065 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3830,Z7803,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4316 u87 87),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1140,(R Z5258 u32 32),Z1140,Z1140⟩,⟨Z2100,Z6074,Z2100,Z2100⟩,⟨Z2886,(R (R Z7338 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨Z341,(R Z4624 u102 102),Z341,Z341⟩,⟨Z1397,(R Z5385 u20 20),Z1397,Z1397⟩,⟨(R u45 Z2310 45),(R (R Z6776 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3298,(R (R Z7460 u64 64) u94 94),Z3298,Z3298⟩⟩,⟨⟨Z606,Z4869,Z606,Z606⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5531 u27 27) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),Z6941,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3656,Z7668,Z3656,Z3656⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z4998 u12 12) u27 27),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1962,Z5718,Z1962,Z1962⟩,⟨(R u62 Z2754 62),(R Z7142 u94 94),(R u62 Z2754 62),(R u62 Z2754 62)⟩,⟨Z3879,(R Z7839 u64 64),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4032,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1064,(R Z5025 u12 12),Z1064,Z1064⟩,⟨Z2034,(R (R Z5761 u32 32) u102 102),Z2034,Z2034⟩,⟨Z2818,(R Z7200 u58 58),Z2818,Z2818⟩⟩,⟨⟨Z189,(R Z4380 u87 87),Z189,Z189⟩,⟨Z1165,Z5303,Z1165,Z1165⟩,⟨Z2206,(R (R (R Z6286 u16 16) u58 58) u80 80),Z2206,Z2206⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z7373 u16 16) u80 80),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z376,(R Z4740 u12 12),Z376,Z376⟩,⟨Z1505,(R Z5426 u87 87),Z1505,Z1505⟩,⟨(R u45 Z2331 45),Z6823,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3388,(R Z7564 u58 58),Z3388,Z3388⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R (R Z4927 u12 12) u32 32),(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨(R u107 Z1819 107),(R Z5566 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),(R Z7003 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3735,Z7718,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4100 u12 12),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1100,(R Z5193 u20 20),Z1100,Z1100⟩,⟨Z2057,(R Z5790 u102 102),Z2057,Z2057⟩,⟨Z2850,(R (R Z7302 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z239 65),(R Z4516 u32 32),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1243,(R (R (R Z5332 u20 20) u87 87) u102 102),Z1243,Z1243⟩,⟨(R u107 Z2233 107),Z6630,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3145 109),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4790 u20 20),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1587,(R Z5464 u32 32),Z1587,Z1587⟩,⟨Z2435,(R Z6872 u58 58),Z2435,Z2435⟩,⟨Z3501,(R (R Z7603 u58 58) u94 94),Z3501,Z3501⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4951 u12 12) u20 20),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1870,(R (R Z5668 u27 27) u32 32),Z1870,Z1870⟩,⟨Z2670,(R (R Z7036 u58 58) u64 64),Z2670,Z2670⟩,⟨Z3800,(R Z7787 u94 94),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4232,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1117,Z5216,Z1117,Z1117⟩,⟨Z2082,Z5838,Z2082,Z2082⟩,⟨Z2874,(R (R Z7325 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R Z296 u102 102),(R Z4566 u32 32),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1305 u90 90),(R Z5369 u20 20),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2269 107),(R Z6739 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3239,Z7428,Z3239,Z3239⟩⟩,⟨⟨Z512,(R Z4845 u27 27),Z512,Z512⟩,⟨(R Z1622 u87 87),Z5493,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2509 113),(R (R Z6924 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3594,(R Z7641 u58 58),Z3594,Z3594⟩⟩,⟨⟨Z932,(R (R Z4972 u12 12) u87 87),Z932,Z932⟩,⟨Z1890,(R Z5697 u27 27),Z1890,Z1890⟩,⟨(R u113 Z2718 113),Z7077,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3859,(R (R Z7817 u58 58) u64 64),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z172,(R Z4330 u32 32),Z172,Z172⟩,⟨(R Z1146 u94 94),(R Z5268 u32 32),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6094 u58 58),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2890,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2890,Z2890⟩⟩,⟨⟨(R Z349 u87 87),(R Z4636 u102 102),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1403,(R (R Z5392 u20 20) u102 102),Z1403,Z1403⟩,⟨(R u109 Z2314 109),Z6781,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7474,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R Z615 u92 92),Z4875,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1746,(R Z5537 u87 87),Z1746,Z1746⟩,⟨(R u49 Z2529 49),(R Z6958 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3675,Z7674,Z3675,Z3675⟩⟩,⟨⟨Z1019,(R (R Z5004 u12 12) u102 102),Z1019,Z1019⟩,⟨Z1967,(R Z5726 u102 102),Z1967,Z1967⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7156 u58 58),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,⟨Z3883,(R Z7844 u58 58),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4062 u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R (R Z5031 u12 12) u102 102),Z1076,Z1076⟩,⟨Z2044,(R (R Z5767 u32 32) u102 102),Z2044,Z2044⟩,⟨Z2834,(R Z7270 u58 58),Z2834,Z2834⟩⟩,⟨⟨Z193,(R (R Z4392 u87 87) u102 102),Z193,Z193⟩,⟨Z1204,(R (R Z5315 u20 20) u27 27),Z1204,Z1204⟩,⟨(R u43 Z2218 43),(R Z6316 u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3041 107),(R (R Z7378 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z382,(R Z4745 u12 12),Z382,Z382⟩,⟨Z1510,(R Z5447 u27 27),Z1510,Z1510⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6838 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3460,Z7572,Z3460,Z3460⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R Z4931 u12 12),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1837,(R Z5580 u87 87),Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R (R Z7007 u58 58) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3760,(R (R Z7774 u58 58) u94 94),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4106 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1104,(R (R Z5198 u20 20) u32 32),Z1104,Z1104⟩,⟨Z2061,Z5802,Z2061,Z2061⟩,⟨Z2859,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R Z268 u14 14),(R Z4524 u102 102),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1247,(R (R Z5339 u20 20) u87 87),Z1247,Z1247⟩,⟨(R u107 Z2237 107),Z6658,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3153 u126 126),(R (R (R Z7395 u16 16) u58 58) u80 80),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4801 u27 27),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1599,(R Z5468 u32 32),Z1599,Z1599⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6880 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3521,Z7612,Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4956 u12 12) u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1876,(R Z5675 u27 27),Z1876,Z1876⟩,⟨Z2677,(R (R Z7056 u16 16) u80 80),Z2677,Z2677⟩,⟨Z3817,(R Z7791 u94 94),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4258 u20 20) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1124,(R (R Z5225 u32 32) u87 87),Z1124,Z1124⟩,⟨Z2092,Z5856,Z2092,Z2092⟩,⟨Z2878,(R (R Z7329 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z310,(R Z4574 u32 32),Z310,Z310⟩,⟨(R u28 (R u26 Z1310 26) 28),(R (R Z5375 u20 20) u32 32),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R u107 Z2275 107),(R (R Z6766 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3246,(R Z7433 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u107 Z548 107),(R Z4859 u32 32),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z5502,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2513 113),(R (R Z6928 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3613,(R Z7655 u94 94),Z3613,Z3613⟩⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R (R Z4978 u12 12) u87 87),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨(R u109 Z1930 109),(R Z5708 u32 32),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),(R Z7093 u58 58),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3866,(R Z7830 u58 58),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z176,(R Z4340 u102 102),Z176,Z176⟩,⟨Z1151,(R Z5272 u32 32),Z1151,Z1151⟩,⟨Z2155,(R Z6166 u64 64),Z2155,Z2155⟩,⟨(R Z2916 u58 58),(R (R Z7349 u16 16) u80 80),(R Z2916 u58 58),(R Z2916 u58 58)⟩⟩,⟨⟨Z353,Z4656,Z353,Z353⟩,⟨(R Z1409 u92 92),(R Z5399 u20 20),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2318 109),Z6789,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7480,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4879 u102 102),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1771,(R (R Z5544 u32 32) u87 87),Z1771,Z1771⟩,⟨(R u113 Z2551 113),Z6966,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3683,Z7679,Z3683,Z3683⟩⟩,⟨⟨Z1028,(R Z5011 u12 12),Z1028,Z1028⟩,⟨Z2015,Z5738,Z2015,Z2015⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7166 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,⟨(R Z3974 u12 12),(R Z7850 u64 64),(R Z3974 u12 12),(R Z3974 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4082 u12 12) u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1091 u87 87),(R Z5038 u12 12),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2049,(R Z5773 u32 32),Z2049,Z2049⟩,⟨(R Z2838 u87 87),(R (R Z7293 u16 16) u80 80),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4420 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1222 u20 20) u32 32),(R Z5321 u20 20),(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨(R u43 Z2224 43),(R Z6348 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3047 u124 124),(R (R Z7383 u16 16) u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z389,Z4769,Z389,Z389⟩,⟨(R Z1516 u94 94),(R Z5453 u27 27),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6852 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3467,(R Z7577 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4937 u12 12) u20 20),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1856,(R Z5658 u27 27),Z1856,Z1856⟩,⟨Z2628,Z7022,Z2628,Z2628⟩,⟨Z3764,(R Z7778 u94 94),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4200 u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R Z5207 u20 20),Z1108,Z1108⟩,⟨Z2065,(R Z5818 u102 102),Z2065,Z2065⟩,⟨(R Z2866 u64 64),(R (R Z7314 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z273 u14 14),Z4540,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1251 u87 87),(R (R (R Z5355 u20 20) u27 27) u102 102),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2241 107),(R Z6700 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u62 Z3182 62) u64 64),Z7411,(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨Z459,Z4809,Z459,Z459⟩,⟨Z1605,Z5477,Z1605,Z1605⟩,⟨(R Z2484 u80 80),Z6897,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3528,Z7619,Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4961 u12 12),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1881,(R (R Z5681 u27 27) u102 102),Z1881,Z1881⟩,⟨Z2681,(R (R Z7061 u16 16) u80 80),Z2681,Z2681⟩,⟨Z3826,(R (R Z7795 u64 64) u94 94),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4284 u20 20) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1131,(R Z5252 u27 27),Z1131,Z1131⟩,⟨(R Z2096 u102 102),(R Z6026 u64 64),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2882,(R (R (R Z7334 u16 16) u80 80) u94 94),Z2882,Z2882⟩⟩,⟨⟨Z330,Z4600,Z330,Z330⟩,⟨(R u28 (R u26 Z1318 26) 28),(R (R Z5381 u20 20) u32 32),(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R u45 Z2300 45),(R (R Z6771 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3260,(R Z7456 u94 94),Z3260,Z3260⟩⟩,⟨⟨(R u107 Z557 107),(R Z4863 u32 32),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1676 u80 80) u92 92),(R (R Z5523 u27 27) u87 87),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u113 Z2517 113),Z6933,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3639,Z7663,Z3639,Z3639⟩⟩,⟨⟨Z970,(R (R (R Z4994 u12 12) u27 27) u102 102),Z970,Z970⟩,⟨Z1949,(R Z5712 u32 32),Z1949,Z1949⟩,⟨(R u62 Z2748 62),(R Z7127 u64 64),(R u62 Z2748 62),(R u62 Z2748 62)⟩,⟨Z3875,(R Z7835 u58 58),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z180,Z4348,Z180,Z180⟩,⟨Z1157,Z5281,Z1157,Z1157⟩,⟨Z2195,(R (R Z6242 u16 16) u80 80),Z2195,Z2195⟩,⟨(R u113 Z2934 113),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z359,Z4680,Z359,Z359⟩,⟨Z1467,(R Z5408 u20 20),Z1467,Z1467⟩,⟨(R u109 Z2323 109),(R Z6809 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,(R (R Z7488 u58 58) u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4890,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1779 u102 102),(R (R Z5550 u32 32) u87 87),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2555 113),Z6975,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3707,(R Z7684 u64 64),Z3707,Z3707⟩⟩,⟨⟨(R Z1037 u92 92),(R (R Z5015 u12 12) u32 32),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2021,Z5746,Z2021,Z2021⟩,⟨Z2795,(R (R Z7172 u58 58) u64 64),Z2795,Z2795⟩,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4016,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1042,(R Z5022 u12 12),Z1042,Z1042⟩,⟨Z2028,(R Z5756 u32 32),Z2028,Z2028⟩,⟨Z2810,(R (R (R Z7186 u16 16) u58 58) u80 80),Z2810,Z2810⟩⟩,⟨⟨Z186,Z4368,Z186,Z186⟩,⟨Z1162,Z5298,Z1162,Z1162⟩,⟨Z2202,(R (R Z6278 u16 16) u80 80),Z2202,Z2202⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R (R Z7368 u16 16) u58 58) u80 80) u94 94),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z369,(R Z4736 u12 12),Z369,Z369⟩,⟨Z1489,(R Z5422 u87 87),Z1489,Z1489⟩,⟨(R u109 Z2328 109),(R Z6817 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3372,(R Z7534 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4923 u12 12) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u43 Z1789 43),(R (R Z5560 u87 87) u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,(R Z6991 u64 64),Z2575,Z2575⟩,⟨Z3719,(R Z7702 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4096 u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1097,(R Z5047 u12 12),Z1097,Z1097⟩,⟨Z2054,(R Z5782 u32 32),Z2054,Z2054⟩,⟨Z2844,(R (R Z7299 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z232 65),(R Z4500 u27 27),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1240,(R (R Z5329 u20 20) u87 87),Z1240,Z1240⟩,⟨(R u107 Z2229 107),(R (R Z6598 u64 64) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7388 u16 16) u80 80),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4785 u20 20) u87 87),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u62 (R u26 Z1537 26) 62),Z5459,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6862 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3496,(R Z7600 u94 94),Z3496,Z3496⟩⟩,⟨⟨Z764,(R (R Z4946 u12 12) u20 20),Z764,Z764⟩,⟨Z1864,(R (R Z5665 u27 27) u32 32),Z1864,Z1864⟩,⟨Z2664,(R Z7032 u58 58),Z2664,Z2664⟩,⟨Z3794,(R Z7784 u94 94),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4216 u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1113,Z5213,Z1113,Z1113⟩,⟨Z2072,(R Z5828 u102 102),Z2072,Z2072⟩,⟨Z2871,(R (R Z7321 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z285,(R (R Z4560 u32 32) u102 102),Z285,Z285⟩,⟨(R Z1301 u90 90),(R (R Z5365 u20 20) u102 102),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2247 43),Z6727,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3235 u64 64),(R Z7421 u58 58),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z500,(R (R Z4841 u27 27) u102 102),Z500,Z500⟩,⟨Z1617,(R Z5484 u102 102),Z1617,Z1617⟩,⟨(R u113 Z2506 113),(R (R Z6920 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3547,(R Z7629 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z922,(R (R (R Z4969 u12 12) u32 32) u87 87),Z922,Z922⟩,⟨Z1887,(R Z5689 u27 27),Z1887,Z1887⟩,⟨(R u113 Z2712 113),(R (R (R Z7066 u16 16) u58 58) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3831,(R Z7807 u64 64),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4322 u27 27),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1142 u94 94),Z5262,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z2101 u102 102),Z6078,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2887,(R (R Z7339 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨Z344,(R Z4626 u102 102),Z344,Z344⟩,⟨Z1398,(R Z5386 u20 20),Z1398,Z1398⟩,⟨(R u45 Z2311 45),(R (R (R Z6777 u16 16) u58 58) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3299,(R Z7466 u58 58),Z3299,Z3299⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4870,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5532 u32 32) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),Z6942,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3658,Z7669,Z3658,Z3658⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z5001 u12 12) u27 27),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1964,Z5719,Z1964,Z1964⟩,⟨Z2757,(R (R Z7143 u58 58) u94 94),Z2757,Z2757⟩,⟨Z3880,(R Z7841 u64 64),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4036,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1065,(R Z5028 u12 12),Z1065,Z1065⟩,⟨Z2038,(R (R Z5762 u32 32) u102 102),Z2038,Z2038⟩,⟨Z2819,(R Z7236 u58 58),Z2819,Z2819⟩⟩,⟨⟨Z190,(R (R Z4382 u32 32) u87 87),Z190,Z190⟩,⟨Z1167,Z5306,Z1167,Z1167⟩,⟨(R u43 Z2212 43),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2999,(R (R (R Z7375 u16 16) u58 58) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4741 u12 12) u32 32),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1506,(R Z5443 u27 27),Z1506,Z1506⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6824,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3393,(R Z7565 u64 64),Z3393,Z3393⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z4928 u12 12),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R u107 Z1827 107),(R Z5572 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R Z7004 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3756,(R (R Z7732 u58 58) u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4101 u12 12),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1101,(R (R Z5194 u20 20) u87 87),Z1101,Z1101⟩,⟨Z2058,(R Z5791 u102 102),Z2058,Z2058⟩,⟨Z2852,(R (R Z7303 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z244,Z4518,Z244,Z244⟩,⟨Z1244,(R (R Z5333 u20 20) u87 87),Z1244,Z1244⟩,⟨(R u107 Z2234 107),Z6638,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3147 109),(R (R Z7392 u16 16) u80 80),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4791 u20 20) u102 102),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1588,(R (R Z5465 u32 32) u102 102),Z1588,Z1588⟩,⟨(R Z2456 u64 64),Z6874,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3506,(R (R Z7604 u64 64) u94 94),Z3506,Z3506⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4952 u12 12) u87 87),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1873,(R (R Z5672 u27 27) u102 102),Z1873,Z1873⟩,⟨Z2673,(R (R Z7053 u16 16) u80 80),Z2673,Z2673⟩,⟨Z3811,(R Z7788 u94 94),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4236,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1119,Z5217,Z1119,Z1119⟩,⟨Z2083,Z5839,Z2083,Z2083⟩,⟨Z2875,(R (R Z7326 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z300,(R Z4568 u32 32),Z300,Z300⟩,⟨Z1306,(R Z5372 u20 20),Z1306,Z1306⟩,⟨(R u107 Z2270 107),(R Z6747 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3241,Z7429,Z3241,Z3241⟩⟩,⟨⟨(R u107 Z542 107),(R Z4848 u27 27),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1623 u87 87),Z5494,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2510 113),(R (R Z6925 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3596,(R Z7652 u94 94),Z3596,Z3596⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4973 u12 12) u87 87),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u45 Z1892 45),(R Z5698 u27 27),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),Z7078,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3860,Z7819,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z173,(R Z4332 u32 32),Z173,Z173⟩,⟨(R Z1147 u94 94),(R (R Z5269 u32 32) u102 102),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6098 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2891,(R (R (R Z7344 u16 16) u80 80) u94 94),Z2891,Z2891⟩⟩,⟨⟨(R Z350 u87 87),(R Z4648 u102 102),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1404,(R (R Z5393 u20 20) u102 102),Z1404,Z1404⟩,⟨(R u109 Z2315 109),(R Z6784 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7475,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4876 u102 102),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1754,(R Z5541 u87 87),Z1754,Z1754⟩,⟨(R u49 Z2532 49),Z6959,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3677,Z7675,Z3677,Z3677⟩⟩,⟨⟨Z1021,(R Z5006 u12 12),Z1021,Z1021⟩,⟨Z1969,(R Z5727 u102 102),Z1969,Z1969⟩,⟨(R Z2782 u126 126),Z7158,(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3884,(R Z7845 u64 64),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4064 u12 12),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,(R (R Z5032 u12 12) u102 102),Z1077,Z1077⟩,⟨Z2046,(R Z5768 u32 32),Z2046,Z2046⟩,⟨(R Z2835 u87 87),(R Z7285 u58 58),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z194,(R Z4400 u87 87),Z194,Z194⟩,⟨Z1205,(R Z5316 u20 20),Z1205,Z1205⟩,⟨(R u43 Z2221 43),Z6336,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3042 107),(R (R Z7379 u16 16) u80 80),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z383,(R Z4746 u12 12),Z383,Z383⟩,⟨(R Z1513 u94 94),(R Z5448 u27 27),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2356 109),(R Z6849 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3462,Z7573,Z3462,Z3462⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R Z4932 u12 12),(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨Z1849,(R (R Z5653 u27 27) u32 32),Z1849,Z1849⟩,⟨(R u113 Z2614 113),(R (R Z7008 u64 64) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3761,(R (R Z7775 u64 64) u94 94),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4108 u12 12),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R Z5201 u20 20),Z1105,Z1105⟩,⟨Z2062,Z5806,Z2062,Z2062⟩,⟨(R Z2861 u64 64),(R (R Z7307 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z269 u14 14),Z4528,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1248 u87 87),(R (R Z5352 u20 20) u27 27),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2238 107),(R Z6682 u58 58),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R (R Z7396 u16 16) u64 64) u80 80),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4803 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1601,(R Z5469 u32 32),Z1601,Z1601⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6885 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3522,Z7613,Z3522,Z3522⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4957 u12 12),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1877,(R Z5676 u27 27),Z1877,Z1877⟩,⟨(R Z2678 u124 124),(R (R Z7057 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3818,(R (R Z7792 u58 58) u94 94),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4274 u20 20) u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1125,(R Z5229 u87 87),Z1125,Z1125⟩,⟨Z2093,Z5859,Z2093,Z2093⟩,⟨Z2879,(R (R (R Z7330 u16 16) u58 58) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z320,(R Z4576 u32 32),Z320,Z320⟩,⟨(R u26 Z1312 26),(R (R Z5376 u20 20) u32 32),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2277 107),(R (R Z6767 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3252,Z7441,Z3252,Z3252⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4860 u32 32) u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1673 u92 92) u94 94),Z5505,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u113 Z2514 113),(R (R Z6929 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3620,(R Z7656 u94 94),Z3620,Z3620⟩⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R (R Z4991 u12 12) u27 27),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨(R u109 Z1931 109),(R (R Z5709 u32 32) u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2731,(R Z7098 u94 94),Z2731,Z2731⟩,⟨Z3868,(R (R Z7832 u58 58) u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z177,Z4342,Z177,Z177⟩,⟨Z1152,(R Z5273 u32 32),Z1152,Z1152⟩,⟨(R Z2176 u58 58),(R Z6168 u64 64),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R u113 Z2921 113),(R (R (R Z7351 u16 16) u58 58) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z354,Z4660,Z354,Z354⟩,⟨(R Z1410 u92 92),(R Z5402 u20 20),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2319 109),(R Z6792 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3322,Z7483,Z3322,Z3322⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4882 u102 102),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1772,(R (R Z5545 u32 32) u87 87),Z1772,Z1772⟩,⟨(R u113 Z2552 113),Z6967,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3684,(R Z7681 u64 64),Z3684,Z3684⟩⟩,⟨⟨Z1031,(R (R Z5012 u12 12) u32 32),Z1031,Z1031⟩,⟨Z2017,Z5739,Z2017,Z2017⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z7168 u58 58),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩,⟨Z3984,(R (R Z7851 u58 58) u64 64),Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4084 u12 12) u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,(R Z5041 u12 12),Z1093,Z1093⟩,⟨Z2050,(R Z5774 u32 32),Z2050,Z2050⟩,⟨(R Z2839 u87 87),(R (R Z7294 u16 16) u80 80),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4472 u27 27),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1223 u20 20) u32 32),(R Z5322 u20 20),(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨(R u43 Z2225 43),(R Z6486 u58 58),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u60 (R u28 Z3061 28) 60),(R (R Z7384 u16 16) u80 80),(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨Z391,(R Z4774 u32 32),Z391,Z391⟩,⟨(R Z1517 u94 94),(R Z5454 u32 32),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6853 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3488,Z7584,Z3488,Z3488⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4940 u12 12) u20 20) u27 27),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1858,(R Z5659 u27 27),Z1858,Z1858⟩,⟨(R u60 Z2636 60),Z7023,(R u60 Z2636 60),(R u60 Z2636 60)⟩,⟨Z3767,(R Z7779 u94 94),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4206 u27 27),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1109,(R Z5208 u87 87),Z1109,Z1109⟩,⟨Z2066,(R Z5819 u102 102),Z2066,Z2066⟩,⟨Z2867,(R (R Z7316 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z275 78),Z4552,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R Z1252 u87 87),(R (R Z5358 u20 20) u27 27),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2242,(R (R Z6715 u16 16) u80 80),Z2242,Z2242⟩,⟨(R (R u62 (R Z3184 u58 58) 62) u64 64),(R Z7414 u94 94),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u78 Z486 78),Z4812,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1608,Z5480,Z1608,Z1608⟩,⟨(R Z2485 u80 80),(R Z6900 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3531,(R Z7622 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4962 u12 12),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1882,(R (R Z5682 u27 27) u102 102),Z1882,Z1882⟩,⟨(R u49 Z2682 49),(R (R Z7062 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3827,(R (R (R Z7796 u58 58) u64 64) u94 94),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z139,(R Z4298 u20 20),Z139,Z139⟩,⟨Z1133,(R Z5253 u27 27),Z1133,Z1133⟩,⟨(R Z2097 u102 102),(R (R Z6038 u16 16) u80 80),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2883,(R (R Z7335 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z331,Z4604,Z331,Z331⟩,⟨(R u28 (R u26 Z1319 26) 28),(R (R Z5382 u20 20) u102 102),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u45 Z2301 45),(R (R Z6773 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3261,(R Z7457 u94 94),Z3261,Z3261⟩⟩,⟨⟨(R u107 Z558 107),(R Z4864 u32 32),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R Z5525 u27 27) u87 87),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2518 113),Z6934,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3641,(R Z7665 u58 58),Z3641,Z3641⟩⟩,⟨⟨Z982,(R (R Z4995 u12 12) u27 27),Z982,Z982⟩,⟨Z1955,(R Z5713 u32 32),Z1955,Z1955⟩,⟨(R u62 Z2749 62),(R Z7138 u94 94),(R u62 Z2749 62),(R u62 Z2749 62)⟩,⟨Z3876,(R Z7836 u64 64),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z181,Z4352,Z181,Z181⟩,⟨Z1158,Z5284,Z1158,Z1158⟩,⟨Z2196,(R (R (R Z6258 u16 16) u80 80) u94 94),Z2196,Z2196⟩,⟨(R u113 Z2937 113),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z360,Z4692,Z360,Z360⟩,⟨Z1468,(R Z5411 u20 20),Z1468,Z1468⟩,⟨(R u109 Z2324 109),Z6811,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3352,(R Z7499 u58 58),Z3352,Z3352⟩⟩,⟨⟨(R u109 Z657 109),Z4893,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1780 u102 102),(R (R Z5551 u87 87) u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2556 113),Z6976,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3708,(R Z7685 u58 58),Z3708,Z3708⟩⟩,⟨⟨Z1038,(R (R Z5016 u12 12) u32 32),Z1038,Z1038⟩,⟨Z2022,Z5749,Z2022,Z2022⟩,⟨Z2796,(R (R Z7173 u16 16) u80 80),Z2796,Z2796⟩,(R Z3996 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30709 ok30709)
