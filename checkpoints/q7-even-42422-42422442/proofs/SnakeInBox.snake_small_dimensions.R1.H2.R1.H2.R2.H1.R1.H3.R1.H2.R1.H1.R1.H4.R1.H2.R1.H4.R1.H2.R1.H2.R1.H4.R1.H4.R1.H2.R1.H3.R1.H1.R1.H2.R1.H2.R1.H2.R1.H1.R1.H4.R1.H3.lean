import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s16733 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112155286552600) (lf 57349) (lf 57349)) (node (lf 35737416622121) (lf 8560136023695180660784) (lf 35737416622121) (lf 35737416622121)) (lf 5973286937) (lf 3490073)) (node (node (lf 13624500363) (lf 116553870213166) (lf 13624500363) (lf 13624500363)) (lf 1515577) (lf 16577798375) (lf 3178857)) (node (node (lf 125905692598437) (lf 8560117987306438590472) (lf 125905692598437) (lf 125905692598437)) (lf 35738356146207) (lf 1144046262788374758) (lf 17046683715)) (node (node (lf 90068884478223274941366282) (lf 8707709960891962720276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 13893214411) (lf 13872496543863466033208) (lf 16107044894))) (node (node (node (lf 1597579) (lf 139646432968728) (lf 1597579) (lf 1597579)) (node (lf 837769598262853778) (lf 9002857885863061717048) (lf 837769598262853778) (lf 837769598262853778)) (lf 761933) (lf 3162411)) (node (node (lf 12013723795) (lf 1144046255204073536) (lf 12013723795) (lf 12013723795)) (lf 66524816023577) (lf 9150666052579048063176) (lf 3473785)) (node (node (lf 1035927981128999074) (lf 765702099425329164) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 35738356260913) (lf 16175194349) (lf 1144021519011135528)) (node (node (lf 24741897609229) (lf 8707664933691781955620) (lf 24741897609229) (lf 24741897609229)) (lf 15839371460) (lf 16846315707) (lf 136350985551916))) (node (node (node (lf 13221666949) (lf 139646432821278) (lf 13221666949) (lf 13221666949)) (node (lf 7852236857) (lf 8781713131959281877052) (lf 7852236857) (lf 7852236857)) (lf 1990891) (lf 3391803)) (node (node (lf 84628054252196339615170568) (lf 1062965523153518652) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 138001394393259) (lf 16040943787) (lf 3506559)) (node (node (lf 57727649128485) (lf 846774590507466764) (lf 57727649128485) (lf 57727649128485)) (lf 97926681115941660810297348) (lf 2007157) (lf 1117002669690388552)) (node (node (lf 130304007577771) (lf 6789194543922755797030) (lf 130304007577771) (lf 130304007577771)) (lf 62127843418185) (lf 17114816751) (lf 12482773050))) (node (node (node (lf 40134926082057) (lf 1144046255204073502) (lf 40134926082057) (lf 40134926082057)) (lf 101717107957911) (lf 15906709733) (lf 3440975)) (node (node (lf 12617728148) (lf 8781388844198808289288) (lf 12617728148) (lf 12617728148)) (lf 4362575931) (lf 130307497500845) (lf 12482797626)) (node (node (lf 101716705222821) (lf 7010510423617259749390) (lf 101716705222821) (lf 101716705222821)) (lf 13893165191) (lf 8121147447) (lf 13690830872)) (node (node (lf 26941189316623) (lf 6936804527508742930474) (lf 26941189316623) (lf 26941189316623)) (lf 134154714497172) (lf 3350935) (lf 139651399532616)))) (node (node (node (node (lf 548871) (lf 1116985074618007576) (lf 548871) (lf 548871)) (node (lf 11216124826914795126824) (lf 8707691962986127622194) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 679963) (lf 3440927)) (node (node (lf 1207006484530044938) (lf 1144050653250650158) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 35737953558569) (lf 16577781927) (lf 3342697)) (node (node (lf 8412490009117514285188) (lf 8560136001704948105224) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 34638576148511) (lf 1144045712696983758) (lf 109962102112280)) (node (node (lf 129205167038635) (lf 747687703466000420) (lf 129205167038635) (lf 129205167038635)) (lf 13893197963) (lf 16712114409) (lf 11274813480))) (node (node (node (lf 872488965) (lf 1144026463994478616) (lf 872488965) (lf 872488965)) (node (lf 4094107699) (lf 8707718987882426777656) (lf 4094107699) (lf 4094107699)) (lf 843877) (lf 3326251)) (node (node (lf 14295408773) (lf 950362884595482632) (lf 14295408773) (lf 14295408773)) (lf 136351858475176) (lf 9150666052579047833768) (lf 3219847)) (node (node (lf 1384489) (lf 1062939679260966924) (lf 1384489) (lf 1384489)) (lf 1441187619047702584) (lf 16175177961) (lf 13086752814)) (node (node (lf 59926403964941) (lf 7010591500505180471332) (lf 59926403964941) (lf 59926403964941)) (lf 100949364644900102929432590) (lf 1711434936395595868) (lf 524334))) (node (node (node (lf 2617319431) (lf 102258876825630) (lf 2617319431) (lf 2617319431)) (node (lf 4093943829) (lf 9003074085033454960744) (lf 4093943829) (lf 4093943829)) (lf 1990819) (lf 3408193)) (node (node (lf 2080595987) (lf 846751500762972168) (lf 2080595987) (lf 2080595987)) (lf 138001528610987) (lf 1941613) (lf 548888)) (node (node (lf 31339370061833) (lf 855787287454646284) (lf 31339370061833) (lf 31339370061833)) (lf 125908377247941) (lf 8121131093) (lf 954876383787122766)) (node (node (lf 130304007577765) (lf 828753596270444582) (lf 130304007577765) (lf 130304007577765)) (lf 680003) (lf 140204578824383) (lf 139650460008506))) (node (node (node (lf 92368171745412) (lf 1144006672784932904) (lf 92368171745412) (lf 92368171745412)) (lf 135802505339063) (lf 16443613413) (lf 3490133)) (node (node (lf 86441664369572064459407374) (lf 747672310303211528) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 4362575917) (lf 1067481769849749676) (lf 1597504)) (node (node (lf 128105521160357) (lf 8707709957593427836942) (lf 128105521160357) (lf 128105521160357)) (lf 57729796874309) (lf 17114800375) (lf 16643981336)) (node (node (lf 61026184060943) (lf 846770193803214890) (lf 61026184060943) (lf 61026184060943)) (lf 581655) (lf 3293449) (lf 139651667968076)))) (node (node (node (node (lf 1204357) (lf 1116992771199516696) (lf 1204357) (lf 1204357)) (node (lf 16107577512) (lf 8707709977384637136946) (lf 16107577512) (lf 16107577512)) (lf 2056403) (lf 3178789)) (node (node (lf 43433863667727) (lf 7527172404258653405242) (lf 43433863667727) (lf 43433863667727)) (lf 4362543145) (lf 66527500509225) (lf 3309933)) (node (node (lf 30239724216359) (lf 882780299124572168) (lf 30239724216359) (lf 30239724216359)) (lf 34638307647519) (lf 62129856946225) (lf 102265520603166)) (node (node (lf 8633913990596238000266) (lf 6494019616045590200356) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 59928820162573) (lf 1121531563521933496) (lf 116559507521576))) (node (node (node (lf 2483134469) (lf 1144006672784883742) (lf 2483134469) (lf 2483134469)) (node (lf 4094058533) (lf 8707746011679214305340) (lf 4094058533) (lf 4094058533)) (lf 1892581) (lf 3309873)) (node (node (lf 3691192343) (lf 950360687451242532) (lf 3691192343) (lf 3691192343)) (lf 34638710399019) (lf 7315742763) (lf 3441021)) (node (node (lf 57727112241189) (lf 792726996127137804) (lf 57727112241189) (lf 57727112241189)) (lf 565315) (lf 1990771) (lf 954865381221548067)) (node (node (lf 33538393350157) (lf 9002839860469435924516) (lf 33538393350157) (lf 33538393350157)) (lf 131405532717199) (lf 1711431637323710524) (lf 16643981358))) (node (node (node (lf 11208302727) (lf 136347495432222) (lf 11208302727) (lf 11208302727)) (lf 11363716799950965997588) (lf 7852597349) (lf 3547567)) (node (node (lf 1269899) (lf 6789041405042750504968) (lf 1269899) (lf 1269899)) (lf 9224227824150620029098) (lf 7315497005) (lf 1597470)) (node (node (lf 97318121824421) (lf 134148203872268) (lf 97318121824421) (lf 97318121824421)) (lf 8412670170696942895236) (lf 136905641205973) (lf 245784)) (node (node (lf 1062952877965025450) (lf 846767994779959334) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 1728659) (lf 2040049) (lf 14227767360))) (node (node (node (lf 109962438189188) (lf 1116985074618204200) (lf 109962438189188) (lf 109962438189188)) (lf 105015642841239) (lf 16443547813) (lf 3539287)) (node (node (lf 417827) (lf 9002776794681489833992) (lf 417827) (lf 417827)) (lf 1564735) (lf 69826572574767) (lf 13825065027)) (node (node (lf 128104984289417) (lf 6936714443421567451156) (lf 128104984289417) (lf 128104984289417)) (lf 99135754527527676485877828) (lf 16577880247) (lf 376862)) (node (node (lf 61027123585067) (lf 8707718980185845383210) (lf 61027123585067) (lf 61027123585067)) (lf 2023635) (lf 3293453) (lf 139652204838996)))) (node (node (node (node (lf 1335431) (lf 1144016568389681176) (lf 1335431) (lf 1335431)) (node (lf 92487031319406406267060242) (lf 7010609525898806263864) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 2056347) (lf 3211559)) (node (node (lf 13825597574) (lf 9372026955618059157562) (lf 13825597574) (lf 13825597574)) (lf 8120639529) (lf 108807751488355205353373736) (lf 3375481)) (node (node (lf 88859811120682653817520134) (lf 1071931485487497224) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 140200551866551) (lf 62129722695761) (lf 116561319460894)) (node (node (lf 33538393350187) (lf 6936768495413189017636) (lf 33538393350187) (lf 33538393350187)) (lf 129756131049668) (lf 8523833403) (lf 100067101294636))) (node (node (node (lf 10000343173) (lf 109955994992670) (lf 10000343173) (lf 10000343173)) (node (lf 7852154917) (lf 1071960072789819452) (lf 7852154917) (lf 7852154917)) (lf 1876131) (lf 3391797)) (node (node (lf 100065692762246) (lf 950362887279837232) (lf 100065692762246) (lf 100065692762246)) (lf 105016045559987) (lf 15906726091) (lf 3383707)) (node (node (lf 31338833174537) (lf 1062942977795899404) (lf 31338833174537) (lf 31338833174537)) (lf 1630403) (lf 16443662515) (lf 1116994970222878778)) (node (node (lf 59927477723173) (lf 8781496945983028166692) (lf 59927477723173) (lf 59927477723173)) (lf 130855776895118) (lf 14093884496544365527102) (lf 109963377180726))) (node (node (node (lf 13355835527) (lf 1117004865827602462) (lf 13355835527) (lf 13355835527)) (lf 34638307680295) (lf 7315693637) (lf 3424585)) (node (node (lf 1269909) (lf 6936714436824497684488) (lf 1269909) (lf 1269909)) (lf 9224227823600260169882) (lf 130307900154029) (lf 548910)) (node (node (lf 97318121824393) (lf 738668409583337486) (lf 97318121824393) (lf 97318121824393)) (lf 13893181639) (lf 134706416615636) (lf 12214255640)) (node (node (lf 34637904994347) (lf 9003074048749571244070) (lf 34637904994347) (lf 34637904994347)) (lf 102762974726248130400632852) (lf 3252619) (lf 112163608428616))) (node (node (node (lf 2885804043) (lf 100059853537326) (lf 2885804043) (lf 2885804043)) (lf 135802505322663) (lf 7449944167) (lf 3195235)) (node (node (lf 1466531) (lf 8560081958509419560968) (lf 1466531) (lf 1466531)) (lf 69823350956091) (lf 132507192090831) (lf 16644333688)) (node (node (lf 8560118009301034107016) (lf 6936777493816350752788) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 110514207752328) (lf 2039929) (lf 13422362654)) (node (node (lf 61026049777679) (lf 9003083058147849257002) (lf 61026049777679) (lf 61026049777679)) (lf 135254024700054) (lf 3375385) (lf 3087253528))))) (node (node (node (node (node (lf 90117) (lf 139646432690200) (lf 90117) (lf 90117)) (node (lf 62126769446959) (lf 8707709976285125509168) (lf 62126769446959) (lf 62126769446959)) (lf 8120901657) (lf 3522841)) (node (node (lf 1206988890263601156) (lf 1117002666804314158) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 4362543159) (lf 15638257831) (lf 3211625)) (node (node (lf 125905424130181) (lf 8707691939896383438856) (lf 125905424130181) (lf 125905424130181)) (lf 69823350956079) (lf 1080995317913796814) (lf 17047249022)) (node (node (lf 90068884532266470469812234) (lf 9002857866071852417044) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 15772262603) (lf 13872496543862660726840) (lf 16643981342))) (node (node (node (lf 1597587) (lf 918844280247222296) (lf 1597587) (lf 1597587)) (node (lf 1089973376620322978) (lf 7231979461982978293816) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 778319) (lf 3195179)) (node (node (lf 1220629) (lf 1144050653250650176) (lf 1220629) (lf 1220629)) (lf 66524279021593) (lf 9150666052579048063144) (lf 3506553)) (node (node (lf 1035920284480454790) (lf 792723697592205324) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 35738356228145) (lf 132507192107185) (lf 918828892922937388)) (node (node (lf 59926403964965) (lf 8781451909986754379812) (lf 59926403964965) (lf 59926403964965)) (lf 61028331806735) (lf 16846250171) (lf 139649520484396))) (node (node (node (lf 13221798021) (lf 837769590141796382) (lf 13221798021) (lf 13221798021)) (node (lf 3825508373) (lf 9003074060844199149628) (lf 3825508373) (lf 3825508373)) (lf 1925315) (lf 3506491)) (node (node (lf 10330573028832560988168) (lf 1071972722408276028) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 105015911276715) (lf 16846250155) (lf 3539327)) (node (node (lf 31338833158153) (lf 846777889042399244) (lf 31338833158153) (lf 31338833158153)) (lf 97926681115943859833552900) (lf 958579) (lf 927853686511222860)) (node (node (lf 103915460059301) (lf 8560081975002093977638) (lf 103915460059301) (lf 103915460059301)) (lf 12396716465226540220488) (lf 17114816703) (lf 112162668904506))) (node (node (node (lf 9740061028098481635332) (lf 1144050653250650142) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 135802102669491) (lf 16443580645) (lf 3457359)) (node (node (lf 10551960982613777399830) (lf 6494001586253917896712) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 499771) (lf 1080994218402152652) (lf 13087752250)) (node (node (lf 97318121808009) (lf 7010528438015769264142) (lf 97318121808009) (lf 97318121808009)) (lf 15503777927) (lf 8523800679) (lf 13825064984)) (node (node (lf 61026184060967) (lf 8707691958588081111082) (lf 61026184060967) (lf 61026184060967)) (lf 974937) (lf 3547567) (lf 113263388508236)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155286683672) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 132503030833321) (lf 8781478939281100046386) (lf 132503030833321) (lf 132503030833321)) (lf 614427) (lf 3473695)) (node (node (lf 9887797121270128132100) (lf 837769590544482358) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 35737953558553) (lf 15503777959) (lf 3178861)) (node (node (lf 1026913085091496068) (lf 8707709954294892953608) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 34638576082975) (lf 1974385) (lf 113262784528408)) (node (node (lf 837764100167843978) (lf 8560036937906308562980) (lf 837764100167843978) (lf 837764100167843978)) (lf 8634004080183119200394) (lf 16712114361) (lf 109962437656616))) (node (node (node (lf 1409359877) (lf 1144050653250650136) (lf 1409359877) (lf 1409359877)) (node (lf 3825623077) (lf 1062950674377605176) (lf 3825623077) (lf 3825623077)) (lf 876645) (lf 3178801)) (node (node (lf 116558232961156) (lf 116007604191240) (lf 116558232961156) (lf 116558232961156)) (lf 16644513960) (lf 9150666052578913616040) (lf 3375485)) (node (node (lf 26940786663461) (lf 828753594659684364) (lf 26940786663461) (lf 26940786663461)) (lf 1441187619047702576) (lf 16175177905) (lf 139651063988270)) (node (node (lf 33538393350181) (lf 8560118002699601379364) (lf 33538393350181) (lf 33538393350181)) (lf 100949364644899552838074382) (lf 1711434936395595836) (lf 13422362670))) (node (node (node (lf 2617368583) (lf 1080966172666970142) (lf 2617368583) (lf 2617368583)) (node (lf 7852236837) (lf 9003083094431732973676) (lf 7852236837) (lf 7852236837)) (lf 8929278100447367282850) (lf 3440961)) (node (node (lf 2080595979) (lf 74772159496200) (lf 2080595979) (lf 2080595979)) (lf 102816351084699) (lf 7584194637) (lf 1597464)) (node (node (lf 57728186064937) (lf 1062952873400696844) (lf 57728186064937) (lf 57728186064937)) (lf 117111747289221) (lf 958565) (lf 1117005970372755534)) (node (node (lf 130304812884133) (lf 8560118003799113007142) (lf 130304812884133) (lf 130304812884133)) (lf 1745107) (lf 1148555360443678910) (lf 13422362688))) (node (node (node (lf 109960357789828) (lf 819747495453573160) (lf 109960357789828) (lf 109960357789828)) (lf 101717107859607) (lf 15906676933) (lf 3539285)) (node (node (lf 303139) (lf 8560036922513145774088) (lf 303139) (lf 303139)) (lf 499757) (lf 1080994217999302828) (lf 13422362659)) (node (node (lf 128104447385737) (lf 8781505941087655018510) (lf 128104447385737) (lf 128104447385737)) (lf 44535120437257) (lf 16712130791) (lf 17046683672)) (node (node (lf 34637770743847) (lf 8707709972986590625834) (lf 34637770743847) (lf 34637770743847)) (lf 974871) (lf 3178765) (lf 136353267253326)))) (node (node (node (node (lf 1597573) (lf 900822184887795736) (lf 1597573) (lf 1597573)) (node (lf 3959873587) (lf 8781496953679609561138) (lf 3959873587) (lf 3959873587)) (lf 1728667) (lf 3195173)) (node (node (lf 9961593105863866925062) (lf 7822320309438543102010) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 4362543129) (lf 108807751488355205487820840) (lf 3342701)) (node (node (lf 88858040197222780681601030) (lf 9002893888271801679880) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216672815) (lf 62129856913489) (lf 107214866432030)) (node (node (lf 1053944578863022218) (lf 6789167521225479897124) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 59928551661581) (lf 2056315) (lf 136350717116456))) (node (node (node (lf 4630618117) (lf 100059182383134) (lf 4630618117) (lf 4630618117)) (node (lf 4094058517) (lf 8781532987974186729532) (lf 4094058517) (lf 4094058517)) (lf 1925349) (lf 3195187)) (node (node (lf 3691241495) (lf 950362886474530852) (lf 3691241495) (lf 3691241495)) (lf 33539064487979) (lf 7449960491) (lf 3506557)) (node (node (lf 31339370061863) (lf 828755793682972684) (lf 31339370061863) (lf 31339370061863)) (lf 581699) (lf 7852679219) (lf 954865381221621818)) (node (node (lf 59927477755949) (lf 846766895268331556) (lf 59927477755949) (lf 59927477755949)) (lf 131405532684431) (lf 2089087) (lf 17046683694))) (node (node (node (lf 13355786375) (lf 139646432968734) (lf 13355786375) (lf 13355786375)) (lf 1499191) (lf 7047258181) (lf 3178821)) (node (node (lf 1532059) (lf 639585919246123016) (lf 1532059) (lf 1532059)) (lf 9224227824150620029082) (lf 110016382146554406048989228) (lf 11543085091)) (node (node (lf 101716168335525) (lf 1099005860212703244) (lf 101716168335525) (lf 101716168335525)) (lf 8412670172895966150788) (lf 136355885498596) (lf 11274616856)) (node (node (lf 1062952877763674276) (lf 8707709970787567370278) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1744981) (lf 17047683312) (lf 16107044928))) (node (node (node (lf 1138699) (lf 918828887084220460) (lf 1138699) (lf 1138699)) (lf 135802505322675) (lf 15369543845) (lf 3318163)) (node (node (lf 1351843) (lf 6789194527430081380360) (lf 1351843) (lf 1351843)) (lf 35738356244535) (lf 62129856700463) (lf 16107044899)) (node (node (lf 6789194545579406164104) (lf 9002749779680795328532) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 99135754527523827993837576) (lf 17114783975) (lf 12214255646)) (node (node (lf 61026049810447) (lf 9002893906963499352106) (lf 61026049810447) (lf 61026049810447)) (lf 1728663) (lf 3211535) (lf 136355548954736)))) (node (node (node (node (lf 1597575) (lf 112155286831128) (lf 1597575) (lf 1597575)) (node (lf 102816619585683) (lf 846777890384609336) (lf 102816619585683) (lf 102816619585683)) (lf 137453047988378) (lf 3227943)) (node (node (lf 113259295359110) (lf 1117002666804314176) (lf 113259295359110) (lf 113259295359110)) (lf 8120639513) (lf 132506789388457) (lf 3408249)) (node (node (lf 100616656707719) (lf 1098953083654373384) (lf 100616656707719) (lf 100616656707719)) (lf 12819316918) (lf 62129722695729) (lf 136350381572126)) (node (node (lf 26941055131661) (lf 8707655926492527198244) (lf 26941055131661) (lf 26941055131661)) (lf 13758972100) (lf 17114816755) (lf 11543248940))) (node (node (node (lf 11074084997) (lf 112155286683678) (lf 11074084997) (lf 11074084997)) (node (lf 7852154901) (lf 1098981670956695612) (lf 7852154901) (lf 7852154901)) (lf 1925351) (lf 3359031)) (node (node (lf 10330428896601853558792) (lf 950362887414054962) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 105016045559979) (lf 15906726059) (lf 3408255)) (node (node (lf 57728185999399) (lf 1098971775351734284) (lf 57728185999399) (lf 57728185999399)) (lf 1663171) (lf 16577880243) (lf 1144016570873266234)) (node (node (lf 59926403915789) (lf 9002857874867945439268) (lf 59926403915789) (lf 59926403915789)) (lf 130855776862350) (lf 14093884494345342271550) (lf 112162400469046))) (node (node (node (lf 11208417415) (lf 1144026463994478622) (lf 11208417415) (lf 11208417415)) (lf 93696104730989123407855638) (lf 7315693605) (lf 3457353)) (node (node (lf 1548443) (lf 738665111048454152) (lf 1548443) (lf 1548443)) (lf 1548349) (lf 132507057823949) (lf 1597486)) (node (node (lf 128104984289447) (lf 8560027918612425900046) (lf 128104984289447) (lf 128104984289447)) (lf 15503794375) (lf 136355885383892) (lf 12482723864)) (node (node (lf 26941189349391) (lf 6936768498711723900970) (lf 26941189349391) (lf 26941189349391)) (lf 134704470204565) (lf 3285391) (lf 113263120072776))) (node (node (node (lf 10403045515) (lf 1116992771199516718) (lf 10403045515) (lf 10403045515)) (lf 9076626847213796245654) (lf 7047274535) (lf 3228003)) (node (node (lf 1351717) (lf 801715505831755784) (lf 1351717) (lf 1351717)) (lf 35738356211759) (lf 132507192058063) (lf 16643981379)) (node (node (lf 1400875) (lf 9002812830075578630164) (lf 1400875) (lf 1400875)) (lf 127556839325832) (lf 66528306077753) (lf 13690830878)) (node (node (lf 1450033) (lf 8560118009296671146032) (lf 1450033) (lf 1450033)) (lf 8120901717) (lf 3408153) (lf 102258473943064))))) (node (node (node (node (node (lf 90119) (lf 819747494782369816) (lf 90119) (lf 90119)) (node (lf 62126769446957) (lf 8707718983484380266544) (lf 62126769446957) (lf 62126769446957)) (lf 1007709) (lf 3359007)) (node (node (lf 1207006482449645572) (lf 1144024264971190318) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 3825655833) (lf 16040911047) (lf 3228009)) (node (node (lf 774711505958748292) (lf 8781478916191355863048) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823350956063) (lf 1144046262788374734) (lf 10938990616)) (node (node (lf 90068884532267569981440010) (lf 1062930883168305172) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 13758980235) (lf 13872496542763149099064) (lf 17046683678))) (node (node (node (lf 7158066364012550996100) (lf 1117002666804314136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1089971177395601554) (lf 855785089639366712) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1040479) (lf 3244331)) (node (node (lf 5704458261) (lf 9150539933640156676168) (lf 5704458261) (lf 5704458261)) (lf 136901614297257) (lf 8855486620552901755048) (lf 3539321)) (node (node (lf 8486322021408760414342) (lf 828752495148040204) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 35738222010417) (lf 16175194345) (lf 102265520603182)) (node (node (lf 33538124898317) (lf 9002812838871671652388) (lf 33538124898317) (lf 33538124898317)) (lf 100949364644900102929465414) (lf 1144052310303654074) (lf 12214255662))) (node (node (node (lf 1105927) (lf 100059853537310) (lf 1105927) (lf 1105927)) (node (lf 7852204069) (lf 9003083072441500418116) (lf 7852204069) (lf 7852204069)) (lf 1925283) (lf 3350935)) (node (node (lf 10330573028832560971784) (lf 738665108095467528) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 138001528610995) (lf 15772246187) (lf 1335363)) (node (node (lf 57728185999397) (lf 855785088431357964) (lf 57728185999397) (lf 57728185999397)) (lf 117111747322053) (lf 8121131093) (lf 1117004865827602467)) (node (node (lf 130303739125925) (lf 6936804525309719674918) (lf 130303739125925) (lf 130303739125925)) (lf 1513271052884082760) (lf 17114783935) (lf 131953878499386))) (node (node (node (lf 9740205152082650513412) (lf 819747494782418984) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 105015777091751) (lf 15638241477) (lf 3211601)) (node (node (lf 10551960982613777399822) (lf 6789149491433807593480) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 4362575917) (lf 1080994218402152620) (lf 1335360)) (node (node (lf 128104984289445) (lf 7010555459613533536270) (lf 128104984289445) (lf 128104984289445)) (lf 8486430125394151096454) (lf 8523800631) (lf 14227767320)) (node (node (lf 34637904994319) (lf 7010609518202224869418) (lf 34637904994319) (lf 34637904994319)) (lf 729111) (lf 3178761) (lf 131955086458956)))) (node (node (node (node (lf 1106053) (lf 136347495284760) (lf 1106053) (lf 1106053)) (node (lf 11879678120) (lf 9002839868166017318962) (lf 11879678120) (lf 11879678120)) (lf 1007643) (lf 3490079)) (node (node (lf 1207006484530044932) (lf 1116992771199598646) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 66524816023607) (lf 1908841) (lf 3195245)) (node (node (lf 1026915284114751620) (lf 8781496930589865377800) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 69823216705583) (lf 62129856946281) (lf 136350381572120)) (node (node (lf 1053944578930204834) (lf 8707610890496253411364) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1679437) (lf 136905641238713) (lf 112161460944936))) (node (node (node (lf 2483101701) (lf 92362064068638) (lf 2483101701) (lf 2483101701)) (node (lf 3825623061) (lf 8707718990081450033212) (lf 3825623061) (lf 3825623061)) (lf 876647) (lf 3211569)) (node (node (lf 1237015) (lf 116011093688332) (lf 1237015) (lf 1237015)) (lf 1531963) (lf 1925227) (lf 3391869)) (node (node (lf 31338833174565) (lf 846767993437601804) (lf 31338833174565) (lf 31338833174565)) (lf 1441187619047669808) (lf 16175145137) (lf 102265520652346)) (node (node (lf 26941055082509) (lf 8707691955289546227748) (lf 26941055082509) (lf 26941055082509)) (lf 131405532717255) (lf 1711434936395464764) (lf 14227767342))) (node (node (node (lf 9597689991) (lf 116553870213150) (lf 9597689991) (lf 9597689991)) (lf 7852236821) (lf 1876069) (lf 3506497)) (node (node (lf 3959676955) (lf 1098953083653816328) (lf 3959676955) (lf 3959676955)) (lf 138001260109995) (lf 7584194605) (lf 1335326)) (node (node (lf 57727649128457) (lf 1071960072789655564) (lf 57727649128457) (lf 57727649128457)) (lf 7822338331541218279556) (lf 958549) (lf 1144027568137027662)) (node (node (lf 846773498580123812) (lf 8707691956389057855526) (lf 846773498580123812) (lf 846773498580123812)) (lf 1728707) (lf 2089209) (lf 13690830912))) (node (node (node (lf 900812293645844612) (lf 9150404808059149271080) (lf 900812293645844612) (lf 900812293645844612)) (lf 135802102669479) (lf 15906676901) (lf 3424599)) (node (node (lf 319523) (lf 6936741458422261956616) (lf 319523) (lf 319523)) (lf 12685107373) (lf 1957999) (lf 13422362691)) (node (node (lf 101716705222793) (lf 6567779561946705330196) (lf 101716705222793) (lf 101716705222793)) (lf 57729259970569) (lf 16712130743) (lf 11274616862)) (node (node (lf 25841409253391) (lf 8781496949281563050026) (lf 25841409253391) (lf 25841409253391)) (lf 103367511432038938879508502) (lf 3195149) (lf 131955623329876)))) (node (node (node (node (lf 1138823) (lf 1080966172666970136) (lf 1138823) (lf 1138823)) (node (lf 7717969971) (lf 9002857882564526833714) (lf 7717969971) (lf 7717969971)) (lf 2056395) (lf 3326245)) (node (node (lf 9597698182) (lf 9150485882748046737466) (lf 9597698182) (lf 9597698182)) (lf 8120705081) (lf 108807456308923179341512744) (lf 3342703)) (node (node (lf 88859811120685952419553314) (lf 1044909887320621064) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 69823216672799) (lf 62129856913457) (lf 13086752798)) (node (node (lf 1417261) (lf 6936741473815424745508) (lf 1417261) (lf 1417261)) (lf 100344827939109294114947140) (lf 1040507) (lf 139649252048936))) (node (node (node (lf 2483200005) (lf 102258474074142) (lf 2483200005) (lf 2483200005)) (node (lf 7852236851) (lf 1044938474622943292) (lf 7852236851) (lf 7852236851)) (lf 1990885) (lf 3227955)) (node (node (lf 12282159251) (lf 950362886608748582) (lf 12282159251) (lf 12282159251)) (lf 34638576115755) (lf 16040960235) (lf 3539325)) (node (node (lf 26940786663433) (lf 846770192460890124) (lf 26940786663433) (lf 26940786663433)) (lf 614467) (lf 16577896691) (lf 1116994970222805027)) (node (node (lf 59926672416781) (lf 8560136017098110894116) (lf 59926672416781) (lf 59926672416781)) (lf 130855776895174) (lf 14093884496544902529118) (lf 102266795671606))) (node (node (node (lf 10134610055) (lf 1117002666804314142) (lf 10134610055) (lf 10134610055)) (lf 31339772796967) (lf 7047258149) (lf 3195205)) (node (node (lf 12550627475) (lf 666607517010395144) (lf 12550627475) (lf 12550627475)) (lf 9224227824150619963546) (lf 132507057873101) (lf 11543273516)) (node (node (lf 92919941079177) (lf 1099009158747635724) (lf 92919941079177) (lf 92919941079177)) (lf 1630279) (lf 136355885498580) (lf 11543085080)) (node (node (lf 1062952877965025444) (lf 8781496947082539794470) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 64327135043605) (lf 3187075) (lf 16643981376))) (node (node (node (lf 1006739467) (lf 9150503889449974857772) (lf 1006739467) (lf 1006739467)) (lf 135801968418983) (lf 9003074085041038983332) (lf 3514795)) (node (node (lf 1368227) (lf 6936768480020026228744) (lf 1368227) (lf 1368227)) (lf 35738356244527) (lf 69826438094895) (lf 16107044931)) (node (node (lf 8560118005452542083208) (lf 6936741465019331723284) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 128106595131529) (lf 17114783927) (lf 12482723870)) (node (node (lf 34637770711055) (lf 1098971775352045610) (lf 34637770711055) (lf 34637770711055)) (lf 2023623) (lf 3293455) (lf 139654083887216)))) (node (node (node (node (lf 1204363) (lf 116553870213144) (lf 1204363) (lf 1204363)) (node (lf 133603213631667) (lf 8707709980683172020280) (lf 133603213631667) (lf 133603213631667)) (lf 6241820749) (lf 3260711)) (node (node (lf 3422724115) (lf 1117009263874179136) (lf 3422724115) (lf 3422724115)) (lf 35737953443865) (lf 132506789159081) (lf 3424633)) (node (node (lf 127005875298439) (lf 9003074032256896827400) (lf 127005875298439) (lf 127005875298439)) (lf 17047216314) (lf 62129722499121) (lf 139648916504606)) (node (node (lf 59926672416811) (lf 6789203550022498926628) (lf 59926672416811) (lf 59926672416811)) (lf 15839371466) (lf 17114816747) (lf 112161729380396))) (node (node (node (lf 13221568645) (lf 131948911902750) (lf 13221568645) (lf 13221568645)) (node (lf 4094107685) (lf 8707908141265799938108) (lf 4094107685) (lf 4094107685)) (lf 1990887) (lf 3424567)) (node (node (lf 10330573011789929414664) (lf 950362887816708152) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 138001528627387) (lf 16846282987) (lf 3441023)) (node (node (lf 57727112241161) (lf 846773490995822604) (lf 57727112241161) (lf 57727112241161)) (lf 1613893) (lf 16846315699) (lf 113262784528448)) (node (node (lf 59927477723149) (lf 1062939679261327396) (lf 59927477723149) (lf 59927477723149)) (lf 62127843434573) (lf 115457101795695841518534718) (lf 113261912113206))) (node (node (node (lf 13356032135) (lf 1080980466318344222) (lf 13356032135) (lf 13356032135)) (lf 105015777091763) (lf 7852564517) (lf 3375437)) (node (node (lf 12684845205) (lf 8560027915313891016712) (lf 12684845205) (lf 12684845205)) (lf 4362575931) (lf 132507057823917) (lf 12214362166)) (node (node (lf 128105521160359) (lf 8707601871202370748430) (lf 128105521160359) (lf 128105521160359)) (lf 13490512007) (lf 2023543) (lf 524312)) (node (node (lf 61026184060971) (lf 8707655929791062081578) (lf 61026184060971) (lf 61026184060971)) (lf 134154714497220) (lf 3293443) (lf 131954818023496))) (node (node (node (lf 11476787339) (lf 102258876825646) (lf 11476787339) (lf 11476787339)) (lf 9076653869361651826838) (lf 7449927719) (lf 3309923)) (node (node (lf 88255274378863047984037892) (lf 7010591485112017682440) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356211743) (lf 140203773485263) (lf 16644595832)) (node (node (lf 90067113590792198824411146) (lf 6936804515414115024916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 127556839309448) (lf 13872496543863466164312) (lf 13825064990)) (node (node (lf 35737416622125) (lf 8707691961886615994416) (lf 35737416622125) (lf 35737416622125)) (lf 5973385241) (lf 3424537) (lf 4295213080))))) (node (node (node (node (node (lf 155655) (lf 92363272028184) (lf 155655) (lf 155655)) (node (lf 91882494649641645491191848) (lf 6936804531906789441586) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 761883) (lf 3408159)) (node (node (lf 9887797121270128132100) (lf 1117004865827602478) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 8120639543) (lf 16040911015) (lf 3309929)) (node (node (lf 1026915284316102818) (lf 846751502105542664) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 34638576148527) (lf 1144046262788341966) (lf 102265520603160)) (node (node (lf 102815948431499) (lf 6936723459416915230756) (lf 102815948431499) (lf 102815948431499)) (lf 15772278987) (lf 16712130805) (lf 11274666024))) (node (node (node (lf 1089541) (lf 1117004865827602456) (lf 1089541) (lf 1089541)) (node (lf 1089973376418857106) (lf 8560145035292481929272) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 778271) (lf 3309867)) (node (node (lf 14295408787) (lf 9150512914241415659596) (lf 14295408787) (lf 14295408787)) (lf 16644513974) (lf 9150634525732254580904) (lf 3187075)) (node (node (lf 1035927981061849222) (lf 846766893925957644) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 11806208975238779568176) (lf 16175194289) (lf 10939269166)) (node (node (lf 59927477723179) (lf 6936804524210208047140) (lf 59927477723179) (lf 59927477723179)) (lf 100949364644900102929465358) (lf 7852630077) (lf 12482723886))) (node (node (node (lf 1006706695) (lf 1144014369366392862) (lf 1006706695) (lf 1006706695)) (node (lf 7852204053) (lf 1099008059235991632) (lf 7852204053) (lf 7852204053)) (lf 1990851) (lf 3375425)) (node (node (lf 1269787) (lf 828737101985054728) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 9224444023324234301610) (lf 1335320)) (node (node (lf 57727112224777) (lf 1062950674377408524) (lf 57727112224777) (lf 57727112224777)) (lf 117111478853765) (lf 991349) (lf 1117004865827602499)) (node (node (lf 103915728511141) (lf 7010591501604692099110) (lf 103915728511141) (lf 103915728511141)) (lf 696403) (lf 17114718399) (lf 136351925076026))) (node (node (node (lf 110512261111943) (lf 918826688060964904) (lf 110512261111943) (lf 110512261111943)) (lf 105015777091735) (lf 15638241445) (lf 3391829)) (node (node (lf 10551960982613777367054) (lf 6936723444023752441864) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 532541) (lf 1080994218401956012) (lf 548928)) (node (node (lf 101716168319113) (lf 7010609502809062080526) (lf 101716168319113) (lf 101716168319113)) (lf 1646665) (lf 16712130803) (lf 16107044888)) (node (node (lf 61027123601455) (lf 7231970447087142141994) (lf 61027123601455) (lf 61027123601455)) (lf 974919) (lf 3211529) (lf 136353133035596)))) (node (node (node (node (lf 1138821) (lf 139646432821272) (lf 1138821) (lf 1138821)) (node (lf 16107577516) (lf 846774591849726002) (lf 16107577516) (lf 16107577516)) (lf 1728715) (lf 3522847)) (node (node (lf 1171471) (lf 1080966172667019322) (lf 1171471) (lf 1171471)) (lf 66524279136281) (lf 66528037642313) (lf 3244397)) (node (node (lf 1368103) (lf 855758701360300040) (lf 1368103) (lf 1368103)) (lf 69823216705567) (lf 62129856946257) (lf 13086605342)) (node (node (lf 1053936882281627786) (lf 8781397866791225835556) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 44535388872717) (lf 16712016057) (lf 113260972589096))) (node (node (node (lf 4630585349) (lf 819747494782369822) (lf 4630585349) (lf 4630585349)) (node (lf 7852204083) (lf 8781505966376422457404) (lf 7852204083) (lf 7852204083)) (lf 106994141370981130044981282) (lf 3244337)) (node (node (lf 2080579607) (lf 950362884998135822) (lf 2080579607) (lf 2080579607)) (lf 34638710399027) (lf 7449976939) (lf 3416479)) (node (node (lf 22542605918217) (lf 1098969576328445964) (lf 22542605918217) (lf 22542605918217)) (lf 1441187618913452080) (lf 1085498367919587504) (lf 927848738104918074)) (node (node (lf 59926672416805) (lf 8781478931584518651940) (lf 59926672416805) (lf 59926672416805)) (lf 113813078204559) (lf 1711434935858593852) (lf 16107044910))) (node (node (node (lf 10134560903) (lf 131948912050206) (lf 10134560903) (lf 10134560903)) (lf 7852040213) (lf 7315726437) (lf 3522881)) (node (node (lf 1269907) (lf 6051171642093026263048) (lf 1269907) (lf 1269907)) (lf 7010609527555859234970) (lf 62129722466349) (lf 548894)) (node (node (lf 57728185999369) (lf 1062953972912341004) (lf 57728185999369) (lf 57728185999369)) (lf 8412634141899923931268) (lf 136905641320661) (lf 1144046259834699888)) (node (node (lf 8707709976289488486564) (lf 8781478932684030279718) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1990867) (lf 2089201) (lf 13825065024))) (node (node (node (lf 109962438189190) (lf 9371765736944066543656) (lf 109962438189190) (lf 109962438189190)) (lf 105015642841255) (lf 16443547845) (lf 3490135)) (node (node (lf 352291) (lf 765686708812726280) (lf 352291) (lf 352291)) (lf 12685099180) (lf 69826572574799) (lf 13690830915)) (node (node (lf 128105521225897) (lf 6789140490831622602772) (lf 128105521225897) (lf 128105521225897)) (lf 57729796874249) (lf 17114783987) (lf 11543085086)) (node (node (lf 61026049810471) (lf 9002857878166480322602) (lf 61026049810471) (lf 61026049810471)) (lf 1728711) (lf 3244301) (lf 136353669906516)))) (node (node (node (node (lf 1204359) (lf 1116994970222805016) (lf 1204359) (lf 1204359)) (node (lf 7718002739) (lf 8707718984583891894322) (lf 7718002739) (lf 7718002739)) (lf 1663131) (lf 3162407)) (node (node (lf 13825597578) (lf 8855392020763685584954) (lf 13825597578) (lf 13825597578)) (lf 3825541145) (lf 108807751488355205487591464) (lf 3482023)) (node (node (lf 88859811084653856798556166) (lf 1062924286098538504) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216607263) (lf 62129856716849) (lf 113262784528414)) (node (node (lf 26941055131685) (lf 8707628904894762926116) (lf 26941055131685) (lf 26941055131685)) (lf 130305886871749) (lf 1007675) (lf 11543101484))) (node (node (node (lf 4630814725) (lf 4295344158) (lf 4630814725) (lf 4630814725)) (node (lf 3422855189) (lf 1062952873400860732) (lf 3422855189) (lf 3422855189)) (lf 1876163) (lf 3277107)) (node (node (lf 12282159239) (lf 950362886877184042) (lf 12282159239) (lf 12282159239)) (lf 94905178124558541550665754) (lf 16846266603) (lf 3359103)) (node (node (lf 57727649128487) (lf 855777391849848844) (lf 57727649128487) (lf 57727649128487)) (lf 1614019) (lf 16846332147) (lf 1116994973108994106)) (node (node (lf 33538124849165) (lf 8707709969688055742500) (lf 33538124849165) (lf 33538124849165)) (lf 113813011087502) (lf 14093884496544902398014) (lf 12214337590))) (node (node (node (lf 11208351879) (lf 1144024264971190302) (lf 11208351879) (lf 11208351879)) (lf 34638441930791) (lf 7852630117) (lf 3227973)) (node (node (lf 12550627467) (lf 6789140484234552836104) (lf 12550627467) (lf 12550627467)) (lf 9224218816401005428890) (lf 132507057873069) (lf 13087637548)) (node (node (lf 128104447402149) (lf 6125057700878335901710) (lf 128104447402149) (lf 128104447402149)) (lf 5302198343) (lf 1117027414004498644) (lf 376856)) (node (node (lf 26941189349415) (lf 9002893904764476096550) (lf 26941189349415) (lf 26941189349415)) (lf 102762974726248130400632900) (lf 3219847) (lf 17046683712))) (node (node (node (lf 2885787659) (lf 837769590141796398) (lf 2885787659) (lf 2885787659)) (lf 105015642742935) (lf 1892455) (lf 3162467)) (node (node (lf 1400995) (lf 792708306576998408) (lf 1400995) (lf 1400995)) (lf 35738356244511) (lf 110620845065368920025317422) (lf 16643981347)) (node (node (lf 8560118009301034123400) (lf 6789203541226405904404) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127556839325892) (lf 16577781943) (lf 524318)) (node (node (lf 61027123585063) (lf 9003074050948594499626) (lf 61027123585063) (lf 61027123585063)) (lf 1630359) (lf 3326223) (lf 139654620758136)))) (node (node (node (node (lf 1335435) (lf 136347495432216) (lf 1335435) (lf 1335435)) (node (lf 133603213598867) (lf 8781496956978144444472) (lf 133603213598867) (lf 133603213598867)) (lf 761941) (lf 3309863)) (node (node (lf 12013707411) (lf 1144030862041055296) (lf 12013707411) (lf 12013707411)) (lf 66524816023593) (lf 136904835670185) (lf 3449251)) (node (node (lf 819747502366670982) (lf 747687700647411724) (lf 819747502366670982) (lf 819747502366670982)) (lf 17047216310) (lf 62129454063665) (lf 139651063988254)) (node (node (lf 33538124898341) (lf 6936777502612443775012) (lf 33538124898341) (lf 33538124898341)) (lf 129756131049668) (lf 17114816699) (lf 131952938975276))) (node (node (node (lf 11074183301) (lf 136347495284766) (lf 11074183301) (lf 11074183301)) (node (lf 4094107669) (lf 8781695117560772362300) (lf 4094107669) (lf 4094107669)) (lf 1892547) (lf 3506487)) (node (node (lf 10330573028832560988180) (lf 116011093852220) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 103916399648939) (lf 16040943819) (lf 3473791)) (node (node (lf 26940786647049) (lf 1062946276330831884) (lf 26940786647049) (lf 26940786647049)) (lf 97926681079912863791333380) (lf 9224480056519836713138) (lf 139648916504640)) (node (node (lf 97318390292645) (lf 8781695104366632828964) (lf 97318390292645) (lf 97318390292645)) (lf 62127843434569) (lf 17114816759) (lf 136351656640566))) (node (node (node (lf 1122313) (lf 1117009263874179102) (lf 1122313) (lf 1122313)) (lf 101717107957927) (lf 6778560549) (lf 3359055)) (node (node (lf 1548437) (lf 8707601867903835865096) (lf 1548437) (lf 1548437)) (lf 35738222026797) (lf 132507057627309) (lf 13087719478)) (node (node (lf 128104447402121) (lf 8781388847497343172622) (lf 128104447402121) (lf 128104447402121)) (lf 15503843527) (lf 8523817079) (lf 13422362648)) (node (node (lf 34637904994343) (lf 8707664936990316838954) (lf 34637904994343) (lf 34637904994343)) (lf 117112082825364) (lf 3318163) (lf 136352864600136))) (node (node (node (lf 13624270987) (lf 900822184887795758) (lf 13624270987) (lf 13624270987)) (lf 9076653868811560468630) (lf 16040927463) (lf 3342691)) (node (node (lf 95119098552453) (lf 828737103596027912) (lf 95119098552453) (lf 95119098552453)) (lf 69823350956087) (lf 140203773452495) (lf 17046986878)) (node (node (lf 90068884532267570048622626) (lf 8707691946493453205524) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 5302231115) (lf 13872496543863466164280) (lf 14227767326)) (node (node (lf 62125695688749) (lf 7010609521500759752752) (lf 62125695688749) (lf 62125695688749)) (lf 8120901705) (lf 3473689) (lf 109955994861592))))))
set_option maxRecDepth 524288 in
private def p16733 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x54c0b488e9122a077c23d851b022e081c548c6170d4e18aa394c18511ee241c48783210d0b03cc527890f013e00fc4558685023a09f619d841a823b112c012811d089600942bb80b704f91a160798a4f013e00fc0c288f71156054c130826311d2077c39483f908960d8c01241c98252061447b81c911de21d40ca81c3038a04044838917047e093447f891b02a605a429c88e9122a11ec227851b15220b0c48781df0642081c31785d90d0a124c2bc8552952314e40798223054a154a43ac0f310ea10cc21a84711236093448382bf044e00740c8487581e60434007801110ea089c220819090eb028c15f82cb01c1125e465800f030a23dc07981b1036a241c48b82bf10e907260c288f7039211de0cd88ca839307241298477092e246c12388ff02d224540bd818502a6075c474812911ee2a4423689170962146c0bf8621153717543158208952311ec079810d0022009c0218225119624442208a8f071a0e4c2748916892f03cc2388539021a0044112447782f604a40c288f7032a040424b88ff02a605a447481d7122a11ec23b89170962113c28d817f0c42175434084930af2151c48d85390aa511de0e58907049a246c29c858b0aa507260bd8129030a23dc0e4849708ee23fa24bc101032a04a40c288f7047e091c483891b039614e4465891700ee12c40c186210baa1a04345817702ae2454227851b09a60e341c98553122215e45568367092d05de1408177151b16242a941c98c6e23fc11f8247120e072448d463782f615ee094818511ee11de0a9816911d2075c48a847b022a18642eb862303d7232c0bec077033605f20e4c129030a23dc07984710a7204340088013004e010c54f88cb12220ae403b819b121e07640be86210c4617542eb862b0c32071c474815302ae23fc48a8323040e2a34285851b071a15ea0e3c11508ee11f4546844b12320e4c25a8916830b03cc0e38a9b11fe072446a822d152208fc123863711f623bc483891b025205440b2853901de11c44748915021a11ec0088a9f044a232c15682b904a6243c0f58115030a2a7630c8a898d52188a0f6c15101e62a240848431086607b2544c00d001e048c21d818e8c6f071c291ca95122203cc0838a9d020907d625d818e830b01dc0c284ad096612c448c89170a4613920f5c1eb03ea23ba2edc5db0c6d07de06982d283eb07dc0fa8a88956303cc0864aad866e010c239834e90eb12ec0c8457b89ce245a1eac6a70c4107260e380f3007e072448b846d0219072646581c701e6072454888ee83db048c00a818e839306a4264803f038e2a6c47f80f3021a10d4233847308e22454488891b072615ec1d08875045e23ec527856d0b21071e07981c9038e06fc48b8907119623bc1ea81ed122211cc085816111fe2ab446a8ab3156a2abc5584ab587b6090448d4ab1866e2ac41a94ab3813e08a447d4ab1804a0e141ce4aaf802e02aa556c8ff047e241a555c0cf01c12aa60458aa78d222a9633985f09547060c33bc6770c4107b646581c9122e071c48381bf11de0f5407981ed021611c4550c5a7123507b646580330392245c1c981c7037e23bc03b819501e604a40a8816511d2245423d81ed0cef175454641ed922e232c22c833100ee12c407789070c2e188433b81ed030610bc46982ad056614c447d82270bdf005c00e809487ab01dc25880ef032a03cc0088027008600fc48888d5066211641c9808b0bd617bc2ea85d90c42195c0c18343055a0acc1ea88fb12362a7e29c8226953705840798a9512222a6c0838a9d807e23544658027001e0cc40798433089a11b4238891712360e4c1ea83430cae17642f7818f11de01dc0d4808a9537058454cc0f302092a56079804308e60422391c723045a08dc47f88db1522041c47b815310e52a4654888d5152a23fc0b08107020a10cc238800f1236064411d824d11f62a5e15f8906952b08fc1168247120e23ec48d82bf152711c429c822700220432548c03f020a04340b0843508e223fc48d8241045e241c47d82bf013e089a547c077151a175430b8621022a05f41298213055a088447d4a8d8bd6022a439c8e90e4607ec4398a8b83ae07840f18a8991a6246403e8a878982063a275c4d30c421a9c34544e789ce10cc27541ed81de012c0f6811681331ae43024097812e005404c48058a72155a14fc29f051a0a844024a85809211ec08b489b91360a4c4124a838102106a540c32d14ff1a7434f864a94fb1a84255c6970cb5075e47488f703ae23ba254c4ab086212a253dc3cb07f129e6260850294ef03e416182270882063253ac4c3031d29ce2d185a1089529c619b83db08de0d4a25fc0f308e6043225ec4bf097a106a067c0cf01a2009224cc6af0ccd125e24c8429092d29be07980f502e929b61ac8a6b87020eda534c3590775299e1ac83b691c7238c479813b11f1141e26081928a0b141c21d850494cb15d418e4a638b6e298630686750d8119961fc8577089519560c5818f01a6130c262841a878b0dac19f83c505a319543548664859f0b4420c82ce94bf003c0c744a188c6128252ec29514b70b741944a598426096a52bc403051e160252ac2fd14a52236289850f14790a1652a8293050a223252ac81f05062042529c0b301c5144648c89170a2223da528c445086600fc0864a4f813e0892526c0eb01f9) (q (ReplayFast.packedGroup 6 0xe8446a83930476091c43988fb11fe097c093409d8012246c48b80f3095a12c4477808b14be0412045c917030a23dc07981c3120e232c1208235049a23fc47d88d5007e042c21a846708e6293c48a89110742097c12e839311d202744874009922e061447b80f308e2041c08580110026009c021803f119624441d088d50726022c00484ad095e12c448c88ef0386241c11f823311fe23ec29c8a9f044a112c161825f08fe243c4748915013b04dc0ef88668117245c47b850b0a36144448a847f0b12128a004c91708b20e4c198847109a61a3c34885d90bbe195c2f8834307a6022c03b88ef0386241c11f823311fe23ec2c58804800f061447b8129039223ec0f2800911fe08a4116822f06820c8448388d5123623bc0ca810101fe072c0f588cb122e18843118625096217542eb85d90c561a2c30c863504de001c10384d3050610a42278115122a055c47440078252061447b851b122a055c54688e90a62095410c8007022500260f281c911f611dc04e80090386071448382351236061447b8169122a245c28d815311d211ec0948103022a2a6c30b410384a6169a004c47702d224540a988e908f607940e488fb025223bc2bd81eb042a188c2eb8619022e00240818917089e0c8a081c15311d205a448a847b0252079404e88ef03d6188c2eb8619022e002400280010c4a176433d86210baa17ac0e488fb0af6085407f810108ee072c48388cb046608d446a891b02062444538838d0115040e2f58453085e12b425989190a42022c1c684e2813b11dc0b4891502a623a423d81e5039223ec094818511ee03cc30d800f0022009c0218103007e232c48888d50662114c119823b120e246c04e88ef0c6e05f454782150c4a0e341c985d9122e19ec21784ad09d1027604e891108a60cc423d861d0976064427484e505760e34285890f04b2045430b86190baa175c32986810c660d0c249821907a615e429885568c3b2444465891707420e4c391461b88ee14ca2edc5d90c3514ce079810d08e62444236891711960e841c9879c86470c8c2588629085e178433f4477830a23dc299847711dd14ce0ca8169122a054c474847b03ca072447d8129030a23dc0798a77151624642ed810d08661134236847308e2064448b8911123606cc25783310a66241c21782bb0cf2243c2eb82590c3204522edca77032a05a448a815311d211ec0f281c911f604a40c288f701e6040c01f88cb11aa06d40d8823b013a245c483891b0976064415d890f0b1609642a981150a6218742ed8218951729dc0ca80f3150d29de0ca818511ee03cc007810d0e53232c23681b5122d07960e488fb030a23dc07981e5032a0c8447f8153151623a2190c0f3045a08bc46a8321123507960e488fb030a23dc07981e511de075c0a9815711fe2454114822d045e241c46a891b007e11c408681cb1196245c03b844f0a3612c40c186210baa1a2c269826f871a0e4c538891083cb061447b80f303ca243c1a088ff02a623a40f181e11232234c260807d03260aec4838235123609bc2d3c58b054d0d060798229045a08bc48388d51236070c190c03f08e20432137c47103ca243c0c288f711560aec4838229046623fc46a815302d20a94133826911d2078c0f0891911a6156c0f3c3db07f20df419c8059076612141b241e5830a23dc07981e703be079448c88e911a613040a9807d11fe063c11481c3120d07260c288f701e6072446a803f013e09bc528810d086a119c2368471149e089c48a89171236146c19085a7068207640c78a7700fa243c0f288d28b4f06740d98a9711dd0d0609482070c561754310832311de0afc2d38906864712c40bf432183922354079803f04de043421a8a4f04a611c448d809f044e061447b8321120e0afc15c88ef121e18dc19188fe8643090419088ff04ba243a137c1c911aa027c01f8129030a03cc39488ef04de0d0447f815302d215ec47481d7122a094c0f5847b149e18843118625087a110422385310a7216842ea85d70bb2246c34086190cf6114408b8009008a10bc01284b30962035c48c891703960b5455a84930af20a9a55ac50b0943171c280434184de072446a80f30682293c29c891b048212821a0c26f0e5223bc08081950392235404f803f0252061447b88ab03b207ac31085d50bd618ac1a081cb120e232c120832500ee246c103850b01560f6c06989110066022c1c684b989c612de25b84b908350d0639488ef030a07640f586230bae186431085d50ca618ac129826f039223541a084a185da241a1a0c91702020654094818511ee0904192891b040e142c28d8511122a11fc0ab858911d212844028113022a0d9c1e983db000200242148341122107ae0c281eb11ed076647781d911ed09be39488ef032a072446a809f030a23dc0798a9f0442246c129857b11fe090448381cb1196245c03b84b10306188431185d50bae18ac30c8aa103b3075c0ec826f121d2a8647f809f01e6089c29e8447044200fc094818511ee2a84559c15704de2454487851b0646081a550c253115623a4089804500960094469807f00f6106a2bdc57b11dd1ca60e488d5013e03cc0e181c5120e245c3948a9f15411ca60e289170386241c0808195013e00fc094818511ee03cc16182cd0596061c0c4890f06421ca42238539004a246c022824111fe) (ReplayFast.packedGroup 6 0x109c137461d8b02180e30186ac864b0bdc057832904ba0c9230dca5d0bfa185e1a086488be30c3c21285f08c1b100c30645e38bc616021a9c42506a5183e1c0841a8c1b02fc302c2150b01180e357869a8bfb165c2a382e28be3298c07145ed8abe0be41a945eb81c6097419645e584b20caa2f1c4990d3517862af83208bbf1abc320417782ee096a2ecc6b90c75175e34d858082ef05dc31d45d588a21a622d3c6510c9d167635f858d8d2e198a25dc427062a12ea2bdc5470b01155e2b0828714b111de212831708ed091e12380bc8a670f3c20d44a589061292298c3d1079602aa291c59507a512ee2ca84bb14a5146e328860e8a231a7c31e44eb8d3e17f2274c56b0ace112a15fc3290b32033432386b9057d12ee53083d284df09bc07144ad8d5e1ab42d7425984b21ada250c59d0b36112a239c60d08e60caa1f0c3cb07c1125e1a283dc80e30f2c1ee406f80de0034038449385160cb2244c203065912062cb82e10b5911de27885b8857f109415f42e385c616b215fc6050d6e0afa165c3fd078e0b2a239c6750c99115e17380fc88a31ae435b43d5884a159417f85b687a710942b283150b6d0ece20385ac86a716dc35b86b90c8e0ca21a1c35906f50d0635786ac864b109c17b80cd01c50c8e33486750d6616b2190c4250b2a03f42db86ad0d5e1aea165c3d9017e199c35785fa857f038c1f585b6857715042d642838cea1832137c32904bb181412cc6b90c8d03f62ca85ac806f00dc07e423f868a0f7a111c38914cd088603286170d4e179210cc48b09120fe210bc4c10a01085635182138cea18020e1c46f0385081e22084e483bb03e40ee41eb896a074a0f3c4b303e601e40c041e58906056c04541df812a01541fc41db8a4e08420ecc3d50c21075e08186108397120422541c986ba00920e3c0f9002e08920e1c3db0ab506460208a7081ab035c06a8024830b1aa42f641778d721a6208ac47f0a4a1282086c3970835042e2f18602820f03cc08540f1866e0d4a04ec05d07f1022e02b8122804f17b4354862c801303cc083400781e603c400382ad021a04540ca808b02160044013891b00122a7c0e281cb11f623bc1598906804f0434079808b021600fc46a88cb004e004408a8195022624440788007055a061411d824d11f6241c11081c3039607644778917013a01dc1c986770301022e4658115032a0434236808b11de061447b8467122a245c28d809d089a044c488803300ee0e4c55484d2822b148c086c0f1000e0ab40798177021a23fc19088fb022a246c12381c8822b03cc549410d82ee03c400382ad01e60454238810d002200fc54f88d511f608cc1778906822b05dc078800701e6246c08a88fb038e241c0ef824d11de064446a411582d22454228815311d211ec0bb812901e2001c0c280f3042e084c11d88d5007e04342368473122e2444198819111de075c2588115085e186435486788323294401f80f1000e0ab4079819114ee14ca0e4c8d5007e027c0868435044d071e0bb80f1000e0ab41774177825203c400382ad030a23dc0798195038e23bc0ed88fb02ee23fc0a9816911d2075c48a847b03be241c0e588cb122e01dc258844f0a3607240c082530c42088c2ea85390d02246c2a3849283bf0ab4158890f04ba088c1108539013e246c12688d482ef076c47d80f1000e0ab40798177122e072c483823f0482235448d81dd813e2a7a0bbc28103b623ec0e388ef032a03c400382ad030a03cc25888cb00ee05dc48d824711aa027c11081d90302188431185d50bae18ac30c8aa082ef071c477819503b623ec46580770962040409480f1000e0ab40c288f701e614e411181d9030218842ea862b156605da0edc1c711de0654078800704260acc48381cb1196245c03b84b1039223fc117891b045a23540788195038e001c10988ef0566241c46580770396245c25881c911fe0ad448780ff0202061447b80f3115609bc0ef8157122a113c28d84d30d161754310818103b60774469891900ae121c093827704f2079c2ac88ab0882171c28483b307f1077e47784b1025223a40eb81810c42188c2ea85d70d1618640bb8115087a1104214847d09a62ad448c41c991de04a40c2815302d223a40eb891508f6045454e8180838f03c400381c305c6241a082c5e10d25040e353861681e3061447b80f301da03bc07888e911de23ec081815311fe041408081c3120e08fc120832511aa246c04f8a9f0a72061c0c482c3059a0b2c342410581da23a4081815311fe03c447d80ef11de03cc43a88d5007e027c086843508e2089c48d82bf0482241a081c0ef11de03cc081808b08da0714083410381e223ec07788ef01e6065424b810481170024081808b1235001e0c288f701e6001c0e381950e52041a0e3c007022624440c288f701e6072423681070216072c0e280110026009c01f8907119623bc46a8077049a08fc119891b11fe23ec29c822504a6076412f81eb11d2188431185d50bae18640e38553026e163448a41c9800e044c48880f3122e002448d809d0206022c47781c90216009c465807707262a8a0e4c0070012246c081808b11de027448b8457022624440c288f708ce245428d88cb02fb01dc1c984eb0305044e079804308e6042a081c0091236245c0c288f701e62a540838105122210c4006803f1196))) (q (q (ReplayFast.packedGroup 6 0x994090410988ce05ac01d810895431e1454fc2f70f912a6e02b811e89a712bc2694a97860a0c5443c4a93860a20d2548c05102452a3e028886f8906048a417c82f10620c44437482f862e0c4c4174a8d8092045a243c4870245046602481189517012c0fc8116950f07bc08bc47d022d29e62608a78950b01f42834a79890e1422515c02d1499282602e8057076d26f60188a4c92ef2ab41a7803d02f1078602581e0804f0824013808683c311ec0f082091522045a4b7c96f12ee09244ce496f846608c44b749a189ea16e2116c9bd048608b44d049bd935a08dc5044985930a26f41218a2a93cb13ec1af83b48c770ffc247863a935724f44cc81bb140523760ea818c8bab157c2ea4143828626ac4c5813911b9050e4f2812d028623aa4f2c901025e272a4a7c94f13ca24d40d1892693cb06a453c494f929626dc0d089ea833f067c0d281b7132d067e49c819f1251252603d8094926f252449b89f1034a253a49bc1a7037a24da4a4ca2d13ca06a44a44a7983762652004c46d0011010e01f804307bd190633484eb0c8129de20180be8c83100c32d8641017d29d6234855294e3154c23783de8bab16042ea85b494c70e240124a5f892a199c30a4687846a096a32fc5810c0616c22abc49500ca0ea62f48686874f0dfc1d342618aae0ea413042cb814a0b2a2c1c65f0b05178e2a285e294bb132c2cb85ae8c7f017c1bc45e38bc60f5a2abc0b30aad0ea6141863e81d30ea407442cb883e0b2a191c323078d062e0c58a5294b313442d74a5394a6297452c89db036e24c252ec197035a06ac49a4a59833e068449e4a5394a6266449181a51321294e52989210362265252bc197035e06ac4f54a55833e068c5014a53833606644934a51801a2aba527c03f08e22ac24e1c00f003a02aa078c04101e1246e2a4841d0e5112462a38595092216da48cc2d30ca20b3a48bc1890895238e06988e2868f0d1c05483de91df23bc1bb49158906049a488c21d0ab1243e1a085ac8b1b01f4012406780ce00921d4c58d075123ee12d85d90bf123de05580e091df00f407848058a8e2012171c54d05c5063e2628081031d18ae04c862a85c7165c17148e9801e2aaa471c59f05a51c8e066872291b713fc27e844a8cc711ac1a7436586ca0fe232fc65f0d45148e05985230aca198c35e48d5887a154a469c49d06f5232e29b8552915719a42c048758b3e172a33bc359076918ee334863b0ced21ce20b839c90cf087429f42618612033413045578612155a402c29b0b011ca62f183c68e470c3c32746bf86c629ea151c2a30b511ade20f80a50d6d1ae601e806a8d6f15341e3460b809a01aa2c6c58d0c151abe05282ca8d5b0a6c05f86a987d61602353c38308951a7e20685b68d3b112c341c38709f20ed2336c4af089e1254269866d0d051a5e01c806a8d2b01f431a4689862a1a241e946938abe16da320c5410c811a3e25e83b107151a361c2839a8d170e0c20d40b5816e02d2344c6c10d0b0a0c073467f8abe19f62ca85b68cf711bc1a7455b87020ed22aac55b086a15522ebc3fd0a8a107c1e382cb09320fac2eb467988aa2932217c4bd0a05002e005842e8cef19dc2be45ff815e17fa25fc043097d19de1f383708ceb0dfc1d2467380820d3a338c59508ed19be1ac83768cab00e401e83de88b30d2403840b5816a00920bec45902f90f1619883c48b7b03dc32a4215819a085201bc45f006d0f6609e8a8481cb109c072411781da045a0c0c0ef0301060e077818282ff03bc0bf433f86620cfa1e3c3c707b10f5e1e383d68b6f10942db40e9884e03a2073c42701cd16e621285b88b6b10942da4423884a16f21d5c42307550ea621183a8874b108c1d243a788460e9a32fc6750cbd184e35486128cdb1aa434646638d3e198a334c69f0d3918e635786388c8b191434a46678c8a1a222fac6730be917a633985e8885f19f421743ed8ce20fb2331c66d07d9197e33783ec823303b408c42618166038e21380e2814314e40508261044916ee21285ba8cb7158452b4659884e29520f3c0ef03cd022e07a808a8caf03e454f4653890e29e2328c0f714e9141e07b850686a30cdc1a8453f879e14fa084c0f30211049607a8124824f03d4093418b81ee062a091c0f50245048607a8120823f03d408f43df87960f7a1c5c33b07150d3619b834c869f0cdc1a7436586720d920c9c0f70325063607b818c831f03dc0c74007800e236a113c0f9044d089607c82248c0303e452741e581ea07920f6c1bf03d917fe05280be8bd70e041ce44918baa16021eec0a50bd502ee24880ba86e70d641fc42a38c521aca05dc3cb00c2100c15180bb07d60f9c06185ff0c021a5c33a865b0d460dcc2c2833d0a820f722f8c66707d61abc2fd80c0842b02bc2f840bb8796100c1518491042a160c1f486a10d461a5c33a865b0c020dcc05d833d01460f7a10ac4030546018424880c3042a160a327c427015e038a326ca7f064d190605183e08c7b191c195463b8d3e19622f6c4250b3217b231bc625065d17ae2a482ca8bbb109c2f5400b801619cc2ee463581ee2a1a319c0af017d18ae213831114a518a633a866883eb1ae432f40c581ee07d205dc0c507ca02ea312c0bf09d6192a24bc3cb092d08fe1e5823e8c470804181832c8c43270c0a788e28be3165c2af85f084df) (ReplayFast.packedGroup 6 0x9ba32fc3e50d5119662ca8352850f0a1c3db46038aea0c6443a45fd8c2e0c9a246c3050abe285c19483e51156192a1eec42105d229621d3c42109010e2e540858086e70c142fe42b3898a0e2a12dc25b02ee0dcc3b28545074e0acc3b143a782ee0f741b987650a8a108412d83a70b9e12343b3457d81321962246c4cb06b20e342bc829514c6180c2aa848d0a3e291c477846b06ed0e9e2a283fb0ed6157c31586bb0d7a126433483d70afa0cf4246866e86e7096c0bb83730ec6151c159c2b30ece132c17384050d5607d41d3875686e70f741a383cb02ee1b2c363842104b615e415985d306e61d6414682fd01662aea159c5cf056518ae182867e8bfb0c0440743dd87ba096c0bb875f091e0a5430143dd87ba05dc3b343dd8b9e096c0bb82b38ed60c14190425b8eba05de2fe82b30c56096c2bc83dd054e0f7435985cf0542034c05781770602080c196864b09d616ac0518a0505420e3426584e7041e27f21eec6b313e20a841c683dd14c61eb4102865f05da1e5a4f8c3190d66173c15080d3015e0c04101832d0c9613ac2d580a313e2281617680e093e30e3427384cb041e28123c8c3010f5d096e3c882b3054202bc12d8adb0f5505de15081770f491e4631582b30d670a8405785cf0f5e096e180825a86f30d641bc462b8c560aca0e4c339039118ae20e862a8d4b15143c8462b854202bc267825a8c530814172832e8bb3132420244cf86021eca159c62b0bfa0acc26786290b9e0e3432f87d30f6e1084265828f0a8e17643d4465f81a6167c1e5841b06760d1c1ec857506320dcc2e58abf05aa13041c54629853618a2315c3dd0fa118a615985fd080602bc2c280a314ee042c3528628830f061c0e84629958a1f5a2c2c0d301c1133e14d84cf0bfa0acc06980af01c2028c3e58547091e16142bf44cf95ce133a2c2c62b0d45133e14d84030fae12441f8c3170f510ace14d84030bfa0bb43cd8ae5099e161415982db084227c42a386ab0d66197c0fa86290aba0f9c2b0859f0dca1ba41f887b707960d1c18c83730b961f3c2768acc8b0b0a6c57282db0a8e100c4f886b10cd2161424787ca95cb2b94573c5cf0fa52b9614d85fd05da1e6c20182b289a3037c1f042b38fae108426885950abe151c15948ef86b223bc1a14ae388d611841bb46058542100c2af83050c09298e1738a6295732ae434d4a6394c627c256dc48f0c0517f62fe84210542277c56d83010f4d0dce2ba837306b202dc05a80cf0712106c2e083b495c30cf42a080708bfb1f0421080cd0bfa1aac04c864f06161ea2191c0a506452a0e54185bc95bf1584146858095bb0ca413784ad8c9210342564acd877a19d247dc41701c118ae1098a768bb31584201865b05661a64206862a82ef0bf405780bf065215840578177049a08d447d8a7682ef1584057865b02ee2b3212dc421157502fe2b084030c8e192c2ec866909d6096c32d823b017d0e9e1de8091074d034628389b101a2106a2a9c4390892154a20cc41901c1195e00b811b016e195c13f48d58862235256dc0af15750d7605a835c92fb0a844ef496f92de269c503823712f9049610c81248e530fec3944177846605da56cc04d01292b5e01f81068c0b160434c809908a21a7c32740c1880618140604ad5949e2b4e556807095a3047c090805b043119ee1f0867b07bd030620180af018126c6040819286bb0d7453d41cd81e603dc0e6497f846226c208ec0f904360472116c22d12fd2b3e069859f05a914de29b85a4959b02bc3064441886611042a94acb809a01a2139c27304e20fe2564c53915810ace159858088e311c408344918abe1242563c35914f529c653883e0958b157c2bd4ac38a8e15fa26bc4d7089503c623580f0958311c42a94abf8b3e2a0c16a43dd85360f72301c2e70a8e27c4301857e957b0b742f64abb85ce0ca41378649081a2ae61a082e70a8e16b255ac3271237185c20243dd92360fac1ee43a789e60e9a54bc617065529f6006800f0129298e30b832e93bf0b74192441d815e157c182841d013211444ef4a17860a09bc206835285bf0b7c192441d8542191c50b832887bb10741ee4a5d814e02a40124a178542100c34c85f90b0209342d5406786b20ddc1bd803d00cd27c62a384cb0809277e1828693081a193a159c6030b510ac64cd846f13b90abe15789f1142e0acc51642af856227ac15789de85630ad41588a1094ab0ce41e683f887e31d7407587d081eb03e407a827a844f0fc41e7822704f515fe2bf83e30b090c862af84210a8e0b9c190491b8806029448d4a1f8b0a29f41b841e1826e0782165c54d05951ade2108a5c8d1302cc3444643862e2a5a2efc03900d111be0cb8a5486a311bc1a843d58b2a0f52075c3fd0d6d00de0758036856f0adc32185df05061aec50f468f87760ee41b08a628c3b01fc34744478abe187407e4437866e111c21b8ab4956f0b8452e43238a9a0c8a55ac55300e10e7e19b833b073d1cae27984ef0e55287e0668a13861e16dc505c3eb01c526be07d894f0372067a163c2c70835268e46e81ce8b6316c44d189af0462287a4d1c22b045226e22d8c9a3141608f450945ab854229da151c41f05460f1a1a8c3db06a110162d584050b612ace28d8ab18d8616e21ecc0f901ee0b5a076c0ed07b12aa602880689547120c090416b8906)) (q (ReplayFast.packedGroup 6 0x165434286da8137026c36f40b98b9a1bf204dc6db003610fc093802101360bf437e839f08860244088831b032625844b181ef12d614242b480b882230e7c04882fd0e92006c21f81270042026c1cf84430a120c7c189896b12c21cac0f181ef02221d0c3a7896512c61c8410586508e1f13d4387449385f6124a189c4f5062625aa0b4c16915ad1c5e1ef8a4f00e103a606680e8833f26bc0cf4245845209041228238848308a412082388e171ba438586ca8b33166427785b88e171ab4368439f873e1d3438585cd0e951c2e38b870b0e7a0a841cf874d13be1cbc3a4c59f0e87034c13e45ad8ada29521cfc39f0e92165439e870b06470ff41738322873f165439e833700e2150417389150b5a101421084c9073e1d0a48ac70b0e7a1ad42d38ab70e2d104620883f89133249449981a3128d13de17b889889af137426b4179895e13da0b9c173122a05e24bdc2030bfd25e605185aa8f3b1dbc3ce825b0f4117fe2f285b886cb0a4c2ff409d813a0d924b9c6390bf502e600d802301722952340c0410699191603d85f78ab2025a076c479092a1a0408181ef01d913de287847d0746024c27b86450bed25c60ca84be92db065401d8a9890fb013c03444a582b6129243cc38f0fb121de1fe832290bf0fec2a28a5b14fe2b7a291c0b10a45210e18285ba8c7b0c1450982e10c7920de1468a5a893f127c1bd469f89e21a7c24444e388c2138a2f0c41f0a8a1782112c2250c0214f420d47298a920a6c39444258a8e10923f8c5c308351fbe10187b08fdb1ddc12d87cc8fa3151c2a6885e85e721dc179884305ea20ca179c2f305f620d23d6c25503ad0a1e14387d48eff06a44c8443b886210ea3b2c54908ed19d62a3854d11390c2643e8837061221e2242c3f9097a1212312c0d305922a0a251c4a30ada0fe2237c46f111a28d42868a3688df28e451f85191481092e1258a5708de276a125c999136e06744ca42458496267211ac235045108e611c822f048a267a11cc9a70472281a0ebc02d0232075c52642c181a60b0454145b5807205b456543e788b606ec4de41f583ea114433a83e70b6911de23b87d0856f1664066830f056d11de3bf86250fe20c1423b865f0fdd11de31287f10b2a1dfc3d684770d86169c2e887ed09120a4c3b2447788ee17443f646258b9a1fbc3bf86250cbd236e17e865e8d3f16ec323468b8d16112a091c05d02450f3e1e788da8c4b0c043d6424f87c61a7a124c55f05420d4a11dc2a107160cb41f58624846f120c0454233846608dc124824b046225ea119c24f046626ec11d899e846708cc12689a4849f25b44b8823512e5092611b89790472260a11bc24f049208dc50a494f802a003c034419f929e067c0de81a7124126ae28784d280f301e40f380930bea189a487c407121d0aee15d83e092ff0e043b1440b808e01960148064847b05b403441b7836e102a114c229134a285411e8a0c845308a44dd822b144108a6114897e8b970a4c165459d88060a842c04559876a0ee41b08094836f15640db81ab035a252a0dbc559127e06dc4d54559837206ec0d7893c8817102c2118923037a26aa211c1b315f9102e4cd8929036226da1b2c21906c90a1614a8284831b130c0c643e987960f3c2ac43ab8aea172a132c0e701ca0fa41f5840b081a0eac2ce842282a709940a94abb8586141a0a9c153023d296e1798a5a956f0b9c1828293065102fe05880bf065126c600c801f0129219e2a884588d5b0a4c4ef461d882e1872346c57110cd190626289b08a470a3c320442588061ab20bec4250a4503be077817c878b00bc1e2463f88422ada0e4cabb073502f61a28347047e1a3405180a7039218fc05e4a13819a114404c859914252c1603e89f09603169c5804b0381221ec243dc2fd060221ea580c2e706552bfe29483a095ef0d6c1bb490f881a243c32445bb813211442dc85bb081a282a175c2eb15ed2bf60da892695f716a412085ae823b087408e42478b2a16ba061c247018508961e883cf04492b361748acc95df167c13e839d073611ac29949a181222bba342c9a10d8202443424af98b2a16e257bc4cd0b5d2bd618b89a095e7006c0108339012a0eda578c0af01cd2bbe18080e691170c2c4454aed862e19fa575c7a7079b0c0432f427d879a09f2242c4850a052ba61c083b8940b034c50245ab815e16aa573c2f70cbd21de17b88768af70a542bd434b86960f7a531c38114c52b961c0867691f72794299c44b14e614ca1e3c3d7078e0cf405188fb07352b861af83f895b7034c1ec429985360a64403435180820d42566c205065521de17e88769047096c41148758a820f82329c135151900fe01f847089130c0424442d98aea0c6443a827f0ca60b62562c46b08d201c2074c3bf06ae02440744371877e0dc255dc46b09c92a0614d866e887710ec27240e9861613cc07449fd85d627f2191c41f0645298e1a2839a94b31ac42024481883e15142404877860221da1b8c35706e127f6266840493e3015c04a4395872a2b842d4447388e6038a477c75704061d9a455c3ff09210d761a2823f0d1a0d721ccc2a106490d761a3835d14b90d262aa841511960d241cc476389be0e721ccc46907311d6632586690afd1ace18082030bb91aa605285d68cdf02bc165465f85ce151c14a83290c9619a432f8abb080e) (ReplayFast.packedGroup 6 0x276448e80ed13ed03be077891313e6275c03b81a90301060e497895112a6233449d80ed86de03b2077c39301de23c41e289f4823329144fc895501de292a056c3190ba5016653e860b01a60c6400d800d012e07ec178808f0ba20e7c107821105da0a9453785910a82016405683f704e202d403e807f05ae0ed42c984ed0232060c2dc87d683071b0414180e70eed0466173832b0bfe191c32480990682039c20288610996216a02cc211041e034c18c80970232040c02c83f907d205ee21884330a010466176801b012e0b24162841104f60d7c0a8811914e5016604b810302fe03d413d401f863a01642e18a7d012e0f2c33d80d9003e008202cc31d0b8e17bc53e809700b202ac01b80e1082e156202cc31d0b86171c04b80db00b205ea0bfc05713e2252403f817b82060ed2010c3cb0835006e00d8021012905d658086c282d7083c0e98b0502d505c633b834307122b620b5c211041e00340e9831302e9046623481d2822b0dac43c410387de0ebc20d40f581ea09ca043c2bd006d01ee19682590b7101ce075882a801b14b4006406580f608e4114406382220c7a006c20f001a0bb404b831d00b2018c1f7806480c7003402c831d01b61fc202cc31d012e0116207801f8712011404a400d842205940b7820f03ca025c03180d900e6003418d801f03a6118402c840f070212e202cc31d01b21fc41f783b4803f036403e81930c82130c0b5841a801b018c06c800d042205bc10781e500b20c7c00f80f700fa0b241618189012a09f402a827b010e072a00fc05900e6018c53e809702060364298821102ca083c0e9846108360ed409c855906be007c5394103863e036404b840f082a0ebc13982d680b3018c06c821102ca083c04b83190b3e01640e982d702060e041c384e28207036411240f5881e0ed202cc07d012a016404b8073076a103c022408782ca05bc231807b846a0912022c05500b20112039c06301b20034108816502de083c04b83b108fe04e4039807b0b9213f420d8adb0a66118423181d300fa2aec1208245046222c203dc501042e07aa039c139012e0ec403180d9042205940b7820f06360c7408a8a8500e617240e980f5083611841e7406380c6104c070406394fa00dc04a805500b2083c1fc8a05022901162e283f8806f005400f802115550036031804500c600dc156831d001a172420d8037055a0c7400685c70c8901ce1fb80658b8e0ed2031c037055a0c6c108816f03ca05aa01bc103042205c4094820f032a079401b8065116a22dc03188a880cb00dc2768045820608440b2820f03a61184006864509720034081821102ca083c0e9864508c2025c26c860f076a0ce41af8059012a007c29984a1063900de01b831b04a60c740818073042205c4094820f032a07942e389ed121a27544a680770322186408c8429085a28ac0ec8182806f0034081821102ca05bc10781d301a601ec461841b058a16c2006c10300e6079404b840f07020e241d783b1012a00340228055042205940b781710252083c01b82ad06360c742ba83f880c712cc0f7817b153a2a3201bc19503a600dc0e0817f0bce018c4738a8711d9018e031892d126a07bc546406380c627a4032836706d6198c4f34063805a12cc03b81830302189c4e889c5154a018c04341c1947227b4486894d00ee06442f3806506ce0dac3318a328323184c5448a2b0856060a01bc6190c3e184c2f4803702fe24344a68a3300ca0d9c331417f951205fc47388ed096605ea0bfc613006e2a24515842b08ba05fc0c1817b00ee24b20bfc9ef13ce06444f0824312e905ee0f7817e80c701941e0806305261f4a081c073042205940b781710252083c0ca81e5012e07040bd864107620b0c0818a1d020b08ac508410388b60f441f381050c220e44081825487a324b4464894d1286250423e87ac820b116c1f386110c2a040c0828255135616c212aca3913a2286c4838a0f08fa095408c417b80fa156455d817b117608ac45e411594ca0c6a039c21102ca05c4094820f03ca025c459898711b226cc09c8073012a01644938115132a07044db839102f626cc4dc855b0a1e1f920bdc3b1058e2a1208ac927032a05ec03b81d3030226e403dc4b5022901ce4598195003e01cc03e807b00fe26540e98461030226e425a847f0a02128420d4181896607bc0c0439f8ada15a418f4181951a2a740c042c785920b1a0bcc04b03f201d40bc41cb8ae2072a0f9c3050d3d01e60f9807886130bcc18442e3883e0b8a189c07d15b1089e0d7842282d70f44113413b804204ea077c1a901dd05760ae816a82730cec09c42b3881e1872040c0810565034626080d085b3167c16c42e387f6178a14cc4031009035e06b8abe844f0fcc113413b803e23a2077c4b101dd04e65798012826f107c1714127852a0a62088c5a10d1902e605c81110c42052c0a488ea822302e447289c1029a272a05cc0b9022204d409b8900822302e4479813d13f502e6099813b027223e204dc3170d09004e00986e880470c1432f401382221d0c2cf809b0af210dc00980b901361b2c15086d70eca1c0c174848c80270bb40698013004623da088c70b0dc502e604d8579086e026c38a870b0e260e7c38c854507f61d0c2c9859f0e3e0a5438785d481371b44374809b01721c0a04dc3050dfa026c2d680ad073e)))) (q (q (ReplayFast.packedGroup 6 0x210c323433b9046209217ec7770f5202443e740bf85fa02fa12ac0cd04a90ce61cc825b0f850c6e3b4825b0ec10c4e3bc8783091e1e02188c80b04b62032187c2f50ee10c261828a9e860f1ddc3eb82ff861e1f02123c421048d0186030875c85e70bfc17984f711410bfe427886105f2212a179c305061e223a103c435040d0b5e0ca820e84572b1411542d18b2a21da082c105136d0b263558451058b19c43d4427d870a0b0413e802480c31e2403087ca85831164353429d94e60a72021c3bd00850af629186bc856302d456342418ee2080c3c0417585420ca4120864b07d613ac0ba42ad894e14ba152c1570a5d0a8e33181d4851b0a343268ade853f1d64197429d922e0b52120c32914fe16720ebc303064106e60dc87d4835f04bc0eb419b83361a3a0a9c44f035d04ee140824080af015c0a94015802a04ea05fc295017d0a4617682c0851f029439441a588f2069213cc57704f10a260d9877084fb15dc35f427b90320bdc401427987ea15c434e4277879a1eca139c4bf0e2d06261df8357143d032627c8189019109c62bb8ae084b3183c217425585ee11ca08dc345074102de05b811b04f5092e181883c848b0c0c3b841bb8b2a06ec3b8423d815e0a4c13741f583ea0bfc17d884084770d1424b854f0b122bdc1e58867047329cc34542358c1e168c53984e915c108c61e58ac5097108ae25b84e484530c0c17c8834844b15ac2b384d6842f0c0c10b42198a82176210bc2ff0c8620ca091c2190245080610187b283eb211c181883283b313c4181859512f506ee278830312f506e63f787f2836b1ec4100879282e3080c26581708367157c1818658819702bc50b40c9870e131a059c4cb0165030e20a841705a500ae18b84f10b75002e05783050b2a2adc2a1854b0526191c324864b06a609bc04c8843068213ac1f185630192032c5788247018618cc25780470056002a040c081058d06c613b8279013902ce2ca856501660c541e986bb0d7a0d0428885a90b5e2bec343404389de165421084cb06fe07d432e86ab072900b6021802d08e20f820d4c0f301f208ca0d3c12705260a4440441a18352278c44c81a11359068e024847b0aad06762fa863083370ce419d83b500250666125819b033a06640d98996833b266c0d389908337092c52b81b9056101661da8695031e0eda022c045033a068c0cd8058834706744f581b1127106760d981b5033a24d201fc03f03b2068c0dd877e8347248c0d1893083d7034c16a41db84322a4207ac82f01ea21920ecc03f133627740d0893e83970c0c0e4c5e50cfd0706179830903820c1c18888488383222c4224197832e0a7c0e041a9913206a40dd899283830a741448810837b01c433983e0835f143426941a58a1a19b20cbc197100e0a7c4044197832e21ac1478870832f0a2c14f886c83230644181830510710646442830110ad060e5608ad282ff028c3064175853629da008c01100d905c654b85ae82d715441f041198392139a081ca0b0cf903d64348315105901a601d816700d103be0b7858f095103b60f1865281cb056454740ad867e0b441e14087874601ce545861f0bea024a032c36b071e1e3424e87d880b306644a54045808a016449881a7127901660de81a913b5011649f89dd034a280a01fc03f035a06d40cd8996807f00fc4948197127100fe0ce81af124100b6556803f00e1006e23c802d028e0dbc52f8a4c801b025c00d8359001a298c572852703b6171c10785d3093e0c7450289c315b1007e1fe82a2801b025c00d8359001a29f41a1837702e2013411e8acb02c6149c2e38949041e0c7450282ed02d62b8c07883cb0971006e00f801a806f0ed43228102803f00dc04b8381003e174c295839c803f171c322801e806f025c1c0800d073e17342e8831d063e083c1088a05054a0e6c1a885908037006c18f831b01a6007e04b85c30206171c02283b48037007c02c83190ba600dc00f8059063229f404b82f1011e14ac03285410aaa0f2c33d80a301be01cc00d80870ffa096c40d40878536100c04380af0922214a043ca770c1a17e42af809901ce214a00dc5270632006c53e809703f60bc404380ad080608ea056c295065a191c22886930ed5021e06981fb05e210342c9810308360f6407a838905ae02d42de83f904161574093838b07ca0ffc20185dd0ffd01ce18c87d500e616543fb407381a60c6400d8a7d03f60bc403981d301ee01f416480b502060fe42ae8087105605d433e408785260cb432384510b6e1fda039c625033e1e82032c5270a5600dc00f805901a60c640068a7d012e07ec1788073069a0d3c1e5867b0872037c0328021058e164c0cf81d30f361e843d181750d2501961e58a7d0036025c1c483af016a03d41fc826900c901ce088801b0bde29f40388475015601cc2078389070e0ebc04a801900aa1992039c0d314fa0ed42ac8087020500de00f805914fa025c55680ad0a4e01cc20a85a1057a1564560803700e2270a039c09714fa17bc00f8059015a149c295850b155a03cc30580d306320ab400d800d03f60bc4047810302fe1a0c1da80f5081e0e2405a83f90aba15dc2b88ac1089601c422680ab140a08340c7812905ae0b6c07686750656191c324809908a2126403985b7081a03943e8407388ee152403940ed8232060c0778a471492) (q (ReplayFast.packedGroup 6 0x2fc009805f0faa11dc02180da823302fc3bb40eb81be08fa06dc403083e036a027c0bf0ba209542e785d1017e0b6c02780eb02d604640b581a1073e21320b5c2d11139046616d827681d7228c44f8a8110a5036e05280eb0be20a3a027c5d10026037c1f083df14e208fc35c8535007f013c0298a7a802702fc01f87d3002617340c480bf008708e43ae4013817e0b6c009804305da0a42021c013007e174c06f8189050202fc16d87d70f9a1d74116804307be0f840b582970f9e16243c48343041e25da009c03f0ba6037c06d80bf05b6004c17687770fae1d7411687c1060e0f7c1f087230a9e146c12e86c30bd616643e74013807e174c06f80db03120a0405f82db0f36046400982ef0dca08b43e7823b099a09cc11587cb077e2612148c7770fae1f343e082c90d6d09ee3eb87cd0592091a11ec80304b620a211cc29b0fa9068614d8850831302fc01f87d30342173405f80db01be1f543ae8255047a100c2a383cb07c20f7c11f8349067a1f2c307848f03121f3a0d0c03f034202fc3e941a1834202fc01f85d30b16037c1f0823c845b08e43eb41a1834202fc01f827b01a60bb415c879b01be08f4139822b099a08b211cc595047109ee18e81a084ab1fb43ea41a181b602fc01f8255079609ec176879b04e608ac14881a084f700fc2e9825501be0f842a7858907be036c05f82ef04ba0c1c5128a270a3228a212ec3cb046213642d2810c84ab02fc11ec77708ee19bc3ae422b879608aa11cc47710ee1d72114c2ff0eed0866291864b106d0856244825d134108162668205159a11cc20384ac82330e042f58119096a095425b4137860a08a205fc219007e04dc11e80db01be02fc10a875b0ea22b9c3b4421585da1d543b48547052a092a05fc5d305b60a4c05f82390a8e100c10387750b2e0c8c23b83cb047e29c41ef83130ef2166c19e857f0c1e1a843be84ab06e1081e3568aea817f0a4c2e982db05da081c05f876f0f06151c12540bf8e92167c14980af059611dc1a58a7107c2008422485390a820e1412587a1017e08543cc424b8c52185c4fe423d826e086418d80df05b60a4c11e823906721dd43bd8421061e186a11ec29305da1e74314864909320d04075824a826f086409b85cd01be1dac13d82ed047909ee14987a30f0a18a4057864905960d04125c47710ea27f211ec7850d5a1f22103c0d3070217ac1cd8119066e11141034219826e00fc10c87f30f020f343d742198b9a1fd20ecc30505b104de09b821905da165416d81d90ea21dbc102823c83b30c140ec87550daa1b4c16c41d9860a165456686470c920264228834103b2040a123c4cb048d08f616d832305260cbc324834113fa15042688476843300fc16d8219060a092a10cc7670dea1bcc16c878083b3101c1754137826e00fc2ca82db01be076411e82f904f61d441918293065219241a086b70ef611dc2f5821907c108f63ba823d0eb507660ec82f904f61d4414983290c8e11442cc877c84f71ab4477863c83b307643ad8835047b1654191830504f608f4398873305750b661a2840704790aee2038344826f00fc16d80df026e0aec14988ee857716cc17983290c8e0aec5098780857716cc17983290c9613ac2ca835307c62054425827b05b104de2d982f30b2a0cac32386490c9611441a084eb0cfa0fac1f181370576101c2398780826f0b6431e813710b90b6640a884b06ca225a11cc7c7064a1e0a103c3810bd60e6c103843b023211ac11c84b504ab0fbc2ad4215816a0b620e4c0af04a903f61c28762807f17440e487d50392173c3eb803f05da07242e78214807f07243f681c90eee072407e879b0b9e174416d80db01be1d7410a8277079609cc53883df05221684086803e84ef09dc18b888105360e7a13bc299077907260e482770b9e17443fb42778392174406f827705b61e0c3b4827b860a165411e8ab7080e0ea432442778b2a1da41918476849316542af8ab90af507262e782db03920bb4124827705420b6c2af8595036617b4549835284930924401827b0cbd092601187fb052a17b20e4c5cf0392092413bc2770f09092615082db0b2a06cc12483050ee107260e483b11005072616d87510eaa07240fe87568533157c14c867e877b20842f0881c81fb173c2e880fd03971f543eb875d0abe1ea43bb829915d903f60fd85cf0ba2072c16d87b10ed21bec3fb86f70f060c0c057832b08e619242038341001603f21d8c3cd101d072e16d81cb039209da0e5c77103961e120e4c305039108563eb87770eba08543e043a986820aea18dc31b0ea1048e1fb8122873f107c2a283fb088d0e663c58a690f1d09b60fc878680ff025c4f8807f076909ae135826c820f00ec08341ad916622e40d688ac80b7016c551413f8a6a2b0202ec13f133223d40a38a0080b7120c437805d00b50e560068a2c80b7016c2514393824e069c14b881e872317ac556416f80762aa20afc5db022d04fe09f88d9029a26d209fc141027e242208bc1e3022d054e0b78210811b011c049408982be08da001c44f02a602343488003154a0222136c26d07f10e2e20583a909290e1e0df807d0b7902360468aa713550dfe14a889a86770cec3ff42998d7a19a414c4357884216542af8ab905310d462ca85fe869f11ec0d7434d87fa0d921a2c00b01fa185c55b433f8652) (ReplayFast.packedGroup 6 0x270a005c59505ce002c04c8ab680430a5417381b2802f00841af835906c2173c00980f70ba20aec00b85270a5a14ac10581bf077201bc20b83890c82038411986810aaa032415584750456044418f820f042e07d41b987e902ee21ea00bc021057617441af835906c20fbc1fa83f70b9e004c07b8017038a148429482810772105c1c48641055a038411980f10aaa06a408882c3054e0a140b98125017203d4107401780420aec2e8835f06b20d841fa801301ee005c29283b9082a13141c4864100c602fc110819b053e087c2aa853e80c7008400b801306b214942e8835f04be075200bc2bb0ba20d7c1ac836107de0fd41fb85cf0a5e0eb4031801700de019c06982c708360b3413f82a901720892033c35900de13041f783f507ee004c46e831d01a202b41c8827f0382065c154820e80c7130415d85cf002603dc05f80cf0836018c28380eb0a6e00740de88f680c703dc00980bf019e09ec08081d4804329ac1db83bb09da13ec29385210a4a00842e785d10fd20b2409040218b9e1744010830300c603240e840638ba219041c485cf002603dc05f818900c6019c20b80e103aa08cc564813f018602dc18f4067802602fc07b807107c20464053806680c7004c05f85d10aaa018a05fc0ff03a9018e3208389082e173c00980f701c207545288101017e018c06a4189881e004c153818707f209a40c441d185d6074432342eb8c460892010c2c10042006416dc84104b61fa200cc403083a006441d4021907e2224173802085931e140bb87f685830c443fc42ad8d2e038214fc2330cf5097e07681c5055906ae46b81ab11e508963c487530eda1e4c3ca823d0d4a1812110c28102ea126c297420f944a251447e8115144503b6236820e8093012411080ec824f049c20285190a3a0a7a093c6b10d6a19a42d3857f0a3e0cba064c0c9024d02b629e85a480670da40198453071e02b2081c13b044a040a0d4c25d050206a429f411f84be047a081c53514e902663238649013211441a083b302050afe17b82be845b02a41a5420f88ce14ba004c0090741013e229836d009d06560ca820e831706540c5422b845608b20c3c187045909ce0ca827281ab035411640eb81d608b20d0c1a1045902fe05f822c8233046411640fd81fa08b2112c225045903160ca80c4857b1d8c1164059832a0162140c281045906360ca818c857725fc116418f832a063a15cc19512310ad6502822c8563065456a4109832a0422151c1950c6900260ca8008853b065454a429b89b208b207fc0ff045907160e2822c837f06fc116420d832a0832105c20b04590a5e26f822c83ab0754116428f89c208b2080c1010459097626e822c81c706542de40a58fea1f4c3b382930f020c14057828f0c8e192412780990682028c05280e308ee101c12e428f8fa62adc3c041c7851e164209cc139038d08ae09c822a830f04e40c340d58272035205fc139017d0a4609c835c84fb04e413e4279827209e2112c139044908ee09c823a846b04e411a428f827213a2140c13909ad09ee09c853284cb04e447d411d82720472119c13914b9019e09c8066816b04e405a41cf82722aaa067c139019d06a609c8a7282eb04e4225402582720092093c127034e21c2091c12306f504ee0e7801304661b9407980f90b9a154c0d4813b02ea1c1c39b82e70e22100c05180af0c6e07ec06f4175802603cc07c813b05ba05d417b832504f505d616e80130352028c07b80f90e0a1c6c2a3817513de0ad450a42338b3e2b6a0e7c6e50d9a1bfc1328013039e07ec079843901f21b1c149828f15b60cb412782810146232c119428f8392107439b8281852603cc07c832d049e028c119858b12dd09ee32f870c84cb004c07b80f905e20b3c132873f0e760bdc38e426581ee03e400982f1059e0994396830d0e4d099607b80f900260bc4167830305f21c9206fc0df0399073e00981cd81ee03cc0e682648333073c0cc822c84cb294c116424f8c9613ac32384510132193c127863284c704e407b858c83a3114457c4045808a074411641d383a6067c116c79b045a1e843aa85d10f3e1dbc132829304c509de5368ae5011e13b45598af084cb1e8c11685cd0f41072617081c884c707cc3cb425d87c2150422b423f95ea2984132423d8c56181435e854109d625e41f0422d845a1dba11cc2bd07a908b63cd83cd0f2d08ae07b8916845325cc128420f80fa063c328841a830f061c05a41c7868e0ac20d1c4eb0cd2109200fc54d014a007a0d0c0e109be21ca06aca7301aa0094169821f053903ae219810101d5048611e882a823f048408f843d038d062613180c282e31dcc12d87ba82df0d8c1b08502802f29e450484868023005c00840bf89ae02fc080844a82d70f2c3074119955a0a8a075c4dd1345037609b822881b70a6c35440c982520e4a060c013146d02fe2d180c880d705540b7405f884205c2005c2e7001500de01b83b8809f04f40d1403f8b9611da010c293060a0cfa00cc4210491004e00980bf0eb9004e05f80130032173412a40198232004c05f82db04f602fc02787d28027004c00c80210caa03ac035803f0b0e1342010c0190b9a02fc16d822c8033013c05f801300be174c08c80db0caa10dc075806b003200fc2ae85bf0aea15cc2b7828714e21f5405180dd018200842a082c081b7))) (q (q (ReplayFast.packedGroup 6 0xb243f4404f883207da020c021015e02c43b940218eba0b9c010876b0eba001c3b388ef0eae13c4181835080431d5c3a8875d0b9a0f343b4400d8d9e1b9c02e87010b2a0c1400686f100161b62006c6e700ba1c04182859500aa1bd402786fb0d8a1b24057800d00c21b8401086ef0842132c020829315b9018637386ad0d9100862f5829b051e0e04069802104f6023c1af80e70ab6146c2768ab080bb013c2e686fa80ab013c2e886fa809f013c37a80030dde096c367404f8d92100c3738331009e11dc20f854507ae19ac085834d0d9d013e02a85610dba157402787010d921b9c362833106660cd41e586cf12fa096c37086ef01a6167c301860f052213b437886ed0a8e0efc1d2863b0cc1015636786e70d920a8419882e308ee100c36283c90666109c057825b07da160c377810b091e02f4376404f8dce1b2420e86ce80830b9c373402f83fa07fc3e9402d947a242c0a78a1c804710d4538402194d617ac1fb83ef051e08d200ec13b038d0066017804e802f03e429c8174801b0ba4102400b812213d411f4009860a0912003c009002e174400580230006004c1738007060a096c04b800d115e02044b34007804610842e88003000e09240108403058100560fd800f836e0752004c5d100121e0c00485d100060b9c37d86f703b20c6a004c013001600240f582f10642008a004c0090ba2000c00781d70045003e00c82c0801b1fac58187828013174400185930012174400580030046003c00685a10b4610542c980d30026279400e83b909da14842dc81990d7603cc1a0826507ba005200ec9e51362099400a804508da294a00ac2810332040407681b509da032403d400d8ba2008c001800d001f0c1418182c106ae20fa006c1fb0b261744001800d0d261b0c2d3832d05420c6a006c5930276149c29585d10016000c00680090026168c20a80d30006156402a8265001e007400a81d3126e040401680aa801b149c20a85930ba2000c00683b900130c6c3f5878300121ec2005c0230ba204dc190804100ba205c39a873900150176020802305ba0adc15f8a130d5608bc1d340418ba2008c09b83210f05008e2e8800300c2008c4138859015e165402e80410136229a011c00300461dea030c5d100060174181806100c60a64400406380c20a54182841d11560cea030c7470e8a209c42c82e703b101761608887083a20ea020c0170082004c29685290089010600b80550712004c1a18ad9008229a202ac35900260ed4020c5270a420112003c5d10f05000e2e780030fae165402e8777015e01543e7809b0f51000e00385d10082000c17486fb0dee01740ec87828083001c02e80030542157c17480cb0511001e00185cf00ba17443fb82a10f0a0b7c3e480d3015e0ba420180130a8e172c23b827300b2028c31b81a3044e2962001c05d0b9e174400982970342001c00180a300820af410580df03aa03ec0e180610f0a1fdc14a85ab05ce151c1144061814601843c18053860a014a030c2a10146004c2eb8abd08ee08f405382390eea1dcc0c3811104f901763ae85cf0ba21dac3b480230ea101561c080130bd60af41cd852b0a4201544b88a5280b3004c0704053956e0a4c1274009815e026a003c2970741000e00482970742044c009800903420a5c1d08041057a0e0c07e82bb0b9e17441c681d503a614b429380f7012e064c02c805d0556000c064800700c223444818905118e05e447f400780a6272a001c0070006262a02ec40f00262b4409181b1016a030c13a809c800f043c0318007119e257c4ac836f00b9001e03388df118a001c0bc88e080cf04f41124063821e050c4ad826d137d018609782248007247c4c6898f0006262202ec95712ba233c09e81a480b3002414b801303420e84020806f0bbe046c5574053925627244e68003139d0026009800900ce0174009800900b203642e8852b00a601bc06482ab03560b940304053802614ac529852900a6018c4a780c480c70e5c009852b14a6073429484d509b60dec1f7835b021a09ec0c6405d8026002402c80d90b9e1744031807109b613542958529039a294c0d68053072e043404a818b129e017204ac01304f60b341ad837b058e253c15c405386fa0ddc02985de80e3004c0334063802600240318067873a063c0cf406380de004c00485cf0ba214ac294805d80ba089202cc01501c2034c439852b0315002614e800880ab063c02c83b907de0d844a48194802329a4008819a8017108400540178132005c03e806300ce2b641d7801300aa0d0c46983790a52044c0ea405580ce190400b807d00c6026407b8013012a015453e83af05760acc20785d10b9e077c038831f04e209e42b8828101da0752038c01302320ad4061853b14a2004c03881830206075204cc01700fa018c0338641160a29f456c8095075e131420782bb0ba2173c009838704160ad400680c30556077c296853b068629440d3860104a60474226809911fa289c4e3834f135102660c88099015a0c0c1608019107d02b640188310176218a04cc301060a0b6c4444067802e01f42fb8527002e01f403182bb0ba2004c07b84c1150a034c132809515b210d412e81d500ce119c1a1818280cf294415a4063831e038c1f78058802f004c07b8017031e0edc1dc8a6706c20a8c00781cf0a4e14842f581b70562) (ReplayFast.packedGroup 6 0x101426480130bd62242000c4cb0001011e02385cd10a9011e3e585cd104a012444a8047039101262e68825015e1f2c3a085750a16167c30180d30632004410e837f059622941e58a71005602a411980b507f20d842424045808a1f2a023c2031105011610187aa801b1de401087cb060a1bac00682e705b100f626485ea80770a4c357403989fe2bba016c41f0a8a00b201ac2e10c7e080c2fe401380261612019c01303ed00be0098ace805b004c1e3402b8026035a014c01311c5009e00981ce803f004c51d401d802628ba00dc01313fd006600988be802b004c16a401180260b4a004c0131435001e0098a18800b1dd410c8772800300042e780010ba2001a000c013001200140008a41001f171c2e94009801e004c0048a2d000a1ec41808782801f004c0048021145a0a840608547024e1e443c040098026002451680050002290446087d50f52003c2e0877704aa0c2c3e080d311aa0962007c0130a8e290a004c013145a00240054005802617340058005145a002600484cf0f0900162e6831d0026000452088c101a612f417885cd001602940bd85050a020c7c23f8271147a099c00e85410182147c48d832a80030014000800f002205441064011802600045018011005e004c51b8a030a2e001400a800f09da00aa008c013000a000451b8015001e13b4297810902ae242c14e894b15fe01945184005802600444e980050002230400c80130089006603e80e28023004c4e98a37002a25a4040807512950016000820d002600040078005121628dc0b2888d00310016000801f001d0006009800f0022242c000806b13a50006009800f0022242c00a8001037e058c4f581ef0f0d0006009894b146e0054501851703c60824317862d0bb6061408b8001000a020a008c013129628dc00a800f005200444e9801b1406145c024802706ce0dac1c68aad1461006e009800f037e006c4f540118026004400784ed005a280c0a8808b091601fa016c013002207ec582804480571e1c15287ae8023004c4a58a37002a003c276896900ea0e8c03989d30022242c023807913d606fc501851703d208240ce808c802303cc01d81550021007e0b1820c8037004c00a818100ee252a00ac013002a25a4094801b041a003c4a581bf13d628dc0f38627154a01d41d18083000201e200dc013140604a400d890b003e28740a58133147a2a3c4e9401f8026003c00d890b00de004c007801512d2280c00d890b003e13b42338a3d00ce07844e9805100d1007e094896c8037004c501800f0292053409a8a1d147a274c233815d02d2004c516812909da004c08f804f0832007c02a4015802604a400a890b003601ec501401b825200ac00980151216003c0948a3d005a04f44e981ed00ae047c4f58a2d059e0abc0f887a6802b003c094803b1595003e009800f136e13b451b80151216013400d803300c616d40b6802b00c2260451e846f006a115423c86790c2a199c24a836706d201b401e8a308067004c4db8033140605040958a3d0112274a019c013025226dc460802b147a04c44e9808b1536122c135402b8a5a084200dc013001e00544858a1d002601344db81050486260401c809f04c6074a00ac013001e26dc00a8a030056006c0f2803313a6287423e804b089a117c22e8a311486041412185391302077430083db1221012e00981af04ae0e5200dc013146e13b451e846f08aa006a019c013002a280c29681528063004c0e9402b80260054501807105ad00560098014801f004c4db800f03a6004c07b8969129601d42768a370746016c485802b147a11bc0198a31007a00c450e81450102274c0ac801180221e3a018c013007a23040b6887d00221e3c09881db13a500ae009805b121625a44a58a37074600c403a80e513a6012c04081f9025a024c50e85f3030a00ac518838f010900ae1ba802a80b7004c4b48a370746252c03a84ed010e28f4047846500b60d9c29684a513a604bc040408f8026252c51b8a31074204541c78a690fc5016e0098a37118211940478129025e274c296805a811f004c4b483a309da02044e9815b0731021e22a84790a26051c1b7838a80e7012c0fc80728103012c0fc8086804f078c0138209000a057c3174019947a00644b88a3080f7004c09a814d13a608dc51e40718ba2173c003406f82ce041a033ca03147a145452040638026003a030c16d041901762a3828c805714b4077401f85e20eac0e040038f6e002c2e682870016008405885cd0faa15843bb82610f82002c2e687d50042100c2a3858104aa1a6c00183410fa627f40bf82b48017002c23b81cb0ba21f4c02e87cd09961f5c2ca801f0041002e0e5800b0ba21f4c02e87cd099610843eb85950dca00843bb80610f6e15b43d48317005619c42fc86ab0d82091c2d48afb050609345788633011e10043e582230271002e00587ce80bb000c3e987d70042018c3bb806700ba193a033c77707e21f5a031c7770fae0fc400181cb0eee1f4c01080af0fae018c047805d01cd018e06687c1018e000c00587cf0dca2ba453583f707de05ec11a406180421ddc3eb859509760c543448409011e018413b8a6b0f960d54200817c80c31ddc3eb84bb080e02cc3e6400b8eee1f5c2ca800b0f51017628d86c30589002e18b800a80ab03745508306800f000c0108255000e)) (q (ReplayFast.packedGroup 5 0x43f4400d8006002c1738021015e15040068305099d0036137890f0651001600180710ba5000e010813b0b9a001400c800d0806003c12a8003045a15d400e82910afe002435180bb04261e2431980a3004e0f840098656801f17340068019004202bc00880210032110446a865f001e0bc4011801b002e232c0198308803b01c400c87d304aa000c24782910011006e0108071003225f40078023002e00a400387c4801f0b9c20180a30b56068c31b85fb0d6207ec31c840504a21324007401180420a841f080a30b5617ec27586390682192c1738405065e094426481fb001f03ec031400d8a8e0062003c00d003200841508071079604ec173800f0992132c3ba877b0bd61df400880050ee2090417a84f30036001c00e821102c2170406880308023004400c400f801e1dd2008cabd0f09003e00c8021054201c43b8824105ea151c55a400d8032081c0104005801a0064007802105420bc403880050aea0c640088477003e02bc4be85d70f4e028c35980c700b1007e3ba824105c217f424040118032008415080710cbe1dd43b8824105c200d4193877b0c960a4433483131585001600782f1003e197c0108011000a11da008c2a100221514150897d0bae1ed4051865b00b21a64063857c803f0bc42cf801f08ee034c01082a10bae028c02c401f81a6010401082a1003e1dcc3d28171042a05ac3de401f8042100c00f820305ce017200fc65f0ee1003e17880710cbe1e02006c07105e2006401084030eee0954057800d001e2b9417e8af10c0e182424c84eb017a00b423b400d80421ddc05787a900e21f4c004801f0f6e0c643e080e90f9e0e04006401f84a6000a00cc0190f8e008403887d50f0606e40e4401980321fdc00f8575004201c437c87d50c060c643c1802f005202bc2e584c10436087423b83cb14e200ac05480b5004a05bc53d401f8faa0b9c3df87d500421ec403880150372124c324834101620a2c3c182150fd60bec2ee840d080e017c2d7803d0fcd00663c180210faa01c400a87b1052607ca00ac0a50b9a1fca008c77310be1dd2006c5c70b8600da004c00900e21f72004c77900121ee400685cd0f96236c3ef40098012003600687e080131f2c0238779001225f43af40098f96011c3bc80150fb61d7c15080af042a21fc3e580470ebe0a8400a85750b3e180c06983190022034c28582e70a8e049c00f8009003202842424015808e15e4022881306761c242cf860301a60c6400a8381098200e2022c7cb05ce011c3e587790542011432584eb0b56028c024801301b6224a022c7cb008a0cba024c7cb04b61924325834109d616ac05183e10a82) (ReplayFast.packedGroup 3 0x80050b9a1e1400180710af2005417381ba8003000c01080af007e001c00285cd0001001e2a08005004217340038477001600243c2400b8a82001c23b8005004201c42bc80150b9a000c17380090375001e20f8003000a173401082e700760b440578784800b0084038801900060a8406d8477000a1e0400380030542151c3c0824b05ce0ad405181a30c960904197400380161ddc00680190042010c06d800308ed00362e6800a8013002c149800c8003002c010829307c2028c2bc800b05ce04ec05789df00a61f24038801501a6000411d80090802080431b40018462)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16733 : (runProg 6 (evenMask 217) (s16733,get4 s16733 0) p16733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h78 h80 h87 h90 h112 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u79 := (R u112 (R u80 (R u78 Z807 78) 80) 112)
  have u76 := (R u112 (R u80 (R u78 Z816 78) 80) 112)
  have u72 := (R u112 (R u80 (R u78 Z818 78) 80) 112)
  have u96 := (R u112 (R u80 (R u78 Z819 78) 80) 112)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u108 := (R u128 (R u112 (R u80 Z2480 80) 112) 128)
  have u104 := (R u128 (R u112 (R u80 Z2481 80) 112) 128)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s16733 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4929 u76 76) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1206,Z7655,Z1206,Z1206⟩,(R u43 Z2251 43),Z3437⟩,⟨⟨(R u65 Z239 65),(R (R Z5545 u87 87) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1413,(R u113 Z2603 113),Z3793⟩,⟨⟨Z922,Z6843,Z922,Z922⟩,Z1580,(R Z2835 u87 87),(R (R Z4047 u8 8) u72 72)⟩,⟨⟨Z1065,Z7261,Z1065,Z1065⟩,(R u109 Z1918 109),(R Z3075 u64 64),(R (R (R Z4780 u8 8) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5020 u76 76) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1301 u90 90),Z7739,(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u62 (R u45 Z2337 45) 62),Z3517⟩,⟨⟨(R u65 Z446 65),(R Z5785 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1432,Z2675,Z3862⟩,⟨⟨(R Z984 u87 87),(R Z6933 u70 70),(R Z984 u87 87),(R Z984 u87 87)⟩,Z1627,(R u128 Z2868 128),Z4312⟩,⟨⟨Z1101,Z7440,Z1101,Z1101⟩,(R (R (R Z1995 u70 70) u104 104) u110 110),(R u109 Z3150 109),(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5234 u79 79) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1320 26),Z7791,(R u26 Z1320 26),(R u26 Z1320 26)⟩,(R u113 Z2515 113),Z3591⟩,⟨⟨Z589,Z6586,Z589,Z589⟩,Z1501,(R u113 Z2720 113),Z3885⟩,⟨⟨Z1002,(R Z6983 u70 70),Z1002,Z1002⟩,Z1755,Z2946,Z4610⟩,⟨⟨Z1125,Z7502,Z1125,Z1125⟩,Z2061,(R u128 Z3239 128),(R (R (R Z4849 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨Z161,(R Z5309 u79 79),Z161,Z161⟩,Z1389,(R u113 Z2549 113),Z3683⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),Z6790,(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,(R u62 Z1523 62),Z2779,(R (R Z4007 u8 8) u72 72)⟩,⟨⟨Z1026,Z7087,Z1026,Z1026⟩,(R u107 Z1828 107),(R u43 Z3009 43),(R (R (R Z4743 u8 8) u72 72) u76 76)⟩,⟨⟨Z1154,Z7588,Z1154,Z1154⟩,(R (R Z2204 u108 108) u110 110),Z3328,(R (R Z4875 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4949 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1224 u8 8),Z7693,(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u45 Z2308 45),Z3463⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z5585 u87 87),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,Z1418,(R u113 Z2616 113),Z3800⟩,⟨⟨Z932,Z6851,Z932,Z932⟩,Z1584,(R Z2839 u87 87),(R Z4086 u76 76)⟩,⟨⟨Z1077,(R Z7405 u104 104),Z1077,Z1077⟩,(R u109 Z1931 109),(R u128 Z3089 128),(R (R (R Z4789 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5035 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z1308 26),Z7744,(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u49 Z2490 49),Z3525⟩,⟨⟨(R u78 Z503 78),Z5994,(R u78 Z503 78),(R u78 Z503 78)⟩,(R (R Z1464 u76 76) u96 96),Z2679,Z3868⟩,⟨⟨Z989,(R Z6942 u70 70),Z989,Z989⟩,(R (R Z1648 u16 16) u64 64),(R u128 Z2877 128),(R (R Z4384 u87 87) u96 96)⟩,⟨⟨Z1105,Z7445,Z1105,Z1105⟩,Z2021,(R (R u62 Z3179 62) u64 64),(R (R (R (R Z4816 u8 8) u72 72) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5258 u79 79) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1324 26),Z7844,(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R u113 Z2519 113),Z3615⟩,⟨⟨(R u45 Z631 45),(R Z6722 u70 70),(R u45 Z631 45),(R u45 Z631 45)⟩,Z1507,Z2734,(R (R (R Z3975 u8 8) u72 72) u76 76)⟩,⟨⟨Z1006,(R Z7001 u70 70),Z1006,Z1006⟩,Z1774,(R u26 Z2962 26),Z4652⟩,⟨⟨Z1134,(R Z7525 u104 104),Z1134,Z1134⟩,(R u45 (R u43 Z2113 43) 45),Z3252,(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z5339 u87 87),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,Z1393,(R u113 Z2553 113),Z3713⟩,⟨⟨Z750,(R Z6800 u104 104),Z750,Z750⟩,(R u62 Z1534 62),(R Z2785 u126 126),(R (R (R Z4012 u8 8) u72 72) u96 96)⟩,⟨⟨Z1030,Z7141,Z1030,Z1030⟩,Z1849,(R u107 Z3031 107),(R (R (R Z4748 u8 8) u72 72) u76 76)⟩,⟨⟨Z1158,(R Z7599 u104 104),Z1158,Z1158⟩,(R u43 Z2223 43),Z3357,(R (R Z4882 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4999 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u96 96),Z7701,(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,(R u109 Z2323 109),Z3488⟩,⟨⟨Z320,Z5717,Z320,Z320⟩,(R u26 Z1424 26),Z2648,Z3816⟩,⟨⟨Z941,(R Z6863 u104 104),Z941,Z941⟩,Z1589,Z2844,(R Z4210 u79 79)⟩,⟨⟨Z1093,Z7411,Z1093,Z1093⟩,Z1959,(R Z3102 u108 108),(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5207 u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1312 26),Z7778,(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R u113 Z2506 113),Z3550⟩,⟨⟨(R u43 Z522 43),Z6310,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1468,(R u49 Z2688 49),Z3876⟩,⟨⟨Z993,(R Z6959 u70 70),Z993,Z993⟩,(R u49 (R u1 Z1688 1) 49),Z2893,Z4529⟩,⟨⟨Z1109,Z7451,Z1109,Z1109⟩,Z2038,(R (R u62 Z3184 62) u64 64),(R (R (R Z4823 u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5274 u79 79) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u26 Z1333 26),(R u49 Z2524 49),Z3620⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z6738,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,Z1514,(R u62 Z2754 62),(R (R (R Z3984 u8 8) u72 72) u79 79)⟩,⟨⟨Z1016,(R (R Z7025 u70 70) u104 104),Z1016,Z1016⟩,Z1781,Z2986,(R (R (R (R Z4734 u8 8) u72 72) u76 76) u79 79)⟩,⟨⟨(R Z1145 u70 70),(R Z7533 u104 104),(R Z1145 u70 70),(R Z1145 u70 70)⟩,(R u109 (R u107 Z2141 107) 109),(R u128 (R u112 Z3307 112) 128),(R (R (R Z4862 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R Z5379 u96 96),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,Z1398,(R u113 Z2557 113),Z3724⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6816,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1572,Z2796,(R (R Z4023 u8 8) u72 72)⟩,⟨⟨Z1034,Z7193,Z1034,Z1034⟩,Z1858,(R u107 Z3041 107),(R (R (R (R Z4770 u8 8) u72 72) u79 79) u87 87)⟩,⟨⟨Z1163,Z7608,Z1163,Z1163⟩,(R u107 Z2233 107),Z3378,(R (R Z4893 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5011 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1280,Z7733,Z1280,Z1280⟩,(R u109 Z2327 109),Z3500⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z5749,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,(R u26 Z1428 26),Z2654,Z3858⟩,⟨⟨Z960,(R Z6871 u104 104),Z960,Z960⟩,Z1611,Z2852,(R Z4232 u79 79)⟩,⟨⟨Z1097,Z7425,Z1097,Z1097⟩,(R (R Z1990 u104 104) u110 110),(R u45 Z3121 45),(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5226 u79 79) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1316 26),(R Z7784 u104 104),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u113 Z2510 113),Z3564⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z6458,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,Z1493,(R u113 Z2713 113),Z3881⟩,⟨⟨Z997,(R Z6967 u70 70),Z997,Z997⟩,(R u113 (R u65 Z1720 65) 113),(R u113 Z2928 113),Z4543⟩,⟨⟨Z1113,Z7458,Z1113,Z1113⟩,(R (R Z2046 u104 104) u111 111),(R Z3235 u64 64),(R (R Z4840 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5289 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1371,(R u49 Z2528 49),Z3654⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z6784,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,Z1518,Z2770,(R (R (R Z3995 u8 8) u72 72) u87 87)⟩,⟨⟨Z1021,(R Z7076 u104 104),Z1021,Z1021⟩,(R u107 Z1815 107),(R (R Z2997 u90 90) u126 126),(R (R (R Z4739 u8 8) u72 72) u76 76)⟩,⟨⟨Z1150,Z7562,Z1150,Z1150⟩,Z2178,Z3322,(R (R Z4868 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5522 u87 87) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1404,(R u49 Z2576 49),Z3767⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6824,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1576,Z2816,(R (R Z4038 u8 8) u72 72)⟩,⟨⟨Z1041,Z7239,Z1041,Z1041⟩,(R (R Z1885 u104 104) u108 108),Z3052,(R (R (R Z4775 u8 8) u72 72) u79 79)⟩,⟨⟨Z1167,Z7630,Z1167,Z1167⟩,(R (R (R u107 Z2241 107) u108 108) u111 111),Z3432,(R (R (R Z4923 u76 76) u79 79) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4936 u76 76) u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1210,Z7656,Z1210,Z1210⟩,(R u43 Z2252 43),Z3439⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z5556 u87 87),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,(R u26 Z1414 26),(R u113 Z2605 113),Z3794⟩,⟨⟨Z925,Z6844,Z925,Z925⟩,Z1581,(R Z2836 u87 87),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z1067,Z7263,Z1067,Z1067⟩,(R u109 Z1924 109),(R Z3077 u64 64),(R (R (R Z4781 u8 8) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5021 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1302 u90 90),Z7741,(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u45 (R u43 Z2393 43) 45),Z3519⟩,⟨⟨Z459,(R Z5787 u96 96),Z459,Z459⟩,Z1433,Z2676,Z3863⟩,⟨⟨(R Z985 u87 87),(R Z6934 u70 70),(R Z985 u87 87),(R Z985 u87 87)⟩,Z1630,Z2870,Z4338⟩,⟨⟨Z1102,Z7441,Z1102,Z1102⟩,Z2006,(R u109 Z3151 109),(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5247 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z1321 26),Z7792,(R u26 Z1321 26),(R u26 Z1321 26)⟩,(R u113 Z2516 113),Z3595⟩,⟨⟨(R Z590 u16 16),Z6590,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1503,(R u113 Z2725 113),Z3886⟩,⟨⟨Z1003,(R Z6992 u70 70),Z1003,Z1003⟩,Z1756,(R u62 (R u26 Z2953 26) 62),Z4624⟩,⟨⟨Z1126,Z7507,Z1126,Z1126⟩,(R Z2072 u8 8),(R u128 Z3241 128),(R (R Z4851 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5311 u79 79),(R Z162 u8 8),(R Z162 u8 8)⟩,Z1390,(R u113 Z2550 113),Z3684⟩,⟨⟨(R Z747 u16 16),Z6794,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u62 (R u26 Z1526 26) 62),(R Z2781 u126 126),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z1027,Z7099,Z1027,Z1027⟩,(R u107 Z1830 107),(R u43 Z3016 43),(R (R (R Z4744 u8 8) u72 72) u76 76)⟩,⟨⟨Z1155,Z7593,Z1155,Z1155⟩,(R u43 Z2213 43),Z3339,(R (R Z4876 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4971 u76 76) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1240,Z7694,Z1240,Z1240⟩,(R u45 Z2310 45),Z3464⟩,⟨⟨(R Z272 u14 14),(R Z5653 u96 96),(R Z272 u14 14),(R Z272 u14 14)⟩,Z1419,(R u113 Z2617 113),Z3810⟩,⟨⟨(R Z933 u90 90),Z6852,(R Z933 u90 90),(R Z933 u90 90)⟩,Z1586,Z2840,(R Z4096 u76 76)⟩,⟨⟨(R Z1089 u87 87),Z7406,(R Z1089 u87 87),(R Z1089 u87 87)⟩,Z1939,(R u128 Z3091 128),(R (R Z4790 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5055 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z1309 26),(R Z7755 u104 104),(R u26 Z1309 26),(R u26 Z1309 26)⟩,(R u49 Z2491 49),Z3545⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z6006 u104 104),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,(R (R (R Z1465 u76 76) u90 90) u96 96),Z2680,Z3873⟩,⟨⟨Z990,(R Z6949 u70 70),Z990,Z990⟩,(R (R Z1649 u16 16) u64 64),(R u128 Z2881 128),(R Z4420 u87 87)⟩,⟨⟨Z1106,Z7448,Z1106,Z1106⟩,Z2022,(R (R u62 Z3180 62) u64 64),(R (R (R Z4817 u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5264 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1325 26),Z7849,(R u26 Z1325 26),(R u26 Z1325 26)⟩,(R u113 Z2521 113),Z3616⟩,⟨⟨(R u45 Z633 45),(R (R Z6725 u70 70) u104 104),(R u45 Z633 45),(R u45 Z633 45)⟩,Z1509,(R u62 Z2748 62),(R (R (R Z3976 u8 8) u72 72) u76 76)⟩,⟨⟨Z1007,(R Z7005 u70 70),Z1007,Z1007⟩,Z1775,(R u62 (R u26 Z2964 26) 62),Z4664⟩,⟨⟨Z1139,Z7526,Z1139,Z1139⟩,(R u109 (R u107 Z2129 107) 109),(R Z3263 u111 111),(R (R (R Z4859 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5353 u96 96),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,Z1394,(R u113 Z2554 113),Z3715⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6801,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u62 (R u26 Z1537 26) 62),(R Z2786 u126 126),(R (R Z4013 u8 8) u72 72)⟩,⟨⟨Z1031,Z7149,Z1031,Z1031⟩,Z1850,(R u107 Z3033 107),(R (R (R Z4750 u8 8) u72 72) u76 76)⟩,⟨⟨Z1159,Z7601,Z1159,Z1159⟩,(R u43 Z2224 43),Z3372,(R (R Z4886 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5003 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z1255 26),Z7702,(R u26 Z1255 26),(R u26 Z1255 26)⟩,(R u109 Z2324 109),Z3489⟩,⟨⟨(R Z323 u8 8),Z5719,(R Z323 u8 8),(R Z323 u8 8)⟩,(R u26 Z1425 26),Z2650,Z3817⟩,⟨⟨Z957,Z6867,Z957,Z957⟩,Z1590,Z2846,(R Z4212 u79 79)⟩,⟨⟨(R Z1094 u87 87),Z7413,(R Z1094 u87 87),(R Z1094 u87 87)⟩,Z1962,Z3105,(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5223 u79 79) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1313 26),Z7779,(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u113 Z2507 113),Z3555⟩,⟨⟨(R u43 Z531 43),Z6314,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1471,(R u49 Z2694 49),Z3878⟩,⟨⟨Z994,(R Z6961 u70 70),Z994,Z994⟩,(R u49 (R u1 Z1694 1) 49),(R u49 Z2902 49),Z4531⟩,⟨⟨Z1110,(R Z7455 u104 104),Z1110,Z1110⟩,Z2041,Z3211,(R (R (R Z4825 u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5276 u79 79) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1360,(R u49 Z2525 49),Z3632⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z6742 u104 104),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,Z1515,Z2757,(R (R Z3989 u8 8) u72 72)⟩,⟨⟨Z1017,(R Z7029 u70 70),Z1017,Z1017⟩,Z1782,(R (R Z2994 u90 90) u126 126),(R (R (R Z4735 u8 8) u72 72) u76 76)⟩,⟨⟨(R Z1146 u70 70),Z7535,(R Z1146 u70 70),(R Z1146 u70 70)⟩,Z2155,(R u128 (R (R Z3312 u96 96) u126 126) 128),(R (R (R Z4864 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨Z194,(R Z5423 u87 87),Z194,Z194⟩,Z1399,(R u113 Z2558 113),Z3756⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6819,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1573,Z2797,(R (R Z4033 u8 8) u72 72)⟩,⟨⟨Z1036,Z7200,Z1036,Z1036⟩,Z1861,(R u107 Z3042 107),(R (R (R Z4772 u8 8) u72 72) u79 79)⟩,⟨⟨Z1164,Z7616,Z1164,Z1164⟩,(R u107 Z2234 107),Z3384,(R (R Z4898 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5013 u76 76) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1292,(R Z7735 u104 104),Z1292,Z1292⟩,(R (R (R u109 Z2328 109) u110 110) u111 111),Z3501⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z5758 u96 96),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,(R u26 Z1429 26),Z2667,Z3859⟩,⟨⟨Z970,(R Z6872 u104 104),Z970,Z970⟩,(R (R (R Z1619 u79 79) u87 87) u96 96),Z2853,(R Z4242 u79 79)⟩,⟨⟨Z1098,Z7430,Z1098,Z1098⟩,(R (R (R Z1991 u70 70) u104 104) u110 110),(R u109 Z3143 109),(R (R (R Z4803 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5227 u79 79) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z1317 26),(R Z7785 u104 104),(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u113 Z2511 113),Z3572⟩,⟨⟨(R Z586 u16 16),Z6498,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1494,(R u113 Z2714 113),Z3882⟩,⟨⟨Z998,(R Z6969 u70 70),Z998,Z998⟩,(R u113 (R u65 Z1723 65) 113),(R u113 Z2934 113),Z4550⟩,⟨⟨Z1114,Z7459,Z1114,Z1114⟩,(R (R Z2047 u104 104) u111 111),(R Z3236 u64 64),(R (R Z4841 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5291 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1383,(R u49 Z2529 49),Z3656⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z6787 u104 104),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,Z1519,Z2772,(R (R (R Z3996 u8 8) u72 72) u87 87)⟩,⟨⟨Z1022,Z7077,Z1022,Z1022⟩,(R u107 Z1818 107),(R (R Z2998 u90 90) u126 126),(R (R (R Z4740 u8 8) u72 72) u76 76)⟩,⟨⟨Z1151,Z7569,Z1151,Z1151⟩,Z2201,Z3324,(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5529 u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1410,(R u49 Z2579 49),Z3769⟩,⟨⟨Z883,(R Z6833 u104 104),Z883,Z883⟩,Z1577,Z2819,(R (R Z4039 u8 8) u72 72)⟩,⟨⟨Z1042,Z7246,Z1042,Z1042⟩,(R (R Z1888 u104 104) u108 108),Z3067,(R (R (R Z4776 u8 8) u72 72) u79 79)⟩,⟨⟨Z1201,Z7647,Z1201,Z1201⟩,(R u43 Z2245 43),Z3433,(R (R Z4926 u76 76) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4940 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1216,Z7663,Z1216,Z1216⟩,(R u45 Z2300 45),Z3460⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z5558 u87 87),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,(R u26 Z1416 26),(R u113 Z2613 113),Z3795⟩,⟨⟨(R Z930 u90 90),Z6845,(R Z930 u90 90),(R Z930 u90 90)⟩,Z1582,(R Z2837 u87 87),(R (R Z4054 u76 76) u79 79)⟩,⟨⟨Z1068,(R Z7279 u104 104),Z1068,Z1068⟩,(R u109 Z1925 109),(R Z3078 u64 64),(R (R (R Z4783 u8 8) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5026 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1304 u90 90),(R Z7742 u104 104),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u45 (R u43 Z2394 43) 45),Z3521⟩,⟨⟨(R u26 Z475 26),Z5804,(R u26 Z475 26),(R u26 Z475 26)⟩,Z1448,Z2677,Z3864⟩,⟨⟨Z986,(R Z6936 u70 70),Z986,Z986⟩,Z1636,(R u128 Z2871 128),(R Z4378 u87 87)⟩,⟨⟨Z1103,Z7442,Z1103,Z1103⟩,Z2017,(R Z3153 u126 126),(R (R (R Z4814 u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨Z88,(R (R Z5248 u79 79) u96 96),Z88,Z88⟩,⟨(R u26 Z1322 26),Z7830,(R u26 Z1322 26),(R u26 Z1322 26)⟩,(R u113 Z2517 113),Z3613⟩,⟨⟨(R Z591 u16 16),(R Z6716 u70 70),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1505,(R u113 Z2726 113),(R (R Z3895 u8 8) u72 72)⟩,⟨⟨Z1004,(R Z6993 u70 70),Z1004,Z1004⟩,Z1768,(R u62 Z2958 62),Z4637⟩,⟨⟨Z1128,Z7522,Z1128,Z1128⟩,(R (R Z2075 u8 8) u48 48),(R u128 Z3244 128),(R (R Z4855 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5328 u87 87),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1391,(R u113 Z2551 113),Z3690⟩,⟨⟨(R Z748 u16 16),Z6796,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u26 Z1530 26),(R Z2782 u126 126),(R (R (R Z4010 u8 8) u72 72) u96 96)⟩,⟨⟨Z1028,Z7110,Z1028,Z1028⟩,Z1833,(R u43 Z3018 43),(R (R (R Z4745 u8 8) u72 72) u76 76)⟩,⟨⟨Z1156,Z7597,Z1156,Z1156⟩,(R u43 Z2214 43),Z3351,(R (R Z4879 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4976 u76 76) u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1248 u72 72) u87 87) u96 96),Z7695,(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96)⟩,(R u45 Z2311 45),Z3465⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z5669 u96 96),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,Z1420,Z2628,Z3811⟩,⟨⟨(R Z934 u90 90),Z6853,(R Z934 u90 90),(R Z934 u90 90)⟩,Z1587,Z2841,(R Z4110 u76 76)⟩,⟨⟨(R Z1090 u87 87),Z7407,(R Z1090 u87 87),(R Z1090 u87 87)⟩,Z1943,Z3093,(R (R Z4791 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5194 u79 79) u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z1310 26),Z7772,(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R u49 Z2495 49),Z3546⟩,⟨⟨Z512,(R Z6066 u70 70),Z512,Z512⟩,Z1466,Z2681,Z3874⟩,⟨⟨Z991,(R Z6950 u70 70),Z991,Z991⟩,(R (R Z1650 u16 16) u64 64),(R u128 Z2884 128),(R Z4514 u96 96)⟩,⟨⟨Z1107,Z7449,Z1107,Z1107⟩,Z2034,(R (R u62 Z3181 62) u64 64),(R (R (R Z4820 u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5271 u79 79) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u26 Z1326 26),Z2522,Z3618⟩,⟨⟨(R u45 Z634 45),(R Z6729 u70 70),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1510,(R u62 Z2749 62),(R (R (R Z3982 u8 8) u72 72) u79 79)⟩,⟨⟨Z1008,(R Z7006 u70 70),Z1008,Z1008⟩,Z1779,(R u62 (R u26 Z2965 26) 62),Z4672⟩,⟨⟨(R Z1142 u70 70),Z7527,(R Z1142 u70 70),(R Z1142 u70 70)⟩,(R u109 (R u107 Z2139 107) 109),(R u128 (R u112 Z3296 112) 128),(R (R (R Z4860 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5360,(R Z190 u72 72),(R Z190 u72 72)⟩,Z1395,(R u113 Z2555 113),Z3719⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6809,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u78 Z1553 78),Z2787,(R (R Z4015 u8 8) u72 72)⟩,⟨⟨Z1032,Z7191,Z1032,Z1032⟩,Z1853,(R u107 Z3035 107),(R (R (R Z4768 u8 8) u72 72) u79 79)⟩,⟨⟨Z1160,Z7602,Z1160,Z1160⟩,(R u43 Z2225 43),Z3373,(R (R Z4890 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5008 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 Z1258 26),Z7703,(R u26 Z1258 26),(R u26 Z1258 26)⟩,(R u109 Z2325 109),Z3496⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z5722,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,(R u26 Z1426 26),Z2651,Z3825⟩,⟨⟨Z958,(R Z6869 u104 104),Z958,Z958⟩,Z1591,Z2847,(R (R Z4216 u79 79) u96 96)⟩,⟨⟨Z1095,Z7414,Z1095,Z1095⟩,Z1964,(R u62 (R u45 Z3108 45) 62),(R (R Z4798 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5224 u79 79) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1314 26),(R Z7782 u104 104),(R u26 Z1314 26),(R u26 Z1314 26)⟩,(R u113 Z2508 113),Z3557⟩,⟨⟨(R u107 Z554 107),Z6366,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1477,(R u113 Z2708 113),Z3879⟩,⟨⟨Z995,(R Z6962 u70 70),Z995,Z995⟩,(R u49 (R u1 Z1697 1) 49),(R u113 Z2921 113),Z4541⟩,⟨⟨Z1111,Z7456,Z1111,Z1111⟩,(R (R Z2043 u104 104) u111 111),(R Z3232 u64 64),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5282 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1362,(R u49 Z2526 49),Z3633⟩,⟨⟨(R u109 Z663 109),(R Z6758 u104 104),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1516,Z2763,(R (R Z3991 u8 8) u72 72)⟩,⟨⟨Z1018,(R Z7034 u70 70),Z1018,Z1018⟩,Z1784,(R (R Z2995 u90 90) u126 126),(R (R (R Z4736 u8 8) u72 72) u76 76)⟩,⟨⟨(R Z1147 u70 70),Z7536,(R Z1147 u70 70),(R Z1147 u70 70)⟩,Z2175,Z3318,(R (R (R Z4865 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5485,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1401,Z2574,Z3763⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6820,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1574,Z2807,(R (R Z4035 u8 8) u72 72)⟩,⟨⟨Z1039,Z7218,Z1039,Z1039⟩,Z1879,(R u107 Z3044 107),(R (R (R Z4773 u8 8) u72 72) u79 79)⟩,⟨⟨Z1165,(R Z7621 u104 104),Z1165,Z1165⟩,(R u107 Z2238 107),Z3388,(R (R Z4900 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5015 u76 76) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1293,Z7737,Z1293,Z1293⟩,(R u45 Z2334 45),Z3503⟩,⟨⟨(R u1 Z414 1),(R Z5776 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1430,Z2673,Z3860⟩,⟨⟨Z982,Z6879,Z982,Z982⟩,(R (R (R Z1622 u79 79) u87 87) u96 96),Z2856,(R Z4250 u79 79)⟩,⟨⟨Z1099,Z7434,Z1099,Z1099⟩,(R (R (R Z1993 u70 70) u104 104) u110 110),(R u109 Z3145 109),(R (R Z4805 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5231 u79 79) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1318 26),Z7787,(R u26 Z1318 26),(R u26 Z1318 26)⟩,(R u113 Z2512 113),Z3575⟩,⟨⟨(R Z587 u16 16),Z6534,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1496,(R u113 Z2718 113),Z3883⟩,⟨⟨Z999,(R Z6973 u70 70),Z999,Z999⟩,Z1731,(R u113 Z2937 113),(R Z4564 u96 96)⟩,⟨⟨Z1115,(R Z7475 u104 104),Z1115,Z1115⟩,Z2052,Z3237,(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5299 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1387,(R u49 Z2531 49),Z3671⟩,⟨⟨(R u78 Z703 78),Z6788,(R u78 Z703 78),(R u78 Z703 78)⟩,(R u26 Z1520 26),Z2773,(R (R Z4003 u8 8) u72 72)⟩,⟨⟨Z1024,Z7078,Z1024,Z1024⟩,(R u107 Z1819 107),Z2999,(R (R (R (R Z4741 u8 8) u72 72) u76 76) u96 96)⟩,⟨⟨Z1152,Z7574,Z1152,Z1152⟩,(R (R Z2202 u108 108) u110 110),Z3325,(R (R Z4872 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5532 u87 87) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1411,(R u49 Z2588 49),Z3773⟩,⟨⟨Z906,Z6840,Z906,Z906⟩,Z1578,Z2827,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨Z1063,Z7248,Z1063,Z1063⟩,(R (R Z1889 u104 104) u108 108),(R Z3073 u64 64),(R (R (R Z4777 u8 8) u72 72) u79 79)⟩,⟨⟨Z1203,Z7648,Z1203,Z1203⟩,(R u43 Z2246 43),Z3434,(R (R (R Z4927 u76 76) u79 79) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4942 u76 76) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1223,Z7688,Z1223,Z1223⟩,(R u45 Z2301 45),Z3462⟩,⟨⟨(R Z270 u8 8),(R Z5563 u87 87),(R Z270 u8 8),(R Z270 u8 8)⟩,(R u26 Z1417 26),(R u113 Z2614 113),Z3799⟩,⟨⟨(R Z931 u90 90),(R Z6850 u104 104),(R Z931 u90 90),(R Z931 u90 90)⟩,Z1583,(R Z2838 u87 87),(R Z4078 u76 76)⟩,⟨⟨Z1076,Z7402,Z1076,Z1076⟩,(R u109 Z1930 109),(R u128 Z3079 128),(R (R (R Z4785 u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨Z35,(R Z5033 u76 76),Z35,Z35⟩,⟨(R Z1305 u90 90),Z7743,(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u45 (R u43 Z2395 43) 45),Z3524⟩,⟨⟨(R u78 Z492 78),Z5820,(R u78 Z492 78),(R u78 Z492 78)⟩,(R (R (R Z1462 u76 76) u90 90) u96 96),Z2678,Z3866⟩,⟨⟨(R Z988 u87 87),(R Z6937 u70 70),(R Z988 u87 87),(R Z988 u87 87)⟩,(R Z1647 u64 64),(R u128 Z2875 128),(R (R Z4382 u87 87) u96 96)⟩,⟨⟨Z1104,Z7444,Z1104,Z1104⟩,Z2020,(R u62 Z3176 62),(R (R (R Z4815 u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5257 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u26 Z1323 26),(R Z7838 u104 104),(R u26 Z1323 26),(R u26 Z1323 26)⟩,(R u113 Z2518 113),Z3614⟩,⟨⟨Z618,(R Z6721 u70 70),Z618,Z618⟩,Z1506,Z2731,(R (R (R Z3974 u8 8) u72 72) u76 76)⟩,⟨⟨Z1005,(R Z6997 u70 70),Z1005,Z1005⟩,Z1772,(R u62 (R u26 Z2959 26) 62),Z4639⟩,⟨⟨Z1132,Z7523,Z1132,Z1132⟩,(R u45 (R u43 Z2103 43) 45),(R u128 Z3246 128),(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,(R Z5332 u87 87),Z177,Z177⟩,Z1392,(R u113 Z2552 113),Z3708⟩,⟨⟨(R Z749 u16 16),Z6797,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u62 (R u26 Z1532 26) 62),(R Z2784 u126 126),(R (R (R Z4011 u8 8) u72 72) u96 96)⟩,⟨⟨Z1029,Z7137,Z1029,Z1029⟩,Z1837,(R u107 Z3028 107),(R (R (R Z4747 u8 8) u72 72) u76 76)⟩,⟨⟨Z1157,Z7598,Z1157,Z1157⟩,(R u43 Z2222 43),Z3352,(R (R Z4880 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4978 u76 76) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(R Z7699 u104 104),(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,(R u109 Z2322 109),Z3467⟩,⟨⟨Z300,(R Z5713 u96 96),Z300,Z300⟩,Z1423,Z2645,Z3813⟩,⟨⟨Z936,(R Z6857 u104 104),Z936,Z936⟩,Z1588,Z2843,(R (R Z4200 u79 79) u87 87)⟩,⟨⟨(R Z1091 u87 87),Z7408,(R Z1091 u87 87),(R Z1091 u87 87)⟩,Z1956,(R u128 Z3096 128),(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5196 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1311 26),Z7773,(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R u49 Z2505 49),Z3547⟩,⟨⟨(R u43 Z519 43),Z6134,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1467,(R u49 Z2682 49),Z3875⟩,⟨⟨Z992,(R Z6957 u70 70),Z992,Z992⟩,(R (R Z1651 u16 16) u64 64),(R Z2889 u104 104),Z4528⟩,⟨⟨Z1108,Z7450,Z1108,Z1108⟩,Z2035,(R (R u62 Z3182 62) u64 64),(R (R (R Z4822 u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5273 u79 79) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u26 Z1327 26),(R u49 Z2523 49),Z3619⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z6733,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,Z1513,Z2750,(R (R (R Z3983 u8 8) u72 72) u79 79)⟩,⟨⟨Z1009,(R Z7012 u70 70),Z1009,Z1009⟩,Z1780,Z2975,Z4720⟩,⟨⟨Z1143,Z7528,Z1143,Z1143⟩,(R u109 (R u107 Z2140 107) 109),(R u128 (R u112 Z3298 112) 128),(R (R (R Z4861 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z5362,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,Z1397,(R u113 Z2556 113),Z3722⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6812 u104 104),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R (R (R Z1567 u90 90) u96 96) u126 126),Z2795,(R (R Z4019 u8 8) u72 72)⟩,⟨⟨Z1033,Z7192,Z1033,Z1033⟩,Z1856,(R u107 Z3037 107),(R (R (R Z4769 u8 8) u72 72) u79 79)⟩,⟨⟨Z1161,Z7603,Z1161,Z1161⟩,(R u107 Z2232 107),Z3375,(R (R Z4891 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5009 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1261 26),Z7708,(R u26 Z1261 26),(R u26 Z1261 26)⟩,(R u109 Z2326 109),Z3498⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z5739,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,(R u26 Z1427 26),Z2653,Z3830⟩,⟨⟨Z959,(R Z6870 u104 104),Z959,Z959⟩,Z1592,Z2850,(R Z4228 u79 79)⟩,⟨⟨Z1096,Z7419,Z1096,Z1096⟩,Z1975,(R u62 (R u45 Z3115 45) 62),(R (R (R Z4799 u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5225 u79 79) u87 87) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1315 26),(R Z7783 u104 104),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u113 Z2509 113),Z3559⟩,⟨⟨(R u107 Z558 107),Z6414,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1489,(R u113 Z2712 113),Z3880⟩,⟨⟨Z996,(R Z6963 u70 70),Z996,Z996⟩,(R u113 (R u65 Z1714 65) 113),(R u113 Z2924 113),Z4542⟩,⟨⟨Z1112,Z7457,Z1112,Z1112⟩,(R (R Z2044 u104 104) u111 111),(R Z3234 u64 64),(R (R (R Z4839 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5284 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1365,(R u49 Z2527 49),Z3635⟩,⟨⟨(R u109 Z664 109),Z6783,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1517,Z2764,(R (R Z3992 u8 8) u72 72)⟩,⟨⟨Z1019,Z7068,Z1019,Z1019⟩,(R u43 Z1789 43),(R Z2996 u90 90),(R (R (R (R Z4737 u8 8) u72 72) u76 76) u87 87)⟩,⟨⟨Z1149,Z7550,Z1149,Z1149⟩,Z2176,Z3320,(R (R (R Z4867 u8 8) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5521 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1403,Z2575,Z3765⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6823 u104 104),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1575,Z2810,(R (R Z4037 u8 8) u72 72)⟩,⟨⟨Z1040,Z7238,Z1040,Z1040⟩,(R (R Z1884 u104 104) u108 108),(R u107 Z3045 107),(R (R (R (R Z4774 u8 8) u72 72) u79 79) u96 96)⟩,⟨⟨Z1166,Z7628,Z1166,Z1166⟩,(R u107 Z2239 107),Z3390,(R (R Z4902 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5018 u76 76) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1299,Z7738,Z1299,Z1299⟩,(R u62 (R u45 Z2335 45) 62),Z3505⟩,⟨⟨(R u65 Z440 65),(R Z5778 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1431,Z2674,Z3861⟩,⟨⟨(R Z983 u87 87),(R Z6932 u70 70),(R Z983 u87 87),(R Z983 u87 87)⟩,(R (R (R Z1623 u79 79) u87 87) u96 96),Z2859,(R Z4252 u79 79)⟩,⟨⟨Z1100,Z7435,Z1100,Z1100⟩,(R (R Z1994 u70 70) u110 110),(R u109 Z3147 109),(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5232 u79 79) u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u26 Z1319 26),Z7788,(R u26 Z1319 26),(R u26 Z1319 26)⟩,(R u113 Z2513 113),Z3578⟩,⟨⟨(R Z588 u16 16),(R Z6578 u104 104),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1497,(R u113 Z2719 113),Z3884⟩,⟨⟨Z1001,(R Z6978 u70 70),Z1001,Z1001⟩,Z1754,Z2942,(R Z4586 u96 96)⟩,⟨⟨Z1122,Z7480,Z1122,Z1122⟩,Z2055,(R u128 Z3238 128),(R (R Z4846 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R Z5300 u79 79),Z141,Z141⟩,Z1388,(R u49 Z2532 49),Z3680⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z6789,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,Z1521,Z2776,(R (R Z4004 u8 8) u72 72)⟩,⟨⟨Z1025,Z7079,Z1025,Z1025⟩,(R u107 Z1827 107),(R u43 Z3005 43),(R (R (R Z4742 u8 8) u72 72) u76 76)⟩,⟨⟨Z1153,Z7584,Z1153,Z1153⟩,(R (R Z2203 u108 108) u110 110),Z3326,(R (R Z4873 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5533 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1412,(R u113 Z2602 113),Z3774⟩,⟨⟨Z921,(R Z6842 u104 104),Z921,Z921⟩,Z1579,Z2830,(R (R Z4046 u8 8) u72 72)⟩,⟨⟨Z1064,Z7253,Z1064,Z1064⟩,(R u45 Z1892 45),(R Z3074 u64 64),(R (R (R Z4778 u8 8) u72 72) u79 79)⟩,⟨⟨Z1205,Z7652,Z1205,Z1205⟩,(R u43 Z2250 43),Z3436,(R (R Z4928 u76 76) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16733 ok16733)
