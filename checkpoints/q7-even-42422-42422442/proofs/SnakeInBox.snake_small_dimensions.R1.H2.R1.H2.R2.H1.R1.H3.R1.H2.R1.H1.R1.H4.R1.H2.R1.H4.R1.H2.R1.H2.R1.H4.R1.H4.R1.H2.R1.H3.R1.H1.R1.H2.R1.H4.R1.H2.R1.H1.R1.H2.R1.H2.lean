import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s31299 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211631) (lf 1153055658179723332) (lf 57349)) (node (lf 34637904994319) (lf 927833887449923624) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027432133) (lf 116007604027400) (lf 14027432133) (lf 14027432133)) (node (lf 132507057873101) (lf 792711603769704462) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1138699) (lf 1080971125838446656) (lf 1138699) (lf 1138699)) (node (lf 65424767508519) (lf 1008911876090232878) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771141) (lf 950367284923760682) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315699) (lf 8707628904894762926116) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573028832560988180) (lf 1116976278525034520) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 137451705688242) (lf 8265006138411358617658) (lf 137451705688242) (lf 137451705688242)) (node (lf 6510321741) (lf 1062972120357503038) (lf 6510321741) (lf 6510321741)) (node (lf 141303956250817) (lf 9002803834970951778346) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 26940786663433) (lf 756691607138664478) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172896167502018) (lf 7600977402648716738632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 1153014972222357512) (lf 7449927719) (lf 7449927719)) (node (lf 3424567) (lf 8781695110963702595632) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (node (lf 3288719401) (lf 102265856147496) (lf 3288719401) (lf 3288719401)) (node (lf 8191291231262545068174) (lf 1004403881503293454) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080995317913796814) (lf 1098956382189092878) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 43433863667727) (lf 13691805772) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653869361651925142) (lf 1008922871206674478) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777863) (lf 122607358148656) (lf 1777863) (lf 1777863)) (node (lf 16712114389) (lf 882795691481989156) (lf 16712114389) (lf 16712114389))) (node (node (lf 10551960982613777399822) (lf 8264979098121896673304) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638576148511) (lf 8855364999165921312826) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401457315920) (lf 1071986467847127148) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3318163) (lf 140748897353770) (lf 3318163) (lf 3318163))) (node (node (lf 101716168335525) (lf 7822239229252087496734) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259987013) (lf 136352864600136) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 882780298319200264) (lf 62129453998121) (lf 62129453998121)) (node (lf 3547567) (lf 882806686598266936) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 1080971123154092056) (lf 2617368583) (lf 2617368583)) (node (lf 16107700401) (lf 112161460944936) (lf 16107700401) (lf 16107700401)) (node (lf 5436448841) (lf 17181597716) (lf 5436448841) (lf 5436448841)) (node (lf 62129454063665) (lf 93462515236884) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 149538950479886) (lf 1117024662070427760) (lf 149538950479886) (lf 149538950479886)) (node (lf 11511308769138242404392) (lf 7822257256844736544822) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 5973385241) (lf 140751649767472) (lf 5973385241) (lf 5973385241)) (node (lf 66528306077753) (lf 6494019617145101828134) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 352291) (lf 109961363914776) (lf 352291) (lf 352291)) (node (lf 35738222010417) (lf 7600959383852160712768) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892547) (lf 8781289765007005958152) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 9003074050948594499626) (lf 3178773) (lf 3178773))) (node (node (lf 128104984289417) (lf 9150449838557864919070) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035269) (lf 9150539936938691559502) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 8707800026287440527368) (lf 128108474212521) (lf 128108474212521)) (node (lf 3457359) (lf 1098982770468175932) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4899151881) (lf 864791188510081078) (lf 4899151881) (lf 4899151881)) (node (lf 133602945163411) (lf 927841584031383598) (lf 133602945163411) (lf 133602945163411)) (node (lf 132506252353741) (lf 950356289538883622) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347153) (lf 140750642249748) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2080563219) (lf 7822131139562495524888) (lf 2080563219) (lf 2080563219)) (node (lf 16711622825) (lf 927841587118587958) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 122609505796156) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302006923448) (lf 1098969576328626214) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 88859811120682653817520134) (lf 123155503644696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 927847084676726848) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 6494001586253917896712) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 1071953475719888944) (lf 3522847) (lf 3522847))) (node (node (lf 4093992997) (lf 113260301500446) (lf 4093992997) (lf 4093992997)) (node (lf 15772278987) (lf 14228095060) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 8707601871202370748430) (lf 16846266603) (lf 16846266603)) (node (lf 3473761) (lf 1099008059235991612) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 8781713142954398154832) (lf 1138821)) (node (lf 25841409253391) (lf 1116985074618056744) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 950373879711924232) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152652) (lf 8707655914397899292686) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1663115) (lf 12886237248) (lf 1663115) (lf 1663115)) (node (lf 93696104730989123407757334) (lf 12885426222) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134154714497220) (lf 1044957720505810986) (lf 134154714497220) (lf 134154714497220)) (node (lf 66528306159701) (lf 792723698397610020) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12416393353) (lf 7084369463003828371480) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311931) (lf 7600959380553625829434) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369933) (lf 950373883738456132) (lf 8389369933) (lf 8389369933)) (node (lf 141303889133760) (lf 1153019372550635562) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 57727112241161) (lf 864777994169073694) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172895966150788) (lf 8855365006862502707272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 7231916385199915925512) (lf 15638257831) (lf 15638257831)) (node (lf 3277113) (lf 9003074054247129382960) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 4362477609) (lf 8265006128515753967656) (lf 4362477609) (lf 4362477609)) (node (lf 1712209) (lf 1044957718626762766) (lf 1712209) (lf 1712209)) (node (lf 131957436235982) (lf 8707800029585975410702) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 86871016292486) (lf 1080980471888609364) (lf 86871016292486) (lf 86871016292486)) (node (lf 1515577) (lf 14227767342) (lf 1515577) (lf 1515577)) (node (lf 2023635) (lf 936845485086998576) (lf 2023635) (lf 2023635)) (node (lf 8121147507) (lf 1071946878650122276) (lf 8121147507) (lf 8121147507))) (node (node (lf 105014031999119) (lf 7379562404179991855128) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691405471) (lf 9150539925943575281722) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214564909264) (lf 140753327775852) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3514795) (lf 9002866885365735079978) (lf 3514795) (lf 3514795))) (node (node (lf 97318121824393) (lf 100066161770526) (lf 97318121824393) (lf 97318121824393)) (node (lf 57730333745221) (lf 113263388508236) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807456308923179341512744) (lf 1071931485487333384) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293509) (lf 1098979471933276216) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355786375) (lf 13087473688) (lf 13355786375) (lf 13355786375)) (node (lf 11289668611578869858322) (lf 8855392010868080934952) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 62128917192777) (lf 1004399484933111844) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 96761050169364) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3422724115) (lf 16644333688) (lf 3422724115) (lf 3422724115)) (node (lf 12416639145) (lf 7379562420672666271798) (lf 12416639145) (lf 12416639145)) (node (lf 8120901705) (lf 140751649783858) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543862660726840) (lf 792724797909237798) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1400995) (lf 918817895189413912) (lf 1400995) (lf 1400995)) (node (lf 1441187619047669808) (lf 900825486912454720) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990851) (lf 140746615324680) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 801737494722134064) (lf 3326229) (lf 3326229))) (node (node (lf 8560118009301034123400) (lf 8265042151815214858270) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119311039013001) (lf 1008919574550937678) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835670185) (lf 8707908112678497615880) (lf 136904835670185) (lf 136904835670185)) (node (lf 3391829) (lf 1062957271447273532) (lf 3391829) (lf 3391829)))) (node (node (node (lf 92919001325703) (lf 12215148598) (lf 92919001325703) (lf 92919001325703)) (node (lf 16443138213) (lf 918836583665713198) (lf 16443138213) (lf 16443138213)) (node (lf 1080987069898670284) (lf 1062965521677123622) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 141303419314353) (lf 6272640672762163413028) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12282175639) (lf 86871619387416) (lf 12282175639) (lf 12282175639)) (node (lf 9150449853405433495704) (lf 116560447045686) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 680011) (lf 129757338239036) (lf 680011) (lf 680011)) (node (lf 8389615723) (lf 8707908129171172032550) (lf 8389615723) (lf 8389615723))) (node (node (lf 127005875298439) (lf 1116976278794076184) (lf 127005875298439) (lf 127005875298439)) (node (lf 1613893) (lf 954868682440998976) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 7674593206973476683784) (lf 15638241445) (lf 15638241445)) (node (lf 3309861) (lf 9002866888664269963312) (lf 3309861) (lf 3309861))) (node (node (lf 7315267621) (lf 954849990743326750) (lf 7315267621) (lf 7315267621)) (node (lf 59928551710789) (lf 1117015861212676192) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 7010510423617259749390) (lf 16040943819) (lf 16040943819)) (node (lf 3162467) (lf 7674728344649111994430) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138823) (lf 3178869) (lf 8781713156148537688168) (lf 1138823)) (node (lf 61026049810447) (lf 7822239234749645635624) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929432590) (lf 140751649439752) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 7674674275065304383502) (lf 1957999) (lf 1957999))) (node (node (lf 1679493) (lf 1117002669690388552) (lf 1679493) (lf 1679493)) (node (lf 135802505339063) (lf 1008918473160097838) (lf 135802505339063) (lf 135802505339063)) (node (lf 680007) (lf 1071979318270083114) (lf 680007) (lf 680007)) (node (lf 13724918087124272316500) (lf 8707655926492527198244) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 2080595987) (lf 8855256894083166552088) (lf 2080595987) (lf 2080595987)) (node (lf 1564735) (lf 900822188377571386) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 1062965524495695952) (lf 1843423) (lf 1843423)) (node (lf 1157561459784024256) (lf 1153022671085568042) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 31338833158153) (lf 1008893184392413214) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893181639) (lf 954873080487510088) (lf 13893181639) (lf 13893181639)) (node (lf 16577781927) (lf 1153018270757289992) (lf 16577781927) (lf 16577781927)) (node (lf 3244349) (lf 1153055656837546032) (lf 3244349) (lf 3244349)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 7583834161) (lf 105564391079976) (lf 7583834161) (lf 7583834161)) (node (lf 53331750412361) (lf 140752454795278) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946257) (lf 8781713106670514438158) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 113260302033030) (lf 116561319788628) (lf 113260302033030) (lf 113260302033030)) (node (lf 31339772715033) (lf 15033172014) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826967) (lf 1044951123838697520) (lf 1826967) (lf 1826967)) (node (lf 16712130791) (lf 8560172045895129923620) (lf 16712130791) (lf 16712130791))) (node (node (lf 1843359) (lf 8265006119719660945432) (lf 1843359) (lf 1843359)) (node (lf 864796144299327646) (lf 1008908579434659898) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 106994141370981130044981282) (lf 140753864745076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 8707746001783609655338) (lf 3293449) (lf 3293449))) (node (node (lf 101716705222821) (lf 9150422816960100646942) (lf 101716705222821) (lf 101716705222821)) (node (lf 99135164195684672269221896) (lf 1008918475039309900) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905372803303) (lf 7674701293364533772296) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457353) (lf 8707908139066776682552) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208417415) (lf 900812295390167080) (lf 11208417415) (lf 11208417415)) (node (lf 12550856883) (lf 123156577386536) (lf 12550856883) (lf 12550856883)) (node (lf 114912858317001) (lf 950373881590972452) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419363561) (lf 101159096746004) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1243006692703223812) (lf 1015875) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 136902151184567) (lf 8855301946572114755638) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564368585) (lf 1062965522885083192) (lf 14564368585) (lf 14564368585)) (node (lf 141303956283625) (lf 828753594928267302) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11342749829) (lf 113259898847256) (lf 11342749829) (lf 11342749829)) (node (lf 12953575601) (lf 8855355995265201438784) (lf 12953575601) (lf 12953575601)) (node (lf 7315726437) (lf 6789140484234552836104) (lf 7315726437) (lf 7315726437)) (node (lf 3473689) (lf 8560118009296671146032) (lf 3473689) (lf 3473689))) (node (node (lf 102266058326154) (lf 109961766567966) (lf 102266058326154) (lf 102266058326154)) (node (lf 8560226109437932765320) (lf 136353267253326) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150634525732254580904) (lf 1153055654153191432) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424599) (lf 1062963868517138492) (lf 3424599) (lf 3424599)))) (node (node (node (lf 110511187370117) (lf 12483584058) (lf 110511187370117) (lf 110511187370117)) (node (lf 16376070322) (lf 1080966172666970158) (lf 16376070322) (lf 16376070322)) (node (lf 1745107) (lf 1004399485335765034) (lf 1745107) (lf 1745107)) (node (lf 9445818464107210014896) (lf 8560036937906308562980) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12282224791) (lf 8264898033328603856920) (lf 12282224791) (lf 12282224791)) (node (lf 33539064487979) (lf 131953610063926) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007643) (lf 134155384815676) (lf 1007643) (lf 1007643)) (node (lf 138004951548090) (lf 6789194546121779052586) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 8486322021408760414342) (lf 6715371534432717832222) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115943859833552900) (lf 1008911877969543232) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 6494019600652427411464) (lf 16443547845) (lf 16443547845)) (node (lf 3260711) (lf 8707746005082144538672) (lf 3260711) (lf 3260711))) (node (node (lf 1351139265060618276) (lf 123155906297886) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 12249124497688531386436) (lf 136355548954736) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941613) (lf 765690006005432334) (lf 1941613) (lf 1941613)) (node (lf 3178857) (lf 1153051259730493502) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204363) (lf 3309941) (lf 1153052362329145452) (lf 1204363)) (node (lf 61027123585039) (lf 100066832859176) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405666967695) (lf 950352989393338382) (lf 131405666967695) (lf 131405666967695)) (node (lf 110620845065368920025317422) (lf 936826793187835918) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2080497671) (lf 1008918479804039244) (lf 2080497671) (lf 2080497671)) (node (lf 105015642742935) (lf 1008919572671741998) (lf 105015642742935) (lf 105015642742935)) (node (lf 974871) (lf 950357389721616432) (lf 974871) (lf 974871)) (node (lf 16712114419) (lf 8560118002699601379364) (lf 16712114419) (lf 16712114419))) (node (node (lf 34636696870935) (lf 7084387477402337886232) (lf 34636696870935) (lf 34636696870935)) (node (lf 35738356211759) (lf 918836586887086138) (lf 35738356211759) (lf 35738356211759)) (node (lf 12986944728738600517712) (lf 140752455336016) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3219847) (lf 1044928579018129450) (lf 3219847) (lf 3219847))) (node (node (lf 57728186064937) (lf 10603577374) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893165191) (lf 123158724870216) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642343) (lf 7674674271766769500168) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440961) (lf 140749434224690) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 7583834161) (lf 9150485872852442087464) (lf 7583834161) (lf 7583834161)) (node (lf 6510223439) (lf 14965768212) (lf 6510223439) (lf 6510223439)) (node (lf 62129856716849) (lf 90163980304404) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436219407) (lf 1117015865977405536) (lf 5436219407) (lf 5436219407)) (node (lf 66524816023593) (lf 136347764326446) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798002143725928598) (lf 1071972721602969648) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1117028513516142774) (lf 8707908128071660404772) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1843393) (lf 105563317338136) (lf 1843393) (lf 1843393)) (node (lf 1581121) (lf 131953878499386) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 6789041405042750504968) (lf 1876163) (lf 1876163)) (node (lf 3408145) (lf 1153035865225297962) (lf 3408145) (lf 3408145))) (node (node (lf 128105521160357) (lf 7600923336363444011038) (lf 128105521160357) (lf 128105521160357)) (node (lf 110514274869385) (lf 1117004866096398412) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608430249) (lf 8707745983091911983112) (lf 128108608430249) (lf 128108608430249)) (node (lf 3490125) (lf 1153055657374416952) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4899020807) (lf 107215269134382) (lf 4899020807) (lf 4899020807)) (node (lf 16308986035) (lf 136350717116456) (lf 16308986035) (lf 16308986035)) (node (lf 132505178595529) (lf 1071979317867429924) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507191877809) (lf 127550328635412) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1243039678253408260) (lf 6862900447727854010392) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12953526441) (lf 7822320307239519846454) (lf 12953526441) (lf 12953526441)) (node (lf 16711950553) (lf 116011630624828) (lf 16711950553) (lf 16711950553)) (node (lf 136904835801273) (lf 936839987327369254) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 30239724216359) (lf 954846692208443416) (lf 30239724216359) (lf 30239724216359)) (node (lf 17248559289) (lf 7822347334334842257472) (lf 17248559289) (lf 17248559289)) (node (lf 7315693637) (lf 8560027915313891016712) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 882802288551755824) (lf 3408159) (lf 3408159))) (node (node (lf 1053944578863022218) (lf 112160789856286) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1663051) (lf 123159530176596) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 6272631653468280750094) (lf 7449976939) (lf 7449976939)) (node (lf 3318163) (lf 1062977062656868412) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900803497552822404) (lf 927847087293972544) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1499191) (lf 900825483422728238) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 116009885728810) (lf 1744981) (lf 1744981)) (node (lf 9445818463007429755056) (lf 765702100633337892) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 31337759301653) (lf 864774695634190360) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001528610995) (lf 7379562422871689527354) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056403) (lf 17181696060) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675216444) (lf 7674638261661448142890) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 31338833174565) (lf 7822176178857304195102) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377215173) (lf 131954281152576) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 7674611221371986198536) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 8781587024572645507120) (lf 3162419) (lf 3162419))) (node (node (lf 61026184060971) (lf 1116979577328959518) (lf 61026184060971) (lf 61026184060971)) (node (lf 14027432139) (lf 950352988990685192) (lf 14027432139) (lf 14027432139)) (node (lf 7584194637) (lf 8707628892800135020558) (lf 7584194637) (lf 7584194637)) (node (lf 3309929) (lf 8707908145663846449220) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155655) (lf 3244399) (lf 8707908152260916215888) (lf 155655)) (node (lf 61027123601455) (lf 954855485616799784) (lf 61027123601455) (lf 61027123601455)) (node (lf 15906513101) (lf 122604673794056) (lf 15906513101) (lf 15906513101)) (node (lf 132507057823949) (lf 7010555459613533536270) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2885804043) (lf 1116999922857476160) (lf 2885804043) (lf 2885804043)) (node (lf 34638307680295) (lf 1080969471201902638) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098997070630109380) (lf 950373881993625642) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9224480056519836713138) (lf 8781415881189735350308) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028832560988168) (lf 83571205586968) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 137451705688234) (lf 9150449853951027707962) (lf 137451705688234) (lf 137451705688234)) (node (lf 8389402717) (lf 1071979319612260414) (lf 8389402717) (lf 8389402717)) (node (lf 141303956119745) (lf 1153018273038991402) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 57727649128487) (lf 92369580261406) (lf 57727649128487) (lf 57727649128487)) (node (lf 7822338331541218279556) (lf 8265060189303468556360) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 6789194527430081380360) (lf 16040927463) (lf 16040927463)) (node (lf 3506487) (lf 9003056039848619868208) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 4362477615) (lf 7379562412976084877352) (lf 4362477615) (lf 4362477615)) (node (lf 8781650092566125297806) (lf 116008006680590) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131957436268774) (lf 140747018305550) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 81605370723245044522893318) (lf 113260637421646) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 9076626847213796245654) (lf 1080980466318344238) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023641) (lf 1004407182319927344) (lf 2023641) (lf 2023641)) (node (lf 16443547861) (lf 936838887815741476) (lf 16443547861) (lf 16443547861))) (node (node (lf 10551960982613777367054) (lf 9150422813661565763608) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 34638576082975) (lf 9150512904345811009594) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101272273) (lf 1071986468652433516) (lf 15101272273) (lf 15101272273)) (node (lf 3326211) (lf 7231979454286396899370) (lf 3326211) (lf 3326211))) (node (node (lf 92919941079177) (lf 8264961087021922041886) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 13422788680) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 936823494652952584) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178821) (lf 936849882932019256) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597689991) (lf 83571205759000) (lf 9597689991) (lf 9597689991)) (node (lf 131954281685160) (lf 927833890537193512) (lf 131954281685160) (lf 131954281685160)) (node (lf 62128917192781) (lf 950352990869733412) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 936842186350477332) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1225023082331226120) (lf 131954482577520) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 11511308765289750265880) (lf 9150422830154240180278) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510288969) (lf 140752455073840) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466164312) (lf 765703200144965670) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 417827) (lf 7600977376260437671960) (lf 417827) (lf 417827)) (node (lf 11806208975238779568176) (lf 8265042170506912530496) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 1152999579059339272) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 1153051258388316202) (lf 3195157) (lf 3195157))) (node (node (lf 8560118009301034123428) (lf 864777998195752990) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455598217) (lf 954876379022393422) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803273) (lf 8781587002582412951560) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490127) (lf 140750239547452) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4899282953) (lf 878307492667850806) (lf 4899282953) (lf 4899282953)) (node (lf 8929061901273685835922) (lf 1008906378532012078) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132506252353737) (lf 1004399485067329574) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347121) (lf 140753058463764) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3691241495) (lf 8264852997332330070040) (lf 3691241495) (lf 3691241495)) (node (lf 16711622809) (lf 113261912113206) (lf 16711622809) (lf 16711622809)) (node (lf 761931) (lf 127557509644348) (lf 761931) (lf 761931)) (node (lf 9445854496202495295672) (lf 140748628918310) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 100616656707719) (lf 9150666008041444212760) (lf 100616656707719) (lf 100616656707719)) (node (lf 1614019) (lf 113262583201856) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 6789149491433807593480) (lf 15906709733) (lf 15906709733)) (node (lf 3178789) (lf 1098975073886765104) (lf 3178789) (lf 3178789))) (node (node (lf 7315218469) (lf 8265096195010743402526) (lf 7315218469) (lf 7315218469)) (node (lf 13893197963) (lf 9150666047623862812768) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 1153011674090078222) (lf 15906726091) (lf 15906726091)) (node (lf 3490145) (lf 140753326932028) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 9003074071839315427408) (lf 1204357)) (node (lf 61026049810471) (lf 11274666024) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806735) (lf 936823495659749384) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957302051020) (lf 9002803819577788989454) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 11476787339) (lf 13087801408) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957927) (lf 1117002666804314158) (lf 101717107957927) (lf 101717107957927)) (node (lf 729159) (lf 1062965521945559082) (lf 729159) (lf 729159)) (node (lf 68727597867093) (lf 7231916400593078714404) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14563877001) (lf 7379517368183718068248) (lf 14563877001) (lf 14563877001)) (node (lf 8389107771) (lf 7822320309438543102010) (lf 8389107771) (lf 8389107771)) (node (lf 794719) (lf 1062965523690389572) (lf 794719) (lf 794719)) (node (lf 141303889002688) (lf 828755793951522858) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 31339370061861) (lf 900806791724908574) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630279) (lf 927851482723237960) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 7674638242969750470664) (lf 16577847527) (lf 16577847527)) (node (lf 3309881) (lf 1153051258790969392) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 401449) (lf 8855301938875533361192) (lf 401449) (lf 401449)) (node (lf 44535523156041) (lf 1062972117136277518) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407344877774) (lf 8781587005880947834894) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 927828394254614662) (lf 1117009266760155220) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737953558569) (lf 1080987063388209198) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728663) (lf 950373882396278832) (lf 1728663) (lf 1728663)) (node (lf 8121147495) (lf 140748494700580) (lf 8121147495) (lf 8121147495))) (node (node (lf 999903581552427150) (lf 7527136356769936703512) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 105015911309471) (lf 954865383906115642) (lf 105015911309471) (lf 105015911309471)) (node (lf 843877) (lf 140753327874156) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 1153025969620500522) (lf 3547567) (lf 3547567))) (node (node (lf 128104984289447) (lf 7084387480700872769566) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259970569) (lf 116561923440716) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 1098953083654209544) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342661) (lf 140749836877880) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134610055) (lf 107212987285534) (lf 10134610055) (lf 10134610055)) (node (lf 11289920815357227327522) (lf 9150539916047970631720) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6510223433) (lf 116009483075620) (lf 6510223433) (lf 6510223433)) (node (lf 141303419363565) (lf 936845484885409812) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 115460667523219) (lf 16644595832) (lf 115460667523219) (lf 115460667523219)) (node (lf 12416639129) (lf 7600923349557583544374) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 116010825252920) (lf 5973286937) (lf 5973286937)) (node (lf 13872496542763149099064) (lf 8560081975002093977638) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1466531) (lf 112160387203096) (lf 1466531) (lf 1466531)) (node (lf 1441187618913452080) (lf 109964048269376) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990819) (lf 6125057697579801018376) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 7010564485504485965872) (lf 3375385) (lf 3375385))) (node (node (lf 8560118009301034107016) (lf 8855337962174994251806) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107132035209) (lf 123159127523406) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579048063176) (lf 1153049057083326472) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424597) (lf 1071964470836232252) (lf 3424597) (lf 3424597)))) (node (node (node (lf 110511187370119) (lf 13087719478) (lf 110511187370119) (lf 110511187370119)) (node (lf 16443187365) (lf 927843783054671918) (lf 16443187365) (lf 16443187365)) (node (lf 1080987069898670280) (lf 1071979318001647654) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132506789224625) (lf 6494001601647080685604) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10671546515) (lf 6715371531134182948888) (lf 10671546515) (lf 10671546515)) (node (lf 1531963) (lf 9150593966940080570422) (lf 1531963) (lf 1531963)) (node (lf 679963) (lf 130856044576828) (lf 679963) (lf 679963)) (node (lf 8389615675) (lf 1153049059096592422) (lf 8389615675) (lf 8389615675))) (node (node (lf 819747502366670982) (lf 136349643374616) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 46734412161093) (lf 116561118134336) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 8560036922513145774088) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 1153025970023153712) (lf 3326245) (lf 3326245))) (node (node (lf 7315365937) (lf 116558836432926) (lf 7315365937) (lf 7315365937)) (node (lf 59928820162629) (lf 136354475212896) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 8707610878401625505806) (lf 16040943787) (lf 16040943787)) (node (lf 3195235) (lf 8560172060188781084734) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204359) (lf 3195253) (lf 1153051262549065832) (lf 1204359)) (node (lf 34637770711055) (lf 8264961092519480180776) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967755) (lf 140752454746120) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856700463) (lf 9002839848374808018958) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13691338884) (lf 109964250021960) (lf 13691338884) (lf 13691338884)) (node (lf 101717107859607) (lf 1117004865827602478) (lf 101717107859607) (lf 101717107859607)) (node (lf 679959) (lf 1098994318964588586) (lf 679959) (lf 679959)) (node (lf 13724936101522781798484) (lf 8781442902787499622436) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 2080595979) (lf 9150404799263056248856) (lf 2080595979) (lf 2080595979)) (node (lf 35738356244535) (lf 109963645616186) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827023) (lf 1071972723750453328) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 855777391849996330) (lf 3162371) (lf 3162371))) (node (node (lf 57728185999397) (lf 1080950779504082974) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503794375) (lf 116561655005256) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 801715504489578504) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 936846584397135922) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 925745) (lf 7527172394363048755240) (lf 925745) (lf 925745)) (node (lf 62127843434569) (lf 116009885581332) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946225) (lf 1153051256509267982) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 927828394254614662) (lf 14228414548) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524279136297) (lf 1117024657037197358) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023623) (lf 1044957720908464176) (lf 2023623) (lf 2023623)) (node (lf 16712130743) (lf 8560226089090658467876) (lf 16712130743) (lf 16712130743))) (node (node (lf 12953313433) (lf 8855301930079440338968) (lf 12953313433) (lf 12953313433)) (node (lf 105565935583390) (lf 123157785346106) (lf 105565935583390) (lf 105565935583390)) (node (lf 1892581) (lf 6051171642093026263048) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 1153029268155433002) (lf 3326217) (lf 3326217))) (node (node (lf 97318121808009) (lf 837756400431480862) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485877768) (lf 123158993305676) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789404841) (lf 8560145008904202862600) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375437) (lf 1153049060304551992) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13356032135) (lf 1008898686447255592) (lf 13356032135) (lf 13356032135)) (node (lf 12282388627) (lf 9150666016837537234984) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573325) (lf 1004417077119418404) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192074417) (lf 104457765879828) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1243039678253408274) (lf 1597564) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 101717107875993) (lf 9150449851752004452406) (lf 101717107875993) (lf 101717107875993)) (node (lf 16711885013) (lf 140751649833016) (lf 16711885013) (lf 16711885013)) (node (lf 141303956283609) (lf 8560118003799113007142) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 15369314469) (lf 8265096191712208519192) (lf 15369314469) (lf 15369314469)) (node (lf 141300197744817) (lf 9150503900445091135552) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852597349) (lf 738665109706276872) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 8707691961886615994416) (lf 3490073) (lf 3490073))) (node (node (lf 128655344099490) (lf 7600977379558972555294) (lf 128655344099490) (lf 128655344099490)) (node (lf 8560262138234951729288) (lf 13825441870) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052579047833768) (lf 765690004797292558) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3490135) (lf 1071971067906097212) (lf 3490135) (lf 3490135)))) (node (node (node (lf 110512261111941) (lf 13087752250) (lf 110512261111941) (lf 110512261111941)) (node (lf 134152768077988) (lf 1116994970222805038) (lf 134152768077988) (lf 134152768077988)) (node (lf 1728707) (lf 950357389318963242) (lf 1728707) (lf 1728707)) (node (lf 8892402629997261095088) (lf 8707610890496253411364) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12282159239) (lf 9150341748868272947224) (lf 12282159239) (lf 12282159239)) (node (lf 34638576115755) (lf 1116992771468492854) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608356753915930) (lf 17180549180) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727329366077) (lf 792726996932493354) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1035927981061849222) (lf 6862945487022662680606) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747322053) (lf 123158187999296) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 765686707470549000) (lf 16443547813) (lf 16443547813)) (node (lf 3309863) (lf 1153029268558086192) (lf 3309863) (lf 3309863))) (node (node (lf 26941189349415) (lf 9150666011339979096094) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124504285802504266) (lf 16107143280) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7584194667) (lf 7010528438015769264142) (lf 7584194667) (lf 7584194667)) (node (lf 3211625) (lf 9003083069142965534782) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 1153055660864077932) (lf 1335435)) (node (lf 1450033) (lf 7600896320263237877800) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 1004396184921784334) (lf 113813078204559) (lf 113813078204559)) (node (lf 13503516619794991923246) (lf 1044913185855340558) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3154370575) (lf 1117004870861127756) (lf 3154370575) (lf 3154370575)) (node (lf 135802505322663) (lf 1117005965339246638) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038938879508502) (lf 950360688256548912) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443662549) (lf 8707691955289546227748) (lf 16443662549) (lf 16443662549))) (node (node (lf 34636696838159) (lf 7379535382582227583000) (lf 34636696838159) (lf 34636696838159)) (node (lf 35738356211743) (lf 112162668904506) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944728738600517712) (lf 1062977069569114216) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3252619) (lf 1062942977796046890) (lf 3252619) (lf 3252619))) (node (node (lf 57727649128457) (lf 6863008537417445982238) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503777927) (lf 9150666034429723279432) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642341) (lf 8560117987306438590472) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473729) (lf 8707718984583891894322) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 878307490654584856) (lf 1105927) (lf 1105927)) (node (lf 132504104607913) (lf 109962437656616) (lf 132504104607913) (lf 132504104607913)) (node (lf 7583965263) (lf 122608297689108) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695761) (lf 91263491948564) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5436219401) (lf 123156242071648) (lf 5436219401) (lf 5436219401)) (node (lf 66524816023577) (lf 16643981358) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510288981) (lf 1071979318672736304) (lf 6510288981) (lf 6510288981)) (node (lf 2039929) (lf 1153049058962374692) (lf 2039929) (lf 2039929))) (node (node (lf 123158188507288) (lf 7822320290746845429784) (lf 123158188507288) (lf 123158188507288)) (node (lf 35738356260921) (lf 1116994970491748410) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876131) (lf 639585917903945736) (lf 1876131) (lf 1876131)) (node (lf 3440913) (lf 8707908131370195288106) (lf 3440913) (lf 3440913))) (node (node (lf 128104447385737) (lf 7822284265248361283614) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614601) (lf 136353133035596) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803301) (lf 8781532959386884407304) (lf 136905372803301) (lf 136905372803301)) (node (lf 3539277) (lf 882809985133166652) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4899020805) (lf 1597486) (lf 4899020805) (lf 4899020805)) (node (lf 16308920467) (lf 11275305000) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353743) (lf 140751649669156) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419347177) (lf 129749620326420) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237015) (lf 7084261376612771282968) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 109963377180726) (lf 12953526425) (lf 12953526425)) (node (lf 15101272217) (lf 122608700391484) (lf 15101272217) (lf 15101272217)) (node (lf 9445854497302812360888) (lf 1044926379994873894) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 56628540203047) (lf 116558433779736) (lf 56628540203047) (lf 56628540203047)) (node (lf 17248559281) (lf 8265069192104676802624) (lf 17248559281) (lf 17248559281)) (node (lf 7315693605) (lf 8707601867903835865096) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 936845484885508144) (lf 3440927) (lf 3440927))) (node (node (lf 3288686629) (lf 8265069173412979130398) (lf 3288686629) (lf 3288686629)) (node (lf 5302231115) (lf 1080980467123880020) (lf 5302231115) (lf 5302231115)) (node (lf 7315742763) (lf 6493992582353198022670) (lf 7315742763) (lf 7315742763)) (node (lf 3375457) (lf 1071984262045827132) (lf 3375457) (lf 3375457)))) (node (node (node (lf 900812293645844612) (lf 954870336271843392) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 31339772796967) (lf 918839882200645678) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 122606955495466) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 7010528450110397169700) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759285257) (lf 927825091356901400) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001528610987) (lf 7527136375461634375738) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056395) (lf 1004410481794383934) (lf 2056395) (lf 2056395)) (node (lf 14020088513050138345532) (lf 8560081977201117233194) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 22542605918217) (lf 8264898036627138740254) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111478853765) (lf 1116998269026631744) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 8560054936911655288840) (lf 7449944167) (lf 7449944167)) (node (lf 3195187) (lf 9002947953457562779696) (lf 3195187) (lf 3195187))) (node (node (lf 34637904994343) (lf 136350046027806) (lf 34637904994343) (lf 34637904994343)) (node (lf 13758980293) (lf 1004396184519131144) (lf 13758980293) (lf 13758980293)) (node (lf 8389501029) (lf 9002776797980024717326) (lf 8389501029) (lf 8389501029)) (node (lf 3342697) (lf 9003074065242245660740) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 8781695128555888640080) (lf 77978150488493595035746308)) (node (lf 61026184060943) (lf 1008898681950552104) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906480325) (lf 1004407179635572744) (lf 15906480325) (lf 15906480325)) (node (lf 1080994218402152652) (lf 7231916388498450808846) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1171595) (lf 105564056027200) (lf 1171595) (lf 1171595)) (node (lf 93696104730989123407855638) (lf 1116998268757737518) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118761551708356) (lf 1004417077522071594) (lf 118761551708356) (lf 118761551708356)) (node (lf 2007157) (lf 1153014974101405732) (lf 2007157) (lf 2007157))) (node (node (lf 10268893321) (lf 10200924184) (lf 10268893321) (lf 10268893321)) (node (lf 137451504287914) (lf 864793391358541882) (lf 137451504287914) (lf 137451504287914)) (node (lf 6241820749) (lf 1099000917376532542) (lf 6241820749) (lf 6241820749)) (node (lf 141303419248833) (lf 801734196187250730) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 31338833174537) (lf 819741997224280094) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 8855355999663247949896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 792708305234821128) (lf 16577798375) (lf 16577798375)) (node (lf 3178809) (lf 1153049059767681072) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446959) (lf 7600923341861002149928) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092566125265038) (lf 122605076447246) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080995317913796814) (lf 7674701296663068655630) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 113810124955787) (lf 13826023502) (lf 113810124955787) (lf 113810124955787)) (node (lf 9076653869361651826838) (lf 1117009263874179118) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777815) (lf 950367285326413872) (lf 1777815) (lf 1777815)) (node (lf 1117027414004498644) (lf 1044925280483246116) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12819095703) (lf 837753101896597528) (lf 12819095703) (lf 12819095703)) (node (lf 34638307647519) (lf 927843786141843514) (lf 34638307647519) (lf 34638307647519)) (node (lf 17248821465) (lf 1099008065611399276) (lf 17248821465) (lf 17248821465)) (node (lf 3350935) (lf 8560145027595900534826) (lf 3350935) (lf 3350935))) (node (node (lf 128104447402149) (lf 9150404802561591132190) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 8265069198701746569292) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820872) (lf 1044909887320457224) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195205) (lf 1044936275599523896) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134560903) (lf 107212585271320) (lf 10134560903) (lf 10134560903)) (node (lf 131954281685160) (lf 113260972589096) (lf 131954281685160) (lf 131954281685160)) (node (lf 6510223437) (lf 1004396186398179364) (lf 6510223437) (lf 6510223437)) (node (lf 13577312605488242360368) (lf 1062942977795899412) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 149538950479880) (lf 16107724912) (lf 149538950479880) (lf 149538950479880)) (node (lf 11511308769138242289688) (lf 837769594571014198) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 8120967257) (lf 116010422599730) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543863466164280) (lf 1153014974235623462) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1351843) (lf 8265060162915189489688) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 8855337980866691924032) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 74770817384456) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 9003083058147849257002) (lf 3277077) (lf 3277077))) (node (node (lf 8560081976655523119240) (lf 105563719991326) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119310502109321) (lf 116562057658446) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803241) (lf 9002947931467330224136) (lf 136905372803241) (lf 136905372803241)) (node (lf 3539279) (lf 936856480001851452) (lf 3539279) (lf 3539279)))) (node (node (node (lf 40134926082057) (lf 1080963973643681827) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416606373) (lf 12214255662) (lf 12416606373) (lf 12416606373)) (node (lf 1008921229322191048) (lf 116009617293350) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507057660081) (lf 140753326931988) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268893331) (lf 9150296712871999160344) (lf 10268893331) (lf 10268893331)) (node (lf 136902151184553) (lf 8265096208204882935862) (lf 136902151184553) (lf 136902151184553)) (node (lf 1007709) (lf 127558314950716) (lf 1007709) (lf 1007709)) (node (lf 2056315) (lf 8707745999584586399782) (lf 2056315) (lf 2056315))) (node (node (lf 127005875314855) (lf 1080947481775046680) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630403) (lf 8265096213702441074752) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 747672308961034248) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 140749300006960) (lf 3195173) (lf 3195173))) (node (node (lf 7315365931) (lf 8855392005370522796062) (lf 7315365931) (lf 7315365931)) (node (lf 8634004080183119200394) (lf 1080987064193646688) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 6494001589552452780046) (lf 15906726059) (lf 15906726059)) (node (lf 3514795) (lf 140753461166140) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 1153051260938453072) (lf 1335429)) (node (lf 34637770743823) (lf 6863008542915004121128) (lf 34637770743823) (lf 34637770743823)) (node (lf 100948774286038799349235726) (lf 1004417075240370184) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307833233612) (lf 1153018271159943182) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 13624500363) (lf 954873085252239432) (lf 13624500363) (lf 13624500363)) (node (lf 105015777091751) (lf 13422362670) (lf 105015777091751) (lf 105015777091751)) (node (lf 974937) (lf 1062972119015325738) (lf 974937) (lf 974937)) (node (lf 66528306045013) (lf 7674638258362913259556) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 119309428007049) (lf 7600878297068635340824) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389140541) (lf 8265042167208377647162) (lf 8389140541) (lf 8389140541)) (node (lf 778319) (lf 140751649931332) (lf 778319) (lf 778319)) (node (lf 141303352131776) (lf 7674674290458467172394) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 26940786647049) (lf 918821190502826014) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302198343) (lf 113263120072776) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 8560081958509419560968) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 9003083061446384140336) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 7583703081) (lf 9150449844055423057960) (lf 7583703081) (lf 7583703081)) (node (lf 53331750412365) (lf 1071979316391034894) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 9002947934765865107470) (lf 1974385) (lf 1974385))) (node (node (lf 113259295359110) (lf 1117009268907638868) (lf 113259295359110) (lf 113259295359110)) (node (lf 35737953558553) (lf 1117015860944044078) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827015) (lf 936845485892304944) (lf 1827015) (lf 1827015)) (node (lf 8121147447) (lf 8707718976887310499876) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302681) (lf 7600923333064909127704) (lf 1302681) (lf 1302681)) (node (lf 864796144299327646) (lf 116560715481146) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 942183) (lf 140753462091886) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 7674728333653995716650) (lf 3178761) (lf 3178761))) (node (node (lf 101716168335497) (lf 7822257243650597011486) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874249) (lf 8855446073854818779212) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487591464) (lf 140746615652360) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3375433) (lf 1153025970560024632) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11208351879) (lf 13087522846) (lf 11208351879) (lf 11208351879)) (node (lf 11289920813158002606098) (lf 9150593959243499175976) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7583965257) (lf 122606552842276) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107217) (lf 1044931877552914452) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46730922074131) (lf 1015843) (lf 46730922074131) (lf 46730922074131)) (node (lf 16711622839) (lf 7822284278442500816950) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 122607895019576) (lf 8120901657) (lf 8120901657)) (node (lf 141303956300021) (lf 8707655927592038826022) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1351717) (lf 9150512885654113337368) (lf 1351717) (lf 1351717)) (node (lf 106115691389105) (lf 7600977398250670227520) (lf 106115691389105) (lf 106115691389105)) (node (lf 8929278100447367282850) (lf 6272631650169745866760) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408153) (lf 828759092486406192) (lf 3408153) (lf 3408153))) (node (node (lf 1400875) (lf 9150485867354883948574) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 131955220676686) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063144) (lf 1153051256106614792) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473749) (lf 140750642249788) (lf 3473749) (lf 3473749)))) (node (node (node (lf 110512261111943) (lf 864793393975787578) (lf 110512261111943) (lf 110512261111943)) (node (lf 12349489316) (lf 954865381221548078) (lf 12349489316) (lf 12349489316)) (node (lf 1080987069898653896) (lf 140752454991910) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419117745) (lf 6789149506826970382372) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12282159251) (lf 7084306412609045069848) (lf 12282159251) (lf 12282159251)) (node (lf 34638710399027) (lf 1008906380411404342) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007691) (lf 130856849883196) (lf 1007691) (lf 1007691)) (node (lf 16846315707) (lf 8781713119864653971494) (lf 16846315707) (lf 16846315707))) (node (node (lf 1035927981128999074) (lf 10201563160) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 97926681079912863791333380) (lf 8855446067257749012544) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 8707610875103090622472) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 7674728336952530599984) (lf 3162407) (lf 3162407))) (node (node (lf 7315365925) (lf 9150593953745941037086) (lf 7315365925) (lf 7315365925)) (node (lf 100344827939109294114947140) (lf 15033401440) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846250155) (lf 6494019603950962294798) (lf 16846250155) (lf 16846250155)) (node (lf 3309923) (lf 8560226103384309628990) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335431) (lf 3228021) (lf 1153052362060709992) (lf 1335431)) (node (lf 61027123585063) (lf 8855256902879259574312) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912858300559) (lf 1004392886386851854) (lf 114912858300559) (lf 114912858300559)) (node (lf 61029808201775) (lf 855761998687207438) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1171471) (lf 13423108168) (lf 1171471) (lf 1171471)) (node (lf 135802102669479) (lf 112158508154926) (lf 135802102669479) (lf 135802102669479)) (node (lf 974919) (lf 140751649718314) (lf 974919) (lf 974919)) (node (lf 13724936103172250566740) (lf 1153018272636338212) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3959676955) (lf 819738703387082776) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244527) (lf 8855355991966666555450) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826975) (lf 1098994321514725456) (lf 1826975) (lf 1826975)) (node (lf 3187075) (lf 882798990016872490) (lf 3187075) (lf 3187075))) (node (node (lf 57727112224777) (lf 1116979577059917854) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490512007) (lf 8855446071655795523656) (lf 13490512007) (lf 13490512007)) (node (lf 9076870068535266164902) (lf 7674647250169005228040) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375425) (lf 1044932977064640562) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1351813) (lf 3506557) (lf 1351813) (lf 1351813)) (node (lf 4362477609) (lf 7822320299542938452008) (lf 4362477609) (lf 4362477609)) (node (lf 5436465225) (lf 116010288283668) (lf 5436465225) (lf 5436465225)) (node (lf 62129856913489) (lf 1153052356020912142) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288457225) (lf 14228676692) (lf 3288457225) (lf 3288457225)) (node (lf 66524279136281) (lf 131949717749806) (lf 66524279136281) (lf 66524279136281)) (node (lf 1630359) (lf 1062965522348212272) (lf 1630359) (lf 1630359)) (node (lf 16577880247) (lf 8707800041680603316260) (lf 16577880247) (lf 16577880247))) (node (node (lf 1581209) (lf 9150449835259330035736) (lf 1581209) (lf 1581209)) (node (lf 105565935550622) (lf 9150666026733141884986) (lf 105565935550622) (lf 105565935550622)) (node (lf 1925349) (lf 6272532570977943535624) (lf 1925349) (lf 1925349)) (node (lf 3293455) (lf 8560226092389193351210) (lf 3293455) (lf 3293455))) (node (node (lf 128104984289445) (lf 102265185058846) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485861384) (lf 1080976069077368908) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835915977) (lf 8781505937789120135176) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391821) (lf 1153051259327840312) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7305658333200028598407) (lf 13087604776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308953267) (lf 1080956277868068904) (lf 16308953267) (lf 16308953267)) (node (lf 132505178595533) (lf 1062965521542905892) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419363537) (lf 107756703416340) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10182981044251920580612) (lf 6198817661073102192664) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136901614297257) (lf 864791192335286326) (lf 136901614297257) (lf 136901614297257)) (node (lf 14564368537) (lf 140752455139384) (lf 14564368537) (lf 14564368537)) (node (lf 141303956283577) (lf 8707691956389057855526) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1026913085091496068) (lf 8855392002071987912728) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 17248559295) (lf 918839885421969472) (lf 17248559295) (lf 17248559295)) (node (lf 7047258181) (lf 7231862342004387381256) (lf 7047258181) (lf 7047258181)) (node (lf 3522841) (lf 1153022671488221232) (lf 3522841) (lf 3522841))) (node (node (lf 128654337392778) (lf 8265060166213724373022) (lf 128654337392778) (lf 128654337392778)) (node (lf 8560262142083443769480) (lf 9150593983432754987092) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052578913616040) (lf 792711602964168718) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3359067) (lf 1098992666072973372) (lf 3359067) (lf 3359067)))) (node (node (node (lf 110512261243017) (lf 900827140743299136) (lf 110512261243017) (lf 110512261243017)) (node (lf 16376021156) (lf 102262903357486) (lf 16376021156) (lf 16376021156)) (node (lf 1990867) (lf 950360687853895722) (lf 1990867) (lf 1990867)) (node (lf 9445818464107209818288) (lf 6494019616045590200356) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 6715326495144419672198) (lf 92369177608216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94905178124558541550600218) (lf 136351656640566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056415) (lf 17181597756) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675347548) (lf 7010555475006696325162) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1384489) (lf 7084306415907579953182) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 9150666030031676768320) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 7010528434717234380808) (lf 15369543845) (lf 15369543845)) (node (lf 3326247) (lf 8560226095687728234544) (lf 3326247) (lf 3326247))) (node (node (lf 34637904994347) (lf 1080950780309930014) (lf 34637904994347) (lf 34637904994347)) (node (lf 12249124504285601153092) (lf 16644014200) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68727060930637) (lf 7231889366900686536718) (lf 68727060930637) (lf 68727060930637)) (node (lf 3228009) (lf 8707800059272789360708) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1597579) (lf 3375481) (lf 1153055660998295662) (lf 1597579)) (node (lf 4362477615) (lf 9150422822457658785832) (lf 4362477615) (lf 4362477615)) (node (lf 131405532717199) (lf 950356287928270862) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192090831) (lf 1062927584633257998) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5301854223) (lf 112163273277516) (lf 5301854223) (lf 5301854223)) (node (lf 7010591510958326464662) (lf 113258019799086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777875) (lf 1004403883784994864) (lf 1777875) (lf 1777875)) (node (lf 136905641205973) (lf 1153022670682914852) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10551960965571011592206) (lf 7600896311467144855576) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356146207) (lf 7822347331036307374138) (lf 35738356146207) (lf 35738356146207)) (node (lf 1585320401457348696) (lf 1071984268823871592) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3285391) (lf 1071950177185005610) (lf 3285391) (lf 3285391))) (node (node (lf 57728185999369) (lf 7084369466302363254814) (lf 57728185999369) (lf 57728185999369)) (node (lf 8486430125394151096454) (lf 131954818023496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 8707691939896383438856) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506497) (lf 1153051258925187122) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1006706695) (lf 918841536568459288) (lf 1006706695) (lf 1006706695)) (node (lf 12886352040) (lf 8265060171711282511912) (lf 12886352040) (lf 12886352040)) (node (lf 53331750395977) (lf 116012436029460) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695729) (lf 140748628738068) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 149536802717704) (lf 123158389555296) (lf 149536802717704) (lf 149536802717704)) (node (lf 66524279021593) (lf 1015854) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973385289) (lf 1098994319367241776) (lf 5973385289) (lf 5973385289)) (node (lf 66528440393785) (lf 8781713118765142343716) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 303139) (lf 8265042148516679974936) (lf 303139) (lf 303139)) (node (lf 35738356260913) (lf 136351925076026) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925351) (lf 7010402333927667777544) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 1153049059365027882) (lf 3457297) (lf 3457297))) (node (node (lf 101716705222793) (lf 8265006123018195828766) (lf 101716705222793) (lf 101716705222793)) (node (lf 128106595147913) (lf 13691224140) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388457) (lf 1153029265873731592) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359055) (lf 1044939574134423612) (lf 3359055) (lf 3359055)))) (node (node (node (lf 40133852209157) (lf 864791188308672547) (lf 40133852209157) (lf 40133852209157)) (node (lf 102816619585683) (lf 837769590141796398) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085556937) (lf 140752454975524) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856721) (lf 17180360724) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080579607) (lf 7379409281792660979736) (lf 2080579607) (lf 2080579607)) (node (lf 16711688377) (lf 8265060179407863906358) (lf 16711688377) (lf 16711688377)) (node (lf 16711885001) (lf 114354779979836) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302812229816) (lf 1062940778772791334) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 88859811120685952419553314) (lf 9150593950447406153752) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1153027620231119024) (lf 8855365002464456196160) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852564549) (lf 1153011673687425032) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 1044931877553012784) (lf 3473695) (lf 3473695))) (node (node (lf 4094042155) (lf 9150512888952648220702) (lf 4094042155) (lf 4094042155)) (node (lf 13893214411) (lf 131955623329876) (lf 13893214411) (lf 13893214411)) (node (lf 7449960491) (lf 6789140487533087719438) (lf 7449960491) (lf 7449960491)) (node (lf 3408225) (lf 140753058463804) (lf 3408225) (lf 3408225)))) (node (node (node (lf 900812294652502150) (lf 1008911880586788928) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 34638441930791) (lf 927847081589604398) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632900) (lf 950363986388828202) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332147) (lf 7674611236765148987428) (lf 16846332147) (lf 16846332147))) (node (node (lf 48932092846101) (lf 1008889885857529880) (lf 48932092846101) (lf 48932092846101)) (node (lf 138001260109995) (lf 7600923351756606799930) (lf 138001260109995) (lf 138001260109995)) (node (lf 137453853360330) (lf 1044957721847988286) (lf 137453853360330) (lf 137453853360330)) (node (lf 14020088509751603462204) (lf 8707655929791062081578) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 57727112241189) (lf 8855193846986918133790) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377247941) (lf 136352327729216) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274567) (lf 8707628889501600137224) (lf 7047274567) (lf 7047274567)) (node (lf 3309875) (lf 1153035865627951152) (lf 3309875) (lf 3309875))) (node (node (lf 26941189316623) (lf 10604216350) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906480331) (lf 950356287525617672) (lf 15906480331) (lf 15906480331)) (node (lf 8389501005) (lf 1153014972625010702) (lf 8389501005) (lf 8389501005)) (node (lf 3195245) (lf 1153051260133146692) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 1106053) (lf 3342703) (lf 1153049061915164752) (lf 1106053)) (node (lf 34637770743847) (lf 1080956277062221864) (lf 34637770743847) (lf 34637770743847)) (node (lf 1062963875027697860) (lf 936823494854443016) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 131957302051044) (lf 7674638246268285353998) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1400971) (lf 107215269625920) (lf 1400971) (lf 1400971)) (node (lf 93696104703966975552176150) (lf 105561438289966) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134154915848402) (lf 1044951123436044330) (lf 134154915848402) (lf 134154915848402)) (node (lf 68727597867123) (lf 6789194542823244169252) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 101715094462601) (lf 6863008534118911098904) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575931) (lf 105565599039546) (lf 4362575931) (lf 4362575931)) (node (lf 8389369941) (lf 140752455188542) (lf 8389369941) (lf 8389369941)) (node (lf 141303889133792) (lf 8707664936990316838954) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 57728185999399) (lf 837756396002197534) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670170696942895236) (lf 112163608428616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 7010555456314998652936) (lf 15638257863) (lf 15638257863)) (node (lf 3211577) (lf 8781713125362212110384) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 4630585349) (lf 4630585349)) (node (lf 7583703087) (lf 7822284270745919422504) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092016033906830) (lf 1004407180038225934) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131957436268750) (lf 8781505941087655018510) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 113810124955783) (lf 1008922877850550356) (lf 113810124955783) (lf 113810124955783)) (node (lf 9076653868811560468630) (lf 116556554731566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 1004410480854859824) (lf 1728711) (lf 1728711)) (node (lf 2023543) (lf 1062939679261163556) (lf 2023543) (lf 2023543))) (node (node (lf 12819095695) (lf 102264782405656) (lf 12819095695) (lf 12819095695)) (node (lf 106115691405495) (lf 113262180548666) (lf 106115691405495) (lf 106115691405495)) (node (lf 17248821457) (lf 1099008066416705644) (lf 17248821457) (lf 17248821457)) (node (lf 3449251) (lf 8707718980185845383210) (lf 3449251) (lf 3449251))) (node (node (lf 101716705222823) (lf 819742001921966110) (lf 101716705222823) (lf 101716705222823)) (node (lf 44535120437257) (lf 8855365009061525962828) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820840) (lf 1062924286098374664) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260741) (lf 1062950674377441336) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208302727) (lf 10939990040) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 8265096200508301541416) (lf 1466419) (lf 1466419)) (node (lf 7583965261) (lf 950356289404665892) (lf 7583965261) (lf 7583965261)) (node (lf 13577312604388730732592) (lf 140748897206292) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1204243) (lf 136352529088632) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 102266795671606) (lf 12953526455) (lf 12953526455)) (node (lf 6510288921) (lf 1062965522482430002) (lf 6510288921) (lf 6510288921)) (node (lf 13872496543863466033208) (lf 6789194543922755797030) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1368227) (lf 8855355973274968883224) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702576) (lf 9150485886046581620800) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925283) (lf 936823494652624904) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 1153055656434892842) (lf 3293461) (lf 3293461))) (node (node (lf 8560118005452542083208) (lf 7600959365160463040542) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595131529) (lf 8855446074954330406990) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 1153035862943596552) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375445) (lf 1044942872669356092) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760605869319544422404) (lf 1080963973643788342) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16443187379) (lf 864793387331960878) (lf 16443187379) (lf 16443187379)) (node (lf 1080978823360118984) (lf 1004407181648838694) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419314385) (lf 140753461166100) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10268893319) (lf 711652312329994264) (lf 10268893319) (lf 10268893319)) (node (lf 136901614182553) (lf 8855392018564662329398) (lf 136901614182553) (lf 136901614182553)) (node (lf 761883) (lf 129756532932668) (lf 761883) (lf 761883)) (node (lf 8389615731) (lf 1153029267886997542) (lf 8389615731) (lf 8389615731))) (node (node (lf 127004935774343) (lf 131951596797976) (lf 127004935774343) (lf 127004935774343)) (node (lf 1663171) (lf 8855392024062220468288) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 7010510420318724866056) (lf 15638241477) (lf 15638241477)) (node (lf 3260709) (lf 8707718983484380266544) (lf 3260709) (lf 3260709))) (node (node (lf 4094042149) (lf 9150539910550412492830) (lf 4094042149) (lf 4094042149)) (node (lf 1679437) (lf 131956428636256) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 747675607495917582) (lf 16846282987) (lf 16846282987)) (node (lf 3539297) (lf 140753863868476) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 1153055658985029712) (lf 1597573)) (node (lf 61027123585067) (lf 7084369471799921393704) (lf 61027123585067) (lf 61027123585067)) (node (lf 100949364644900102929465358) (lf 1062965519663857672) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957302001868) (lf 828740400788733966) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 1679499) (lf 1008916280780783688) (lf 1679499) (lf 1679499)) (node (lf 105015777091735) (lf 927853678659469358) (lf 105015777091735) (lf 105015777091735)) (node (lf 729111) (lf 1071972721200316458) (lf 729111) (lf 729111)) (node (lf 13724936103172250681444) (lf 8560081973902582349860) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 972878684850667656) (lf 8264961083723387158552) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1423205656265465914) (lf 8855337977568157040698) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 778271) (lf 1044951125986181200) (lf 778271) (lf 778271)) (node (lf 1157561459784024256) (lf 8707691958588081111082) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 57727649128485) (lf 927828389891784734) (lf 57727649128485) (lf 57727649128485)) (node (lf 6912811079) (lf 9150539933640156676168) (lf 6912811079) (lf 6912811079)) (node (lf 16040911015) (lf 8707655911099364409352) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 1153052358302613552) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122437) (lf 3391869) (lf 1122437) (lf 1122437)) (node (lf 532529) (lf 864783495753891880) (lf 532529) (lf 532529)) (node (lf 5436465229) (lf 140751649488910) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946281) (lf 1153035863346249742) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113260302033034) (lf 116559172304980) (lf 113260302033034) (lf 113260302033034)) (node (lf 66524816023607) (lf 123153624596526) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023647) (lf 1004417077924724784) (lf 2023647) (lf 2023647)) (node (lf 16712130803) (lf 7674728330355460833316) (lf 16712130803) (lf 16712130803))) (node (node (lf 1581215) (lf 7822284261949826400280) (lf 1581215) (lf 1581215)) (node (lf 105565935583414) (lf 8855446063959214129210) (lf 105565935583414) (lf 105565935583414)) (node (lf 942187) (lf 140753864646772) (lf 942187) (lf 942187)) (node (lf 3211529) (lf 8560172049193664806954) (lf 3211529) (lf 3211529))) (node (node (lf 128104447402121) (lf 8855274911780210950174) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877828) (lf 9150593979034708475980) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205353373736) (lf 7231979435594699227144) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424585) (lf 1153035866164822072) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355835527) (lf 878307491728326696) (lf 13355835527) (lf 13355835527)) (node (lf 11289920815357025861650) (lf 1008898683830009896) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7584096337) (lf 1004407181514620964) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107185) (lf 1062946276330831892) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46730922074117) (lf 1335420) (lf 46730922074117) (lf 46730922074117)) (node (lf 106115288719529) (lf 8265006136212335362102) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101272277) (lf 1004407182856798264) (lf 15101272277) (lf 15101272277)) (node (lf 141303956299961) (lf 8781442903887011250214) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10773348921001831055364) (lf 927825094444171288) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953575609) (lf 8265060184905422045248) (lf 12953575609) (lf 12953575609)) (node (lf 1876069) (lf 6493992579054663139336) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 7674674293757002055728) (lf 3424537) (lf 3424537))) (node (node (lf 3959808043) (lf 900806795214782494) (lf 3959808043) (lf 3959808043)) (node (lf 7969930299079227113608) (lf 1117005965608026190) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8855486620552901755048) (lf 1153052355618258952) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359063) (lf 1044949469739221052) (lf 3359063) (lf 3359063)))) (node (node (node (lf 92919001325701) (lf 102265521143866) (lf 92919001325701) (lf 92919001325701)) (node (lf 134152768077988) (lf 1008908577555300398) (lf 134152768077988) (lf 134152768077988)) (node (lf 696403) (lf 950356289807319082) (lf 696403) (lf 696403)) (node (lf 9445818464107210014928) (lf 747687702123823140) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10671546503) (lf 7822176175558769311768) (lf 10671546503) (lf 10671546503)) (node (lf 34638710399019) (lf 123157516910646) (lf 34638710399019) (lf 34638710399019)) (node (lf 614427) (lf 134154579509308) (lf 614427) (lf 614427)) (node (lf 16846250171) (lf 1153051258119880742) (lf 16846250171) (lf 16846250171))) (node (node (lf 1035920284480454790) (lf 756691601904173086) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681115941660810297348) (lf 9150593972437638709312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 1153012773199069192) (lf 15906676901) (lf 15906676901)) (node (lf 3211559) (lf 8560172052492199690288) (lf 3211559) (lf 3211559))) (node (node (lf 1351112876781551652) (lf 1008893186271871006) (lf 1351112876781551652) (lf 1351112876781551652)) (node (lf 12249052440094493458500) (lf 1117024657305698416) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15772246187) (lf 6789167509130851991566) (lf 15772246187) (lf 15772246187)) (node (lf 3342691) (lf 1153035866567475262) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597575) (lf 3277173) (lf 1153055660595642472) (lf 1597575)) (node (lf 61026049777679) (lf 9150404808059149271080) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858267791) (lf 1004393985898496014) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503521126143666995246) (lf 882783596854083598) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 2080497675) (lf 13423370312) (lf 2080497675) (lf 2080497675)) (node (lf 105015642841255) (lf 13690830894) (lf 105015642841255) (lf 105015642841255)) (node (lf 581655) (lf 140752455024682) (lf 581655) (lf 581655)) (node (lf 136905641320661) (lf 828752495416639524) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1302559) (lf 100065759117336) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 9150503897146556252218) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843297) (lf 140751650029648) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 936842186350624810) (lf 3195139) (lf 3195139))) (node (node (lf 31339370061833) (lf 86869740470302) (lf 31339370061833) (lf 31339370061833)) (node (lf 15503843527) (lf 9150593976835685220424) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 828737102253850632) (lf 1908841) (lf 1908841)) (node (lf 3408193) (lf 1062947375842558002) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1613957) (lf 3539325) (lf 1613957) (lf 1613957)) (node (lf 7583703081) (lf 8265042157312772997160) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192783) (lf 14160461844) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913457) (lf 1153055654555844622) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5435940873) (lf 1080987068958376032) (lf 5435940873) (lf 5435940873)) (node (lf 35737953443865) (lf 16107044910) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023575) (lf 1062972119417978928) (lf 2023575) (lf 2023575)) (node (lf 16577781943) (lf 1153035864822644772) (lf 16577781943) (lf 16577781943))) (node (node (lf 1843353) (lf 864774699660869656) (lf 1843353) (lf 1843353)) (node (lf 105015844192414) (lf 1080966173472718906) (lf 105015844192414) (lf 105015844192414)) (node (lf 1990885) (lf 6493893499862860808200) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 8707800044979138199594) (lf 3375377) (lf 3375377))) (node (node (lf 101716168319113) (lf 7527136360068471586846) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614661) (lf 131955086458956) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915945) (lf 7674728314962298044424) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457357) (lf 1153052358839484472) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 105564055535662) (lf 1122313) (lf 1122313)) (node (lf 12550824083) (lf 131952670539816) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573321) (lf 1062972118612672548) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419363505) (lf 114354578489364) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1243039678052057092) (lf 711652307095502872) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 136901614297241) (lf 105565330604086) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101272265) (lf 122608297689148) (lf 15101272265) (lf 15101272265)) (node (lf 141303956185273) (lf 882796790993616934) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1368103) (lf 9150539907251877609496) (lf 1368103) (lf 1368103)) (node (lf 12953526449) (lf 112163071557696) (lf 12953526449) (lf 12953526449)) (node (lf 7047258149) (lf 7674584199774221926408) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 855780690384879664) (lf 3359007) (lf 3359007))) (node (node (lf 1053944578863022218) (lf 9150503881753393463326) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262142083443753096) (lf 1008922873085821012) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1925227) (lf 78069352267790) (lf 1925227) (lf 1925227)) (node (lf 3391835) (lf 140751447654460) (lf 3391835) (lf 3391835)))) (node (node (node (lf 756688309476966532) (lf 918841539252813888) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16376070308) (lf 12482723886) (lf 16376070308) (lf 16376070308)) (node (lf 1728659) (lf 1004403883382341674) (lf 1728659) (lf 1728659)) (node (lf 9445818464106941382832) (lf 6789167521225479897124) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1253401) (lf 837753097467314200) (lf 1253401) (lf 1253401)) (node (lf 105015911276715) (lf 12214829110) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728715) (lf 17180647484) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675347516) (lf 7231916403891613597738) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 26940786663461) (lf 7379454321087469649950) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713432342661) (lf 1080969472007602240) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 7231889363602151653384) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391789) (lf 8707800048277673082928) (lf 3391789) (lf 3391789))) (node (node (lf 26941189349391) (lf 131951999451166) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124504285802504260) (lf 1004380791356112904) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 8389533805) (lf 7674611224670521081870) (lf 8389533805) (lf 8389533805)) (node (lf 3260777) (lf 1153035866970128452) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 401455) (lf 837761897989619752) (lf 401455) (lf 401455)) (node (lf 8781650092566125297862) (lf 1004399483456716814) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192058063) (lf 1071934784022216718) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5301985295) (lf 13691543628) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925158) (lf 13825065006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827033) (lf 116010288382000) (lf 1827033) (lf 1827033)) (node (lf 16712114405) (lf 855774093315112996) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551960982613777399830) (lf 7822257240352062128152) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638576148527) (lf 8265069188806141919290) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401457348688) (lf 140753059438696) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293443) (lf 1098971775351881770) (lf 3293443) (lf 3293443))) (node (node (lf 97318121824421) (lf 7379517371482252951582) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 1117002667073142856) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 1153022668803866632) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522881) (lf 855785088431390776) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 954852741401444376) (lf 2617319431) (lf 2617319431)) (node (lf 16107577512) (lf 9150503887250951602216) (lf 16107577512) (lf 16107577512)) (node (lf 62127843418185) (lf 129756532932628) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722499121) (lf 792726996127137812) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 149538950201352) (lf 15033983072) (lf 149538950201352) (lf 149538950201352)) (node (lf 11511056563710617518104) (lf 7084387493895012302902) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 8120901717) (lf 1099000916437008432) (lf 8120901717) (lf 8120901717)) (node (lf 66528440295481) (lf 1153051257985663012) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 319523) (lf 9150485864056349065240) (lf 319523) (lf 319523)) (node (lf 35738356228145) (lf 12483264570) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990887) (lf 7674485120582419595272) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 8781713122063677227050) (lf 3522833) (lf 3522833))) (node (node (lf 128105521225897) (lf 8855301933377975222302) (lf 128105521225897) (lf 128105521225897)) (node (lf 119311039013061) (lf 8265096221399022469198) (lf 119311039013061) (lf 119311039013061)) (node (lf 136904835899561) (lf 8560226073697495678984) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440975) (lf 1062953972912341052) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2751668233) (lf 864791194952532022) (lf 2751668233) (lf 2751668233)) (node (lf 133603213631667) (lf 864791188308672558) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178579145) (lf 950352991003951142) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856689) (lf 140750239547412) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3691192343) (lf 7600770210677578252312) (lf 3691192343) (lf 3691192343)) (node (lf 12416524441) (lf 112162400469046) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 116012436029500) (lf 14564270233) (lf 14564270233)) (node (lf 9187586568371679461560) (lf 1071947978161750054) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88859811084653856798556166) (lf 1008889887736987672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565315) (lf 9150512907644345892928) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 6272640657369000624136) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 1062946276330930224) (lf 3490079) (lf 3490079))) (node (node (lf 7315267627) (lf 927828392979054622) (lf 7315267627) (lf 7315267627)) (node (lf 15772262603) (lf 1117009264142909524) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 738668408241160206) (lf 16040960235) (lf 16040960235)) (node (lf 3440993) (lf 1071986461069115452) (lf 3440993) (lf 3440993)))) (node (node (node (lf 900812294652502148) (lf 1008913531800387648) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 31339772698647) (lf 954868679756480558) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632852) (lf 1004407181917274154) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 8560054952304818077732) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573011789929414664) (lf 1080947480969199640) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 104466155454634) (lf 7822284280641524072506) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510321749) (lf 1062965523287736382) (lf 6510321749) (lf 6510321749)) (node (lf 141303956250849) (lf 8781442906086034505770) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 31339370061863) (lf 9150341752166807830558) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111747289221) (lf 12885917760) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 8781415865796572561416) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 8707908134668730171440) (lf 3359031) (lf 3359031))) (node (node (lf 61026184060967) (lf 864783491727212584) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323589) (lf 1004399483054063624) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824881924623630630988) (lf 6789194530728616263694) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3162479) (lf 1153052359644790852) (lf 3162479) (lf 3162479)))))))
set_option maxRecDepth 524288 in
private def p31299 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x67c6da8db707ae37140108d99028a00d40aa85690ade36fc6e086c1061e368a38acd950cf609fc34887790ba720a4408430f9a8e11ec2ae8d9906761bcc34a88150e361e4418743d78252067c1d4c1450ae641c2140c5e503a904a60948da284ff03241244129825236c413f8dc505020bb41d442818252174c6bc827f1b8a1c546b480211b3204a46d8827d04fe37142b9813f1a8e0514004808b02aa34fc0ba81b504d201046df8d9507ae03241404715828a074482e82690601174e0108d99025236c46b4827d04fe37142b9813f1a8e051410382ef006a05540ba81b504d236fc6ca857f01920574140d06d049104a61408dc11b4604a40f28d78825309fc6e285731ad200846cc8145006a05540ba81b504d236fc6ca827b010e351c6ca80c90afe04fc6048c0d03aa07442a285ef0bd60bac6e182490ef61c643b7815d07ae085c01d8d3f003e032c25a8129083e02ca1d4c2691b2909fe6b4814520ee09fc6df81b520e509fe0108d9904fa36c46d1827f0de63704140cdc706a641e213fc0211b32061c2bf86c10aa6351c2e985ab073e204c34a88110e2a1db40108d990d82154c6a381870afe174c2d5839f10261a5440b871d0f4e169c140827f0d0a41ec39383a91b6d1c9e1b180390aea0e121d4cd47073e204c0108d99030e154c6058c0706be0da401583a907420dc424d87d10e4e1efc6dd85f91b8136ee3ff862d0afe302c2b786090bae177c2f28dc31af236ec6b3861b07b6103283dcd4707ce41ec6db835f00560dc283dc0211b3209f46d88c0906c600e42ba8387090e134c267862d1b8e0d4c387481388f211ec6db868f86c600e42ba83868ba700846cc86c10aa609f46d885d31b2a351c0a287f30e321ff440986950d1e11e423d852f1b6e0d8c01c857507120f9c6d184051b8217fc0f2862f1af2370c04382f70c5141e63318240a0ef35a46a380211b3241dc0ba81b51b7e154c360857f20f211e423d8db706c600e42ba8389070e0f9c1cf85ab1b461fcc3fb87190e3a1ff43c48dc720fa18b433186571b82370c37985d90bfd41e66b49077036a36fc2bf80211b321b042a981750d0a351c60490791b6e0d8c01c857520f6169c2d5862d073e0e1c24384d3099e371c1ad8710a0f704fc3f887f30e2a1c643b6874307ae000483d5079a0ee06d46df857f00423664360855302ea04fc6a3802b20f218b42d387f10fe61c5438c876d0e860f5c83dc00301ad41e66a3802b06d20d7c83b81b51b7e15fc0108d990d82154c0ba813f20f21c543b6815d20fa1e1c38c87a510260dbc83d8694a0fb36641608339048141ee83d8dc10de6368a83dc56f0c0e177c2f28dbaa0f30d7c2a987a30fe220441b885a70d2a0f9c2fa9078a0ef00846cc8db51b6e157483a8dbf0d8241da83cc60b1b8141de6cc81870afe08fc31685a70fee1c743c482c10e8f0ce411e47218e421d1a83ac14520e715a4838c03502a941be2f286068ba704fc6a380211b32032433d827b049a1de438a87a3102241bc6da8db706be1574015847b0d220dbc35d86c1073e36fc6e386690ba541be0108d9904f604fc33d8d47019209343bc87150fe21e140ba81b51b7e154c360857f0582169c19c862d048141b63b7906b90561dea834c16f0022075280ec4a505493fbe2688486804306c40a28db51b6e3fbc00480211a8e09941358d951b8a368c0a180c90cf611ec06b87410e2a1de412782eb05e207446bc4fef836236d46db814502aa099413585350a9e15bc6a38d951b8a368c6e080c908f6050c33d86f30d26204438a8779049e0bac17881d31af136d60a280390aea05526c3c5ef011a075a307c5eb03a9182e30585350c1d359e0a080410412057a5c4c737016320e43ab40af815e00440584b819ace2e045c2842f17112e06223843b170123ae15c82af057623aa484c2b3057a24226bfcfaf1fae0cec7f74d67889a110421a8ba69a83350480b4d5fa02a1b047db4a55807e15fc0af4a4994aa294c3458a489a83406c317901c9a7b34f46af8d7103f635d269ecd3d1ace07d46b04d3d840e07cc6c341d98bca07624e6c9cd1a7a35041068d7e9a7b08641078d34939b35d469e82111b69272e1a4882110461e622eac5d512ee27342cf89ca9b7741a41058dc3074a36ea834cd79074a35da2eac5d512fe16744be45d58b42168c4f945d38baa14cc2e950678cda090a47fc239044623fa832c51108e2133c25c5063830605dc6ac50618a22114c1ee8420a087144c821505f827e04f40a08e68a0bb17b40ea505b860a416637786ed0a99415e1c9839502e50f5e2bf816087a30f5c25083d0a0ab026c82745e98bd2179c27e505387c213f42f38426a0a3137c087504f91ae027c46f504d8fba16be41887c88b5b16bc29585aca09720c43ee504987b60fba3e1c145028e071a394c7290f85411e289839107ba114421050458a22115c821c391084941061c8851108ae108281fc51108ba14a281ec3dd080d40ee6b08d83030e3632314c5eb03b1189e314853d0c4d1d2e3ab88390e9540e60ea85ed0bde13f281bc57b0bba186281ac0eb025540ce03a83d2a063133415a86c6a04f0c6c813502f8c6a18c47ec502d85be043a815c50b097613fc28e50298a02111428f502781c6047a812c50b089e131c29050238a02142c2229021898e146280fc08909f9) (ReplayFast.packedGroup 6 0x51c0b941d182920742294c5110a5105be0a3816e82db051c0b6416b828e05aa244c47109111216238848487cb0d9c1f2438386c60e0a1c2c363070910862898420873b0d941ce41d78292075a0eac14903a9108e2898422883f144c20f44258a261092213c513084d355e0108d5684c7052c13151038656440a0ecc14903b141ce0a390729b0f05246c3503f89ae40fa81ac5152069455e019807682571454095448789a6121a8aac5f51f69121e2388486a2a70e4c25c515186d60ec28a7c4430bea40328a6c11d09de1032243c6a1090d452e06f9021898e142c08190e120414526263902b0eab1d543f35147805e01da8a2c5650d4a14fc2e651438a260e4425c514180ae0da41e7513f865603c4150513d88f632f289dc8350f731f943dc50e58a22439289cc0e9021d44de0ac8ee28f63202c24a87b107651476285851ca26b0acc35686c6a267133415e80650b4644c608190830d9144be2298406a25b143c06e811ea23710c488d4757891e1d5a895c5a30d911ebe41187aea253425436451278d660b5c37051258566448e35686c8a243117c33747ad8f7a1eb288fc0c1032e02fa88ec3db07e543f628790fc8eaf143c1a487950f3220e441187571042047c24c86c8a2370e341d95119828a09ba38fc0050fb21c7a855c50f2155183e0a4860ea22f0374080511580be040a6aec19d1ab91e86062873f8f421cfa889c74f0e751ef641c87bca223160c310428182920a02887c77f0f294436247848d0511120e2388482a11b11c48464ecf8fce3b063cf834a9013202c4044de59d8237941088ecea0773b2c0ce903aa217015c1ea510988b2410a883c0df050e062408150938a1e424a848c31701ba0d1484890a0a1a7143c111809b21a60d1a882d0a30f2d440e28a80f10255440625a84b3054143ce1ee84fc851709dc1458274a0e311c4879429fa0e209c42b9826c853b0a7425b829ea1d343a436150ff88de1a2c23f50fd823e43ee8488348a1f309441658270a137142c262850321353fbe2388fee8f1f20c43c750f788de0dac23e50f5805e024a3bfc8390efd435640f86c68f9f20e43e7849aa1530c6c85490d4a1e7135424350f18a22118c26b8528a1531d5c18490a88f3f1e843cf47c190161f02877c0610205146626184490a3143b623a84fca1d7407c00f50e9892a0eca873c6b30db943962308528a1c7125c07f50c98986112c28d47e38f2a1e7441c87e50eae1f8c864811ea15742ac06e87e7023e1d863d087608f03208c3c050e18fbe1d3e411874ea1bf17d480d50dd8d62436e357854ca127424c08f482f906220bc37d50bd8f2a1e7441c87e50eae1f8c08f84e70a3942ee28581150a361f6c41c80dd064642ea85ad0bd0ead1d7e3af90b5068d43661088f60a1af11c4243448386e6120a86ac0e32141434e3ce9097024143462b18606a19f11c424150cd8fca1f8a03fc395097101f603e800700fd432e1568348a193123c28e50c78b2e0aa437050c58d321a7c2a64225844a0d22861c25105fd430637583090df142fe1288300a17b20e43ed50bb8eae047a3e4c4c108de1f22838d07104d942e68158345216f1f8c85ac7e50f3942ce26e85c30dc142c635980f1215f094416682a0a15b1f6c81550ab898e1472854c8390f2a0d12853c39107a9429682586f8a14720c441750a18a1e0c5c08a811e8f97208c3e5509f88de12ec23f909da09a40aa3e4c47f02021f24418874ca1371be428e904ba09620ba84cc25105411a76238869d0bd2153284bc7e50ebd42563f187e51049424e1a290918eae20e43ca508f89a21212846c3730909422e15d84cd020542261f19040a10f021c30745918b26164425c46e3828e164c37150858a8e14f4023816ea10720943a9c7e50ea542062b18608a0ff052404381d69b7709f42c08dbaa0fb001c049507b89ba12e283cc5e11ad141de25b810ea0e716240d58714a0d302a402584b89b8b1d1440287669b871acc6dfc4dd0b921b7a6ddc13d02f208540ae4d99811607523d4c7d90f51365634887629ad30ff427e4d4787260f52606c3fb09f9076604381d8869b0d341214c0b872a007a604c35f08f60dba603c14b0a7a150c0b9801304c5206e0a58011003205cc29f82628dc7014c0b846db8db6128c37147f590361fd240cc5830bbe192431147138e26001240bc04d03aa14f40b947178e2e001240ac56f0c0d00860108d8b028a368c0ee81eb1af237040438280902718dc2d347ef8bda13f21c4c363080a0e223c8c35f0aba11ec1b8477990521de23aac1030e571cac3aa477b8d26035c3b6c7211031013e02784b88e4b0d8c1c4471d80a612e238dc7a7100a205a38ac04d02dd1a46414876c8ba7192c6e343d78a621c943f7430f8c0a074e2f085e309f905a62a6801f02d2153400f86b7025303cc15240218252067c0a290711a8e15cc6e28129033e36d42b483d1102600846cc8dbf0d82153c29987191af2074c6db802b06be05140b6816f0076013469f8083061e0f5c6d882971b2a032433d80050d22174c389430f84f2351c2b98dc50252067c6da856907a2204c0108d991b7e1b042a781d3061e36c414b87148e33067c0a2871902aa14cc29a906883a7067c0a28141028635e46ca871902aa14cc29a816d04a2074a38cc007001205bc29e81d487af0bbc6d1430f8252)) (q (ReplayFast.packedGroup 6 0x146a274c75d0f821d6c287809d071a126c274840c820313340805177a2ee40c293cc5c707a949de1f1801ea4eb13441ea527383aa17ac2f28674a4e300dc242526f8dd61be2936c085015949ae263851ca4d3053c2d487d90ed5499e27d8406a427484c8ac52658e621fe28edc3db081d03be26b91da81d703bc0755263897e132449d480d8a0a0dac40652618bfa1bea92fc6ad15ed49760ed81e903ce3c6a92dc1e103c63d7a92ccaf524ae29cc1908994a4af0c9418f89b48b0f131425f84cd12a516162c38585097149564ab84c717a9494e3da83f2a4a307840f38f02a49f34ac3798d30a49b1ab4574524b8d5a245a924c30120ba0bfa900c08724010f5e1eb876aa48f0e4422c83d4a48b113c28f52438636038c4118344a3ef47dc28e524186f6423a91fc4a10a51489691283cca47b0b443599218a4771a2c363523989ba170c1e65237a1461d62873c2d121cd00163d58004a46b022c00f47ff81161ffa8c2c251230948ce29887a2a463179440a522f8cca14a288ac2bd222948b634287e9206148ae04381d4a45311542115227808e451a912c0330e49488e1b384fca44309b4376921f8ae61a92167c2cf04760d7290ed0c9212a40aa90dc0630185486638090b2a42f1a7c36d521589fe146a909d0b5205548462df86daa41f1a2c8be520d84e209dc1298151011e007a905c3252413026c09152078bde02340ea5205894a128c1939098a4070c8c09052018a6a07528ffc06d00e6007a8fec153038517062dc85c10a9947ee2b591f98bbe15328fbd095206147d602f82bd204147ce38c82fe8fab1f543d4836ca36b02748da840ea3e3172437051ef89de0fca8f6c09d017d47ae04e811ca3d31f7c3a787db0efe037c081805704e207241238157050d41e61ef9079080d479e0aa800702dd40a602f9028a3cb171436d51e38ada0e128f0c07507090e761ce84b8a3bf02748b7480d88fa20341fb47238e4620928dcd1b9023947762b88380a3b7171c23183d4a3b3433428e51d789660f528eac391083d474e27683f2875f1fa43d783aea34b17d41f6d1a507d9474601b8382a39f024400f51cd806e472e2b88386a39313842e282e70dc1471e0268172a33b0e348ce503d88aa40f28e2d0b50a35470e2df854ca3830f7421351bf89c20b9c08751bd8aea1c928ddc08f015146e624b840ca36f0c8408a9158a36b13bc08e51b38bbe18228d8c047038546be01b8384a35b1d3c8bf51ab810a024a8bac45922e946a61c6809d22fe1ebc1d950e38f5e0ec21dac3b5076611ec87151a787e6469627686f4a2f7132c342848906d20ed48bd83b0a34700cc03c51a1808601e28cfc0dd233b0274415519b8f821d7203fc04b00fd46662018092a32f165c1d9508d89a242328cac4990d8d464e04a80bea32312cc370518f880e00dc1c3518da03e024a8c5c4cf0a5146262a6918787c2187420f518586020bfc3778d98a10745c48419122a3071c2481f516181da45828c0c08b0c1d45fe3ad87bf105545f68b89083206145ee24b86c1020545e60178093002201e28bbc68521ad448e15a9122a2eb0e44210517386d645928b8c0df056a040a8b7c38d081943a62ce90e8a2db15ac303516b87be13f2418c0f3106145a626c86ff0a51459e05887db0a39459627f868b20564136826847c901b1edc3e647298e522032075c0eb003d458e2638520a2c3094c06550d58ae20e123e4c3dd083d11fe260868b0a0e11fc3e485af093243528afc4ef0819457607580caa29b12243938276a297159c1c2412982c604a21d7c3af0d85441e3898740a1931a2c81850bd82061d3c85e43af892a0eba85ec7df0a4142ee128829ca13f12cc36f506382a6054439250538d661b7a81cc391079940a6158914a94ab00cc242490981e620e602484b8906303b400f47b38f7a1eca34ec2b1220d1a5e34b869c905714348a648298a1640a2411c50b21791f8e28587e29043052481c4817898e42ea405c4ff213d201e2899052900b142c86447ff8292205a3fec2b912111fee0c0906284ff050c13f47ed831229523f2c4d52059048628781208a43142c290424d82860932125c1430495093e0a1824e8493050c124415f827e057a0aec13f02b90db61af836c86df0d7c1b7437186be0dc2206c50d081911fe237847e88fb11bc23e451f8a16147a08ec50f0239048e287812288231434208440f8a1a103a0a7c13d029d1c8e3f287228fa720ac3e9471790561c5a3d2c82b0f491d0e41587428ecb20ac3b247eb90561ff23dbc80b0f6d1cf6405873c8937208c24d47e9904620823e8c8310fa11ed641887b48eef20c43bb44f3907213ca3c6c8390f191e4e3c988068fb31e4c3fd47ab8f261eaa39ac7d90e691cc63ec87308f1320143c44745900a1d12298c8290a611c4e41487128faf20a43ff45318fd214c23eac7ed0a611f4e3f5853089e71f5427947d18fae13ca24dc7d109351c8e3e9849a800b1c8c002515b8afe058609f81608a33142c28c515981c6047e287811e8a37142c28d448389a2120a818c6ad2061409e2879026a24f1384893508f88e2423a3c8c02b0f2136660a48d989b870b546e14715828e1c52843c149210d415e0a39056a0bb052482e4629829218a21c0c36307010e1e1b183868d0711d434140cb88ee032a0aac14502a905c60a3817082e7) (ReplayFast.packedGroup 6 0x4ad43a38d0709ea304c0f68215157a493c1858c5d186209a41808986842b4a3c60a8719210e305c10a8c2ca51f0864109908718b21c646354d0798261d1c6834c1386b6304a68fc5152596319e92b89a89827052428884b10a2a127c09d823d010e0b7c08781d103aa00bc0348c6d264d1d1e28a83510666319c3a392ef25aa08f23a3c35118ce145419987191a3e09b219ec09f13bd0a7e6958cf903da3172122c245266a304c19c85150e8e0cf49479317053d4a3e99b928f0a8a091427a933926770754182533998261d1c19e82450672145498b533798261d1c19e8339010e4b12947c245266a304c636928ea66b13d4999c14b02920c12998c08705011d1e1228c130672127c25885110a2a04ec0878747036609b4128814b18da13d419a8303010e07542a2928e991b323463d81e319d132360f081ed19191fb609f87ec8ef719ec3bd4c6d8962095c0654c1398260b7c6364c138e8e304c1718c6d8672144428a813a982731b460953258a7a075268fc4f50a2a4c941804c6d848a13d401a826502aa48041824c13867214443858cc318ba079c67c417798da330c0bb818103063174609931b1a3d091619c851506660912994c14903ae4c9e2a2801ea5d3076c626528f867214442588515093e04ec947810ea5b733a465081e91899340663d8ce903be328267eccf9192e07946954a1b8ae60552122c245143605d496d8c4f99fa34040ec8c7f03c2313c94cc035253133f60f281ed18fe313c66ac08703ae00d450fc53502a9091650d83390a22145466b8f450452328412282cb027509160ba8339095e12c466a8ccd054209143348ce525ca064c1348c4c94370ce42888515143633f466b92c1143d37160f581dd2651287e1868307143d33f67a282c925d1286e19c84af0a2212c428a849f067a04ec07b810f256a286c7a292e903520a9250dc33d095e12c466b8c27143606a40e082a519fa06cc61d8c4f04ee09b4014867f04c6155c063814f1b8a034250dc30714350cf619e9326a65f021c0e8532d806a0552995cecf20554ca668081d918fd4c9e66b8ca30682333a992c28d06694c8e2c4816ca64319ec127531f8022075296ac51525a94bb62c4856325d94c7608a912ca63715a40dd9318a5cb12bc288849f25c94c660188154a61f06bc987531784a20cd298ac7430e5d335666a8d06a6270704335824499ab335419d8cf8a6230f2c03d52f18b1205c27a2c51525e24c447a289c4a6234bc456b530f8b124c360238170a60f011c03b513181ba44c2971c51525b64c1c614d2e3151130862c7816c97ef05d46108c150326064461492fd17ed4afe25784b1257d4c2e026816aa60f2c1c96dd2db260d4c2604e8a7ca60f29dc28a831713314b2e28a899925962992982c40b206d0806982820103ee31fa982cca3041a31c285fc4f5217d4c0e2c492eca603011c0b752ff808e05aa97ec0470b1205ba927d24f19f14bee4c1832514314be650592f90646288297cc51513054bde97b8c1b0432324297bc20f041a30b297ac49f25e709a486b4d958da21a9264ecd95259d0cf619e8ca106763272633c51505ee0cca631d2f318ce080c6314c6798ce328a979cc2d1a06080465d52f18a2a4b6c4cc831b14c94bbe27a84af0962145418082a306694bb60b780170a994bae13482a2a5d328845188515062e260a973c03f258d3d161908b0698c7086410a8c1f1e8a318a633c20503fe309c7a28c66a5cb1b7c38552e386462712970c1a9008e163c0b752df84fa057296ec51506654b6e28a831d062a26d296cc03f02c14b5e16c82db00f94b561648334867b0cf419f8ccca5a718dc968c57b0b514b3e0208217258d4b360578c26a58b14549628334a5970c8453b52c98a26193c31352c78b02057a962d2b906654b0e2898515133229ae04e8a9e930f144c28a8987013a29aa960c2df02754afe16382a4a57313d495c52bd86220c0a95dc057254516c637086dd0b62431290ac4bb24294ae61288304a56f10e42904a1b8a2614544b9809d14354ad62898515015d4ace2d492b18fb21dd27f9c04301553e3631686269ed3163c38a4f458a261454045804d01653ca627086e083eb07d47b48f01041e3e320fac1f51fe607e479441f583ea080c7a252af80a6013421052ad8ade1832955c5e51b314aa61e18726881f184c21b840ea54f187c1cb841e86fb0f7422a860306fa101a952c3c70ace00cc1c352a3885e47b2406c4bd101949ee261927aa543130c29050b58916125c28d90b5023d0ebe264859d075d4a7e2df86de9d334a7c74c8e71030a356294fd29f02f206446b5529f9b3605ec769527f898a148493f87e09cd70e7c2e54d619ac2063c0c1819b1a953586735819502fa3582735ce6b1a9d4a7694e8f191d4a076c7ae529da53a07740f38e7ea53b3a3c0f08efaa53700c494cc56f02a94a5e11d82d906b94a56062873f0fcd4a4e2298528a52317ac83f528f80de4a36034801e9cd706247355129898a167c894851ca38f163c8e3528b888a113c4a3528989c6146a943c5c7248d4a16280851aa507029c052801ea503131c22580610a4243848b851078cf210643384361828e05140e24113804644b409184eb0226044401e849b01ae0d8488351778fd245da143c13f02860a1a93fc8090c85494e92987dca4fb1344923527b8a06))) (q (q (ReplayFast.packedGroup 6 0x2444097868b269a2db29a5c501269524464888b78a6ab13448bb4911826a24429a9c825219a4a123d0c04700f51b163f384450f410fa685185af0a1212fc345847d07d21b12826c43d06d6413428d491193ee24445f353518846109c1c8846ca69f01848bd51f38bfa1bda488c91123e62fca279c509098a147423791650d1613ca8f9c2c707ce47cc9a48685269b1424262934b8a3a28543ee5349a696435a8f9d34917b92a8e163832704a20d7414e91f304d913ce3ee90a30fb6143c28481150dd613cc1f4c3e90de92856222934292232fcc2228509098a14743ef874f15460b644888a572052259a488c911142a037488a4aa38a122a8c4b384c50a3a1f7c3f483e715e240c48bb8685269713448a6480788e21344847839121ae15c434d88070a992a8e28484c50a3a1f6c058934915ce48145515349888a4d1e28484c50a3a1f749a2c68b2687428c3da85090bfa469a9a0c72709114a162229284a67f05141365337822a4cda99ec0fb017d4ce60e782f4a66f026c090532786360c5c5635253a4a626d2869c1150612434a848c3092121441688286f68c87184c99387290c854cd622b84d70a2241148ea84f707c601fc05453278c26476a981c007001202a2853c4d708ae429a97cc09b063a43ec0914757822a0c5c3ab90fca5df0f6c04e811d23361032976d2dd1f154ba6510805f222a444c06252e58636037415d917d2062207441380b10f3e048c05a8348a5c70c1c84850fd822a0c5c87e52dd8a4e3dda8e9c4e523a5419635b839720c94b6e7f185271fa11d2e18b80dd263a1d2c84552d58bf217f459b5131899a44c2966cfa30a4e3eaa965c115062e0c1c8424efd9d22489c77e4f9b8d5a2b5a6fcccb51a3618dc6904de19c3a37840f08df89e0f3c1c7938f9b05e23efa783d2cb1e360bb478352cb85e60bbc7cb52c99e1e1b047a052c5a0c6072a961cd1f09aa435486b52c184ae4afe07280caa573052c0a382a29f773d647b1847b1c91394e7298fbb08f63f0295ac39500a9494e18b9252a51f010c017807aa4c7347c26a92628d8b11bc28287d0891b1b1424686caa4ef09dc136867f04c5498e86b857124e20e1292dc68524ab133c86b5253862626a2927c147260544562669114a2fb13348be5173898645ca841c4cd2105434e18e90d2a4731794956522783b6496a905c58724a94816071920aa2cb12ec8b25123899a448a8b8c4cd22e148060d49226a3cf133493141d1811607428e1c2c7240944be2678484a10b1d7c0904425884a108c1cc92768a33146422487e11012191a646c25102a6323281cc0b10a1e1bac8508115092613ca819c27704da19fc3524d03888a0fdc6819214a00b0d8c2424f459e6e3ddc0ee8fd09d970d8c1b3912e9d1f0d8c68f4e718de213f26e2d0031eea18cc8024d618c46109a67ec1b302a91fee462861310b506366b08cfd0ff639c40c68d6a9a63017c8104d2389be0d8c1b285c72065347e26a84849a0f140421683db24a64852681c7b70fc133f66b08d8d1d1e05ec7654cd786c60d9491c4ccd836a41d265bc4e108e60d9435980e90971328e450889706d622d2080c2bb0201323614e8165191341641804c7b88b240e263bc5b7238531c62c185e70a991bf61198c6c8def1bdc27286fc98db17dc3214c578fb602c404e8122989f139427890aa98930834622808705020e22622cc49189e31ec0f38c44989f07749744c49994231240f08c709837159436885d0982b001c5fdc01101250e2696d838903ce07b465b4389989207ac62b4177806e15b41c44151841a05440bb8ca1189207840f68c71266232da0bbc15102ee31340ee81eb188a4cc462b4177841a05440f381db25b64cc463d41518a2214540bb92c109ea14540a88bfb25720cd41814bfb82ee054410692dd17f63d1466b8c7f03ba328a5fdc4af0a2212c428a849f054a068c5fd415182a24cba5fdc10f027505460bb8151028a31b40438bfb003e15140ea4bfb8a2212c428a849f027601a40874a2f9b8a328a513cca31b8a335a0bbc17706a700d4900815482ef05dc01a81550ae615a4972856f19f905de27a8265060a05dc971835282ef127c6da848509ea09ac13283050a221454198828d059a1c2c106824502ee34c45168a270d1628ba5fbcc8503c2338250fcc9703c233e21a9ccd709ea0c0c627421580ae0312106c51309ea08541a9831106064b8c62c92bf256a083411d819f0c4e4bdc50f92c3184a078460a4a1f8a26189c97b92c3183508361a984f5042a0c4418192e318b20b1c95f92b5028e12bc25882a104aa4be450f8bf7041a31dc6228191191a064c5fd8c89210a4bb2106c4f506220c0c97c820d1a06011c0b78589199a0bbc4c34ccd999a33940c98c4c9a07340c0f08c0303223332681cc4d18d70bbc53b4a1f86a613d410a831106064b8c62c82c7257e4ad425784b10542287c13492f7006a05542b78abd06b6493a62cc5152596347c92b8323158d0d4e1a9821518d6144c28a92cc86a70854961835318b2084463f8c6b86a24b121a9d2c306a608549648cfc98b33244676820903c207946358c591a4630c60cf929886a708541a98c7f0e8e144c616c6570c4d0d4e10a83532589305e04e8a98982716240cf856923cd287e289858f02de18ac0038a1e8e8f08446814215a662304c67c8c131a56) (ReplayFast.packedGroup 6 0xf0496251bd807246f29c0c38307021c9c019856703954dfe1cc801ea6fb481c27e537b810a02a29bcc5350a6e1bc29bbc4891fde47d48d74a478272291a9bac16b02da01442c85373899e435c86a912e87ef052c12e816887e30fc427183f6a6e317e41198fb506b63d4a523ca4717d9452e1e0914aa6df12fc87f536d8c5a1c1a9b0c5e503ad28d6030805f14694d5e25184a505414d4e33e86f0a46f0e5403683d2a3630274206517d808601da8a2c95b06d62502523c139148d420e29a85430d49291e9b0917d0672045c1f381130bea451452383592106182c80d4a47a28a0ce408b81130bea4d848be83e7246e46c413b860b20363ed434586c112a6404c15e81b5148d46c630582331f15451619c8117022617d49b0917d07ce1aec8d8935306b20b648a290130b3e29429a9c6bb26c20f9c8be91b10672045c08985f5246e3ed49a9935726bd4d4e35d83e723621a149a9508385b21a2c4a98a47058e167c02f908315c94dae01783eea6d315c401b8724a36346c4895536182724d829b3c0dd23d544ee28483f722761bd29b0d17d0672045c1f381130bea48dc9b0860b1fc60d5c7c5936326cb079c75f536384d644ca9b0d2370672045c08985f522fa0f9c9a486850c163ed49a98aa326bf258415a8aeea6a717d4284935304063fc29a9c31126a604545995353a6a620b437a86eb16654d4e058912d12c14d0624f84fca46f45f435d8706a3ef48dc37a51f58ad615b424451b18a6e150c302517d8672045c3168139022545c61ca83d4933f134494343ef810e024a101c3ef1665044e08989f10406044c4b0899f17d944ce7f79340933f038c88b913314a20b64123875b133d44ce26686ad00be44cc8be920f17321a147f78bd8a29b02c4902512b8ad61a9288bc3251561267e9028ab0848f0ad435687e90f0240c41428685048e09c2488cf211e06079c74248178732109a101c11313e2044c10189608d3b026c558420382262fb40898203166613cc41680b10d3913ce28484f28d3b4c741f7c3231561080e08983e726ae2bba089c203122246c408984c507de2374280843d0a36239c35688dd0fbe1fa434e87dd07ce4d0c342868b229a238234ec2a905b2205a1f7d0230fbe1fa481886852246165c3a782b50d5a13148b8899f2502017c4bb42878fba13b43da83ee82274d7c81187df0fd240c48918685056a038c26287df0e9e040c356850b022611bc345849b07462e8a089c4c50d5a0ad42cb899f01c61f7c3a78103222e1f6c3bf82870162142c1f3811322560c94244872704ea091c34e8a0aa363080c48891b123ea131428084450a36239c3ee93430d0a1a2c7f788e0a3eb13148fb9353224640c42cb868501be0ad435684c50a02111481191f5133e26028fbc4c50a0247dc06f82b50d5a131428086850d163fbc222902323ea25e411d82d90b8e47a28d8d1b126bf131428084450a361f6c0589358a6bb46dc4935359a40a24128d8d0230fbe1fa489190310d0a3fbc26286ad056a165c342899f0fbe1d3c895868b01c6445452d499f8476267a895c4c5056a1f7c3a7911722e21ab407187db0efe0a1c058850b02260c94554499f85b247a240bd12b11a90ed68d881ca84070ed44748911076a205c10183e7133e0b1c8a6868526b1267e2628501133e1114030851b0fba1f7c3d7874f22f64d0c4d3481784063fbc342881726b30f9c9ab89b513fa1bac9ae48178d0a269c222902326861f72279c6eb26bd0ed64888203076a205c27983e726ae131428084450a364d363ed80b1204113ce81184450fba0f9c163914d0d0a4d5c28084f2a03b128c80e51b1a36201e240bc4c50a02111428d87e70e7e2b6c48b8061017e026c53243b584063fbc342881707694cde134829c902f0f9c9ab84c50a0214743ed80b1102e408649393370646241240bc501098a147422287dd07ce4d5c279d34326990ed61018fef0a02131428e87dd0d0a285457b420389e627ac10184f313a20ed447444f3840613cc28083e715d24d5c5c9843d102d13ce101902109e54d1e98e934689e713cc9ac83b5174513ce8b984f3162540861f3935715b6245c1dac0610769080e1019020a6bb0c2c84d52c9a5923cea101c203088a0f9c9ab935d13d54d7e1859260a6bb140440bc95b165a205c5544203888a080a9abc2c7064e4d2a101c2030a02131428e93570fb94d6e11580c4a6af4d144fe420384064d5a99bc927266e24129acc92709e625b29abc501098a14743f3873f120a4ba604d821f0181080e28084c50a3a1f7c3a782c707ce080c10d835104764d2c06e850125d2205c88a8a0aa68f048c04d8a7684071404262851d0fba1ed43ed80b1058e4d1c101935706ba3f5c7be831103d647be8f7912ca6af140416383e706aa4d2c9a6cb3f102e2af2101c4590a02131428e87e70e7e1f6c3de80b104054d2e12882ff04da46d60439356840703745e9809d236a048c0608203157948267eb8f3903ca4032810c44520422ba2826c5fd07e540869a38af696cf03749044911922204b4488812f16da24cc9a58501168a131421e851b0fbe1d3c3d787dd00c20ed45b3917b26862dda1dac4c50a0210f428d87df0e9e1ebc826836b076a0ec4360849720414d2e488812f16da13149a68b671fde1a149a58b76a69b2444097934d16ed4d5e01a8092a69b)) (q (ReplayFast.packedGroup 6 0x4e7459982cb11f609dc52882350572124c3ab809d0b2e167c6da8bcb18f62f9a87dd1e7273a43ec8fbd1f716662bbc854d0a917d947de1578aeea3e743f424c87b8a3cf4e748f3906395de0abc0719062a3cf040487d91458d0a43e287dd39d02020fd415c88fb14a10fd69ce83f517d9434e35b9152a0cb088c5585063a5f22ac2824c223046a2812820c09b0181295626a92c314aa043a81cc4d5258629544e543818ada0e024e5c0e905a6043a482d087060523ee074807505a64142419c509061a4982416c30d1f99201e07482cb021d0406523810127351f2e04d809d11f51ede1ed809d20c91d362cb86850d85124e08a831721f604821f6c4d708ae14a2080c10101de25b2080c0ef0202124c1f64643861a0d1a1f6c74d01de1edc1f686428f77167c24646438a1225444b383db013a10bc11c85f50c860fca1f6c7b707da135c35d84570e1214a23dcc9cb0d8d1ede080874d01de1edc4ad8951013a10bc11793450f711ede1f681010e9a142407783e70f96249c8ef87b705520abc15c84d7122e23d412885c718f64894831857104dd1ede28484d712b612fc3dd83490f2e1e642d787e908fa1edc24647bb844624122f7c5ef07c9040608085090e9a03bc897836912a2027421790490f761cfc4828223018104061f6845723161aec08087088f97045418b90c1105a02c43e5903882031d3407790d302011f4611188f682030fb426b90050e9a03bc08b8847124e040448b80e3055e4be44824101a4aa1a6c26b939f08e2144440384b70d6e04043e6d05909f91f2e1ec904102411ede1b4859718f50fb607791f312820fb4249c68b12b50fb622085fd23ce14244ad914508fa1f343e587b710660fb2248c09d07b614242878115062e1bac09084910eb2124c3e851f387ce4dca8efc31d1209434e8698904a34f1e7c89dc22f068d43de1b4912ea11702740605065885e1032518c44107b6477a3a6c0ef12710fd6117908a868b33bc65e81eb1a4904061f090650a9903be07783f50e9a28c415d80dd25f20bac117810121ee1a141a2910595ee1a2c574434584a20d1401a8274a1ef2af4845c30d0bfa44141a54c0b86ca302a844d0a30ded28c615d80dd08e2490492a912f0d0a0da497292f90a220f9c8c680930dca0214844834515ee2b8c2fe842f22750d161f383ef04a20bfc55e831106891c8e1288722904f1104062474d81de0aec06e83e725f24dcc3a68abc903f08bc062474d8576037497c874d0d162aa23a6c509099a207c3a685af151a43dc554481fa752422a406c30d23e51d463da90a3234d190e060873f0f7503be40680ef0c5a135c35d870916fe14a42fa845716c602745448447044e190a365c325151103be40683f501de0ad456b82bd05520ad43a88b6b01ba222c5bc8b7f1462118c34585c704a2135c1f3827126d20f3425386ca8ea3135c06e847124aa40143428ad70d9709441368145022e2dfc5188a890a12323404d93b70622048c2fe86e523ed03be40683f501de1b2a391c2c904e11b2e5b5850501ba143c3658f9b09ae2de45bf84630d161c8a365cb6b04a21b2a391c46f099a1c8a365c4d70a0a037426683e716f22dfc231868b103e1d343a8872b0b5e1cf4413847d0d960da42cb8c7b07a24aec5b1481f899a040c88a80571462171c16483d120c609b2391c81f0d8e0e2c39140ef901a495434280ef099a3e6c363881d266b02c43d9cad70ea7481454440ef89ae40145bf850916f2495434280dd099a143c08b8a8901361ecc363881d104a02c43a9811d02064454275805714621f3c1c580ee8f67222489783690d4e12544038b6307b610bc20687b32091201e920847109ae450c99a88310c3e0214403480d96960f9c9b98b6b16fe1a2c22085fd10194ee61648128a76f14449dad37d262d467e1c6919ea6e7133c9389372a7530184546522588ae0e4426b9225214d45062b685630799207e26686c7103e20942d7875308fa450408141018576037408043f5a7520fd415d80dd25f22af29d4d3a907e90406356831b02024ece3cc8348a7630c7453b53a985764244898c0dd25f229da1facb7f07ea4ea23d8c10322621ec43a853af846603129d4cb0716d60fa43ac93af26391246287849087eb495489783690d0a133c1fa47b98e7203021fac5fd0a12037435d93a90dea20b441a913b01621ee42148441085e0fd429484ef07b21c2408e8095169645d45b1449187b6027421792ef023a12443e88758a75f0c8c5445041812a41029d6c5c70ce54eae0ed8eaaa7531bac58347818d5a0abc363410185761fa43a78781224640c4080908b050a0a2433d80c927512aae118821d15554ea6127906d0fd94e9e114834aa74b0aec9d1c0dd25f14e8613b856b20651be634586f8868b14241868344a737291c849c117027520be3cb84f1105d0d161a2939b21254c5e182931706054e7e35190d6a73b291c5b9539b8f2e13c42fe882e8e3f1c7c3b953998736165297cc22325f14e5e18e8ab094df4e5c18e831714dd4e5e58083231501291e09a8a46a72b13dc21353938b2205c2738c5490a8a0d9c7384d618a820d942a283671ac14e46042907d01514e3e213865508414e360429384a22f445c577538b8032024a9c4c1b307514e1e07482a487d3143c08a86eb07d14e1602180a8a707018c47752c58786) (q (ReplayFast.packedGroup 6 0x43a4439887114ee026c0478091003e087c09480c1017a128c21c844b00ae2c9c9438b12a1d3037408a9203023a025404e8a9f07ba411c22a938f151a108c1c5844b00c2192c1d8836920793ee62628fb9217b40ac290934517c140361288c6b991a09b2551d3550fbd04f609a813d12ce145c09a8339022e04f40898aa3176e2bc49408b9d211a2f7481587db0162481455b4aa3827a31ac26287290fb602c435d85170e0e2adc9018aa3167131ae09e8bf287d3112c03090bc827b04d426286bb0a2e0fa409e8c6b0e521c1c3ed80b11546166e9ac8916888700ac3d2836c827b04d419c84c50a2e166c09e8c6b0e521f7c3f4900d21d240c42218adea1d31aec28b87070d0a4ddc7f7846d089e313a806c4c50e521f7c3f487dd251640c450a8ade827b166c1f484c50d76145c63587290e0e1f7c3f487af027a4234227900d206243a456d500d8d0a12242028401189f3f5c379900c827b131439487df0fd21f748518503251640c4574813d039a17dc37a86e5257a313a945c4c50e521a2c864c7db016244149028aa898d7113c26285210b361dfe3ed80b115ee1b9e9028abc8c8f100c1fe841e8b370fa435d85998a2e1c1c55143e98dce04d41f4928b27910fa637384c501ba166c39487db0fba1f7c05887b521461fa43d7874f0b32113c88a937105b20fa432393490d0a40c48748adb15be423c1b4877e87d3432456f83e9158d1666262859b0e521aec28b87070dce113c2cc93c10d0a1f743ed80b126864f2a2ccc2c7098a1ca43ed93cd089e1f9c39f87dd0b5e02c4281859921fe0d7410d80b118d64d1a9b8ca19236e28827dccfb90fb531ae9e580c518d603ec0ec9370a7972a5c9018b1aa78f28849018a0a9f7302c47d7d3c7167d1b9e09a86e7089e4f22373c4c527961ca43ef874f0f5e1fa43ed80b11f5e113c3739031158e480c53246e78d16191c84686e69f5f13149e587290fbe1ebc3f487db01621aec28b8707058e113c9e6835d04364f3c10690e91f5e16648468b1324062a327d7c4c50e52113c3f3873f0fba16bc28186bb08f243fc06280fb1f72334c7d7908307f24d4c27e53cf858e131439487db279a0d7406e87df0e9e44543d780b10d0a1a2c2cc908d21ae4d3c13b84a3094a0a940cf8a3aa79b0c449a353cb8b3604d44b653c9898a4d342904c6b8182031404d80fb1f5631ac7885347816203749a353c7a4062af2373d34f162646dc56d459ba04a166c3ed464795d246dc596459b8162166c08a8b3e8b37037408e809b15791666554920316590e8628184c508de43fc8b287cf005615542be83a107af16a41b681f18f4a1fca09ec44f098a1ca43f088090fba428c2d787770a0643fc8b2835f005617dc11986f50c8e07c437486e70b3e16642cd813d07ae053a9e2d08303a944a615e9128a787026c53a53c1858e4d22874c06121d14cf699e80fea77f17dc1198646a407045490153bd87ba11448ea53bb80c2030a944c75d01621f043ed928908194ede28992a721d9453654b914d0fb5146e21c85010a361f6c05887bd27350df61be87cca73b11541ee92a70a260e448c390ed0c060dd481e50ed8a9a4164876539b87b602748dc5345889642345d152038136480a12ec25d01954c762ce8518a1d712ac07390eaa24b167c89252e58ada1c92487c2af0576243a961c30721514aee3f18346a4c3112429052418f261dd291dc317144148960808a3ca3b347643ce51f781c60c6c09151f38296051c15351e7862e2c4a8d2c18125cd43f60a5814905fd42ae1c6842b076110463098410964314f430347518ea211242188b208ea32c2421b8b0e8887140c2628117022617d4221851b0ea21f72836c5470c0d409e18586fa9713140c855442d885a2bf254ec043003d207625f923a8eff14248d2477d880247423a5c22f06910a265c480c2850b027454e424f85760c5c26280dd263a1d2c87e80b10fb602ec2904111a1f6131439487e70f3e1f7c3f487db0efe02c435682af0636038c142881d204e0a24364834902461a1c08880410afe060c0fe824f20da057a069c27f01921df439080d301a200ac8b251d38446030a8cac44b01890d2e186822f0695190e18e82230c8543ee26287290fce1e7c3ee90a30fb61e342818115062e0c2487d51458b3a140c2fb82310a31422684487dca1f71bac17a834721c7077c37d50a984720d1a84bc30d22753b06186822f1d811d7e02680a8823f1d7c08f5085898a1ca2831c50726dd40e61b98d1e94df129c27e4a478a0e4302508c239013a4212412c44b25411e0e87187de850b1ab407182850f06433484b8a10903b1e0440e882501624334508d02709ce1472394c5030a3910463228729082120b624791948f8f17f48e988328eaf0c7455e469d857208d41a444c9898a0abc92143f585720abc5084101820204dc1fa44938926123c87e4493862e47ca1fad39d07ea2ccc2498aef055e42a2249c49302020f9c07484c905962952264c49317320fd45998a4714de4e7408083e717b214141b584c90d0a0b2c13b87270d3a0ae43608a51045e0c1c7e381b51eb11a761838fa089930454264847d0f8e02c434e812087eb4e74831849317324e740808a4707ce1aec8a283f505520ae4528903904a22f64136836b0e4e1c2c4168bec89274e748f391f70202137c87d868523ce) (ReplayFast.packedGroup 6 0x4dfc8c34fb9964e43ec5e94b598fce1cfc3ef87af01a62b4481c90710d0a347c1b180e1112a131456c8b5906fa3e6e0a581451f270b2c1364b59a0822a7a56ccd1f06d213540748431071a0ec41658fb4912b13145d188950e5243ec3ed8b1306fa2e34276885c9397112c2278b4490bf10e45ac484f99be0784641450f8a1e007a3a5cfe11e3e077c7b1450f80d2272a241c45f080d034e262850f0906034c3f3873f0a1e044c22592e9150d034e08980d30fb602c437ad2031511034e0708ad10596044c06986c382964cfa069c1510fba16bc08b86c302a2140c16580f704f21aec28b8b0716d61c2c87c825126de09b4069857319921a9437693b48d87024404782cb01d2458423884d5273e3a3c08d810f003e242435b9059160d143e0708ad102260b2c0749161011e024428746bd80d64142287cb4b1112222c828806b003d038635e80e3098a1d2c07043f584620d22070c6bd01c2044c2628ad116f20fd4237c44f0a410fd65bc87db016246dc5838091011e4b0426287df0fd244943ee90a30fb602c456c86ad01c6143c7c98b4b10be11bc3e7838b07ea13fc26f84c50d1645942fb86c306d21bd42cb83d30dca01ac03a9333109e007a7c9c7df0fd213142ce86c31f261a2c5bf4f9396d208cc28185f726392b66262908d15b21ca49308b4895b341c4342908d0d5a1f7c3f486c30b3a2d2a568c1130a2e424a483c2bb120d1bee281872920961bea566c7450f4d2b2627f847c90e311dc23a826290c70c5c961486187ba29bc21346bd81c2044c08b85170d7a04ea423c2411f211dfe28187290fba428c3a9c6eb0bee409a35ec6bd0d0a41c488246bd8d7a13143a94777861a17dc7f1475395ee2bc4394830d0bee422235ec4c515aa2b442818729089e17dc11987e7263a49fc39f8ac90c2203049de809d159507be183913a839b10e4845414d96d640ac3ed80b10ea5038608b8517022604ec070925f0d5a3e6c87d8ac7048a023c43084c50e521f9c3cf834b05521af426287290fce1e7c3ee87770d760c34117909b068e1b941888303039a07bc0a693c504ed038607084c50efe2bdc071874b855e0c6c411874a8eff044c5bf43f5a40a2a1a08dc471181a347a070c11301c2046c1d0c11121f62b1a08dc4c50e521f6c058811b236e2c1a08dc4c50e521f6c0588abf2406297a070c4c50e521f9c3cf81170a2e044c09d884705d605441d088610696044426287290fce1cfc3ef87e90fba16bc28183e705721dfc070811b21fe4594345887101a600ac361842907f203442aa87490e8a1eac3b3836d029e0eac431909b0dca13f46628cef04d2312a08dc0db0552131439487e70e7e1e7c1fa811b154701d482848718572131439487e70e7e1f7c3f487dd0b5e140c87f91650d16034c01586c301a215543a487450f561d9c1b6814f074a0eac4318f931d4609a47ea48638682031208dcad9045e0c342258347023603023bfc2b90c5a0f9c2878ae9098a1ca43ef87e90fba16bc3ed868b0efd21862388d1f20e20fec34284fd0dca2176186909a8743044c08b85170276131439487db0162211c31683e70a1e0e840718aa310ba217e9028a7e90bb054426287290fbe1fa43ee90a30a061aec28b84711a3e41c4846840107f6101434284fd0d861b942cb909b0dea1c2c5a5866f03ca112c8438f388743024404792c1098a1ca43f3873f0fbe1fa43ee85af0fb6140c1f3886310c2217442f801f0076039c7dc8acd21fe4594345802b0d8e1b0c2aa83a101c203443a087490e421c4c3d5878b012e0db415f844b223d0e8642f88630c5a0f9c28783a1033a168c4388ac9273a2b2a7dcc85f10c61ebc3f484c509aa347c838908d06fa0da43428ac915961b1c225838d05520ec47dac057021d211e0898517022e1d3607b813a8907112c290413d8b8e0f32094c3dd2451044e0948517026a0ce408b813d0c5a044c4a581290a2e04d419c8117027a18b408984c50a1e2124423896d0e521f6c3ef80b10f7a1fa47da924b122e038c9ae8aa312b60df44a88439013a467441589410716117c241837309a21d341e6437d88e2144c1ee8455254e0df2551c4c50e521f7c3f487dd0b5e1f6c3458aa29f6b04a409a896d1f723ed2806c51321e513b621c809d0f7a02c427884ed23713ee61938135108e2124163900d1437094413682710122286a7dac4c5269a1ca2551d1350eff0e84361448d9f563ed40f28f108253145c09a8339022e04f43168113098a04a42468adf177a4a0490e8729170e2a8c5d5448d8252037409e84c50efe1ca43ed87df0fce02c43d7874f0e7e44547dc848d211a418c94092051519418e56d8a652083087c22590409f73045c19b93c704760b641ae90e914ee4814563448d898a1ca43ef87e9091a48748649030891b131439487e70e7e1f7c3a787e90fba16bc06e886910d62ba4882916520c60da424680fb10e22b8c635c51307ba1154953903d0c0618048764871887247b2246c4c507d2040c2468adb00ae165c22f83d08eff04a4262877f217904a606e8517026a0ce408b813d0c5a044c26282c702522ef444f88a10e521f6c3ef80b10e9e4f2c88a8251064e31ac520412982520b3e1288327217e0c0417f84f9011e2082094d161058e037409e84c51f721ca43ed87df0fce02c49e687af0e9e1cfc88a93c7059e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c270811b171603a435982d72572234c5bf8757115e2f4a3abc0e908721e0c5f084ff0eae21a23c1cd1f20720da40878ba300ae130c1c6878325412e2e2438be115ee298681586e78fb602c43734905904a2e2a321c2d70d6603a495c84e1022e190c1ee845520c6412c48246438c862a7a52dc8b5115e2f12482d3b70b76180c36f85712079046e0e681350a2e1c2c411811a915f144c1ee845520c64a9c87685bb0c0622bc36f48698872147c81387da9047138407482d7021e1acc87c82510d3e024413682a30346055208dc1cd026a145c385890509f61bbc243811b029a21a4071831b116612ec41148b3916622d45e2939d1726130c411c823212d21a6435886915c6115495393b705c6431430182770aea40f242fc795212d05360a68ad68237073409a85170e16121c42f811b0636038c52d8c572055296e18690bc82372ba481587e70e7e046a42fc50310bd24160e681350a2e1c2c08b8487066a24140578a5b1c4a2b8c5e28a612159389608b83350a06389481587db0872409c84dc31b063a2992712cae92136027421c831b08be389285fd0bf2055296e281885f16c524164828a5a90bf1b2c204885f217f1f6c21c90268d971b2c56b50bd95d208bc21c831b068e409c3ca485fa056217c28f509b95d2426c5c950a98802121284dc0e3212710e404e84c3100a0e34415c7db25121ef4415508b900a10e45c6504184be31da7dcc5c50dc134c635886e097df16d437044ef889e08cc94a9024881f1ef405880a1023a13bc2074ae78dda1bbc63b90590d621b7a1fbc25f07ed28e60308a3894330c3485441cd9432073256cd0cd0e51286e26382ad2485286608b8517067204ea4aac5c907a921961b48ac8902f0f7440b459b8a0613fc5ef4599889e40a2167c4e72259073616781cd022e145c09d82c70b32286c193825106021bbc163859b003a49222cdc251053a059487e8c8d218a09ba02ec05d019e03fa0e6c2cf01a625543ed80b10b36034c16789550fb602c40e6844f15a1073606982cf12aa1f6c3f3873f01622b449d7805f039a282c9028a18839b034c16789550fce1cfc3ed84c701622b449d78061039a1f6c7dc80b110ca29849028a8d09ba1724823839108a202541ea8057107d21962438adb15c6219426e85c90722114488541cd84660732568cab7240a2bc24aad02b15b2258c2438ad1089e25524b1caa3089e258a56cc4c7204a1ca456c848717dd07363f3873f0399219e65284fc90cb03743f3873f0fbe1d3c41f8099012e4d6c08180ff05821e14062823310ce219457380cf019a1c4a41fc0dd0fce1cfc3ef874f267a040a167c2cf107d243628983dd08aa4a9c831904b21da16ec30186db115f15c42034891898e03743f3873f0fbe1d3c02f933d1a610b3e08b8517059e04ea41fc0d3022e145c09d890d2056224438082dd090e2b442148439178a0f74831904b208222bc55f883e95a340ac290851f098e140c4ac4891a0562a8c214843908962b441ee904b211222ac8468890a1134e741be8b8e921b045c28b813b01a61f6c3f3873f1f721c0416e890d07ba115482590630d864102831c6ef0c3a296a825c017003a0d940548420a0834a9c9db90c50b761b6a486c1170a2e04ec057890d08722b8c530c0b1240a2a7a486c7010f7a02c448680e3240a2a7c04e919d1c5e117c546490d921a0c445378ae304360732486c0b1204e29845b3890ca04f1ef4058809d0246048424b915e9f732d6457a4faf81ba048a5acc0b1240a2aea568cbcf129a2afe26387289547148428f84c70a0625a2537c70105ba0d7252dc51307ba115453787c894ab4be454b48fb893a127c9be47bb85be2a8a37ac0b10f6a47ba088c323157d034e06981130a2e045c09d86f502222af404d8223098a2ef43d9c501088a1474224c7e70e7e03021d0c50122ce480a088c6f502220e8426287290fce1e7c16587b3063a1a7407490fb1636288422488fb22e6295459647b3a1f629da088c6f50222131439487e70f3e0b2c9a58311212d044637a84c50e521f7485187b502222b7c22287c68deb2dfc26287bb0fb61f7405887b301621bd458347b38f6643e43428a1516ad1eee394851d0a022d52287c72920562caa276c30705710dfe2399222857308741a3411b88720274070c22f0181034e08d8ad101a6038427684c5112a1f7c3f487db01621aec10a850f1f5e43ec52d82b9228a0dfa15cc2b90f752b668158521089e2f6a276c11b15a2034c07084ed0d0a43e426288950fb602c452d8fae89db046c07080d315a2131444a87db01621aec10a8faf098a22543ee90a30b5e1f6c87d8b2d15920da4186909b0dee13b42f8903d1f71296e87d868b16592256394902b17c1112622488fb06fe43ec52d4449974643ec58942158596085487c825124410ebe90f826c86ff2c4c47d8a20842b43e41289083011e4cea08dc0e115a2034c08d84c5042a0dfc394926117e50dfe83886851a3e0da43ef83af17e643ec1bf8b38875f11241d7450f967243ec5f9437f8596458468f837f06c61354128808f04da36d40a2850e842b40e42628ba3173a1ca411c844f0fce1cfc26a80e905960854087411b898a046c39490bc82372d643ef87af01a62b4481c90710d0a347c1b180e1112a0dfc262808f08022b647dc85130236458434d86f10a8e) (ReplayFast.packedGroup 6 0x7400780928037006c0068092923b137426c846c846f08d411b8a82921b004c00c80ac920b18dc31e901891a31a443bc92d90a5a0932467cf850d823e42466c5510afe0eb431d85a8919315543f688b386da1e943b74497837a042403b43b3891e125c1d948af80c6110401040ff864e03fa455c17f25bd22562f681d6912314541bf4869898a1482363c4cd05761b1a432c4d90a5120fe2f285e10605206e20f8423073202a2402c04103fa057a1cec591073920062f6907e8ea7112c9dd4717888a4714902464587560db230dc9cb168611345b643af875e09c20e6c08f2491048608a8317024101760e6805d026a20948158b4b20722daa0e6c7db01620734901805d026a2a220e6c11b00ba04d4583414d8c3640ac02e81cd0872053481584390a06422c81c8bc48c37073402e84390c8a186c0f7c3170fce1e7c0f7461b8fce1e7c08d81cd0872017409a861a8c8b04d45b144e9862e17ca0e6c05d039a13a490a8bc520722f4c04b8b8c89d3046c02e8135039a13a43f3879f0c8a07bc5b146458fce1e7c08d805d026a073430dc4e9164a046c02e8135212e2bf2274cb27062e2d8a0e6c05d026a13a430d92150c8a073418b848716d5191630d921509d2046c2438b2c8c37017409a87db0162409c30d9203062e2a2230dc11b00ba04d43ed902727622c1a2ddc23524351466281851e89d3017408d80d3167a146421c84e88a33034c5e844e981a604d427485190b7517ce81385bb8fb6073228cd02709d30c5c5be44bf81ee0172245c015003602a2207d32724a50e3e25d8ac8852f0a5c17b881b180e075a1c5c6c3241903fe0a28c8c819b10d42744099897e483a04bc5031009017608d848b00ba121c4ad934d20550176245838b081e017408a80dd090e025c81287db0162047404e8095208e480c54f409797ba40ac3ed80b1023a025404e90471799017608d805d12824d34412405d81a6045c28b813b09160e2c207883f090e219408a80dd098e14843ed80b1023a026404b809d236e480c3f088090fbe1d3c3d783390b76040c07f8753174623444668be100ba13fc06687130e2e1e1440082c1046e16841d986450a320e3c2f9861a8ea70e2c207883f10ca131c29087dd2146140c3a94865898e20fc29087db0162480c55b483f889e112c5ce45bba4064ea2207c38b0916046c2dd84dd124e2ce4812844f0fce1cfc8468b2d09fe103c59390470722114404a80bf1122015c4aa8a20881f1f6c06e840f14ed16ee1c5811b0b7621a43f3873f124e2ce45898061275d16ee227844b161d0e2e1c587db205616ec8468895098e256a2ddc38b0fb62094815848b090e24ec263872917210e2e24581170a2e04ec08d80b1115616ec90191b7071648f4532438b871640ac4128b92871746dc90181150e021f7c3d7902101ba131c41f811d07ba115404a8421151a299425084b30716112c03082d1232e1b8241fd203022a0374535811c8b7722ac24581170a2e04ec08d85bb08be170c66b84dd107e0f749539047277a31ec923861d06ea0ddc8be938505ca006c86d9218907f20fc815891f163a131c95b483f88be045c28b813b0e0220fc48e809d087202bc717483f8162037441f920514ed20fe26387df0e9e1f742d7883f05520b94168810300be283241fc4dd0b861c0490c86db09661acc34283cd10ca2b022ddc8ab023616ec8158825161516ee08d89270236045c28b813b091616ec22a83dd098e03743808b13089601841f4883f1b8e0aa404a807d08421714321c4a1232116ee2dd86429157121c2454869904a1484263891a8c871ef405889271626467c59345bb8872112c584448b81a6122c321859b0b761f6c93589628c87034c245908d0b761f6c4b18825204a2e6a2ddc0d3023616ea245c11b01a6122c2cd85bb0fb640ac93589568b7702c459e92031575122e069811b091642342dd81170a2e04ec321851308e239c422a82c722c21b0c0478091003e0e648c38823a6a61bc43abc68104e1190e238900c8b772cf42dd80b10fb620945d045bba36e2bd2245c11b01a62f4421c8aa30fb602c459e809d022a047406e896a842b027404d8a9a839b027421c88690a42139c271848b0242466c8d8414d920a40e45e1411b839a04d4069811b029a08542dd882315ed16ee2438a6117c108560e680d3026a046c0a68823039a04d410a84870a06190c3f384e125820b8c361808f012216ea321d02b248a2f722ddc79f0e7e16ec18d90968b772bc4435822f089e007c06280e71f6908565bc88230a06113c28f93350fb505365f88bf516fa113c281851f0fce1e7c45790968237073409a80d30236053446788d317ea08545e98bf509c22dfc5c582d70ead08561ee845520c631ac9db85bb0c0615c433c86db05ce08f20a6c11b039a04d40698117029a03a4455821509c21acc16b84872572296c81587e70f3e24343218b62842b232c4648bd106fa0852455c0e90a0622ac2818b7d10d222be18e8aba91571acc16b825105420c44434414d839a04d406988af1156121c0a68b5920561ca4574848f063622ca5acc7e70f3e426c84b48ab9196232457a8bd106fa22ac5ac87da915f140c08b8409115e2f0424380af1c492f0628186cb10d122be5be8af5063621a2455d02b0e5222b44558bc1098642223c1c79f212d046e0e681350a2e)) (q (ReplayFast.packedGroup 6 0xd8c0078365002e135c09e846310810c4e18991b6a1c7038c4654e719ce2438a3c7c42b071a1e3a738c2eb08e6144473850e3912e22fc45284310986222c29087e70f3e13b442d4b899e423d940ef8fe294230c5487f484180ee0f3a41ec4cf200904f61b1836509ae118c09e478f822a0374977475989ba0b948f842f5908a018444940e385ea038c4528849117e10e417585450a92121c45a92150fb602c43788891109a124608a936681c7038c09a888a85eb038c09c888a81c7234c07191d9109a2e2445282f50612045418b8491107a4244508884085eb04dc071c0e3117d09162398e7081c747648f588d3109a0bd4071824510d50bd628183090dd60c5c08a90a121d21d643c790a321c60bd28f5cb89109147665c4812d109147162318cd69713234c8dc8b88a123136437f90e49713213406e8317022a42448748b89055a0adc45f886b10aa126c8e1c239118946e62a482eb0a8a1bc444851b7822a484a8d8c36306ce101a1bfc51106fd09161228cb6a19f135486751ad89f213d425c511b8986446a8d4cab1062a2cca107c20f14ed469e18b8b38a31303748c4519f83a643428cec5530756302283ec12727091eb6042907d24d910361c6836b07b642ac3d6840c98433b8c6108fe4a15b42b4081437787aa0f441bb8c0a9f7313f41fc918c89371acc16a849a89d71acc2e282d50dc1126e26c86ff1f710336066849b09d647aa8cdc09d086a0e3406e91ad12c5462626580612351070e0a3814503851c7625986af23110e7638e839c9037021440d51978d621abc33c91fb0ced1c5e28087168b9f009c2e75195978235928c8cec91c020824779428d851a3082814c445205109ce9a986f10d0209ca2d2c555074a18d41b681f10b4945ee2ef864f22d918262ef864f0c1145ce40d80aea29710048a5516781f6008c033516589720a549c9513b8afe44ea8afc57b0b521fc4348820b0fd945162bf8189227716a49588d66981b00dc606918c8d270504041803d0e250dc623d855901921a4c2fe8370a26b1f5c30c512d8cda1c42892c1890afe0eac013855911921fb42fc92b2a23f1fe42d24c0980563022468c0c911a120463488810a2171e44015847b113d44160de823c820f0114083807696430f0c5908078a1a70e7c20091aea183032499047338f561ccc0334fef806e0e147f78724a11f15fc7964cfd806233f2818c5ab24ca019a566c1b10db529560f885ac913f2b3406c47b1873e01e23bdc5e10c191d3623d802b01921dea353c0dd099a0aec2ce844d00c21ec2271c1bd00f90ece1d98962892b2ef424a894b09c62ecc09680d313b1138e24a81371295125619c8495057604c452a89d8892b2ecc842874d15be1f7c3a787af0fd22d5c15d86a709c62eac24a8b8700c2112c4b1917b10591d363ef87e916ae13343c092810d0a2e1c7f7911f17551a9e28b874c89c71f7c3a78b570fd20aec35d910b0592290488a8499103a2ef224ac7df0fd22d5c28b82bb01ee3fbc84786850ae240c43638adf0d4e125409d84d108e21f9c3cf87dd21461f6c3de88a1113e1454078910521a6450c0958ba9012a10e420684e307b213f482c8b1b21822ef2885cbbb22162b7c88fd21d1779442e81587dd21462eec5ab8bbd0d16291c58d832b2695441618891050691295606e8a54a20b088c54b50ff860e4ce287dc4dd0d660b548f850f989a201f2879c04d015943be0178078a1d703ac25c50e9822a0c2408f43f18bfa0fc2826c3db2099439e64d8c9904f6318268ec6330c7a347286dc2350185432627082e3021d42f6217939aa16301bc08750af80c246523e3c7dd0f6a111485187c6a15b1d3c9d9508b856e4e9a844c51d234e1f9a83dc48f0e5140e626e83d4a05f10643134fff94420c8c4c146458296051c14e45cf8aaa1912296c52d02c10ef625684a1096a129c2c281c1077a173a796c15f2562169a6e7cdcf202a0eac7ff4d799e5a0eac6bc4eaf87563aba816c0d3020140867f28f2104163b8a276c31509d9406617091e48823027c2084ab384462aca5bac10116e93ed6117822b046628aa712c50920992c86931838294cf14cc5904a5fa10645b2190ca6713120c8452f428385e6081c1418a5c993b100c305441381ca43aa1f2c5e908260f92646c66d0481322617d937c98af0cac85845cd8b9e1734359907a980f301c8178fcf0c5e3f42603cfd31fb618ec7ef4bcd979a49749138ef2979b3a2475381df1cf12f167f386c11fb92f060c881851cdd2e6e09380ae97231e243fb4b8b8046154c1d5847b06de07c42d54b6b83fe186256cc32705ba42ec35982512386439c370869f0b12322241acad910692d668ec8346968745ac2a64b1d8d6642ba029c05302dd2c3e7f18eab1617078c7904b09895612748164af588aa40f48c392a715d3180c2a64ac98d3e158c36d47d586be1f52560d1f50912435c20284d1235d2a8e2c487148e37157438d4a35946a4e0c49d45678ace0e1a38dc47b18121c6c34a46e3800e0552028c6e302e2014425c45d1878e1742532cc9d029d0026008800900f52986008800900ed157e2af8029029d296e2ab814e91a309ec4684a0d82f2053a2e8c5670ba1272e26b852892c7132c877476d808649b2349c0c908f619ec06a876d0d250dc606a8acd06e1034606480d092b736b41d58fcc92ab) (ReplayFast.packedGroup 6 0x5e45328c8f0cae3252715ce2918aa07946214e2983da07846454e27986e03ec6004e13986a03ec5fe4dc1893a4d02687c581259e1866920861890372344396475f97762d5a20bc66d08d90a3e1a88127066a0a3c0938b9b082e1d7c2938d830cae343c27d881a9a1f0a3c6c18657024e2e6c1a8841b262e481c20f4b858a6614d4311475f851e049c1a8813b0e16138416b80e9024e389a1a6cd090756343a148c44b089e2e12147c12706a20cd45cd875f051e0d4414842d388e213f2147c28f024e0d4409d82d31c260d32147c351024e1d7c147813b01d22e6c20a851309fa1274713428f86a20a3c11e4417824e0d44199428f824e0d4414781b1033e105c25184a505460be41994417851e06c4093875f17360d44120845b027603a420b4497802e007405444179c4e04ea147cb9b0ebe105c6e084971c520a3c0e38299053646b2714c1270ebe0d4425184a50a4604ec1698e290665125e3af812726060d445cd80431c56042c0938b9b06a24c0c3af80431c5603a424b8e269c5704ec22b80788523116c120428f851e0a448d64e13824e0d4419a8b9b0ebe116c09d80e906661054289823d05a6389c24e84a31c5213f26f4c447089e2e0a3afc12706a20ccc19a8de91c2604ec29484a3094a09443af4e2985f21d7a709c12706a20cd419982511c25106e28984a7083613f2709c12706a20cd46f48e1301d2389a5ddc4951775389e9c6810e9c2703a409384a30ebf0a8c042875e9bd7022c0544de986a2049c19a82c9047937060938b9b06a2360c33586531b824c0c6f484fb06660fbc98b4de9824e360c335865310362e6a6e0c3dd1035366e00980190151360e1a882409ad7391c6c080fb1e21358e293846c9ac31acc19a4d2385f613f2142c09b0509340e0508cb788b645a2604c3ab1b81220600e8017015221ca42cd1c31102089c42c436f87560dba4e0c65f0c152326042841921e51c6e015871a8643103c19048a5804e23221f4c4cb07d113a628484e89123022c83e474d8aba1d32446c55d181121561b3885490e73584050408d811a17ba435cecb0141091e06f824687170b241c541698c8a05a2431c5011a052186289886090bb4b149c04855a0960282426c1150a060c2495d47fb81f6019a2f9c03702ee101493a91e28a3f18c4578451b8a36147c81d8199032e35aa28fc51b1ac63b1c0cd8ed28a37146c28f81810306366a28fc51b1b0606247a8451b82fe061c0c28d8c89d310bc82644918d661c1a112c2251dda08146f5422583fe07f4718413d9d9a3e1c10b8e088243270c4dd868b1381045e25990388227089445e40a1822e04840508139022622fa08bc121022e028435d88a50a92007429c8017092213a4443887f107a1a9443d868b020202ac43b809d1c6e1c2423081371c5a04f421a887489d3124445f8491024202840808137107a048408b80a1114a007400b80ab10920aec2a486bb0a721a941b1800f06ca005c04e919b114222d444b822f1c26135c22e83cf092e382a248c0a101a604862488121117d1246098884c82432134097812086ff1ab406f87ce849f09a42444121909a348c09080a1200a13441b18d1f003a005c05691031092225c940886a8243028444588b511a62244372885d0141038e431888c8167094416383ae81430284090884c81430284445813901c5028646580e30a22028465b8121114a151400e8539002e02cc31680ab013a10ec469824f114218142fa8e290a4e38ca127c849001e005c127845d112e01e403085271a85093e1b183670a8a14e430384068167144465b8849118a471424d889710aa0adc8cd40a190d6216c45280a106360ce400b854102e6007409080b301c6151431583351c4e37a4105837f20ba37ca071c0e3117d048607184e8823306640c98d4e81c7048446588a501c6093c469884d0a0610e4450885b092217cc192886b247a225c26190930232146a248c43911160c742f9424f8a2e11a400b801d015622942a285410c42093c21c87fb1c55038e465812111a604bc44585390a8a038c302851708d20ce4450870d229e2312071c12f1116229407188730a0610e428f84910fbe1d3c1b18365114204b442484c710d6037c156902912c6040c42a889700ae1714738c4dd07a5335e1118319219504866918121023604b4426424f813a093a090c84919ae39c46918017003a225c0908e71104a04bc43587df0e9e037c4b182ad1115335e4658e7119ae145c2a28539025e1c3430388c521b63f8c469830d1115436e2fb88d29ce3348c08d884c9a47038c4394cd788be335a461c47b1cb5212e02f90da8923007400b8121815a440a071c0e30242232a112c68b114d04860908139117e089442588a511a642143ed88490162124245ac8b50d16234a454c8a90d16230a431c68b1125212e09a812090833c7477f81e71d051a7678b8ef903ce39f2127c09f10950896426812f0243093c44588a5044a231404e812101621e544314225844a2134274c131117d10de1578348844b222c4528225087204b4274884c844b2124871888b0576093c462888b21c6131445284370a421f9c3cf885b062a0892127d0e31ce2222c4528841049e348c26284390a421f9c42a879f0d3a04b418b884c849f21248dc888b21c62104127884c90832104738813d117d210609b88be827b))) (q (q (ReplayFast.packedGroup 6 0x1b04409424982fe09ec0aec58102b90586293870a82af07c42d4413398f2092c186824b026630cc63c816118de055c62184f908e207ac1858c8b02ee3204124826504d60c14649847b15fd092663c824b0266055c621830b186613e4255849d18ea0924643931b17f2043c07d827f058a2462124c47102c231bc63c813302ae310c40d81eb191605dc6408175028a129c24e85970aaa092454e81a31832317c2bf8a0d0eea1f64176839f079a16a4201855d8c5a182a176c81b02ea058463781571886051454e8c190346317c506876f0f4a11c463c81eb191605dc64082ed074a320c201860b0cc23252176c47102c231bc63c813302ae310c0f58c8b02ee3204125830b186613e457c888d058b0c141348c928493165c63a8c3302ae310c255849d17f2043c1b880fb049224a2125cc7902c231bc1768c3302ae310c23881771902092c132826b18e61d34649424b82ae310c94c813318f2058463784a9095631d41a0824b04d231cc16281a318be0a8c13d8ad4858b30cc0998c7902c231bc63a8341095612745fc810f01f624da125cc7902c231bc63a834108e205dc640815718864a640998c3309561274649871b08f61574497810f02ea058463781571886051454e931b034630646438c5f0d8228344088694826730cc0ab8c43049609a464988ef058a1c6c3908c8108f6051423884ab093a25640878133153a27a460c809b154d1c8663c816118de11c40bb82ec8e3731d40b08c6f02ae310c0a2847101f62fe454e8c190e36320434783c30172320a38dcc9318f2058463782ed02c231bc0ab8c43028a03ec5fc8a9d183202e464180f708064c6c8bc8c87073e1b0438d42c5992623bc63a833918f2055c62184f908e212a424e86f31916325494c8177190211ec13f80fb17f206ec1aa8c870dbe0c2c18186c1165109fe0ab8c4318f21bcc645847102ee320423d802b253205d464a80d90e921c843d5878b0f220b141f386c10c16196c643424b986623bc63a833902c231bc0ab8c43028a11d42388c7314ae05d412583af0d760b143c287870d221d0c068802317f22a740d181bb1832317c5068c86849705d44778c7518f2058463781571886051407d8bf9153a068c0dd8c1918be321c13d8a0d0ede41ac125827e94af23bc0ab8c43075209c2477c2d9103705846378c7902ae310c94c82ed83d6322a125c2ed049631f23fdc4ab093a043a1b8c471094e12741e983d5080246f20b0c15718860dc41d48a5717f2055c62183711866008c0ba819f036206d462f8c75190e00fc2bf881b19020eac3fd872d0d22058413d826918e5206e01f8157188630cc01184710d1e0e7c13487fb103631ca1b8cc9302ae310c4778c7503620dc483a8c8686e330cc0ab8c4311de31d40d88db5190211ec52b8bf90046304c07b9299191609941b88c729827129c24e8a570b2e0f4c5fc8471146923be52b8bf91866008c0ab8c4308e212ac24e82a901f6043c4778175033e06d462f8c87007e15fc2a986c117163204347839f206123be52b8bf901f6055c62184711b6a320423d88ef030a067462f8c13190d295e6198a5718ea055c62181b308e212a424e8cfd263636d42998573190e320464986df08f61b0452581872602317a52bc157188606cc1358c93186633f46da856f04ca32046458c7918e61bcc3a64a0d8afe2012452c55702fa15fc2d4477d8f2211044464625873e01f22b3c1ff234914ae2c1856682af055c2958241192a14ac3318624849311c41244769875622920abc52b02ae0d5c63a4765893a198c917456788ea11cc2b191f884970d5464a41578a5638c42b38c7909ee129c0ab833b18fa32541478c8d0841055e0ab8c5f0496323c9708bf90b1e051c154847508e6129c254849d0c4a177c2a685630ad615b46438c930dbe32041e986c107562d1a312ce2918f1159e2b38c948c2b177c3124567849630b4647424b992a1844125835b0ec9092e3b48c9504962fe40c88a45141618543098a570ace19a4643424b8ed232540ab8c5f26021624643819318f2291450586130496295a3b4cc9502ae317c0d58c8702ea06a42bd85670c5a18d43178c831916129c24e852708d211ac1ff83d28ecb13dc2538c8d083d159e2ab8c7908e22fe40128a5b0ed61f642d385a90d820e7c1d683ab1926320c64091dd07fe38a2125c6631c5109261cf83ab075a32043be8c8282af11c4125815704920a3c295c52b18f1092663c82490a57079c63742498ace09242958c81005a30640ab83511c59159e0bc82490a5632040168c1914ca323c0ab8bf9016e02d46418c6f0ab70d4432c82408a5b070411e452b8ed61f643b4873102f211c401b852d190614ac64392a50ace2fe41cf8025007e1fec619452d806e11c48a58401190e4da41c1857f19260e7c36085aa8a5711c40bb8c8b006e15fc31d85a90b4e0e7c36091cb1925092612484710495055e2388157049715842ad8c8102ee322a0abc1570ede1d94124ca0d005230ca0abcc7d04fa05e423881570ef21d8c124915b02c2321c2958a0d005a009464092a517f109260bc8471000200fc5068a5b17f2158464392a51901055e63c8c7d04fa12a415484ab02ae0a940bc84f908ea11dc181826318e60bb4124824b000614b2718c35b19292a76017847308ee021454e4e2d847a09040e08c870aae) (ReplayFast.packedGroup 6 0x10bc0308fd71b5a148c48490ee89c702bc711904f131e271c11180611eca138c6d64a239446026c9844a239372027c4c4478f96a62d1c3c78b5e93ab01f45118dac93934894526485d95ba040457544eb969e04045b743379762471442e813904063f0c19b923d05a23eac09a8e3706a246e427585c509a63f749c08fcd13922a445c1809b12b63a1c71149c997b20dac5cc485d827227541018fc3066e48f416889c91f5604d471b8351237211042758fd709a6217477e51c58272470e4f8902da05a2faa8dcc07d1b5a065c478913780c228da49ec06312793bf677e89e2934725ec02f8dad12f6268c4c892ff226d46de0808b5696eb2dd45a84a7b94f60404542492b9256040449a51a784123b8a8b7d16f128940b68168bb291df07cc0fb81f911dd46962348ba508763f5a84ac46d170611347eb50939702119c7eb4bb19762424c3058fe280cb01948d2898300be42528d2ca2311b501968c4923b23ce019484a5189944624e2849d0932312465e4fb91a716f1424e1998fc3232e469484989c2a34b17d44ec5197a31e17d48498b7ea31f2d5c18b8b1aa3130ccc7e14be5866604447e14bb1827225263058fe312922f942fc8bb0a2df04044ae516d8aa2423a89fc333227d457e29b85430c0d25962f686f0876b00bc1da49498bee17f45d64947929225942fe8946929317dc2fc8948a297452c2fb85f916a9452e5bb85fd16a144a68a5834f2251453e1038ef2a2973eac1aa8f9e94d7026c535513f84063f0a511c06100be288a894c3591f8513ae38084eaa21f1c14878510d813e10aa87fd39713e123be7f288ef1c45168e2d18b94a1e71b047ae49078446281a157c2af120d43a611c8223156d1ee635682af0f710dde2e0845d23fe0dda3e0cae9080d1d763e0875ca1c7018403188f4909b0c5c4264b6b8b022daa1f2c4f707c903fe16480fe884b322c212478b8d3e1e2a155c33905550dbe2aa836ea19718d486548cd83122332207c6ed081d1e1e2b58786858b192c16247858aca1e1286dc03722952bd61ee8af4a1b306248af471d8d621c72209c4b108250dfe266837e91a3061446850cb84224c12858c4352311264e11c8992a14b302c1ea416582ca0a7284ac927062e23a2849cabd062a2cfa83ec40b042e343a3e0c7c10855085610a89dd932a027c4ee504d80c210d4062504b84ae457281dc251227d10ae1ed842aa07325a41568af281e703cc0b182a2885710ac8b749a993520c644cc5035921a40d2818c05f00c228ec24d8ada8207017c15b8102a05319647eb4b43a0b22d0a59cc6b121ba41648b54613967229dc3098b269fff1acc16686de9ea3443c8864f2d8842028225ec1d30c0d103625e842b08193bf61b58fcc9ddb088c5564edf863a08745ac45b1a1ba16c2769c319057131ee2e184dd18f5014e02982a29d9f114c3e44053897216440294ecb8bf217dc5dc4ab384722aca597ce0121b23bca40dc81b1c012c7e1fc84fc8b4b15ec2d24b0da14a1ca24c9c22313251d463a88b2f0ea22c343a88433163d3b1e0308435018510461c684108d6b1ad41504e91a6a211a2746c4fb06013a1e98191a09c6f38dc7b283511f8538de1aa8e368823089c20843f5898a0fd2740c315057139d602188169c6f0d6c7ab4ae98c022ba23c0d0950f0138c62b485730dbd38b699889109c53117c9d64a2d8e0e0d72429d115093244a21fac46f216e0fd21cec5c514590a6e11c8ece822f117c08b429985320a6c1ce4293852a0a4c1ce485197a6184c55e418d828a051c1b083d1031a214422588529b2b44bc200918a992705f47684c8f9b5a3aac0ca8fdc8d3b1a7464981e1191d324e6498ea29a4b0b6494c4d2183c23bda689cd8503c235c2688c4a10946165264acf1d040a37c2649c69d03ba3a32647cf1703b63d6a488c911191e4eac7b24c8fa4a2077474a4c8b86ca0d9c20f80a0979b2f346458c8f03ba07ac7404c8f9d22079473a4c8b979a49740f68efc990f06e483a4c8384ae0c02640c41f18fb4604903842098f331e474b8f0b03b63d3263ccc791de2079c73b4c7983c207747434c758cea160c33c4203840627c2639c1fd1d8531be043932898bf0f74953497780c225da224c44f08924092489c591260123ae7ff8a0a8d7b4bec505468381ce1af2207c2590d05045e90c85c3022d0c8609688f68223103c1908111063e0c944d5411182222672155ca0f11d60adc155891298870b7c8584a2d8e02479411d91970dc1285e04580ac941f283c47688eb11e5283e50b8a0f056a28b250bc2ad11d6285a619c6530cb20f52616ca8d063a27421ffc56f19fa0ffc3478db5036a0f5260cc4d30971161e9058587097613044ae42f39f863e641798f20982701948a44bf986462ae2553c00b00f5295e020857f03fa3cb2506c9b1062a2652477d1c71dc522ae10482111dbd206e76482171ec1204e22983dd231d204640886330c7e344a408cd210c7234423d5c2e30dbd1e2e170929e8f0f11d423886a48f0b11d42388d948e9b042403e415d83fe057238fc0410e3d1c863908d1a8e9330fc692847b1a151c8669286c119a109260ff82488e3709ec5784473829211d423985e50ade153234ac18314190a360d0828c85db1e243b841fb83f622aa162c5df22d909fe23884a7093a4b941c0803307a9092e2bd85530332)) (q (ReplayFast.packedGroup 6 0x7a47554081888a0a42002c0531b5a1f3401a885d199a3f740408175031206741d48db502aa3b8c7d58fe71f9a14cc38c826506be009c38a8f211f3239747118141010603248ce803d000902066d685171fc616f41cf8ccd1fba154401a83ef01263c840428e23007a2374771857f228a08246b3862d0ee61dd439a87d90b56020431d8fd6810300d404980810a2e11a420480d30145237601a80930022067c0aa88ab8a6605ba2dec7271f9a33347ee8551006a0fbc0498f21010a176c71185bd016e3f5a2dec46d08ca18b432c85bd08123f943f8857b042244d242ec7cd006a0fbc5c448578ace49045b547cd9d563f8c67a8cf903c60f84790478f816e388a365c62f25a116f6316866b0cb23f747f283ab25a1169e0fb81f31c463b8c0d18f688acb022c41044eb8ade33f21d1c6650c150d0e1d2836c842715b48d7416384fa456a029c05302c6084c168933125322442168ccf519f20f845c44213827208f2102c0b51c45058e0298163040a04c410982d102720d0c22d85290942461c1d1860d0b7a15bc33b908712210e8e5c48c7d0ce90cae0e992ac85a3084c168431f81763f5a109d0f10c5a04c411d83a3063e084c7f186650a52128c252832b05924262109c3e51e42084c9c88e22874743c4098831f1f860e8c7f186650cbe20fc3068fd71fba15b461683a51f990e8e7e183e51e4230b40f183a287cb33d467c83e1810e20821d1ceab0e4e0e8a18fd0f10c5a04dc67a8cf9051e32247118f2104263f8c33289091fad084e0f18eab036606d40cf87271b5a3f74771895b0aa24512102c053027213ac7b28053026208141f680af1c46288c4c9821321f623b4559421382620fb40578e230426288a102c4eb1eca21640b18053026233d467c9093063e1e3c10290fd0d96169c26c86b305aa1b7437085650b6e416427e830107c24102102d09310b204c467a8cf910ba136443286b305aa1b7437085650b6e0814711848b082a1f32102c56519ea33e410284fd1a461bbc82c8f210c46051c4558856840b33e41f083e307ca3f9484082051fc618cc541485d8b4e27123c7d0e91ec91b2e4c48227137d169e5ba822714f513ae029813904810e8e0d981b5066d0c7e029831f02620caa1a1c0af1446388a195c3351f861b2c4e2431f8262084e19c83351f86426c4d4405380a6058c10982df865646148814219873e1192109c053025e2dcc0298213043204b41708fab15de0ab44b042139292014c1098219a09208f47b2421384323eac096821284330b7c316821905a308bc7b24219855205d46798cf7043606f40d881bf034e36b47558fdd1dc600fc01285570afe296c3b1876b0d221f648ad87ed0b4e16a418c83ab075a0e8c1a187950f2e0dfc3da894507e2257a109c90f12ba0ab457541fda556388a029c163129208647b28cf519f207f409d821305a20cd4074805309d6088c46e42d19322088c4de41fd84321e3c0fe832706ba0b4481641fd84321e3c09a831f1f860d7442e82e503f9217642e832511bb2a440808aac863f08643c781351eca0c4489488dd03fa171455888ef1e42026c71180af2556441a0fec31f0b8613740fe8e23260602bc8be924691bb3d9442e916f056a087c556478f9322087c7b242198432084c1478e2313e2026c4f882190276084c3c780e919ea33e45488101155a014e6b082d709c2472412880528f1f0cd41094219843608ec09a835706a238dc18f8fab21fa08643c7923d14a240b447182bd13d91e3e3c7832515dd1e3e4d188e28433216c502821911fa0ac453142139f8643fc5b941fd9eca07f47e1835d05a2084a0feccf519f20c44193912926ea3b8c0fe817f140908664c88a9102022b645564213956208641098c20852b11ec51a4163852a04c40b1443f8d3e1c9218fc43f00fa36b402f91368487298487a416384860a543c78f6511ba0c7c0978e23025a419454081fd0172088404f80b51dc63f5c5148b5b1b5a058c22c90ee8f1f0a543c788dd925246a446e4929825e2dca46ec1271f851e3e14a8243156204b471188dd0f1e242605b91791b591e3e7eb86591fca08443c748dd9c46027c5e58e2322ea11646c38fd71e4202dc1048dad24023b8a21fc07d11e224f46d6433792b63f72121c29502620cdc14a812f04862db455588dc8487090c7eb843f072204bc48491a91f86049c711904308420f846c38ab10c463c842c791a6887f10fc84a431f825e0c7a21fc43f1bd124262238b4e848711b40978cf5063e03c409682430d6624748a14243863e24245558f65048625845f582bb05923eaa484ca81044e23761208f64863f0cbc18f8fc28f1f4cbc790433788d23f5c19b8bad085e2f1a19bc4691fae111c8d2431f96662bbc18f8ab0852b2ec419b913f026e43c45f28279052a126c03e8dad206201f46d690e312810a5689f8be5052a23743c748ed82022eea46ec3331f86463c18e810115751e3e87881370f1e126c03e89d51b5a24a403188ec8f1f43c409b892b236e2d4c5818b470f1e110422d8fd6852b04dc14a44e39212237403188d4852b43c44e283331f8627644bb845b015e138c71186b3209e283415d8fab052a3b8c109899892ef43c461684411fad138e0578e23209e138c24d807d1b5a242602f897689c702bc711904f19ea33e44ee82bb1f56138c04f898d1316) (q (ReplayFast.packedGroup 6 0x18647ad48dd875629542e7446d873e11b241cc045107107ce0f99190919b077c6b948b389a61374347481788d6205c23648a59c4e332a44fcf0b1f4e078c74b4891876a41a242ec44d1bd1200e40191951da1200e401817b17823a5a401cd5302f2365a38ac3dd255d05b638a816d1f4a05e475247f59d52078c78e47ef8fde3f1c1d68da08fdf0e941d38da48fd711042228a368fa71f4c7ec46e39aa6369c0f18d7282db05b438a46878d0e3f420becf131d3e078c7df416d830e05f474b416b82da05ac29986e28faf05ac0b68011264919363268edc8fa73a940f18f188f9b0a144cb477b9bbe078c6f8407f80fe49b239ac47118311c5676d8e6f03263b42343cf1703c63a8a326ce6f03c63b0a30cc0b71c0108de83a815505ba485a110c619044208da30cc907145517fe117821f045627fa2d5c5750b550ed628a90ea83ef03ac09541f383ee37c40f98de683ef07dc63941fd83fa368c05c8d3a83970ed40e545cd80624c1a027cecf09424a4a025c0ab0096013a2d5c039090e0e1a2d3d363237915667708ed708f638ea221c5d920f9012e02580aa824f049c09d440b99de336423d8c3687cb25bc5028a01217e280a1ddcc9503f207dc70f42f3808e00bc1dd42d191223efa0f8c561005a0db40f888a4851b1fbc6cc4205873e0e120fec0bb016a38620abc5810c324b9a051c14920b22252020c0fb01a1001600280410146177c3278b850c0d001600280a300823f8c1028fdd0aa20f9c8438f210282176c0ab8eab05a205d41d48db51fce3f341af828d1b5a4b84771857f03f90a360ba8db51f9a06240ce85cf1dc63eac3d1828d04ca1de472e8f9905e64302168c1571d5600d48438f210aa20b446d692e103663b8c6da8fcd047a08fc31686591fae0e9489d8e23026a45f2168c1571d560f9c1688ee308163f5c46683e50fe63eac3d281b10b9e36d47e6440ba10e3c841f384011f9a1da410483431c450f9601f88cd075a0f263fc83bd8e62459c72e43438cb240ba168c19f1ed2388c05b9029047d081605180411fc633347558157a10e2c2a020c0a3000a3f94020820509d636b41688fdd06863b8c0c4857b1b5a0f9c20184051fae3f344ad86350aaa055c2e7434381460104618820485a3028c666820580823f940028eab040a3f741688ee3080610141a18fd71f9a1ea431a83a50ff222921a1c55707ce100c2028fd71f9a00b41a142d19fca08147ee857b1d56155c02080a3000a0f9c1de8f21080610147eb8fcd0c6a00b41d2836d0f461ea43eb87f9219616a471182d1191d081675580411fca028c00283e70cbe081477183bd2042100c2028fd71f9a0f246d681c1047d0f262b0802d02f600fc1d388b3258d0ef69988040840b158c32f8cf519f241cc0d585891c46100c7eb80b71b5a0ef4987920101d21732020cfe5014600141f38fe30bb208141f28f210282078c7558035199a4e240d98cfd1fba3f9c6da85330a9e15ec7e6835f00824c040fe8ee280833f341af8fe31fca3f743178fe707ce102c7719021079200ec020807b1c464ef4936440b808e480403d8171224e433c8908a4883fb061c7d5826503fa39721e4c13f0c5e15ec2ec92c7211e1dbc3f587d30d0e17fa102cfe51fc61764051800507ce36b43e683e51e4205046668fdd0aa215ec31783c91f9a256c10280270faa05d40ce83a91f563f9c132867b1f310f266668fdd1b6a10040cf8fd71dc60e8e1d690d8840b36b41028fcc85a306a4021926d277a4a3a0fecf990f2219ec91940a383fa3f5c1e48fdd08160e8c16880a3000a3d9432083e7080a4a647e68175034615541d28ee3210e15fc79085a90b4e00063f887f30d221e940af800106d9102e71682d087930b4440c83a383fa3f5c16880a31eca00141f38fe51c5a00c42b7931b02aa3f740ba84051f9a15541d292d30fe6110c72e431f83e24b4a0fec1fd05a106be0d78aa28423010c03d40a3814636b47b2831f03fb100c00240a39fc6028c7b28b891b5a0c7c00284010b563f342ac8dad000a0f9c0fe8fdd033608164ad85cf03e21b2a0fec5d90c6641d40d28ee30ace16040ff87750f26185a051cdad03fa028a029c04d142d00160298005040a0f2410884eb1d5508461e48205005e024c4e08fdd010a0fbc79083a30422193c30542118aae3f5c7118fe50c6a102c2ee8211206e200c3fa864d02ea064c53081091f5519362bd8d0f0b523b8c1cf81a900110e8e1d183c9840a0f2498d8fdd2532068c77181751eca00bc28b83ef01263c84042860b03e6388c31686950eea1e4c32680b91fad193698d8fdd0ade4aa42de8fcd1fca155481b913b081208621e4c205005e0fbc4884205840a0f2494c8ccd0ade05d40cf8fdd0c123f941d18fd70c6a3f94771803507de024c7909021010a1774711840b1a1d0f26755864d1fba155c64783c91fae36b41028cf519f21c541e8856d806e15b43bd918c8e2b0eb428b8081042637a43278fcd1fca15ec2d487f30f4a11142e7464d938208121e4c3a3040b08141e445bd8c9a46ca102c0351eca36b40498085040916ae8438fe4879336b40fecf65016a07f44884005800a00bc42e83c903664e240498db51fce00245308fcd073e03dc72e847b111a00ac44f43c99d563f8c01783ef16150eee083807b07760f248b24291805e4c42051cfe31eca) (ReplayFast.packedGroup 6 0x3df47c28f73119e0e947aa80e312220f440db815487d7151429c8607002e105438880a10a8214e41f585d3236211442e586050b3a231c3bb88828c0b216440643eb802e105438885490a721a9442c88468227005c20a85490a721a9445c88bd02260fac45b87110c0a17dc80d460587d614e42a2860687d710541f580171172044c43f80a106c640f442d821d11010fae00b8415114e22e4089887f0a9214e435288990c0a216c111888110d61c2c050836320020fac1b5900f08b2223a440c017082a152429c86a5110230847c84881802e1c2a435c017082a152429c86a50e16406a302c899002e22e408988bd082a152429c86a50a8a22dc302871121bd105620a849791a6005c007801d0e0e024c2a285390c0e152400b86a501420d8c2a091b108a2172c24b901b1ffa404c2e9859d115a11ec732459d8b3a038a2e9c0171152230224bc5f71189105e3608f88882b003c00e80930142115420a812f092d0bd6587807986b62f3200bc017117e340c435401785ea305c4358c7b18fa02841b38365112e222c030844b24f61f9c39f8017271e02548e9885a802f21ac63d8897089631f40308881001e005c03c80a106c636f46e38455090e328a17ac881001e005c4358c7b00f2028420b845511260bd464591b10896174a20bc487113a22c42228c8f18fa2204007801710d631ec03c8363192a01841b58db71b7a105c6c4822310b53256435889318f702841b18c7a991f305c4434c7d91022122639c3a51b65319e1848e8090d7151429c860712aa21ac2a2801d03aa305c3868c4384822dd2618c1ed1d293086332864f19153066050836306ca40f43278646982f003c00e8093025e21525c4c4e120ee3ca25bacb7517123c0c0f28f8a9103003c00e812d10aa024a439c0a110e6115420a48558142220422a8854982722f4222889c97df100c2944be594ee26d418e8b068b5f0c5c2d74781898a1e048424bcba582023c8e74bc58d3e38c413b4bc1a37a4da413b4bb182a6286221ec43d22a12e5615b8c1290570b842df91fc88630e3421884c301ba20ac9504b4784362d1c5a44b8383d6077c78c8f1f0d823c2a5bacb8903ba07ac7a143c587720f1425c4b0f961e2dd475f81e51d092dd60f081ed1e852d1621d843516892db63178631200d2dae1c48c4505ee0762501ca031eea3dfc3188f809407280c31d86351f0d280e5018f769693371431c863f20212d1e31b86412011105e2938416967307946ec4b2f9ede393423d8f829643417427e4b0da65e2f32585cdb509092bae04d8c16934f11347be482d86c6028420c840681030204416485d97ea04045de428985123eba416c85d172a11045d643a189760e8215ec2bd105a4452192c0d3134d091e192824724092b7631d8f5c95a716dc6984acf9a5e343423d8c4095673a3452a82fe921f01b48b84247848e1d6a356c6ad0fbe48b44874a0189ba2802555c6b109ba2fba553cebb1f6606446e54aa3a22e27c2548c3dd271d29ee28084ff1755236649180d311b1214e81290e110a51ba6374896a939327244bd4a659306034c52c4a6386b20d5c7c24a578e2e2ee252ad331080d292663389989473004c5534a2b94ee495c56342b38b3e0acc7d947e589aa1f94621928c94331a7c13b4a1184662a0a506c43916b928160a59118940718bc7bc4a018d62454a35ac2550d6927765e28faa926336d4127490f8fbe1fa415a91230b2e47a2070c42f01c10e8e487893085e718d41d141ad835a0bca4eac033164108de01a823685630adc15846cb8aa21b2a2e6c1a30b99084e2028212938f4bd4624439d89522ce2172c2e507390636214818c87ff0ffc8de49bf8306295a038c4df00e126f659d80d3136526a60698b3c934703a458e46778b1e19da4cec4871245264e170869f2421263e156932a9317393c7b8847b1f1120d6481878d8646239a273c503161910ce28184e6882310cc20844e7906a49ba272c4e709ca1e3450847c78f8e20a24a6c44d277d24ce080894c8a1b06f437042cb9692143449b4071859603a4038810e8083008c02040e1813a409c39b80e0906f1acc56f482780c2209a417c4cb00c211048a8481d8d6603a416b82a2901b09047c247fda336431c858450d96f62d844e180cd871a10d428684cd01ba02748cd90b122fe1afc06645078092418223ec50708f91e660168a648f0724cc37f89348df302744ce46e991d204044a542b181ee1ff41588ad28d57262c5be411f8bee08c450c811f09ce20ba354c2d7227116be18a89988a1314f429f86f087670aec2ce8061089a0eca23fc8330f0620da23ec5091755033e15d834b0f321d3c3f48797214616bc266868b0a0e11fc40e86f9105a1bdc406847d019e1aac35486e912c617ec3ea498d8ffa283a4c5d1b7138925de9d2896c8df3141c37c496f974210d45e8493f84b6032a031c05f00c624fa4aeca3911e5256e8718a3a85db0bb415f49298fde24a24a2c5331289252656490dd2165251629e860c86df009c1b7493192620ad4567493d8d864312495cf151c8211ec78f49299f9e368c1d58fc4921301f48a384dd00920f3220ac36506ce3cb2046c4150119241e042919891fb05fc0c18fa48c334ef405543bb87762cba0fec1fd0c323612477c1a5079600c43d0416f8a6614d498f816e91c738740ef8df08c33)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a9c165830713662cec4928b25019a2c42553c30d06162bf458189ab15f2033448c4a0d83aa2f324c6c08f21ca4244288860107fa198c4c682750f0e1a9433e8d68931b144412881d70fc6076c27e429580fa3e846cb8fa9052a3942158d0e508c204e4288908d131a2834559823d0a2211841588db5154d2ace288846121ca42344c6866920ea2a9e1458bcc94c3284c6238a3998aa07ac6254a139426079c0f68cb49427339c0f48c9e941b144423090e5211a263427b84071b6a2834507ce2b0266339c0f18c4a941b04e411e828a931b05dc32d83cd094e0ac61e883cd228e12cc41c42ab941e0aac4c682b09293361c27e40a3814630322e8c461029214449038a55010e00dc0ea8535104204e424e847708e2439400f8387051619a4487823c851714440438461240e295401b8949104204c405781d50a8614d484884710d4a0e1c0a48477003e12ac29e9087266219cc71485d120ea4ad414587d68f0736b46e886f31b990ac615887829407410c51c842492bb1fbc2074955a77a194481f493d927a022c22d8511129123b64768aba9293481c41084a7190124f622d9207210e108a476c8ed133124ae6cb92cd016e383a2d1ce990b4624ac0c88189033a39b2495c1911d3235440c38d4a91b324ac49e88d91a9d24f60f481eb1aa524ae6c78d5b03ce369a490c3dd0c0620ea46cc1ed1b0922e62b788b891a70214026801e919f2ffc5fe84fc90cf329c433487f996232cc27e45838b0621fa465c2511f25231e5818b0101a626aa283d0ef0086141a3f1c6810de11c567b983a51ef91a5e5d58445085e2efa30dc71502e513b634b84ed0c351a5e222844717cd13b634b84ed277a113c5a844ed89da283234bcbe7169e4ef4276c44f08762d6a272c115062e13b43ca84e50fc5134e269869721ad2316065801e918715442bf81890b51222e461888b1ece0774793488b83d6222a461cfbf1e26077c7ab48c1a096458419748bf94062d1c31e8b48917b19cc33a85c50e1522e62b48672916f16542a643d78aaa0e942bd83d6916b15bc25e438fa13a0e3a15cc1851d91007618e809b003a0ae2137ce310d3e09ba458c8ad0a2e1c1a171c14b028a0b8c13648ad82722f9a193c327218522a60d9823e886f0c6421b45a580561692453c8590dbd076e09988a703ba076c62548a7993e078462348a19f7624ac0ef88c31f911c3e1e8845f0e1d2276491830b12d1226e1198a52913323c450982b51499225e3a180d091272364490489180c62572447cfa70d823f62445c1e51de9221e44588871efd222e0ee81eb1e75105e20b888b03ca1d2c8798f4c91173c0477886c11df5221e0f28efa9107079477f488194c2024a43fc5eb0a99003e0078bca90f7003c94147e5801e1f9243bc00f129121d6007889090e7003c49e40a3801e028a1dac00f076907de00781f68b63003c2d8486b801e2d0a3e0c00f0f810dde0078376873b003c1ce42e5801e0b9242dc00f15d1216600790dc8e3b003c38e40eb801e03aa209c00f082521560078af49093003c56c40ff801e03fa423c00f18d521160078ae6907b003c876483b801e4eda1bec00f06f90fde00783f69063003c418482d801e31c2406c00f18ed0e2e007838a8b83003c2e047ef801e431234bc00f0d2d05a600781688f3b003c82c4777801e416a2a6c00f0a99007e007801e8e8f1fbc6d146dd809a0722363c1dd2591105e7bf84171ea5181629d906c8ba7353473481851ced06460f681911b3a05e46b64191832205ec76a45cb8b963ae40f08f3a8b9707b40f28e7e8b47168c0c98c928b4739bc0c38e968b43168c2d0859f172d168e2d18be28b3b2a9c2ce8193032a367a2cecd5d1d3915260ee8d4c892f3d4c24b8f7e8a8b15140bf88fd030607ac7d845458a8a3ba40cc8ed48a8b07ac2a0c1df1d8514e60f28ef6893307940f58ef8892f061c766446f895212bc6b44433994a44f461a44159e8e391c23d8f3287d74bdc63f8747184d0d9e6e086dc86cb30b45a54363833e4cb214dd2d5162a17dc58c424598a2314c27e4127848a049c21784391759091621d8447089e2e92093cbc7088a2e9a091c6b3065d044e14d846e81431b54385401d8f2a1e7405890cd20f6048a00bc00f029248d2007c113001e0d8c60b8017003a22744438d1f200a20f442284d1117a304c15d902311260fa43ef84990fd21ebc3a7934f0d8d0076007883d117e003c1b18d1f10920284089801d001e42143f3873f0f3e401426884a502260aec42d822306920c4409580950ea6225a050c00f200a13441b18d1f002e305c089887710ea20ec22088250fba1f7c3d7874f269e4d0a00ec00f06c6347c41e8c170275005e60b80170142049c6458545003a100c0ea8c42824f21cc05083670a8a14e4303882c81430284289800f06ca21cc1b1824518320d9c22a8c81002e20f47478c17024e24441278ab2802f003c00b883d182e1c2a089c0171195038e1858432801f003c4aa813110a9003e00b8415001e038c443888310f621dc34584970e16044a071c00f1142125c0718415002e1c2c45a8113801e005c2a485390d4a02841b190010226403c22c8ca28227111408940e3801e005c44d88c70f8e044a007c0171196216c10f80a107d6115464591b10c92193c1b1836714aa105400b870b0a9214e4352800f1102) (ReplayFast.packedGroup 6 0x5f22e9cde10ef607b433d418583ae200c0c886b90ba606140f28e728d0f1a1c37a81e503da39f237acf3703c23ad235ccd4d03ca356a33dcb391bc119de79f8fdf03c23af2324d32f161d186e53589e1013e26622fdd2071a4617422edc5cb0fa51746903880109f9002e00c800b0125168e8a78f568b1316240f281e11d59162673d81ed1e4d160e39b86f50e7110de84290b7086d15de3608fbc8ab321642ca4507855a037c85644db940a21120a3c54b12b9050e0a3814287af18d41eb4493940a229a230c2fd11f50fae13c8aa282c7061c0b1439d98c60faa067c681019d0e660a388d286ef05242c1436185c22ec219ec035120d0ba60a5867f0a990ac601a84050125047e186811e855712bc1ce42a78eba3eba14cc69b0a990a566898d4e819b04cc065c0cb03ba079465a40cb993e077c673405185de0bc47a5404f826204e402880cd026e0a541ee84610a220aac2838529093a128483093030916366c27e88d308c20f7429484a11902013c30e84a50946462c14a80cb06664de43f18813070e0a9c327864902220cdc79581dd1ed5032e1ee883b1242211c2ba8b0e80a301440668295026e2502028c0cd052a0f74230851101ee141c06582ab231614a4027849d0942128c25290612606122c6cd80952302234c09c805109fa0a6430e80dd07ba4a9c32786490426216c49081c90d0219f419982a9054e04447d7875b0e9e258c5d182b11ca62e4a158c30d16950aae23082950a0e0f7495382b120c2108c1cc86570c96194481e803700a2023c15583610596186a158c08508c20a5428383dd22e64c0c2458d9b0cae192c32888d3207a0aae02881c9038a1a3c1359254852b118426b9047072225549c683d481970334065806113a1032e23080f70a0e032c8c58529009e128483093030916366c8c088d302720a5414cd03d0d1e2c3a14ac61d0c9e24841998d3d1331032e23080f70a0e0f749538511052a198c325865b0252107c25a84a7073201441b0885b010a024427e801f0d02032a14ac46101ee141c1ee92a7207a0a5430e865711b205142ba868f0a9a133c34d90d6852b11841ee8129083e0e648dd42678162217a066c267019a0a14057846116fe2f4c382910f1c5e10d45d14267a12203341334285850a1f32133cabd13fa2fd409b8976819b0a54230813700a2099c38280af0ba20aac06688e9138a27844cc8061057608bc04f8298819b02bc53582b1019a10d449c830d1c310ac65b18951274a2a7a155c5d1026e014413380af05560ba4117833d14d6380433482b0867b0ba411782ab0ba204dc0288267015e27844e889990b8e027c15842e98556174409b805104ce1c140578a2315122d2c10f85c705610b2e8b0801e8557099c382830d1696099c382830d0616174409b805109ae222458393170dde1bb4047837722c2095c19a9248852b118409b805104ce1c140579091042a0aac2e88ba10b8e0b2c14a82b18c5a37c470d8e010cae198c70f8e1d0bf6078c6ef81b3033e0ac486c8de6859708bc10f8a84856334ec0f28d3485572df4186839f042a02bc4b78e1884cf02bc8488267042a04e47118295861a2df2133c4610a52136c14a8267027224e2133c5d1052a118429484db207e02bc09c80511446099c10f82ab00c22d2a133c26713110aae7068dfd1a8606cc6f181e11c450a6614c82ab1a6e37fc6f681b703c2376a155c2ab1bde34e40f081b31bb90aae0d881bd1a66078469a42999c0234ec0de8e0e852b118429484db015e0144117830d052a3f5c7b280b7052636b415d81bd1f550a16142833c852b0c347114293a0aa1f2c46b428b80aa007a133ca7d019a29e2028c139047a0144292846104ce4a6483a867884cf04e40288525047a0a2c48841f18b1219da0a1c90d11a501961d283ad1aee07846aa4051a1ca04c4230813921220f9c316808f056201f40288db5265a2c2c94c9075080e40f493385350a6e15cc27b826702860ebc14a82ab04a201946d08d451b4a1d1c6d5847b0d822e3a032c511146a019472982990ab206144ad414389ee4cb42b9854f0a6a4a645858db500fa14441748265052607c483f8143146a01941998e52828736846a28da51b2635946b987471b4e36ac01581430cf615fc2ed87d484cf2a9c0ea931683e309440f840518562023c09c851100a211c48979255181a084c13386ef0925099e33e896504cd075e44f81d71cee07b478741d783c2079474d40cf85fa2592028c0cf04ee033c4c686030a7614dc29a853308c20ac403e8091011e43940988139212218b428891cb183609b43e0903d09ee075c15586b900a2012c2d1892b12b635440f68d9c83af09440eb8267847a2f32067c98d0c0614ec29b85350a660ac4048808f21ca04c4230813921220f9c316851105520ba42bb86852396306c13387c124ce13dc0f8903d0526033a0f8c4f70a220c146448e8c819f01f40eb8aa720be2f340f8821b00ca033c16545778c0614d4288827504a2075c3f18bcd141e30343348576931b0ac4048808f08c204e4848838720660ba44c6840707be124e11e8a0c819f138c067918883e336846d28d650e8e07c46a940cf86921e5c85180cf25c6124c5238956819f2cf459680cf124d0b2e16583490f361cf455989df139e41344734ab395662e7c4b4919b179d2ace2498b3e954f)) (q (ReplayFast.packedGroup 6 0xeec00182af01e611c48de85c90b8e460c46b40f3841211c400191bd028a11d425384a906e2056c07983c12462216c90c8595075e4a4432582f706b903ce001837102b60f4c25587bb027e00e423891bd0aea051423a8477093a1004043801f121e01b407985c706ee0d1447086f3196a30fc607881101f6259a1b8c0030aea33f40da8370877707240368087003d08260d281a306e104fe09f83bb01e7000c23892a504d615d423a8db5078209a42e381b502b60ddc47080f3041232d2079c1eb01e504fe001813f07ff0eec0dc8db4827f0eec238800302ee04fa1e0c4a708e2127400183ff1b6a056c2dc8472827f09c409f8251265e3334066413f84e212ac001847107764a9482883c108ee11d41318575073e05142548db502ea36fc0d285c70b8216e40da85d707a604fc0ad847305ee0ddc47088110a3e0d045bb451f91620d720adc47102ee033209fc471186a32f46308bfd1c2604fc01f802300ce25a448a884312b21cb434686890a62056c48143d387a6326a1ddc003007211c48de8145077636d21e9cccb08e207ac0bb8cd0877711dc24e808f0802243c00f433d95aa0ad449b42af800611c40bb40f3800636d410d803908e246f42ba814508ea11dc254849d19a2331c0668401010e007c079890f0b8e06941bb8c6910221c6a104c0031b6a17c401c8471237a15d40a2847508ee12a424e80cd0802021c655801f01e6243c2e381a506ee439c28f8cb882bf0bc466440d791a234a2065c1a520e9000e44f84f9094e12a4255849d000615cc134826b0196035c1e9905102be22a4666932d02660c140668c9b193206942e4811d1c260bc41518923055e24620afc00301ae127425383d30196327c0da83a881af000c13480cb01ae13ac64c8c9f04d615cc44f8145094e12a4255849d26324c6c0d183cd18c20a8c87385bd19721654239877702660bc41058a5c81af000c2b98cfd11520332065c00304d2086c06b88a90266032c0a28a9d02824a640ee931b034630dc66c8ce3198a308c632802b06be0324041871f0d29035e454800304d612ac828849d094e0f3c1e9821b113e051447d88a5019a0474295865d067a0eec47f88f88007035c00188a9026632f40ee8cee81af22a40998035113e129c24e8ccd07a60f3427581b3110204dc3d58577225a33d40f28d28800722a444f839f120e10cc61a8ca5111a00ac3d187a70d221d1461a8133006a03348d59299183a05d406c80d70006032464c82651936384c98d81a3196231842bf820902bd241e483840b08e222a444f80cd045e087c08e8a7e920f22a447dc1dd026522a644f91b48f5712a424e87aa8d2f1a5c68b48a784ca1b7a44fc89f08ba117c2288145006a100c453931b190e41d40d281b50b920334043828b173622a2470c7fb19ce327c4528ceb0c66259a454ca2d11ad229e44f8403006a117c0a28477094e12741e988a9019a021c453801e91af1c44469cd2919ea23460f58cc0914f48dc1a9489f894e12741e7931b0799217e0da86e0908b23cc52684bf12fd1f564a988e101a6255a107c2ef041d1d06468874100810b06360824b17220b022a3c5470c191c1662d8c5d09f9166e4228ce119be074a2a4cc911976077467644f39ab207846bd411d823a0d5c2a44295852a079c2794549a66215222bbc02f026a22022a4c11d1a4a04741ac891089e715246a7411d823a182a257ce4b03ba390a0c6c4a9095e12f208ed33110be1c1433087010c96196c1ad818d0be20d5409a812f0faa44cc01a92ad2356178c41f84230aee085408e8e031be6077470a411d8b0e080c4b5859b0a3a1f6c3ee80b1214613cc06e811d022a2c5c5948d07164513ce4d889f909e6275a2bbc5e3084620fc2bb820301a6227a2bbc5772386211406984450872274a44fc75d0776266242fd33110be4ab494c823b0c8317842f1864119ea33e40e946418c82225627e813311130774660485f831a09da422c84103a632bc0ee8c84908304cc0ee8caa839733d409981e118b506362b5860d0bc2178c2f2860b031a420c238812f03960d6c03c8661006a09a427e884119c246ac65080b9184921061ad835509fa0bfc25884af10270a8462c8a2e839715ac306818d210611c42f085e30bca182c0e59299047613f4400c0050c83325c0ee8cc2839711c462484fc831b17842f185e50c161c0408c84fd093e12bc62486e10b8a41d208cc49d095233d409986e103ba078432f85c52532311a03cc079100206344a284051a3e20040c6864100f20d6c4a287010cb64a743828813064e0d648468c79039601f408c8a65113104660ce81189027251429f853d03b631143788d68900301e4320870106b24e820c6c35b00f21904330869d0cb61c143ea81db188a15ac0c6869b83a618320c6c4050ad61804174908d0d3609b442d92d70319190603c87d506b6076c622856b097918d6320863510823d840f08e928fab0d6413b47d385f21f8a3e6c2f91ad1188e04886228f97021404793508c47023c00f43978842108c1cb86570c451dee5758991013e276a3aec9fd061626d2399c3ab0b9e009c399475b9b9236940f28d7a85db09f417681628e8f00ac1eb45779f8215dc7cf47399b820aac36f41278852049c82180808deb40747ff467b912a13f2145c4ab094e11dc14545898942129402a417d8b12) (ReplayFast.packedGroup 6 0x24164828f8b0c5e18f47c749019cca399c3178e628947128c8eb48ff9caa38ec72c91251cb523ee200803707dd17be04384fd163e17ba304c2d50c11002e027800a91af3e8c7a781dd1e19103e207854c91a306d456648c79d5e355a436c86d0616221245bc8b7118e36c2465c8b70042231e7f483ab1fd922de45b8daf075a3faa45bc3a718e519ee691867a916b195438642259bf23474658862f197104f6112813c916316cc38348ab984a07ac61548a9981e07ac600489f9a3607ac67145459a1607ac66c446b8cce11aa24bc545092d224677c81e51eb521c60f581e51c7d20fe438883e911f2f3499690750ae6105a446c1dd1af9012e042804a8d8f39140ee8e4e8c7718fc44381eb03ca18ec77c463f8d8e18fc56e46c79f9e18f47ad46379ebe3f6431b8fde882f105c4388b830d8e223a41fc74b107e3e22438c74b03d607747a0486f83d6077c78c81991e1520fe0f28f0088632a6c5568995120210c4545438b80ba265212ac8ab2659091e32d864b2732216a0c6c079023a09a494c818d071601e408e8d252532063412980350ade00441aa813904a9063603c811d080a4a64692826907ce15bc1aa8139026a091c0c6888d0a8620fc43882630e0e22d40098dbf21de3164437488d80f2091c40a486f9a0a333c61d8cfb180a1fd607d910a848f01e408e8355011e00d494c856f02960d6c32d864b0c021fd412384f503aa0c0c62c8a268feb1804254847708ea1fd400f816710b5091e03c811d027209a456081350e021804325865b025e023c201840507fa00d494c8d2502960d6c43784fd0d02208c42d892104ae007c8b981670392015c04c87d503ea278c5ea8aa1048e2b920fac11b13d5026609a812f02720d541ad86b9042a0a14149868b013207d44c2811b0ef51ae6446889103ba1ae2448ce0b1c0a11ec6ea488d9bea37ec23d8dd2892349640698a48807300e445984870d1e01b42e490a484ab09540b493b90c021242271c4e3023628da421c8911392034c2714079908604bc03c4843a662210a437c1d905fa35a242fd24d0d16497a421c35b103b2f34408c0870ff729841c488208feb129c23a88b68f7746a45b947a784361e9c5e6838907c11eae18089488f4f284c51c42e789c20b9c56946f18bc21bc218acbe518520c54476471f9e4635d41d58f248e3705140a48bcc8e33068c98646f9968a2d742268b408dc7256c871805f12811ae67108e1708f6375a33bc0352355109e33b842703ca07b47414697946e111451946938dc61a3635c81ed03c235f2344ca41088228ea304c6b309b21b822efcbd7029a27a2295c1e51e8e3cf4360852a8b7b3fc40f28f2a8aa733d462d81ed1a5114c65e7830d16bd14ae0f286f3082a2f7a290c8c70616270c5bd80d316e1147e5fa80d313f90c961928af28a1b3f8c7ee8fcd1dc644946d644eb860e0c3443744739e22078474e44679d4619b475544278fea19da1ffc66b0cda1b6a1e9c445018a1cf43f08828878315542a985511ff50eee7ec87691f910e8e4ee837703ca3cf21bbc48d06e3406c360901285e329d404d89b285731be456542af8362217a152c1c10a190a8e6c282b91e990586021801e82bf138416b86b3178a03a48648251119620740d19318823301a400f4009801204d4004835b095211c408c812f093a04e40af813f199a1b8417887d482bf002400181b3026a01f2004c47100061a3c27b815f006a05840d99389001201f404980f707ce101c8338d0d1882442c6974161827e1fec08c8471199a00d40af813f0436000c347814509ee12a4255849d02c20a8c0f281330e32021c8da828b080e0254147842901820a941208c8d0e7a013c37087e10b0e148466983a317a90a8e666815f023204fc23880030d1e342c6688d1b181e30fc1d580fb1275058608c813f08e2000c3478cd91802229467183ab1275057e120865f0952198c25384f70cca193c20f87650ade046423880030d1e051423a83630b2a1f0434b4119827e058427587fb0ade11d423b84a9095612741578ccd06c60a8c0998119023a0d6c5f786e119ea04bc1a882a504c6057c178cc4119a603ec608415f82be224a08cc2af054605842b7813f05e2090423a84710cc6046435242f182c211c4001868f06e20902157c16109d615bc0a284f908ea129c2548035199a0d8c178859508e615341828269055d0bc627c90870c120c0c04782f0855f05842b78363006a13ac23880030d1e051427b84a7107e177c147828b084e023c15783718cc62b3a157c47100061a3c2338b811a1230f423d8d1484130d6c646416188e2000c347820904d2102c157813f09ee12a424e8ccd0dbe079409991b5080e05841ad8ace82c3058456742af841211c4001868f04d21d22104c13f028a13e401a8209055e0c141808719010e0bc6147828a84130a8c0998ccd027e11c4001868f055e1fec1b88d0b19a230fc6638d1b181e0eac07d820905e2246a1b8c1e504110abe9c48270854700d40a28719010e41fc0e8853519fa0a2a104cccd027e11c4001868f095212ac665840b19b23314671857307524e241b18b09180222941518c65075609ec485413f83620d5c11e40f386be00ac1b786930f45000e00183ff000636d40018471237a129c24e80f3027e06d40d983d508be090209fc209000600e40a2847702b6))) (q (q (ReplayFast.packedGroup 6 0x2d405c8da71fa200bc09c8fb91fc6396c372865506b2259c5f38fa701fa1bec55a4017927600047ef82410cae3f8a000c025002e00040cf8948802f3b7402680019ebe00047e880250c2202e405d822f006a38746d380850cee010c98d80170ce613b409b81310c324682026c0ab1b4e00047e8804d004a339c67480b71c3a24ec11e85651cb606c478d80231f4e035607d8730815703540124001804a02ac0838edd034a3f640008da712aa3d7c05a8e1d009a19dc05183e71f92173c2aa83ab063d041e05580011b4e25547af80b51c3a00940ff85670ede1d0c3d2867701460f9c7e48e5b07761e440dc8fe11f4e09a40208f96815725547af85ff026a00046d3804d004a04bc7f183591f4e041c0868085014619dc3cc8fc907ce259c33384551fb202ac01d8732821b25541198f5e820f25547af80011256369a000c9551ebe0094308800126363f6431b81071c3a04d42e68edd1fc60d640868fa6820f18440128001002f00c40a281610cee005c9de890c802f04d48d04001804a05140a78161006200048d0812d1b3500064aa8611004a05e40dd86371fb2041c76e814f1ebe005c78d81f9009a0e7c1e1800082f3041c76e814f008625547af80171e3607e40128031009a18441088291073e0f0c7ec863700033f242aa800107ce19da083c025028a053c0b0803119ce33a40d185cd0f42137c083414f92aa005c01280311ebe01346738ce9029e3b740d185cd0f4223bc0d680f7073e0f0c7ec8fa71f92155496987f70f121c6444782790585053e70e8f5f1e3607e42ee804d004a18442c088050eea4c6c3c986370c2d041e0728912802f00944aa8f5f0c224c6c7ec86370af6041c0db81a31f4e3b740868e1d002e3f8412587f10d2207ec1248fbf1f2e0bdc0e84017804a00c498d8fd9036e3e9c0d18edd021a3874021801704d245746f5410d83fe15ec01286950ede1dd483587d90f26092c7f08e5b04d23e5c13d80c9049a14bc30b410792aa17fc7af40d583662522026c1751292013470e8f5f0f4e00947af804d1c3a05d406a85cd00fa3b740c18fd90796175a06ac0d51f4e04340ba8025006a041c7af8ce719d2053c7ec818312263b720a7c17520ea009206acf5f02ea06640cb817f1fb2369c97e8edc809b009406a8da702ea01344a48f5e809b00d40ba819b03023f6476e804d25e245841cc40d5804a05d44a48f5f01aa41d47ec40d582ea00c48be819902123e9a045c4fd05fa1742012c1c10116255401240a3880200a601b91aa804b00946d38029014624ec88240a38382022e5e6808519ce33a4410402983823a9c7d380290316064c0bc8f5f1fb241cc76e4029838200946d38fa700863a9c6738ce91cb600a40bd808b01aa06542af814f1fc2153c2b08fc9078e4a9401991a30902005c0728585014506560128da7038206bc76e8ea70ec61a446dd82d081ab05ec7538e5b005207040128da700863f443088fd9180e155c2bd8a5b0ece1dac13b87450fb216a41cf83a51f9200cc2b883872346005c23c80f7018e03520bdcea71cb600a436181c1004a369c7e88611005e0584063817b1fb2301c2ab857b14b61d9c3b582770e8a1f642d4839f074a46847e480f70ae20e1c23c80d482f72f3449d852c804b3f444a98f5f032a009467481c119ce1592012cea7038241cc76e817b004a3c6c39887991f4e06fc4a4473184164b9c3b987310bba00fc0338435089a055a0cacea7004a3f443088fd9180e155c2bd8195075a49a24a9c0bb1fa124ae05a8e1c8f4f02d46d3479981f6396a2ebc0b91fa107060e087a71ebd070630889531b4e24ec70e823d0f3205d40d481c11fa2301c76e907d0bae1774495479992a6369c70e8ea7262608f47ec81750352155c76e8957182a27543cc495782ea387476e8ea708021e663cc8fc892a7387449d80b712a63f424aac93b12a732347f14949847a24ee1ad8fe2925748ac78d471980621c640d1853302a91f563ea85df8bbe2f6408d872913ce1ab44d0491b861a2fb2479cbd7061a2d92427c47503b605242f2854c885b2c042168afa848b178c2f285e1048a213c5fb81d28837108c20d841e8fd73adc7eb81e11e711a5e3f58697089628f2476c70b1221238e4718e008aff282410d8a4d025e04d4422897f11e628fc04d84c70f6500062bf80010b510c4e3808b7f0dfe2fb44fe8b3f15ee0c4c2438be08d57039c41c810e87ff1a1c34980b70ba50bd61ff82f50d561c2c42ecb0f1023021c82e92070aa60a7c27e46ab85ea1aac42e842904ee204411e81bf1255217602786ab21e24dcc8e8851111da21745d58b0f010e2b3c41048ed8a2223b43438529010e127441048ed8262013c60a937b0a22116c14285d3010e30bc410485d8d5614442fe8b0f010e34a441048118a2224ec5e646ab82620bd4027851707fe1aac09b804f182a04c428b8bbb045e1ba442e830d0bfa246c7af842f0882195c408937b11da411470e809b13a1217642e89fc92370c342fe92da902327840778bd085eb0bd448d8810927729841f0491b86ae09da485d0870ce10ffe1ff891b179a242c84386729237246c13b492b8cde421c5874921920e1b6a1ffc81d07fe246e16e82e10479242e48385c512160b7411e490b8b8a41d440e49078b8a41d413b4161805e02140b04905920a405480986331f09) (ReplayFast.packedGroup 6 0xbfc0c680ff04d2051409c86ef0dda054c3ce81f5082e04bc12b84fb09ea13e409a80350402026460a8fef01ea02040b383930b2645e40e4408186b20d6c53784931402020448e91791e8a12640fe41678e0e4e3c10a88e30d72065410f8aa481330bfc12b81390dde1bb43ce81f5011e007c0b3839b013107d640688b0813304bc1ad82ff031a222c27d8139026a0d640e4805700da0e1c20384290132205c30881f50466031439e873f0fc2203c0b486fd07d62bb20fac83f032e2f9c4b38af1023607d406f914904fa27d423d88a10de63b9204cc35b06b20bfc0c68417025e13ec09c813514de4e3c32a858712d602642ef420182a605143ce8487091244cc1b987070b660df420b821511c610c410f819483b320fc06781d90bde402c7bd81eb1fa907666938cbf03d633c20b4d1630236146447340818e021374040415d83d20002028c15d02d215bc028820d0012080411d84bc80a3057408e820105b2081c02881d907fa2004320882311290146103820105b205a40a2815d023a0d540c681d9080609c41628211093a129c09980030f0e2104172864703ba01443a84211831a0d5408e82110bc2208a108c3fd09fa11bc2588812840f080416c815d023a081c67c8cf5080a0ff420184fd20f2208a103c20105b205a40ba815d0ade04740c6808f04e24d8416282110d761c04368881507ce1014201859b040e12f461b8ceb19b2169467142079872081c2a44211858a023c9b0817507ce1c1c3c386010cc2196c9a9840507fa13f461c854919c2081e672874719b508060ae929902d106be19c88f100ba23520b4c1af02d201e448841af83b205720b4c15d03b20d6c624815d023a072c20283fd08060d5c83c827309f905760ae835b265e2c3c0ae8ccd06ae0d44997835b091a080413486db02d236d449881af0a5600120d7c00106e23d0c7f8901b1cca3ff4177847b165105a60ae8ccd06ae0d6c10082690db64cbc246812f026a0d440d7833902ea08ec0cf81b3000a16f40c981e505de0dc40b4889284030574666835706a24cbc1ad833904e24e242b983a9000a0d8c0ba85bd053a064c0f28eef05063e720fcc0051b0207946e6415da65e05740cbc201000239040ef8e4882bb081c097815d035e065c00081f90bee17f44fb813512ce12fc5db41f9800207ec5ba812f026a07e447389f501f613ba0fdcf0b03be3d320fcc13506aa222c097800103f225b419181fb04662ad20fdc0fb040607e419184bf152907e614d81f90bee26cc25f892483f3259c25f89ae832f065c0cdc35516e9065e103819702ba06bc445819b01f604d4493830b1069066e09a888b04964e340cd89670466113c0ca80c50e7a1f8428c89030f1a0bc20cdc135179a173498d888b033607ec51593370de9066e5e685cd2636222c0cb8169056a105c134829d03f20c2c1084169898e05a44fc89f30efe26c20b4c16906162fe20b4cb3514e608cc04d844882bb081c0d7819b06aa01e43808135025e4cbc445815d032e05a410080fb04964c6c2e681fb09220a7413484171679092e125888d1b1d092e0f281eb1ae1080643886c682d325ac44980d30616239a0aec19b06aa4cbc3808079040e06bc0ae8e491e9a04bc09a816901f636142e68d85263604d4097888b02d2124419c829d01fa09a4101841707162a4a0b4c96b01a623a20aec001035e081c0cd835500f21c0409a812f265e080444580cd0e360ce40ef8f0b1c82124413c916102d23c74115824b1d860a740ae82690ee220fc3c482c1057e3c6407d931b1ae5092e00081df006a0e642e688e3016a35ca0b4c0350ca217a4437882311d6407c0a988310d6a05a2100cd010a26080405782488403222c10081fb130d09264558c1e84230c9410880d3056a239a108c89d157227e426384bf14ad081e1ac8b7505b2361c83f8cd50bda312453084fc84071b1481141fb86162af4191875c83f32b0c069899a8083010498a9166835f4cbc0d7835b06a204bc00282030b7906be5ba8355025e06ba0e8c30b000107060f28f46832f065c0f281dd1ea5041e083867083770ddc295848c802f1b6c4ee8016835f080c44541ad83d630c20cdd32f16e902e66fe8f0301723ce20cbcef103d63c3a0cace0903ca37b20c9cf111e7a3b146c0803f1ad60bb20c5cfcf1e6a0784759418988062f320c1ca1f0e0906060a5827482ff0624399417b833e38f40d98d49036a398c8438e471cba0794732864f0ade46cc1f384051cc21da41038d831cbd05e66e6901303123bba0a7c60104760e7c1098403012248ac09a814f023300140868119074e36040ee8d90829f0e7c0dd91a1029e3f5c71180b91ec9053e0868119074a3e140ee8f3c82333dcc0ee8f32821b3df40ee8f38820f421c5ba40fd8b463b22055c4d521f1013624286a4804b4b0408c4017815e08547114001802e3d7c01280011fbe01347f18655043e08bc508404d802e3d7c7e880b9017638746d3804d02624e32026c0171ebe3f447f180b91c3a02ec6d3802500023f7c6738ce90e1a1db42f4871b02c2010c0178085083a187c27e937b22ba2c843408bcd0a9a15d42038092804b005c7af8233004a04bc0268fd101764e346d3404d80023f7c20c8085026a04bc7f18ff30caa0d646d389670f323e9a012c0171ebe08cc10f813500023f7c6738ce91c3a)) (q (ReplayFast.packedGroup 6 0x2e6564860680c7018c059c0510e020d7400b80b305ee09b2059c70106ba005c0ed8bcd188a04746b482f904d9018e09a80b3023a1c0430086650cbe02e408b89210d4201440678849159216c432786990a9a344498587d70c861f2400b812f0b3a014435e83e506a206bc03189cc819f005c0a5826c8173190c03e84dd10ee0f3400a915681671c04002870100a204d449086990d3e005c624812f0166283c19380cf01721af41a8817c819f01f412191471556005443540b983ae06143469323033a172a059c70100a204d400b8c49025e0524903922b109217b43eb8701002e0d4427e84a9243201f462d81ed03221af467f40818db61b8435887ee802f05e400b406380c2138a00bc0171b6a018c040870300a20d54181929905ba0d6c193907511164cb4299812f026a02cc60a926708521c040b586bd092e08ac28d8057018a1cf43f08169115a0fac2fb8aec816705c48a3851b0d7902060318017046d018e09c8063002e4cb42b9853720ea00d494c8051017236d40978135091202cc04080cf01ea049c083841711320fbc069814f11a903d60408017265a14dc6da857309120144059813500c641d401a929906b615fc01c80f507dd041e093810702de2352093c8451496226c765898a820f034c1198a4f0bee3d4a067c97d17ce034c529408181721c1c00b932d0a6e36d42b9848900a202cc09a80630a6641d401a9299019e090c1f78c15000a12340b88080819f02e400b805100c64cb42b982710a6e36d424480b320ea4a64093811b115a08b45f580390566167c0678ae5165e00e401a8009041a421c7dc8106824f005c99685371b6a15cc2448051016604d409780630172049c5fa88e5134a27cc4f685030b31049e996857320ea4a641a98038820f35042cf8d5f16da404a031c017265a15cc29a853320ea00d494c8051017236d41ac8357069e0b1c16d826505fe3a3424483ef025e101c07a81070236018c2288621120a2bc44b389f313ea48744f2406380a20d3c00b82651d1a4a646da803505fe0fbc2038429025e0b6c05c9075265a14cc29a83570ae60d64163848901ea041c0b487df0fd2046c2c382a925ae1754031901710be1b22083c359115a2414116862114c611442d040f5825e014400b81af108a05bc08d8a50817304e40288017020e02e41ac835704ca0bfc94c90751215018e031878317d2046c4fc40b9820e04e407a80171b6a014409a803502aa15bc2b480b9024e0d6c0bc8303007213ec2bf8193031a01f42418576832704d44b5418d80be07e20bcc01706a502e605c832682df25c44bc8981243a25ea0a7c89902360ad44b84127820e005c01a81550ad215bc09a812f02d6053c45c816f0a3601f422f812682df1af41a9888a829f005c0b5810706ba04e4028803502aa15a429a8533026a04bc6da81450caa18ac42381270a360f4435e88430d2e36c2093c0170aed041e00b835506a200d40aa856f0ad2041a07ac017075102e60b790ba810314ac0bc403993ba0ddc24680810381005e00b803901ea0d5405c812711a617ea093ccc319f207ac69540b9802e00e407a819a802f00e41a7813900a20ca41aa811d0ade0ff4998814f002e127424f8dc1097a0be40c6908d023a049c0284017829e00e41aa813900a24cc408e8405011e15bc1a780f5006a0514242818d04d20be412b8259003e005c320854c802f0474237933108060ff41a7805106520d5429e8a670b6607c41cd883b002e07245cd8045100202e444484b8831b0c1437683ae829f047401c83fd0ade0d3c09c805106aa0514155814f04d20be41b3414f80720d5409c8051028a15bc08e82ab0eb24cc4194877714ce049e0a78b990236274207fc1951c0103d61a8803881031b041d1403980724a5c0408039028a064c07a8127031a021c16c81d501fe0d720c6c03905b20d7409a81b312ce059e0028d6b03f212340f280fb1cc9049e0408193006a04e401c83ef012619dc17f808903763a44093920881eb02040c98039031a00d409c816707de024c17f82d9025e02241ae8135036606ec3e580f483770b641ae81b3000a04d40c68b8504d223448998fef037607e4246817b03eb03ec4b54193a6620c0c3778814831b3334643835c82cf00d4040803902ea051419c816705fe023c16c835d0366067c0028257003e00ec0fc848d0b7a064c0f28e651dde404c07d82ec82cf0514043908703aa241407fc5350a7a150c004820d10d503d605781f901ea123448085f701f60a4c71940f5850a214471a40398072020609c8050807304e409a812f01fe054c01a835906b6051404083030602320c8da808708c2421c903933104d2075400f90d70a7a03d44308039080e059c214931b0e72161c0c687d50e92076621981eb081506362c3825910d6076412482850526085434585de807300d40a2801f08021a3c01c8e290e0d059e430803b060209a41f3825902a605d40a284070852059c43584b1095a09241ce8055052606943bd8739023605a426382150d5a26120b3c003068a11ac04c8225113e151445488dd0e661c840f588a481eb0f9c0b080af22e64034831840111c20d1404c81eb0a8a22a466887f5187d026643388cf186a1fd464d40818dde48ac0a281390dde1bb40a9879d03ea04bc1ac835b05fe095c040937b02c21b72040c35b06b2) (q (ReplayFast.packedGroup 6 0x2dba155c01715110a7e00b8b78853b005c5b94299802e2c1a14ac0171609008600b80e108b645a40278295004222bc3af402188b6013c09b86e30d12008214ac13700f90a4600b845b04fa0a44004851102624ed2148c4fb0dde10841cb923e84fb013c14882930e4e09ec22d829301c245a40278517026e04c48bc827c852743c432b9044852305bc22d9169009e4cbc00b851702620c54199888a850b05141c884d7079a46f42ba829921ad09ee0278511049a09ec27b84fb006a463213dc45b08461084328923e849b013c33b416f88b605bc0278563049a461c306424d88b605bc32d923e82df05bc27d8517009e116c12690a701c209ec8c583810262219413e8529093a14449be8283802e4c5a13ec01706660c5445b425f802e0c14181825f066905be22d827b0a5212848c388650262013c12690a723160e040708517083e1084327848b230205bc2b7883b002e0ccc18a88ca84f7192c331824d214e116c0278213266205bc95685e30bc2106a126c24d0c9600bc027823b23564422126c3ed0475090603d8043140508ee027813722f107d6627900e810322cc04040e781ce1f920e6c01709d621b20bdc65b1c5901d611d8405080200dc0278075028a15d46da817b048207343ce81f50362333467e8243049a09a435091cd121e0f5425a8275811e2312126c6df094616aa121c01709ea13e4385866f0bd2208a0fac01709ea13e445e85e926a607d42e282e1092507360278401080a08ec03a85751b6a09040bd8037048616342c5824d18ea005c8d6814509f2023c1da883102220cd40e6870b04ca09a426d424d802e162c2c691ad0aea051427c803719fa30cc34792f3011e0ed44188509066a0732121c0751b6a16cc0278401080a08ec2ba817b028a19cc33781b1033e005c284870b0556121c26d859507264732120c4f509f20f820bdc23b09ea13e41f0807511661014027817b002e07d63858b7482f701d44598db50aea051411d84f509f210141fd8401006e013c0d88ccd033e33f412082430bd2195c01c808f049a1424953848d04e21c8c0bd8257003e1624057812d04e607d43c14273802e40e45bd424d828a09263ce88228487005c385866e848301d46da81b1116608ec33e826909020eba03ac23b080a0bd42b8867d103a01d424091cd09ba1a9203ac405047613d427c804f07c201d42438b0f047b005c3854075811e005c202823d05ea47342e38037047613e42b8867d0d4a0b84200890f009e09041dc80750d86005c00f813b076a230438e90348483243c3e183d5038e007c8b090568477005c20283fb080200dc6e0823b094e11dc238823f14c2283c0a4808705ea08f400f91cd00da49e211fc47100061a3a11dc01707f6054427e42378d0a370c070422d861a0002114c67d0ead084613592ea82df05bc106c3d101c1080617182008223005c08883311115081e00b823c840314ec0a2854b0d4a0602040c2e1010107c603a80e083834234070419d87ba06568ea80e082370cdc330892881c3005c0e08b9d023603845cc411b951a06540ce811b09ca2c4a0cac9d1033a04b44a084c702362c4c5d183090e521f9c3cf8e811519046e0ce81f1032a046a0fcc60b030b0c340c241f183822e7400b80e1833a013c5c381f1196e04c45c689d106ca03820f8c017009e2e1c09b8941174203bc09889d083db0c745b341c1802e18b40e0870d033a2e8c18680048383005c0ce8ba3026e04c44a089d101ba0d9408f411b82362e820ddc017065d06be0ef8000835b1744343419d802e2d2a08dcb99090e046c62b8ba31726274428184bb061a3b7c546411b9732046c4a08ba315b6064655f82ad0321046e096848713a22e4c56d811b09762e1c38b8a8c832b1aec0ca8b9917460b7c56d8a8d0337088c21b419597422e6406989d08327005c12041919d821f9a0c6c0170e2200120c2c5fd0001060e00b833c82ab196c32e815482ff3d6c6c283a71eb105e6340867d04e905c63308c9c82df1a7494e83ad052a24a20b5c56b0d3505a63f786da82bb3bac1d58ee682ab3f346d683a71fad053e114884c82730adc8a4413581f63922097ce491f7603241348f48824f2f346c2803d1c923eec8b3826b1e99047600b8b7e822f14ec2a34107955e04dc48140f581ba258a067c0fb007e05fa03cc0170659018e0d581a70dc1014671680f4802f005c03c805106ae005c07a9331002e01441ab891080a3005c0288b0f002e2044028c13900a2005c6248063023a10141fe827704da4e842b58471090a370425e82f906ba08ec32f80ce81eb03d4083815d1d55041e0d6936481eb3d940d68f8a805b00b41eb40cf80a2033c00b80f5020e0bec11f8910820f03d411f835c81eb014406786ed0dde04bc047809100c6005c82e826d05f20d7409a8277161e1014301912b07ee013405580050b3a11cc2bf814f035d033e0288017019e0d441368b6b05ee076c6b48bcc819f01441808303002e018c13b922b240e420c4e382d281730f7c2a185350166179414f855310d502ce0e5818309f9018e059835b00c6033c11d8a6700a21814564879d20de0d4418140b38166033c00b80790171033e00b881d06b6005c42e406380c6005c03c4063819e018c00b835d017229841c485fb179902e608e93310806101405c81db188a41e2067c063047d) (ReplayFast.packedGroup 6 0x300460188211ae500a60e281fd1eb605fc6c2844b0052018403a8967026e2f9a0e2c233089a3d6a0d7c821179904d6000818f032e03ec0fd408d826a3d32020ce491e9201047a640538466087c117805305c9016e00088d903be46d46b940538526014c6008c031b5a198400081df00b5014e1158293016a001402c8661000207a40ef81af00a619dc5e68a6107120234146405388aa117c02981c501c106be70b8e1b11c6377c1d591b502df117c07041639eca36b402880b50cee388a056c2090326055c60a86650cb20cdc7718fe5161e038410b808708b202b4711415788be0cdc07040d1885a3d8431e8fda80b305bc33680590cc2207202cc16f0a4e05bc33681570802117c0708059011736142248f5c80b305bc32a81570802117c07083e3076a0fe4330862d035e01646008c0300b70f846b9405983fe000402c806100b6159c3b78743038a23fc0b18ce519c6022c0688f9482c7058c8b641c59e320eac78a41af82de19840d74157806a05bc33080010caa19b431691b502ae0e7c0c781c50483150476441c5838a3d747798f610aa243620e2c1df016a46ac6f8415781c21c9c23283b507c610242ec8157031f23346c2415782ae215c1058ef2830f46f46da9363039105be0b7829303fa00dc0428187028a063c39391bd24fa134448690a4831f01d4149418782de07f404281c5008a19cc3078bcc82df028410341638d7608f2050c29300ea028401b872723c6435417a40a1852601d405091bd02ee4da417a411b9b5a1e3c7eb40a189a20f542568d4705260dec1bc847100ea006c1f78093203e1e742b68001014243c432b816e8143046c0e382f501422c3a08dc1b1090e090a055c62d055201f40c3829302c6195c3318001040e01d40e391bd0e4e267c268839f121e063c3d680ab023602dc70f418f9b463b647e98fcf0d9615443f890d90d223c5c9678a171c31058e7ee8dad1dc63f5c05b83ad007e388c1478fc302c60ef43b9418780fa0aa433686650cb23f746d68ee300023f9401f8207038e061c1e486ca830f0e7c19b80750e4d05be1498021009e18b409880af015605bc70c811b1c3d05be010861a823702dc6f38e1b0aa20bcc01b83ef1be102ae6b28da91b46110c69d407d8cd23b8c33486531fca19ac7eb862d0cbe00042ec907d1c4633e467a828f199a0214587920720ba022c3d5404b90b208f2022c0450cb6012c2b1820700fa01fe64f84bc80fb011432d83ec80f711ec7e2404b8a220bf2022c207253201142888513189a3284672818f07da08bc330839d06b610e46704045808a0bf4022820702621494293807b023607f425190a705e2012a03dc137228e01f41ca82f102de4504202830e808b01ec0178045026e013c440407b8cc2081c08d843703fa128c20285f304fe12841c8807e808b19841039299005e02ac02280e10e9a084c03e807b0f424a3c0c3826d04ee347c096867f048244ac9b586cd048d02ae00a86c30212451a022c66101560bc494c80450212041413682e904ed0bc6253847102ee0f32174c56b03a60ba4500823c808b02ac3309147072a01141e69141080a09fc1e281991fdd02ae33080ab021605dc484823c848307cc07086610c9610cc0aa824107ca0cfc17841998d9a08f208dc0e10426046c14984031ac5061e0aa88fd08663b6c0cc81871d910a8e1518ccd100511261d58f58886f046c10644339f423e8c1d28fa482ab3d6c7ae83a51eb1046e0aa811a81b33b247b092c70ede1d0c06880d91e9209a47dd442d8c6618bc7ae43e39b523f2c1d58fda876b359476b83ab1db50c8e7ac85391ee10a4e1e8892901c10a46194830b0645045e0a28149022e2c3a036c06d01c10a1623b83b484fb0bf40024165860205943ce427b87220382116c5f70459093626b80e08477272c070421da65e0c1c0e7821d1de505be26b83cc80430934010816f04760384098893d179a4e34149423b873e08ec126c93d004205bc0988693004205bc22d804f0d0e305405b937b0ba50086126827b08b605140b7804f04fa0a44339861d004200d404983e302a620ea010c27b02de116c14886730c3e187402782850041005e00b842c8863005c4764423802e23ca20fc0171169107600b87ba862b005c18a441b802e1be220cc0170a610ae600b82b88143005c0504417802e1482205c0170e1d0fde00b88bc87db005c7da4123802e048a1f5c01718510f5e00b8be48797005c2ff43c3802e465a110c0170441048600b81208777005c8a543b9802e1d7a077c01701dd054600b81508753005c44243a3802e21e21cec01714510e6600b887c8277005c09d4397802e2b5a1c5c01716ad0e0600b8b4c86fb005c4db4377802e2d4a1b8c017169d0d9e00b8b6286cb005c53e435d802e24b21adc01714490d6600b8afc86af005c4dc4355802e2d6a1a8c01715fd0d3e00b892e867b005c5b04339802e2dc219ac01716d10cce00b8b7a8663005c5aa432f802e25d2196c01712690ca600b8936864f005c49c4325802e2c0a191c01712310c7e00b8b008613005c38442fd802e1c3217dc01706650bde00b8a8685e3005c4ff42ef802e29fa176c01715010b9600b8a8285bb005c47c42db802e26ea16cc01713550b4600b8988858f005c4e142c5802e2712161c01711b50b0600b8334857f005c5be42b3802e))))) (q (q (q (ReplayFast.packedGroup 6 0x221c0008f5d03be3c62001d31b094e000c0998a9d084203840c7822f03ba106c66f418f89f2329465583a510fd0326064813a831b05442e8418b8a8a32920c3c89f196105fe6bc83a5075a35da0b9cf351e5e0e9c6bd402387a203840b9817f0046362a0bfc3a5075a36220b9c3d101c23dd46c683a71edd05960a884770cf6320a0b1c69d253a0e940aa8d211d15014e368805282bb01d49038a5482af00140c583d101c235e40f088c68287198c0c94141a00e0eac7fb407f80fe001209fc0270282079409f90128283391c6c087411e1104fe6e683ab1ff904e679a900303ca3f3a09ac4ab025501960028065026a0e9c75881e11e5d04d6279800480cb0194002407d836a06cc037c00500de1d6c03e83a703ca3cba097c3070009049e0d98206821b04347eb411b91223d1207ec2c104a20bea079c45701c1036604e8a3123360a9c3e2833f0e7e3b1a06ac5170dd1031e0819113109502de06380b681a30c94185833281930bec9c340c7860e0c3459840bb92360a7205bc33906160c7a05ac7ef10b2103a056c2e104d902ae5e685e10bc614f429a884f188a13f2051c08701430544410408d84ae09b2045d22b1799020e01b839f070a14d491586930d0e0eb42e5407f9af207946048ff480fb37241d38ff880df0eb41d28db903ca35da033c79d0505016e02d83eb07ad0106020805b8b5e0f5a020c2cd0622191424386b304a2268c8618b1d21760c04880935721fe036c2f686ed04de05949278fff0d0a010402b805b13d623a44c1838f172a0da473880e080b70c748ef805f14150106020831d23be2aa409c8a0a808327ac4748139130500960378024804f05746b740239eda0eac7ba4005800a064c002802300b6081a011c023000a009c3298192804700140138023052600f632c8192804f01040028023007a0a4c1038027034e064c915932f041214f40ab8c1500b305cc128826c80830014011803d052602b40c980050046081c0ba806700b2143201ec005040e06ac0ba807d0325009e01380670079009e01380050002078c79082090002078c00280231e420a4c014c6690325009e0028ea9004e00a40c98669161d00a60118005052610a42338192804f008c7508d53000a019c0138c9d0525009e01380291d45009e01380b71bbe41cc1038175037e010474b406780460014332865f0525016e0ba819f036206d402c807e8047001401180750325008e002820702ea008c000805b199a04fc2ba8363237a1c9c24384d100ce0284336807f81563eaa033c18d026e251c184852908524b346d680fb1cb9016e01b91ab07de008c34985d3016e1a1c002802304122c3a029c6d5038d010671c8e7901aa39ba01fc4f909ea12f201ec1930009008e00284050046182c332865f0be5008e1098405000a0e541c883b70c16198c936811a800b001401e817708e2084c202860b007e008c2f9865b0b8e41d40284023800a00f42028022807f12b42b6403d807a0a4c0028563007e00140298041194201fa029c0051802300c25e40418176338466f84bc807f001432d8f651fae02ec6d6403d800a100c0118c9d000900a6201865d0c15008e3308162800b00a440e8151007e008c06580530082022c0708005007a46d422f845d04f90016029881d02a200fc01180cb0082022c0708f5900023d742a88d85005219dc46483e708ba3d8406885cf000a102c2bd87a90d76447a01ec0531de605046c280411eb2009c1af881d02a200fc01180cb011603847ae803500521c6c471803d0106016c1f3845d0b9e00143d18713018e023c2058c0b1ce1016e0298ef311c6020c6c2803d0282010440e8151007e008c0658c15032e016c033817504a9019e0298d85007a3bcc0208f59004e20740a8803f0046032c0458f5d024e019c079808d019209947a4405b9b0a3d64013835f1eba1cb439787130f4a04bc1b7404180a6361440e80290146100447d8db511c61c9c8de85a702ea00f41cf83bf21ae09a40204053903a054401f8023019600a402980a3080223ec47180b500b500fe40e8001093a11c423a8c9f11520334001823f045e02d402980e1184641d4643856900c2460458488e1069e171402681d880470f8440e803500523ee40a18023007e10040c3403f9eba3b24000818f103a00a47ac808b224a03840f980fd0cee11445cd40238002063c0a18ec9007e3bcc0cb8023103a00a438d90db190e15a41518135045220b47b0820b01b1050e000818f032e008c40e80290e36077c05a8ec311c6028c33b8f1500a60f9c6438569026a08a4416910b1e3a1d2c2b382690ede225c782402983fa02140148a61071206ba014c17f00520e7c000871b000605440e2818f032e02ec0118ef3028641d464381a505463d3409a8ec9007e1cc402091671ec209a439785e91ec61e942e0877d045230347ac414382fe07f433b8151038a00040c780bb1de6065c0148003073e1c6c149863b06ea36d460681430bd207240d0858f049107267ae8ec90392230c13582650fe23d8c7a486910ef243040e787ec828700040bf803503fa19dc0a881c5031e02ec7ae85511de600a49de8f6105e6050c76441c5805207f4001856482ff07f4042800119c23d6c66f81df038900a60fe80850002038401481df02fe338466f81c590423c5a0bfc0010052077c0fe80850176) (ReplayFast.packedGroup 6 0x69c09a804f0126001c02c413584da0a5c9979207010e41740a8825109fa1ffc5848135027502e604381d50a7a4cbc82e819302924dac0ae866d017107e6482867100c5078625284b5047d077e220844b06e107260e4883901c106b6170823c823f19e4031410383f6018a077c8bf01b719cc031401783e6018a009c1e1054500460088a21002e2ccc14c8013056e04c489889b4802f03bc24380db0fce1cfc00b40db8026131c287401780260a6400b84c7046a1e7c395810301b6087200bc517002603dc09d4011802e2c6c08f807501de00442e282d50d6606b40e2816f047e023c10684b5039201cc95c82ca835b0a640778011023e126c0098b33104a1f9c39f822f215d047e59f801300c6047c59990250fc220243ee90a3089e03bc00882d5277e165c14c80630bee0c3437b868505fa1b6a08fc299167e03bc26c8063046600441868131023e016c1a3411f8bee0b543cb879b2146202437b868520a6165c4a681a480230044563401780222b1c0778487002e0d4459587c703f2126c599401781de121c16a86b307ce047c8de8017035a018c14d8193088e08cc7a98f7106d607140d286e103be4cbc0cb41df802603ec96e83d3166506b61f380ef090e047c8de80130982171424d8b33088a4a143ee87b5035a0a541f8934306d608da0d6c013250a1f9c39f80ef0f8e08bc1548a75215e027c0e282df1649005e282801309820f9c07785f1002e182a08fc50500261304077848707ce047c2f8860b02ee005e2e2849b16664a144318d070fba0dac3da81c505be005c3e38b24823f4cbc077881d0326126c5998b0f088a19b434340118532047c077801300220ab437f81310042044c4da919b164d047e14c811f136a04c4008411f80c6004c08f8298802f0f9c1ac80172239044e0a7823a81df2cfc009829901de2ccc55f87e70f3e0d2c15d8b3c81df044c031801301ee04c402780ee82270a64316830900262cf426682bb047206b40988b330022140c227902510a60fd40898ac70fbe288418880f10f5e1d3c164812b07663d546bf83431f6e083c3098f1104264aac8aa825c835b004c07b813b136a03bc353819b818608ea05ec3dd051d004e4938013026e2cca00ec04f00c5004e28b89270532066c05e812d0026007205ec927017a0a640ef81ad00d5077e49380bd03be066c35982d705c613840179161178a188c98c820718de2c34055860c83bf0a640f881ad904a112c3f3873f00ae207a0cdc12d135226d205ec927017a0a640968071137902f649380e50a2e02f414c416da37a286439240e780c607cc16f40e589c21aa205ec01100e22b1200ec2d90022266a009c01305c62ccc008830d000a08bc00e80bd029a0394311916114b903961ee806b0092010c412844b084247043f084550c2220246368062817b0c343e3801d14d1004e2438b3300222b14595902b0fce1cfc270880700ae08bc9e180bc802300441868b3e802300440968013124a004c153899d1666004c0cd88f680272ccc26380df055a0a9c1f481d9090e435c242868506d207f40098b3b162e140c55f84e7088a0a1a009cb3301be0ab41f481d922ee1e043ef8829163100464da801105ca2ccc50d84c91245004600881090009004615382e504f22ccc00284d524e21b0c0a8939f1a3e11c4008927700260394073844b040a42a420281ac81cf077c0f8939302da28740698972802313549388d1f20e209a400892bf0c46478498c40119a3e00440738db485cb121c153c2a7055a0b94174831906410ba659982e5054e0ab4096891f097613fc3e88b5885cb2ccc1728b2b135a007453642e5966640ac3f3879f1da629da153cb2d166642e418c8a7682b30adc18c8cd702b23d4415342df83fe09ec11f42a3838e08fa08fc31b055a037c97c811f14e90a7e0e2827b01c1087602f82b7017a0d2404a83110255018e031829f05462f9c0968967043a2bc40c88bf2843b018c14f82e5156a0b7c0c9821d166d0b9614f822f05460bf418681931ec90aa611787b2854f0ab406f805f046a42b2151c13100c50a3e13d842082cb00640b24081828a0202123c015048d0a3614087fa84ff05240fb425f8dda097a13ec5f10c7509be2578e5684d716f47e141f987ce07e2125c24b0009099e4208cde828f1abc0a3425d892a0e2a0c0c145030109261cf838684870e7c1c140e187aa038211fc3cd01c108861e780e08427114407041ff88b203820fec37301c107ee2e380e083e7170c070407380e603820f4c5b901c1078e1ba80e083c316d407041df878e0382035c06b01c1076626880e083930e5407041c7872603820e2c4dd01c106be55f84c701be0ab43aa4063853e018c09b896717e627dc55b80c9863a099c0f64071861a0012031c06313ee2f9c0698bf080c727dc2438bdd17ce40ac3ed80b115a206bc1e182cd0d660a7c17e82fb1f863eb409d80c9068201c427080631ed506be0af813a828305046e340ed81da09720d5c4a7272906962e480e0829f118c07040e78026039a061c45d01c101c6270880700ae458424382e317ce088406180e100e21a0c00f808f029e06945ed8b3707422ed20d2cbe7061a00720a7cab5109a29c2061c221089620943f3873f0186026c55a8a07029e29c20d0c63f000103be28b83b90dd226d40778b3c831f016c17d888a8267)) (q (ReplayFast.packedGroup 6 0x15401c800b000e081c0048127005e06f401e86c304da075c33f81930cda195c00c85d30036009c128823d026204dc02780d5042a0ad415d82b8804f009c027823c804f09b411e851702620c5407e817c803704a49c58424803300bc042876d01260f7495380750f81002601480550016001c00c8193040e19b4013820d00ea00dc00d8093010a0ffc1068151001206c40a991bd203e4d2424080b90f39009e002802700ea00dc121820501061a8c899402780de009a00cc0050052015401c800b000e081c00881cd025e0c2c184866d0cae0bdc0e7801900ca0834044817f0271006603a803701260cc400c8085084a0cf4217809f1bed00a6014800a80ab050c005403d824e06f413b4039807a081c005800706c2016c36886d300b2082436986cd0da21a141038361090e05440408067001206cc01a826900720152033c207090e0b8404086bb02ea1a1c0c9862d0cae109c0338005000200bc0d485d90c9a41f42e980850eda024c03a903c80cf18b450785db0d0e0544033808d0176112c22281c90b5a188c3f98bab0f4a0e3c405802b0aaa0db2033c01106160c1c08e405982a2081c331817100b1016e1038361090e0b840a8800b000e09dc00480350412016c33184bc80b706d40d98039038a427c0704039836a06cc1248038807b00f40054059897a182c004805880ab00d40e480e1041a12d413a91bc807b1bfc0c940398112009e03f81388017009c01c8865040e001c098803d001632740408b0f09b20b845698993036a09a4304877700f2016c135400b90ca1364040804f0016044c2e2849b0cca0b041708993090e1a645698bc100ce0044131927700b63c1c0d9871f03ca001201ec039040e406401c820711a2009c4328007193a2c3a01cc027026e04c4003803d007201540318b0f0c1632740cd844d0fd501562888207009e09dc58781bd037e1d942b6866500c900e692a8511040e002402a804f022600848de832b040e06cc00281b1036a086c01c807d042a106406087370f7a10ac1bb8071177101560d981b1036a00242888153097a00e40b3896900e20cb201ec027026214440038207007a00240d981b104d215cc02a81670166365405683af019e08a458f40b3826e035202ac51101a2013c25e403d807a2c3c305876501a101360178bfb0f6100f60278d9514be2c3a013c007040e015401e808f0122009c07d81cb161e100c20283fd0ad645ec05984f50cfa12f4352804d0cbe070468f80650f6206a400a810e81f7001c02a803d011e009c10381450012067c0da857302a203ec20182b107fa12f46b4917b0cfa0134087cd110f8103ee0038055007a023c0138151040e06cc0028269036206d40cf8009091a02b40678b1f0cfa0ebc09f81c0819f022490440ad82a2100403a83fb2412018c27e844d0cfa07041d7402787ce081c07d81b3033e06d40d88271004e123401c80ad080201d49048063089e052a056c005049e14ac7328ffd1b9a404c0678eee804f03ec10381b5036206cc002815302a2067c004818108060ac41fe8ac1097a35a4106864f015a373c0138141089610d495384231532082c20a40fb83962c3c201840507fa2b0405984f501f6197c8cf40fb961e081c03281bd274100f60038207007a072c587860b13821994068827726ee06f40bb806481a305440b5403d822e01540038207001206cc0da81b1006a0014049803d01a209a42b98777002204bc185811c81a3054c0568151203d02b6002879d04520044378812f0072034201ec0350126021410381b3000a06c40da8055000e05d42998579128a123401e803926923fbc2958e651ffa37348098b8b203500f610381b1128a123429f8533036a067c35280ad007a12140ec8d110cb211b201ec53f0a661a9410381b1036a067c0d982050902071c07d813b021e12dc01e40fb88521a1410381b3043604b407d84b70d6e04ac188813526be052e5f48071056504d60a58273026a131415d87b91229052e28c87dd26860ee209ac18304e503ee10381b5033e00f601e8594815b251429981b5036648240448205090202e2044c1b5036601f41064055800e081c0408055015a00240d9819f036a06c401a88d11712190c04986a102760224042815102da13f407d89450d622b4c2ca84a5038a04ac03e855b241103ee468857304d202043bb80fa815b02040e58b0f138225140a882e103a605a2040c14b028a02b202ac207000e055c09a8091011e001c10385b705ce1ac409d80eb00aa2c3c2018a67080a019432781a91a220a9202ac6b10b6e14f4048808f0366067c0d888d101020abc3218269038a3444462917b00aa01f41a1920882af055c2b988d082af16fc5878403080a2b240de8064826b001c103813509f213d43ce80fb161e12f40bc885a81f700440d981b5036223444118005025e2e2434286a10bc202dc1858291091a0cd46b5880b03ca03ec6e641358122001c1038135027614540ab80090362234427e83df10e5055e0e58d69161d04d62708135024e0a942378b0e826b104c8df406582ae019410640b9838e038202cc0630952129c507878b080a181c11f844d0489014e3168192800f021c82e9207000e00240a884fc800f02e499880870326075482e920705ea001c103815109fa0b4c2a980532105001e05c82070326021c0ea853d265e) (ReplayFast.packedGroup 6 0x3bc84380250032000c0778021019a08cc13e8f8b0e3605447c6803703c6009405e827b010a17a403c8059049a21d2010c0250032000c0d0823324ce014c08d8bcd04fa10ec7c58021094212cc13d805500760c1c19e40558032026413482650dbe01a2029c003007f009400c908701dd000e998802504660064202814f000624440b1869d253a18d4010827b02c9008600c8025010208fc0e2936c800700941198019080a008c1fe815702da054400190788033006401f8021190e207201fc1bf040d008600c80210172321c0bd40218ac600640128233029e05dc40c8157029600fc03c8053040e019c0108cc10315014e0df81b9122100fe2b18019004a01fc03481970335006600c80530115006600c808b00aa00941198021134e066a010c233004a3d947be844f016d0066045801902ae05dc010808f007e076c048931b01960a2a01fc08b014200642b1803f22d604fa010c08b014200640bb815700420232050c51100f10086012849d094e056c1338a9d0041023600c813d01150066045823300aa0094047808d02ce00640c6408d811608cc0128bcd023641d422681a500d1022e02a801d011602cc11e408b811602ac045802500ea05ec047816f263604640819298811702e40758ccd030501560038055004a01d405080b501a2101c1ef808d011502ce368818681430144055815101f615a40a280a0815700945ba9087018102861fe92990186049a046c01d004a05a483a40558166113402a8053004a02348c085eb017a063a046c08702ee08cc01280190141015622680ab000e033438d8bcd0ad241d40a881e900aa02340c540ab800e158c0ab814f01fa04fc1fe8405089a009402a816b015637040a881892636129c11040b3804a08cc0298caf195602cc34e811b028a15a40a5814f031505de2b181768167021c119802500a632ac65788208103093411f401181660042031c08100c501663168058836318b423640038c5a000a013c02700c506a63168468834f317c031419fa07600420cbc62d1cd50636175818c83270b7c031418f8c5a444205bc2eb016d00fe316803e831721ac008415f82be004203ac07500c506263e68010830f241c031418385d619220bfc06305d60c4a0bdc17b00c505f6175841c82f3091c03141778c5a41ba0b9c2eb082d05c617587e282df0bac9b04147828e00420b6c62d102905ae181801082d30fdc031416785d618a20b2c62d0c290576825801082af18b4302400f801e00420a9ca9100c5053e3168a66829718b48af41438c5a0eea0a0c7c100c504fe31690d0827b18b48cf41398936018a09ac85500c504a603188470021049e41e8010824704a40314117a54e018a089d27300c5044681e8062821f45a403140ffa206004207ec79d002103ee300806281db1bfc03140eb8cd2018a070c66300c5035e330806281ab195403140d18ca2018a067c64b00c5030e2d98062818319d403140bb8c06018a05cc65f00c502d632d806281330c14008408d84b20042044c251002101a6316830880b7095c008403b8bee0742012c007004a06240438088804b00ec02d80630466100c903802507ce10040438353210e41740a8937d044a06e4660878501320d1202dc403240e0094002816f00ea021c82e815126fa062c02d83ab030e199c06b405b9152233a01dc403004a00141258401011a0c8c02d8069061a018c05a81e50076114c31388511dfd02d6012824b08020014046832300d2018c01d84530c4e21447c3408d880208cc0ee81eb00c601a4798405b88020094125832300b601a60b783ab16ea199c099405b88020c8c012824b00c600ec09b80c308a601841d582dd08220d7201dc2fd16e9009604780890076100c04680b5004a016c098841f16e9016e201871b0172188c0478089007602d4012808d019a063c12f828309ea179c05d932d00b601a441c8523027502ee2998b8508aa18aa05cc08f011200ec05a802508060234066871b07f2024405c80bb01da0b0412b82fe8177458408840b98a2a07dc8ae84fd0bd21f4a05ac0910eda010c9c68213025a1ec201dc1a3008e0952012c08d0806009410f881b1bca04f407f821711050096201808f01124c6c0fc8527011a04cc38d809108020094008818f05fa08f409681f701d618b40b786bb024606ec31287b1042205d401d83c1211e02d4185830705ed02d61208000804b100c0478089263607e4293808d032e1c6c20080b5027603dc01283e707964c641918573221620fa05ac403011e022498d81f90a4e0234066871b07f2024428a812d03ee03ac27e82fd047a1bbc17c816f118a189402480b39056156405a408d811e022498d84030e360fe42008353210e4cbc82e8175034607e4293815102ca13f43118161031608940c3803b0aaa08f435d808d211e318463481eb18c902b618682aa811b087c65c8c1d042e3182044c28d0311020e998860f01dd00e6002802303ba00e2040c6792536014203fc6d90dae14a203ec7151f09004e0e2801280f318b417e406f8d6608f2033cd19198618e4696403d8a2a00f2032c1ff00c5016e2f4858b0a99016642c8308807300e410640558eee0042027c14f00c500f6288813a807305fc0b94029838a08f2013c1f303fe0a7a010c44d0441006e142801e803332ac65a8631197100260108062800f))) (q (q (ReplayFast.packedGroup 6 0x2609882c5026227f4004805700e1002609889fd0032043c4fd801b085e00744f5868b0011007600d842f24b6002600c810f026227ec15d8009015e266430d8d3f0446474c7088e070e7606f43f4874f057a260a00dc1310012278400c810f00122f44001801b0012145c080801d0701006e0018019021e04dc09880090a2e237c4998942803304dc004801b12a2006c098800913c2006400d8009003e008409c8ae3055a4e8c54f40218032006c06e804f099610a40048a4514d6031a00fc01b0a2e007c080800917a1007e001801b00122ea200ed3a5151d006e00181310036276400d8137026223a4027801d009e018400d81310012186c20689ea803b133c897939f21a5006e027838d003210a409b8517013a006c3db810101b21f143b0873f23ee16ec00e8917027223d200ec13712d5006e00183b900060064027813701da13644a5919b0ffa0ab441b401980060e2c0048367009e04c400c8a31221a0b4200cc04f026e1f1439f8019064e018495140198f7e1ebc027838d026e04c416184cb00c220bc85590f705b5005600180e904f6144c00b800f053e1acc16b905300661cd421f401380060132008c1130219003e0e280e6801b006c0544003800e004400180750032009400f8023001a004c0aa807d061605440078049008e0054933840709ee4df408d8133074a0c8a00ac01d003202ec07d80cf009605e42ca81470479003e00780288027023c0098281007e004e012800300ea006400f8023001a007400a811f080e00bc5e683df002608f400c802503c2023c0e2823f096601243f788a71189004e00e8025002500560018075003200940f0800d003e008c0478015253600c40a8806d0c460ff446284770042016a00ac00301f602ec006801f002201d400e8019004a0f9c0288c45253a1a7406783fd002a0c2c0938013802608f200acf59008a3a247b0817500590036012800300ea006400f8023003a00540068145029201440b181c1040201dc0d681c2803f000c00e8025045e007c0a281490e360e64028869d019e112c21c819d0745007e1178011000601d400e8019004a007c10682930072079c18581290056112c21a83548057009400c820d1aae0d34051401f845e000c00e801f043e0bb2010c02520f205c427e401f800601d400c802500560784010822f043e023c00883cb06ca01cc03681f10872007c16e8477098e00f441081c1118a09bc177805b061601ec071402b845e008410f83650056112c01280190006023c115822f004200dc041869d036e235c0d180570022025c3ef87af2236130c1c683b10aaa1f9c39f87db0a16087c05f814d04de0b4409682dd01f202b466e8ed90f9e1afc4df40378c4a04b40a6832e8057000c117821f003a0bb2014c0910f610086117821f00060074176800300ea00941ee81a7028211d401b81110a26023c008844b012e1f9c39f802102462084067810c8043015c8c94011800601d400e8019004a0044010822f07520ce421c844b067a00dc1064021800601d400c8025003a00ac01088bb0076008c3b68091000601d400c8025002200740158021117600ec5e4843503c2008c02b808f0052188c00e88bb0672257c0e088c502762f5c09584c10622094c2838aec80530044001801d0056008445d803b179210d401280750032008c024806d047e00a4031403b804a000c03a801900460444048803700fa1ec40678e74806f0094001807507ba069c0a0801903c202f449f81608057009400180750032008c008808f003a112c0f0802b07ba064c05e827b19020714021809108624e340a2887b026a096c462402b8022112c21c8021004a000c03a80190046253c015833d114601d400c802503c2015c047803714860adc0e08bc32656452418380df02ba2b840b080fe806f0cf4451807300da231431181c100b6094c5e18307131e2b82015c0210006007409d4021804a000c03a801900460044096810b0056064c0108439029a277a010c025000601d400c80230056004400e8d1f040204b4085819300420ce44f78bc9013a4b2c007402b800601d400880250032347c100801d02aa112c21a80b702522f22010c0250032008c00e8043009201ac225843500fa054c5e44011805604b40158003003a008401b802500ea006401180571eb6031439e87e100220c1c05b91630651004601281250122000c03a8515195641e400e8f7d0032008c0478821047a046c34e80bb07fa033c0c481452532068c093801107362312015c003003a00ac11782c700ba0ce2015c003003a009409d80751a3e080407b808f00320f9c0118f5b195632bc7b68f7d020a04240858e4b0122442c7bd81990d562314311800f04a60c1c0bf817280430084012800300ea023c00c812d012200dc0118cad19523dd47b68e4b00ae00ac06287370e7a1f8401d827f03ee051434e403b8aaa00741f3917d008605d43d8836d0f521fe42d685a910d215f44af837f15d9008601080f1012204ac01b800300ea0094047801d0032008c7be804300de47cc0b0825311890086001801d00ea0064012813b1f3603a40108037004632ac6578f7d0212042c037938705421aac1fe85910c4609840a04021804200de10f822f05ed00860128019006e03ba001c019004a08cc00180ef0042113401bd0870235008601280190006) (ReplayFast.packedGroup 5 0x9401381ed1579009e013802513f9009e0128029004e008400a84c7045e0aa4101809500ae04bc07f4027804e009457b4021804a0082013c02500122fb40018015004a131c53d851d0fce1e7c66b8abc804b0094004802b17d600ac0128027002a2afc3f3879f19ae2aea015c027002a06440018009005600bc5d9402b804e00ac00a82ad0012294455882e104460c347a6402b802a002402f8159035e2ac2013c02700e2015c0048aef000608bc00a820315bd009e1868025002a009c016802b157e1f9c3cf803114b100b60018027004a00240168baf006600bc004823d1ec900ce0048eec805b08bc001847d002a002407b80270b0e2d6409d8311002a2afc3f3879f0592009c01280f10d6a0ebc0448c671575009e001847d002a002435982cd004e13040168abf0fce1e7c3e390890082067c6338a968063422c00a402f830a0384005402d80060b34359801501ee002409d819f0dd605f4017402780062eac3e3800917b1009635d8151001208bc012823d003b002c00e8cc103a62dd2012c009047a006600180870032024a00ec003001601449568b74803300d40058050802b005400c8326802b0054096896d0006252c3e3800900322582006c27b038a009c00780330019006609680158012006400a89f1005a0084012815f003a000c0049117212e1e5c851879501622ecc577883309e24562012c003003a00243758025062e00be23f8bb2805b000c0048bb3004a0404015c00917d5009600489f0804300245f640158032007400a80210f8e000c1dc4021800600640128021003a121c0158bab005a057c56f402d83de40aa015c019002a1f1c00e4015804a008400e80290a3e121c00a815f15ed005641487df0f5e1f6c3de80b1088a140408a8317214242f485a8af717a62f8424780e5002a015c21e402980062ef2012c003004a2ef401280210dce20a2012c01d00421f1c0018025090e0ee2012c003175645348154021803a00843e389fc8043000c4ec401d803a007e004829c803b0aac00e80210046007c4144021803a008401188290fb602c4901815f057d008e001838a8043034c00e401f8fb602c49028396802b13840328014803b000c00f87dd06fa111416393430d0a41c400e8120803f000c414837c803b000c163837d088a121c16d92150fba1ed41f884e906d20dac00783568037000c28185010661006609d8009800604dc00c810f0262145c37480030a2e002400d810104b9006e00d8019021e2fd200dc01d0036145c00481010032043c0648aba803b006408785170012006c08082be8037000c00c810f077100260018019021e04c4004825d13ad)) (q (ReplayFast.packedGroup 4 0xe00181b10009009e002800303510096001855d0009008600280030285007e1198004803b08c4002401b8bf2001200cc5f70009005e2fa8004802b111c0024013889a0012008c2270009003e03c8004801b00140018447001a00245de400d80060014223838a8013000c002855d045900160018005002a00242638019003614743ee86850716285408e40098032007a002c01900120a74006801501ee004c001801500c20064002821b04060e2a002c003002a0184004801903be131c00d851d0fce1cfc00287531b22362c04a800f0431001600180090032077c00a8061000a07ac0f381dd1aae02fc10c8095001e01446e692391b01003e00a80f7007a035406b81ab07c2092a006c003001a0f6400a84c70032006c28e87dd0f6a04741c584451c49003600680650032006c00e8015098e14743ee87b50041003600180190716001c00a80f70012111409d803d002e0a3c08b8195014a00440018181014e0294004823d001a003c26986cf237a09da00bc445002a131c00c801b0a3a1f6c3de8009023a0aac1b3809f23b6184401281f501b6005c11e402580320d9c00a84c70036147422283db0fba1ed42f883f2804304742748366803b000c1c58019804200241178487047a054400c801c8043000c0108015098e29ec28e87db0162) (q (ReplayFast.packedGroup 3 0x3d400582cf0031000e0018006801b001c006813100050036003800d0007000c00a400d800e004c00780610036004404d800c801f04dc011400d80420a22003c00f000e009400f8005001a009c00b4007800e00340128005003e4bb2004c009020d00662c180188053209c00c400b8676002a011c00912d9008618e800a803b00244cb401b801227f2007c0190016001c00a801d01e6009400d800f1f15005e0038f76802b0094003800b0032005400e801b1eed0026004800b8032002c14e811d003e005c00c8025002a001c976400b804a008c010801f00163e2a011c517001d006601480090045001600c801b0051) (ReplayFast.packedGroup 1 0x1a000c28b80090002000c00681310039000601280050002007c003801300521cdc39d80b10e9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31299 : (runProg 6 (evenMask 217) (s31299,get4 s31299 0) p31299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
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
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h63 h64 h70 h78 h80 h87 h90 h94 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31299 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3820,(R Z7832 u64 64),(R u1 Z3 1)⟩,⟨Z1156,(R Z5333 u87 87),Z1156,Z1156⟩,⟨(R u70 Z1982 70),(R Z5994 u94 94),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2763,(R Z7109 u94 94),Z2763,Z2763⟩⟩,⟨⟨Z194,Z4576,Z194,Z194⟩,⟨Z1369,(R Z5546 u87 87),Z1369,Z1369⟩,⟨Z2195,Z6422,Z2195,Z2195⟩,⟨(R u113 Z2937 113),Z7419,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4976 u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1515 u77 77) u94 94),Z5712,(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R u45 Z2331 45),Z6616,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3308,Z7576,Z3308,Z3308⟩⟩,⟨⟨Z995,(R Z5206 u126 126),Z995,Z995⟩,⟨Z1778,Z5789,Z1778,Z1778⟩,⟨(R u49 Z2588 49),(R Z6817 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3575,Z7679,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3860,Z35,Z35⟩,⟨(R u8 Z1207 8),(R (R Z5372 u63 63) u127 127),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2044,Z6132,Z2044,Z2044⟩,⟨(R Z2834 u127 127),(R Z7143 u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z320,(R (R Z4648 u63 63) u127 127),Z320,Z320⟩,⟨Z1409,(R Z5572 u87 87),Z1409,Z1409⟩,⟨(R u107 Z2228 107),(R Z6460 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u90 Z2988 90),(R Z7454 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z748 u16 16),Z5007,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1584,Z5734,Z1584,Z1584⟩,⟨(R (R Z2460 u16 16) u64 64),Z6690,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3326,(R (R Z7604 u64 64) u94 94),Z3326,Z3326⟩⟩,⟨⟨Z1017,Z5252,Z1017,Z1017⟩,⟨Z1840,(R (R Z5815 u63 63) u127 127),Z1840,Z1840⟩,⟨Z2647,(R Z6849 u94 94),Z2647,Z2647⟩,⟨Z3620,(R Z7734 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4108,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R Z5396 u63 63) u127 127),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u8 Z2062 8),(R (R Z6230 u64 64) u74 74),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2859,(R (R Z7218 u74 74) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z4712,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R Z1435 u26 26),Z5657,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2246 43),(R Z6490 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3067,Z7489,Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5028 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1636,Z5754,Z1636,Z1636⟩,⟨(R u113 Z2513 113),Z6745,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3412,Z7628,Z3412,Z3412⟩⟩,⟨⟨Z1034,Z5274,Z1034,Z1034⟩,⟨Z1875,Z5840,Z1875,Z1875⟩,⟨Z2670,Z6870,Z2670,Z2670⟩,⟨Z3684,(R Z7774 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4475,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1296,(R Z5525 u87 87),Z1296,Z1296⟩,⟨Z2089,Z6354,Z2089,Z2089⟩,⟨Z2880,(R (R Z7277 u64 64) u74 74),Z2880,Z2880⟩⟩,⟨⟨(R u43 Z525 43),Z4931,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u90 Z1454 90),(R Z5691 u126 126),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2278 107),(R Z6580 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3103,(R Z7537 u94 94),Z3103,Z3103⟩⟩,⟨⟨Z960,(R (R Z5050 u63 63) u127 127),Z960,Z960⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5772 u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2532 49),Z6794,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3467,(R Z7657 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u22 Z1100 22),(R (R Z5297 u63 63) u127 127),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u109 Z1930 109),(R (R (R Z5862 u63 63) u126 126) u127 127),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),Z7078,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3761,(R Z7792 u94 94),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,Z7837,(R u65 Z20 65)⟩,⟨Z1160,(R Z5337 u87 87),Z1160,Z1160⟩,⟨Z1996,Z6006,Z1996,Z1996⟩,⟨(R Z2783 u86 86),Z7114,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4586 u63 63) u127 127),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1385,(R (R (R Z5550 u63 63) u87 87) u127 127),Z1385,Z1385⟩,⟨(R (R Z2206 u74 74) u110 110),Z6432,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨Z2949,(R Z7425 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u80 Z608 80),Z4992,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1523,Z5718,Z1523,Z1523⟩,⟨(R u45 Z2337 45),Z6630,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3312 u126 126) u127 127),(R Z7587 u64 64),(R (R Z3312 u126 126) u127 127),(R (R Z3312 u126 126) u127 127)⟩⟩,⟨⟨Z999,(R Z5225 u87 87),Z999,Z999⟩,⟨Z1782,Z5798,Z1782,Z1782⟩,⟨(R u113 Z2605 113),Z6822,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3585,Z7683,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1212 22),Z5377,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2049,Z6152,Z2049,Z2049⟩,⟨(R (R Z2838 u87 87) u127 127),Z7159,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4680,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1413,(R (R (R Z5576 u63 63) u87 87) u127 127),Z1413,Z1413⟩,⟨(R u107 Z2233 107),Z6469,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3002 43),(R Z7458 u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z767,Z5012,Z767,Z767⟩,⟨Z1601,Z5740,Z1601,Z1601⟩,⟨(R Z2482 u110 110),(R Z6698 u64 64),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3337,Z7610,Z3337,Z3337⟩⟩,⟨⟨Z1021,(R (R Z5257 u63 63) u127 127),Z1021,Z1021⟩,⟨Z1851,(R (R Z5822 u63 63) u127 127),Z1851,Z1851⟩,⟨Z2651,(R Z6853 u94 94),Z2651,Z2651⟩,⟨Z3639,(R Z7739 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4120 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1275 u26 26),Z5404,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2066,Z6304,Z2066,Z2066⟩,⟨Z2867,(R (R Z7229 u74 74) u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4726 u63 63) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1441 90),Z5663,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2250 43),(R Z6530 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3077 u64 64),(R Z7503 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5034 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5759 u126 126),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z6763 u64 64) u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3420,(R Z7634 u94 94),Z3420,Z3420⟩⟩,⟨⟨Z1040,Z5280,Z1040,Z1040⟩,⟨Z1881,(R Z5845 u126 126),Z1881,Z1881⟩,⟨Z2674,Z6874,Z2674,Z2674⟩,⟨Z3708,(R Z7778 u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4510 u63 63) u127 127),Z175,Z175⟩,⟨(R u90 Z1342 90),(R Z5534 u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2099 u72 72),Z6386,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2884,Z7398,Z2884,Z2884⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4936 u63 63) u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1464,(R (R Z5697 u63 63) u127 127),Z1464,Z1464⟩,⟨(R u45 Z2306 45),(R Z6588 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3113 45),Z7557,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z982,(R Z5054 u126 126),Z982,Z982⟩,⟨Z1731,(R Z5777 u126 126),Z1731,Z1731⟩,⟨(R u113 Z2552 113),Z6800,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3495,Z7665,Z3495,Z3495⟩⟩,⟨⟨(R u22 Z1108 22),(R Z5301 u126 126),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1949,(R Z5866 u126 126),Z1949,Z1949⟩,⟨(R u113 Z2719 113),Z7087,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3765,Z7797,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3842,Z7843,(R u65 Z24 65)⟩,⟨Z1164,Z5357,Z1164,Z1164⟩,⟨Z2021,(R Z6026 u64 64),Z2021,Z2021⟩,⟨Z2787,Z7131,Z2787,Z2787⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4610,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1393,(R Z5561 u87 87),Z1393,Z1393⟩,⟨(R u43 Z2216 43),Z6440,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2970 u26 26),Z7430,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u45 Z631 45),Z4998,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1572,(R Z5723 u126 126),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6658,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3316 u126 126),(R Z7596 u64 64),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨Z1003,(R Z5230 u87 87),Z1003,Z1003⟩,⟨(R u107 Z1815 107),(R Z5805 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2616 113),(R Z6828 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3601,(R Z7687 u64 64),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1216 22),(R (R Z5381 u63 63) u127 127),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2054,(R Z6168 u64 64),Z2054,Z2054⟩,⟨Z2843,Z7167,Z2843,Z2843⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z4688 u126 126),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1421,(R (R (R Z5580 u63 63) u87 87) u127 127),Z1421,Z1421⟩,⟨(R u107 Z2237 107),Z6474,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3033 107),Z7469,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z5016,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R Z1621 u127 127),(R Z5745 u126 126),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2505 49),(R Z6712 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,Z7614,Z3357,Z3357⟩⟩,⟨⟨Z1026,Z5265,Z1026,Z1026⟩,⟨Z1859,(R Z5830 u126 126),Z1859,Z1859⟩,⟨Z2659,Z6857,Z2659,Z2659⟩,⟨Z3656,Z7759,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4278,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1281 90),(R (R Z5411 u63 63) u127 127),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2076,Z6326,Z2076,Z2076⟩,⟨Z2871,(R (R Z7248 u74 74) u94 94),Z2871,Z2871⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R (R Z4731 u63 63) u126 126) u127 127),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1446,Z5668,Z1446,Z1446⟩,⟨(R u107 Z2270 107),Z6554,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3089,(R Z7522 u94 94),Z3089,Z3089⟩⟩,⟨⟨(R u90 Z923 90),(R (R Z5041 u63 63) u127 127),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u80 Z1659 80),Z5764,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2523 49),Z6783,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3436,Z7647,Z3436,Z3436⟩⟩,⟨⟨(R (R Z1089 u86 86) u87 87),(R (R Z5284 u63 63) u127 127),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1886,(R (R Z5851 u63 63) u127 127),Z1886,Z1886⟩,⟨Z2678,(R Z6883 u64 64),Z2678,Z2678⟩,⟨Z3719,(R Z7783 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4550 u63 63) u127 127),Z182,Z182⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),(R Z5538 u87 87),(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R u90 (R Z1356 u74 74) 90) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6404,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2888,Z7406,Z2888,Z2888⟩⟩,⟨⟨(R u107 Z557 107),Z4947,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1471,(R (R Z5704 u63 63) u127 127),Z1471,Z1471⟩,⟨(R u45 Z2311 45),(R Z6596 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3153 u126 126) u127 127),Z7568,(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z986,Z5196,Z986,Z986⟩,⟨Z1756,(R Z5781 u126 126),Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z6806,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3503,Z7669,Z3503,Z3503⟩⟩,⟨⟨(R u22 (R Z1118 u6 6) 22),(R (R Z5306 u63 63) u127 127),(R u22 (R Z1118 u6 6) 22),(R u22 (R Z1118 u6 6) 22)⟩,⟨(R Z1966 u6 6),(R (R Z5870 u63 63) u127 127),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2734,(R Z7098 u94 94),Z2734,Z2734⟩,⟨Z3793,(R Z7814 u64 64),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3848,(R Z7850 u64 64),(R u65 Z28 65)⟩,⟨Z1168,(R (R Z5362 u63 63) u127 127),Z1168,Z1168⟩,⟨Z2032,Z6118,Z2032,Z2032⟩,⟨Z2810,(R Z7139 u94 94),Z2810,Z2810⟩⟩,⟨⟨(R u8 Z305 8),Z4632,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1403,(R Z5567 u87 87),Z1403,Z1403⟩,⟨(R u43 Z2224 43),Z6450,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2976 90),Z7448,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z736,Z5002,Z736,Z736⟩,⟨Z1577,(R Z5730 u126 126),Z1577,Z1577⟩,⟨(R Z2456 u64 64),(R Z6672 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3320,(R Z7600 u94 94),Z3320,Z3320⟩⟩,⟨⟨Z1007,(R (R (R Z5234 u63 63) u87 87) u127 127),Z1007,Z1007⟩,⟨(R u107 Z1828 107),(R (R Z5810 u63 63) u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2633,Z6842,Z2633,Z2633⟩,⟨Z3616,(R (R Z7704 u64 64) u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u8 Z1221 8),Z5387,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2058 8),(R (R Z6200 u74 74) u94 94),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2850,(R (R Z7193 u74 74) u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u8 Z363 8),Z4700,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1431,(R (R Z5584 u87 87) u126 126),Z1431,Z1431⟩,⟨(R u107 Z2241 107),Z6482,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3047 u127 127),Z7479,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z5020 u63 63) u127 127),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1625,(R (R Z5749 u63 63) u127 127),Z1625,Z1625⟩,⟨(R u113 Z2509 113),Z6738,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3393,(R Z7622 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z1030,Z5270,Z1030,Z1030⟩,⟨Z1867,(R Z5835 u126 126),Z1867,Z1867⟩,⟨Z2664,Z6865,Z2664,Z2664⟩,⟨Z3677,(R Z7768 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),(R Z4384 u87 87),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u90 Z1287 90),(R (R Z5416 u63 63) u127 127),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2081,Z6340,Z2081,Z2081⟩,⟨Z2876,(R (R Z7260 u74 74) u94 94),Z2876,Z2876⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4926,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1450 90),Z5674,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2274 107),(R Z6574 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3098,(R Z7533 u94 94),Z3098,Z3098⟩⟩,⟨⟨Z941,(R Z5045 u126 126),Z941,Z941⟩,⟨(R u80 Z1670 80),Z5768,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u49 Z2528 49),Z6788,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3462,(R Z7653 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R Z1094 u87 87),(R (R Z5291 u63 63) u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1890,(R (R Z5856 u63 63) u127 127),Z1890,Z1890⟩,⟨(R u49 Z2682 49),Z7069,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3756,(R Z7787 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4562,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1360,(R Z5542 u87 87),Z1360,Z1360⟩,⟨Z2155,(R Z6414 u94 94),Z2155,Z2155⟩,⟨Z2892,(R Z7414 u94 94),Z2892,Z2892⟩⟩,⟨⟨Z568,(R Z4969 u87 87),Z568,Z568⟩,⟨Z1505,Z5708,Z1505,Z1505⟩,⟨(R u109 Z2323 109),(R (R Z6600 u64 64) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3181 u64 64),Z7572,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z991,Z5202,Z991,Z991⟩,⟨Z1771,(R (R Z5785 u63 63) u127 127),Z1771,Z1771⟩,⟨Z2575,Z6812,Z2575,Z2575⟩,⟨Z3553,Z7675,Z3553,Z3553⟩⟩,⟨⟨Z1152,(R Z5310 u126 126),Z1152,Z1152⟩,⟨(R u70 Z1973 70),Z5978,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u22 Z2750 22),Z7103,(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3799,Z7823,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3821,Z7833,(R u1 Z9 1)⟩,⟨Z1157,(R Z5334 u87 87),Z1157,Z1157⟩,⟨(R u70 Z1985 70),(R Z5996 u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2772,Z7110,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z206 1),Z4580,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1371,(R Z5547 u87 87),Z1371,Z1371⟩,⟨(R Z2202 u110 110),Z6426,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2942,Z7420,Z2942,Z2942⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4977 u87 87) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1516 u77 77) u94 94),Z5714,(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u45 Z2332 45),Z6620,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3309,(R Z7577 u64 64),Z3309,Z3309⟩⟩,⟨⟨Z996,(R (R Z5207 u63 63) u127 127),Z996,Z996⟩,⟨Z1779,Z5791,Z1779,Z1779⟩,⟨(R u113 Z2602 113),Z6819,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3578,Z7680,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u8 Z1209 8),Z5373,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2046,(R Z6134 u94 94),Z2046,Z2046⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R Z7144 u64 64) u94 94),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z326,(R Z4666 u126 126),Z326,Z326⟩,⟨Z1410,(R Z5573 u87 87),Z1410,Z1410⟩,⟨(R u107 Z2229 107),Z6464,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u90 Z2992 90),(R Z7455 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z749 u16 16),Z5009,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1586,Z5735,Z1586,Z1586⟩,⟨(R u80 Z2479 80),Z6692,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3327,Z7605,Z3327,Z3327⟩⟩,⟨⟨Z1018,Z5253,Z1018,Z1018⟩,⟨Z1847,(R (R (R Z5816 u63 63) u126 126) u127 127),Z1847,Z1847⟩,⟨Z2648,(R Z6850 u94 94),Z2648,Z2648⟩,⟨Z3632,(R Z7735 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4115 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5401 u126 126),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2063,Z6298,Z2063,Z2063⟩,⟨(R Z2864 u64 64),(R Z7221 u74 74),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4716 u126 126),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1437 u26 26),Z5660,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2247 43),(R Z6492 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3073 u64 64),(R Z7492 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5029,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1647 u64 64),Z5756,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2515 113),(R Z6747 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3413,(R Z7629 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z1037,(R Z5275 u126 126),Z1037,Z1037⟩,⟨Z1876,(R Z5841 u126 126),Z1876,Z1876⟩,⟨Z2671,Z6871,Z2671,Z2671⟩,⟨Z3686,(R (R Z7775 u64 64) u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4476,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1306,(R Z5527 u87 87),Z1306,Z1306⟩,⟨Z2092,Z6356,Z2092,Z2092⟩,⟨Z2881,(R (R Z7286 u64 64) u74 74),Z2881,Z2881⟩⟩,⟨⟨(R u43 Z531 43),Z4932,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1455 90),(R (R Z5692 u63 63) u127 127),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2299 45),(R Z6582 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3104,(R (R Z7538 u64 64) u94 94),Z3104,Z3104⟩⟩,⟨⟨Z970,Z5051,Z970,Z970⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5773 u63 63) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2549 113),Z6796,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3488,(R Z7658 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u22 Z1102 22),Z5298,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u109 Z1931 109),Z5863,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),(R Z7081 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3762,(R (R Z7793 u64 64) u94 94),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,Z7838,(R u65 Z21 65)⟩,⟨Z1161,(R (R (R Z5339 u63 63) u87 87) u127 127),Z1161,Z1161⟩,⟨Z2006,Z6007,Z2006,Z2006⟩,⟨(R (R Z2784 u86 86) u126 126),Z7116,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4588 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1388,(R Z5556 u87 87),Z1388,Z1388⟩,⟨(R u43 Z2212 43),Z6434,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2958,Z7427,Z2958,Z2958⟩⟩,⟨⟨(R u80 Z609 80),Z4993,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u22 Z1528 22),Z5719,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6638,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3313 u126 126) u127 127),(R Z7588 u94 94),(R (R Z3313 u126 126) u127 127),(R (R Z3313 u126 126) u127 127)⟩⟩,⟨⟨Z1000,(R Z5226 u87 87),Z1000,Z1000⟩,⟨Z1784,(R Z5800 u126 126),Z1784,Z1784⟩,⟨(R u113 Z2612 113),Z6823,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3586,(R Z7684 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5378,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2050,Z6156,Z2050,Z2050⟩,⟨(R (R Z2839 u87 87) u127 127),Z7160,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z348 u72 72),Z4682,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1418,(R Z5577 u87 87),Z1418,Z1418⟩,⟨(R u107 Z2234 107),Z6470,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3007 43),(R (R Z7460 u64 64) u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z776 u77 77),Z5013,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1610,(R Z5741 u126 126),Z1610,Z1610⟩,⟨(R u49 Z2490 49),(R Z6700 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3339,(R Z7611 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z1022,Z5258,Z1022,Z1022⟩,⟨Z1853,(R (R Z5827 u63 63) u127 127),Z1853,Z1853⟩,⟨Z2652,(R Z6854 u94 94),Z2652,Z2652⟩,⟨Z3641,(R (R Z7740 u64 64) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4200 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1276 u26 26),Z5405,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u8 Z2067 8),(R Z6314 u94 94),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2868,(R Z7232 u74 74),Z2868,Z2868⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R (R Z4728 u63 63) u127 127),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u90 Z1442 90),Z5665,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2251 43),(R Z6534 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3078 u64 64),Z7507,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5035 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5760 u63 63) u127 127),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z6779,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3432,Z7635,Z3432,Z3432⟩⟩,⟨⟨Z1041,Z5281,Z1041,Z1041⟩,⟨Z1882,(R (R Z5846 u63 63) u127 127),Z1882,Z1882⟩,⟨Z2675,(R Z6877 u64 64),Z2675,Z2675⟩,⟨Z3710,(R Z7779 u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4512 u63 63) u127 127),Z176,Z176⟩,⟨(R u90 Z1348 90),(R Z5535 u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2100 u72 72),Z6392,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2885,Z7399,Z2885,Z2885⟩⟩,⟨⟨(R u107 Z551 107),Z4940,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1466,Z5699,Z1466,Z1466⟩,⟨(R u45 Z2308 45),(R Z6590 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 Z3115 45),(R Z7560 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z5055 u63 63) u127 127),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1742,(R (R Z5778 u63 63) u127 127),Z1742,Z1742⟩,⟨(R u113 Z2553 113),Z6801,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3496,(R Z7666 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R u22 Z1110 22),(R (R Z5302 u63 63) u127 127),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1955,(R (R Z5867 u63 63) u127 127),Z1955,Z1955⟩,⟨(R u113 Z2720 113),Z7091,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3767,Z7798,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3843,(R Z7845 u64 64),(R u65 Z25 65)⟩,⟨Z1165,Z5358,Z1165,Z1165⟩,⟨Z2025,(R Z6028 u64 64),Z2025,Z2025⟩,⟨Z2797,Z7135,Z2797,Z2797⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(R Z4616 u126 126),(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1394,(R Z5563 u87 87),Z1394,Z1394⟩,⟨(R u43 Z2218 43),Z6442,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2971 u26 26),Z7431,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u45 Z633 45),Z4999,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1573,(R (R Z5724 u63 63) u127 127),Z1573,Z1573⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6662,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3317,(R Z7597 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z1004,(R Z5231 u87 87),Z1004,Z1004⟩,⟨(R u107 Z1818 107),(R (R Z5806 u63 63) u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2617 113),(R Z6830 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3613,(R Z7699 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 (R u8 Z1217 8) 22),Z5382,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2055,(R Z6182 u74 74),Z2055,Z2055⟩,⟨Z2844,(R Z7169 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4690 u63 63) u127 127),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1422,(R Z5581 u87 87),Z1422,Z1422⟩,⟨(R u107 Z2238 107),Z6476,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3035 107),Z7474,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u80 Z809 80),Z5017,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z5746 u63 63) u127 127),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2506 113),Z6733,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,(R Z7617 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z1027,(R Z5266 u126 126),Z1027,Z1027⟩,⟨Z1862,(R (R Z5831 u63 63) u127 127),Z1862,Z1862⟩,⟨Z2661,Z6858,Z2661,Z2661⟩,⟨Z3671,(R Z7762 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4294,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1283 90),Z5412,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2077,Z6328,Z2077,Z2077⟩,⟨Z2873,(R (R Z7257 u74 74) u94 94),Z2873,Z2873⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R (R (R Z4732 u63 63) u126 126) u127 127),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1447,Z5669,Z1447,Z1447⟩,⟨(R u107 Z2271 107),(R Z6566 u64 64),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3090,Z7526,Z3090,Z3090⟩⟩,⟨⟨(R u90 Z924 90),Z5042,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1660,Z5765,Z1660,Z1660⟩,⟨(R u49 Z2524 49),(R Z6784 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3437,Z7648,Z3437,Z3437⟩⟩,⟨⟨(R (R Z1090 u86 86) u87 87),Z5285,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1887,(R (R (R Z5852 u63 63) u126 126) u127 127),Z1887,Z1887⟩,⟨Z2679,(R Z7040 u74 74),Z2679,Z2679⟩,⟨Z3722,(R Z7784 u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z183,(R (R Z4552 u63 63) u127 127),Z183,Z183⟩,⟨(R u90 (R Z1357 u74 74) 90),(R Z5539 u87 87),(R u90 (R Z1357 u74 74) 90),(R u90 (R Z1357 u74 74) 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6406,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2889,Z7407,Z2889,Z2889⟩⟩,⟨⟨(R u107 Z558 107),Z4949,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1477,(R Z5705 u126 126),Z1477,Z1477⟩,⟨(R u45 Z2312 45),(R (R Z6597 u64 64) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3176,(R Z7569 u94 94),Z3176,Z3176⟩⟩,⟨⟨(R Z988 u87 87),Z5197,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1768,(R (R Z5782 u63 63) u127 127),Z1768,Z1768⟩,⟨(R u113 Z2557 113),(R Z6809 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3505,(R Z7672 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z1149,Z5307,Z1149,Z1149⟩,⟨(R Z1967 u6 6),(R (R (R Z5871 u63 63) u126 126) u127 127),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u22 Z2738 22),Z7099,(R u22 Z2738 22),(R u22 Z2738 22)⟩,⟨Z3794,Z7815,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,(R Z7851 u64 64),(R u65 Z29 65)⟩,⟨Z1201,Z5366,Z1201,Z1201⟩,⟨Z2035,Z6120,Z2035,Z2035⟩,⟨(R Z2813 u63 63),(R Z7140 u94 94),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u8 Z308 8),Z4640,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1404,(R Z5569 u87 87),Z1404,Z1404⟩,⟨(R u43 Z2225 43),Z6454,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u90 Z2982 90),Z7449,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z741,Z5003,Z741,Z741⟩,⟨Z1578,(R (R Z5731 u63 63) u127 127),Z1578,Z1578⟩,⟨(R Z2457 u16 16),Z6674,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3322,(R Z7601 u94 94),Z3322,Z3322⟩⟩,⟨⟨Z1008,Z5247,Z1008,Z1008⟩,⟨(R u107 Z1830 107),Z5811,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2639,Z6843,Z2639,Z2639⟩,⟨Z3617,Z7708,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,Z4084,Z88,Z88⟩,⟨Z1245,(R (R Z5389 u63 63) u127 127),Z1245,Z1245⟩,⟨(R u8 Z2059 8),(R Z6204 u74 74),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2852,(R (R Z7206 u74 74) u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u8 Z372 8),(R Z4702 u126 126),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1432,(R (R (R Z5585 u63 63) u87 87) u127 127),Z1432,Z1432⟩,⟨(R u43 Z2243 43),Z6484,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3052,(R Z7482 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z5023,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1626,(R Z5750 u126 126),Z1626,Z1626⟩,⟨(R u113 Z2510 113),(R Z6739 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3394,Z7623,Z3394,Z3394⟩⟩,⟨⟨Z1031,Z5271,Z1031,Z1031⟩,⟨Z1870,(R (R Z5836 u63 63) u127 127),Z1870,Z1870⟩,⟨Z2665,Z6866,Z2665,Z2665⟩,⟨Z3679,(R Z7769 u94 94),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),(R (R (R Z4420 u63 63) u87 87) u127 127),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R u90 Z1290 90),(R (R (R Z5417 u63 63) u126 126) u127 127),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2083,(R Z6346 u64 64),Z2083,Z2083⟩,⟨Z2877,(R (R Z7261 u74 74) u94 94),Z2877,Z2877⟩⟩,⟨⟨Z512,Z4927,Z512,Z512⟩,⟨(R u90 Z1451 90),(R (R Z5679 u63 63) u127 127),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2275 107),(R Z6576 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3100,(R Z7534 u94 94),Z3100,Z3100⟩⟩,⟨⟨Z954,(R (R Z5046 u63 63) u127 127),Z954,Z954⟩,⟨(R u80 Z1671 80),Z5769,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u49 Z2529 49),Z6789,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3463,(R Z7654 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u22 Z1096 22),Z5293,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u45 Z1892 45),(R Z5858 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2688 49),Z7070,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3758,(R Z7788 u94 94),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4568,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1362,(R Z5543 u87 87),Z1362,Z1362⟩,⟨Z2175,(R Z6416 u94 94),Z2175,Z2175⟩,⟨(R u49 Z2902 49),Z7415,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z579,(R Z4972 u87 87),Z579,Z579⟩,⟨Z1507,Z5709,Z1507,Z1507⟩,⟨(R u109 Z2325 109),Z6604,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3182 u64 64),Z7573,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z992,Z5203,Z992,Z992⟩,⟨Z1772,(R Z5786 u126 126),Z1772,Z1772⟩,⟨(R u49 Z2576 49),Z6813,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3555,Z7676,Z3555,Z3555⟩⟩,⟨⟨Z1153,(R (R Z5311 u63 63) u127 127),Z1153,Z1153⟩,⟨(R u70 Z1976 70),Z5980,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u22 Z2752 22),Z7105,(R u22 Z2752 22),(R u22 Z2752 22)⟩,⟨Z3800,Z7828,Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3823,Z7834,(R u1 Z18 1)⟩,⟨Z1158,(R Z5335 u87 87),Z1158,Z1158⟩,⟨(R u70 Z1988 70),Z6000,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2781 u126 126),Z7111,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4582 u126 126),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1383,(R Z5548 u87 87),Z1383,Z1383⟩,⟨(R (R Z2203 u74 74) u110 110),Z6428,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨Z2946,(R Z7422 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z596 80),(R (R (R Z4978 u63 63) u87 87) u127 127),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R (R Z1517 u77 77) u94 94),(R Z5715 u126 126),(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u45 Z2334 45),Z6624,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3310,(R Z7579 u94 94),Z3310,Z3310⟩⟩,⟨⟨Z997,(R Z5223 u87 87),Z997,Z997⟩,⟨Z1780,Z5792,Z1780,Z1780⟩,⟨(R u113 Z2603 113),(R Z6820 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3581,(R Z7681 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1210,Z5375,Z1210,Z1210⟩,⟨Z2047,(R Z6136 u94 94),Z2047,Z2047⟩,⟨(R Z2836 u87 87),Z7146,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z341,(R (R Z4672 u63 63) u127 127),Z341,Z341⟩,⟨Z1411,(R Z5574 u87 87),Z1411,Z1411⟩,⟨(R u107 Z2230 107),Z6466,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2993 u126 126),(R Z7456 u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u80 Z756 80),(R Z5010 u126 126),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1589,(R Z5736 u126 126),Z1589,Z1589⟩,⟨(R u80 Z2480 80),Z6694,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3328,Z7607,Z3328,Z3328⟩⟩,⟨⟨Z1019,Z5255,Z1019,Z1019⟩,⟨Z1849,Z5818,Z1849,Z1849⟩,⟨Z2649,(R Z6851 u94 94),Z2649,Z2649⟩,⟨Z3633,(R Z7736 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4116 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R Z5402 u63 63) u127 127),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u8 Z2064 8),Z6300,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2865 u64 64),(R Z7223 u74 74),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R Z4720 u63 63) u127 127),(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨(R Z1439 u26 26),(R Z5661 u126 126),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u43 Z2248 43),(R Z6498 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3074 u64 64),(R Z7500 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5031,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5757,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z6755 u74 74) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3417,Z7630,Z3417,Z3417⟩⟩,⟨⟨Z1038,(R (R Z5276 u63 63) u127 127),Z1038,Z1038⟩,⟨Z1878,(R (R Z5842 u63 63) u127 127),Z1878,Z1878⟩,⟨Z2672,Z6872,Z2672,Z2672⟩,⟨Z3688,(R Z7776 u94 94),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z161,Z4497,Z161,Z161⟩,⟨(R u90 Z1335 90),(R (R (R Z5531 u63 63) u87 87) u127 127),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2097 u72 72),(R Z6366 u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2882,(R (R Z7289 u64 64) u74 74),Z2882,Z2882⟩⟩,⟨⟨(R u107 Z542 107),Z4934,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1457,Z5693,Z1457,Z1457⟩,⟨(R u45 Z2300 45),(R Z6584 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3105,Z7548,Z3105,Z3105⟩⟩,⟨⟨Z971,(R Z5052 u126 126),Z971,Z971⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5774,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6797 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3489,(R (R Z7659 u64 64) u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u22 Z1104 22),Z5299,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1939,(R Z5864 u126 126),Z1939,Z1939⟩,⟨(R u113 Z2714 113),Z7083,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3763,(R (R Z7795 u64 64) u94 94),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R Z7839 u64 64),(R u65 Z22 65)⟩,⟨Z1162,Z5352,Z1162,Z1162⟩,⟨Z2018,Z6008,Z2018,Z2018⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7117 u64 64),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z239 65),Z4600,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1391,(R (R (R Z5558 u63 63) u87 87) u127 127),Z1391,Z1391⟩,⟨(R u43 Z2213 43),Z6436,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2960,Z7428,Z2960,Z2960⟩⟩,⟨⟨Z611,Z4995,Z611,Z611⟩,⟨(R u22 Z1534 22),Z5720,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6650 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3314 u126 126) u127 127),Z7591,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z1001,(R Z5227 u87 87),Z1001,Z1001⟩,⟨(R u43 Z1789 43),(R (R Z5801 u63 63) u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),Z6824,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3589,Z7685,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1214 22),Z5379,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2051,Z6160,Z2051,Z2051⟩,⟨Z2840,Z7161,Z2840,Z2840⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4684,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1419,(R Z5578 u87 87),Z1419,Z1419⟩,⟨(R u107 Z2235 107),Z6471,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3009 43),Z7464,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z5014,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R Z1619 u87 87),(R (R Z5742 u63 63) u127 127),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2496 49),(R Z6708 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3351,Z7612,Z3351,Z3351⟩⟩,⟨⟨Z1023,Z5262,Z1023,Z1023⟩,⟨Z1856,Z5828,Z1856,Z1856⟩,⟨Z2653,(R (R Z6855 u64 64) u94 94),Z2653,Z2653⟩,⟨Z3652,(R Z7747 u64 64),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4252 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1278 u26 26),Z5409,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u8 Z2068 8),(R Z6316 u94 94),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2869,(R Z7233 u74 74),Z2869,Z2869⟩⟩,⟨⟨Z463,(R (R (R Z4729 u63 63) u126 126) u127 127),Z463,Z463⟩,⟨(R u90 Z1443 90),Z5666,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2252 43),(R Z6536 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3079,Z7508,Z3079,Z3079⟩⟩,⟨⟨Z883,Z5039,Z883,Z883⟩,⟨Z1656,Z5761,Z1656,Z1656⟩,⟨(R u113 Z2521 113),Z6780,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3433,(R Z7643 u94 94),Z3433,Z3433⟩⟩,⟨⟨Z1042,Z5282,Z1042,Z1042⟩,⟨Z1884,(R (R Z5849 u63 63) u127 127),Z1884,Z1884⟩,⟨Z2676,(R Z6880 u64 64),Z2676,Z2676⟩,⟨Z3712,(R (R Z7781 u64 64) u94 94),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z177,Z4514,Z177,Z177⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),(R Z5536 u87 87),(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R u90 (R Z1354 u74 74) 90) u94 94)⟩,⟨(R Z2101 u72 72),(R Z6400 u64 64),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2886,Z7401,Z2886,Z2886⟩⟩,⟨⟨(R u107 Z554 107),Z4942,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1467,(R Z5700 u126 126),Z1467,Z1467⟩,⟨(R u45 Z2309 45),(R Z6592 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3150 109),Z7561,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z984 u87 87),(R (R (R Z5056 u63 63) u126 126) u127 127),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1754,Z5779,Z1754,Z1754⟩,⟨(R u113 Z2554 113),Z6802,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3498,Z7667,Z3498,Z3498⟩⟩,⟨⟨(R u22 Z1113 22),Z5304,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1964,(R (R (R Z5868 u63 63) u126 126) u127 127),Z1964,Z1964⟩,⟨(R u113 Z2725 113),Z7095,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3773,Z7803,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3845,(R Z7847 u64 64),(R u65 Z26 65)⟩,⟨Z1166,Z5359,Z1166,Z1166⟩,⟨Z2026,Z6112,Z2026,Z2026⟩,⟨Z2806,(R Z7137 u94 94),Z2806,Z2806⟩⟩,⟨⟨Z300,(R (R Z4618 u63 63) u127 127),Z300,Z300⟩,⟨Z1395,(R (R Z5564 u87 87) u126 126),Z1395,Z1395⟩,⟨(R u43 Z2222 43),(R Z6446 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2972 u26 26),(R Z7433 u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u45 Z634 45),(R Z5000 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1574,Z5728,Z1574,Z1574⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6666,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3318,(R Z7598 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z1005,(R Z5232 u87 87),Z1005,Z1005⟩,⟨(R u107 Z1819 107),Z5807,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2626,Z6833,Z2626,Z2626⟩,⟨Z3614,(R Z7700 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3878,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u8 Z1218 8),Z5384,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2056 8),(R Z6186 u74 74),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2846,(R Z7171 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4692 u63 63) u127 127),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1423,(R (R Z5582 u87 87) u126 126),Z1423,Z1423⟩,⟨(R u107 Z2239 107),Z6478,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3041 107),Z7475,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z5018,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5747,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2507 113),Z6735,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3388,Z7618,Z3388,Z3388⟩⟩,⟨⟨Z1028,(R (R Z5267 u63 63) u127 127),Z1028,Z1028⟩,⟨Z1863,(R Z5833 u126 126),Z1863,Z1863⟩,⟨Z2662,Z6860,Z2662,Z2662⟩,⟨Z3672,(R Z7765 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4312 u63 63) u127 127),Z139,Z139⟩,⟨(R u90 Z1284 90),(R Z5413 u126 126),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2078,Z6334,Z2078,Z2078⟩,⟨Z2874,(R (R Z7258 u74 74) u94 94),Z2874,Z2874⟩⟩,⟨⟨(R Z483 u26 26),Z4921,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1448,(R Z5670 u126 126),Z1448,Z1448⟩,⟨(R u107 Z2272 107),(R Z6568 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3091,Z7527,Z3091,Z3091⟩⟩,⟨⟨(R Z932 u86 86),Z5043,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u80 Z1661 80),(R Z5766 u126 126),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u49 Z2525 49),Z6786,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3439,(R Z7651 u64 64),Z3439,Z3439⟩⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z5287,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1888,Z5854,Z1888,Z1888⟩,⟨Z2680,(R Z7041 u74 74),Z2680,Z2680⟩,⟨Z3733,(R Z7785 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z187,Z4556,Z187,Z187⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R Z5540 u87 87) u126 126),(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6410,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2890,Z7411,Z2890,Z2890⟩⟩,⟨⟨Z559,(R (R Z4951 u63 63) u127 127),Z559,Z559⟩,⟨Z1490,(R (R Z5706 u63 63) u127 127),Z1490,Z1490⟩,⟨(R u109 Z2320 109),(R (R Z6598 u64 64) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3179 u64 64),Z7570,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z989,Z5198,Z989,Z989⟩,⟨Z1769,Z5783,Z1769,Z1769⟩,⟨(R u113 Z2558 113),Z6810,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3506,Z7673,Z3506,Z3506⟩⟩,⟨⟨Z1150,(R Z5308 u126 126),Z1150,Z1150⟩,⟨(R Z1968 u6 6),(R (R (R Z5872 u63 63) u126 126) u127 127),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2748,Z7100,Z2748,Z2748⟩,⟨Z3795,Z7819,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3858,(R Z7852 u64 64),(R u65 Z30 65)⟩,⟨(R u22 Z1203 22),Z5370,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2038,Z6122,Z2038,Z2038⟩,⟨Z2816,(R Z7141 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u8 Z309 8),(R Z4644 u126 126),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1407,(R (R Z5570 u87 87) u126 126),Z1407,Z1407⟩,⟨(R u107 Z2226 107),Z6456,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2986,(R Z7452 u64 64),Z2986,Z2986⟩⟩,⟨⟨(R Z746 u16 16),Z5005,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1580,Z5732,Z1580,Z1580⟩,⟨(R (R Z2458 u16 16) u64 64),Z6678,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3324,(R Z7602 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z1009,Z5248,Z1009,Z1009⟩,⟨Z1833,(R (R Z5813 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2645,Z6844,Z2645,Z2645⟩,⟨Z3618,(R Z7729 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4092,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),Z5392,(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨Z2060,(R Z6210 u74 74),Z2060,Z2060⟩,⟨Z2853,(R (R Z7214 u64 64) u74 74),Z2853,Z2853⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),(R Z4704 u126 126),(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1433,(R (R (R (R Z5586 u63 63) u87 87) u126 126) u127 127),Z1433,Z1433⟩,⟨(R u43 Z2244 43),Z6486,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3056,Z7483,Z3056,Z3056⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5024,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1627,(R (R Z5751 u63 63) u127 127),Z1627,Z1627⟩,⟨(R u113 Z2511 113),Z6740,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3395,(R Z7626 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z1032,Z5272,Z1032,Z1032⟩,⟨Z1873,(R (R (R Z5837 u63 63) u126 126) u127 127),Z1873,Z1873⟩,⟨Z2667,(R Z6868 u64 64),Z2667,Z2667⟩,⟨Z3680,(R Z7771 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z156,Z4473,Z156,Z156⟩,⟨Z1292,(R Z5521 u87 87),Z1292,Z1292⟩,⟨Z2086,(R Z6348 u64 64),Z2086,Z2086⟩,⟨Z2878,(R (R (R Z7264 u64 64) u74 74) u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u43 Z519 43),Z4928,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1452 90),Z5682,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2276 107),(R Z6577 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3101,(R Z7535 u94 94),Z3101,Z3101⟩⟩,⟨⟨Z958,Z5048,Z958,Z958⟩,⟨(R Z1673 u94 94),Z5770,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2530 49),(R Z6792 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3464,(R Z7655 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u22 Z1097 22),Z5295,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u109 Z1918 109),(R (R Z5859 u63 63) u127 127),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2694 49),Z7072,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3759,(R (R Z7790 u64 64) u94 94),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4570,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1365,(R Z5544 u87 87),Z1365,Z1365⟩,⟨Z2176,Z6418,Z2176,Z2176⟩,⟨(R u113 Z2924 113),Z7417,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z581,(R Z4974 u87 87),Z581,Z581⟩,⟨Z1510,Z5710,Z1510,Z1510⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6612,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R Z3184 u64 64),Z7574,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z993,Z5204,Z993,Z993⟩,⟨Z1774,(R (R Z5787 u63 63) u127 127),Z1774,Z1774⟩,⟨(R u49 Z2578 49),Z6814,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3560,(R Z7677 u64 64),Z3560,Z3560⟩⟩,⟨⟨Z1154,(R (R (R Z5312 u63 63) u126 126) u127 127),Z1154,Z1154⟩,⟨(R u70 Z1979 70),Z5982,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u22 Z2754 22),(R Z7106 u64 64),(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3811,(R Z7829 u64 64),Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R Z7836 u64 64),(R u65 Z19 65)⟩,⟨Z1159,(R Z5336 u87 87),Z1159,Z1159⟩,⟨(R Z1990 u110 110),Z6005,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R (R Z2782 u86 86) u126 126),Z7112,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4584 u126 126),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1384,(R (R Z5549 u87 87) u126 126),Z1384,Z1384⟩,⟨(R (R Z2204 u74 74) u110 110),Z6430,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨Z2947,Z7424,Z2947,Z2947⟩⟩,⟨⟨Z599,Z4991,Z599,Z599⟩,⟨(R u22 Z1521 22),(R (R Z5716 u63 63) u127 127),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2335 45),(R Z6628 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3311 u126 126) u127 127),Z7584,(R (R Z3311 u126 126) u127 127),(R (R Z3311 u126 126) u127 127)⟩⟩,⟨⟨Z998,(R Z5224 u87 87),Z998,Z998⟩,⟨Z1781,(R (R Z5795 u63 63) u127 127),Z1781,Z1781⟩,⟨(R u113 Z2604 113),Z6821,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3582,Z7682,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u8 Z1211 8),Z5376,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2048,Z6140,Z2048,Z2048⟩,⟨(R (R Z2837 u87 87) u127 127),Z7149,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z344,Z4676,Z344,Z344⟩,⟨Z1412,(R (R Z5575 u87 87) u126 126),Z1412,Z1412⟩,⟨(R u107 Z2232 107),Z6468,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2999,(R Z7457 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z5011 u63 63) u127 127),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1599,(R (R Z5737 u63 63) u127 127),Z1599,Z1599⟩,⟨(R u80 Z2481 80),Z6696,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3333,Z7608,Z3333,Z3333⟩⟩,⟨⟨Z1020,(R Z5256 u126 126),Z1020,Z1020⟩,⟨Z1850,Z5819,Z1850,Z1850⟩,⟨Z2650,(R Z6852 u94 94),Z2650,Z2650⟩,⟨Z3637,(R Z7737 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4118 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,Z5403,Z1254,Z1254⟩,⟨(R u8 Z2065 8),Z6302,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2866 u64 64),(R (R Z7226 u64 64) u74 74),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z406,(R Z4724 u126 126),Z406,Z406⟩,⟨(R u90 Z1440 90),(R (R Z5662 u63 63) u127 127),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2249 43),Z6518,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3075 u64 64),Z7502,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5032,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5758,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),(R Z6758 u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3418,(R Z7632 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z1039,Z5278,Z1039,Z1039⟩,⟨Z1879,Z5843,Z1879,Z1879⟩,⟨Z2673,(R Z6873 u64 64),Z2673,Z2673⟩,⟨Z3707,(R Z7777 u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z165,Z4499,Z165,Z165⟩,⟨(R u90 Z1337 90),(R Z5532 u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2098 u72 72),Z6372,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2883,(R (R Z7291 u64 64) u74 74),Z2883,Z2883⟩⟩,⟨⟨(R u107 Z547 107),(R Z4935 u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1459,Z5694,Z1459,Z1459⟩,⟨(R u45 Z2301 45),(R Z6586 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3111 45),(R Z7551 u64 64),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z972,(R (R Z5053 u63 63) u127 127),Z972,Z972⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5775,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2551 113),Z6798,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3493,Z7663,Z3493,Z3493⟩⟩,⟨⟨(R u22 Z1106 22),Z5300,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1943,(R (R Z5865 u63 63) u127 127),Z1943,Z1943⟩,⟨(R u113 Z2718 113),(R Z7086 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3764,(R (R Z7796 u64 64) u94 94),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R Z7842 u64 64),(R u65 Z23 65)⟩,⟨Z1163,Z5353,Z1163,Z1163⟩,⟨Z2020,Z6014,Z2020,Z2020⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z7128 u94 94),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4604,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1392,(R Z5559 u87 87),Z1392,Z1392⟩,⟨(R u43 Z2214 43),Z6438,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2968 u26 26),Z7429,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z615 u74 74),Z4997,(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R (R Z1542 u14 14) u26 26),Z5721,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6654,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3315 u127 127),Z7593,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z1002,(R Z5228 u87 87),Z1002,Z1002⟩,⟨(R u43 Z1792 43),Z5804,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2614 113),Z6825,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3591,(R Z7686 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3874,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u22 (R u8 Z1215 8) 22),(R Z5380 u126 126),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u8 Z2053 8),(R Z6166 u64 64),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2841,(R Z7162 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4686 u126 126),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1420,(R (R Z5579 u87 87) u126 126),Z1420,Z1420⟩,⟨(R u107 Z2236 107),Z6472,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3028 107),Z7468,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z5015,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5743,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2499 49),(R Z6710 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3352,Z7613,Z3352,Z3352⟩⟩,⟨⟨Z1025,Z5264,Z1025,Z1025⟩,⟨Z1858,Z5829,Z1858,Z1858⟩,⟨Z2654,Z6856,Z2654,Z2654⟩,⟨Z3654,(R Z7758 u64 64),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4276,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1279 u26 26),(R Z5410 u126 126),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u8 Z2069 8),Z6320,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2870,(R Z7234 u74 74),Z2870,Z2870⟩⟩,⟨⟨Z474,(R (R (R Z4730 u63 63) u126 126) u127 127),Z474,Z474⟩,⟨Z1444,Z5667,Z1444,Z1444⟩,⟨(R u107 Z2269 107),Z6540,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3085,Z7509,Z3085,Z3085⟩⟩,⟨⟨(R Z907 u26 26),(R Z5040 u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u80 Z1657 80),Z5763,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨Z2522,Z6781,Z2522,Z2522⟩,⟨Z3434,Z7646,Z3434,Z3434⟩⟩,⟨⟨(R u22 Z1044 22),(R Z5283 u126 126),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1885,(R Z5850 u126 126),Z1885,Z1885⟩,⟨Z2677,(R Z6882 u64 64),Z2677,Z2677⟩,⟨Z3716,(R Z7782 u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z181,(R Z4546 u126 126),Z181,Z181⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5537 u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6402,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2887,(R Z7402 u94 94),Z2887,Z2887⟩⟩,⟨⟨(R u107 Z556 107),Z4946,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1468,(R (R Z5701 u63 63) u127 127),Z1468,Z1468⟩,⟨(R u45 Z2310 45),(R Z6594 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3151 109),(R Z7563 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z985 u87 87),(R Z5194 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1755,Z5780,Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R Z6805 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3500,Z7668,Z3500,Z3500⟩⟩,⟨⟨(R u22 (R Z1116 u6 6) 22),(R Z5305 u126 126),(R u22 (R Z1116 u6 6) 22),(R u22 (R Z1116 u6 6) 22)⟩,⟨(R Z1965 u6 6),(R Z5869 u126 126),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2726 113),Z7097,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3774,(R Z7807 u64 64),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3847,(R Z7848 u64 64),(R u65 Z27 65)⟩,⟨Z1167,Z5360,Z1167,Z1167⟩,⟨Z2029,Z6116,Z2029,Z2029⟩,⟨(R Z2809 u63 63),(R Z7138 u94 94),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z4620 u63 63) u127 127),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1397,(R (R (R Z5565 u63 63) u87 87) u127 127),Z1397,Z1397⟩,⟨(R u43 Z2223 43),(R Z6448 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2975,(R Z7444 u94 94),Z2975,Z2975⟩⟩,⟨⟨Z724,(R (R Z5001 u63 63) u127 127),Z724,Z724⟩,⟨Z1575,Z5729,Z1575,Z1575⟩,⟨Z2435,(R Z6670 u64 64),Z2435,Z2435⟩,⟨Z3319,(R Z7599 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z1006,(R (R Z5233 u87 87) u126 126),Z1006,Z1006⟩,⟨(R u107 Z1827 107),Z5808,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2628,(R Z6839 u94 94),Z2628,Z2628⟩,⟨Z3615,(R Z7701 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3879,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u8 Z1220 8),Z5385,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2057,(R (R Z6198 u74 74) u94 94),Z2057,Z2057⟩,⟨Z2847,(R Z7172 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u8 Z360 8),Z4696,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1430,(R (R (R Z5583 u63 63) u87 87) u127 127),Z1430,Z1430⟩,⟨(R u107 Z2240 107),Z6480,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3045 107),(R Z7478 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z5019 u126 126),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5748 u126 126),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2508 113),Z6736,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3392,Z7619,Z3392,Z3392⟩⟩,⟨⟨Z1029,Z5269,Z1029,Z1029⟩,⟨Z1864,(R (R Z5834 u63 63) u127 127),Z1864,Z1864⟩,⟨Z2663,Z6863,Z2663,Z2663⟩,⟨Z3675,(R Z7767 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,(R Z4382 u87 87),Z141,Z141⟩,⟨(R u90 Z1286 90),(R (R Z5414 u63 63) u127 127),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2080,Z6336,Z2080,Z2080⟩,⟨Z2875,(R (R Z7259 u74 74) u94 94),Z2875,Z2875⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4923 u87 87),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1449,(R (R Z5671 u63 63) u127 127),Z1449,Z1449⟩,⟨(R u107 Z2273 107),(R Z6572 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3096,(R Z7532 u94 94),Z3096,Z3096⟩⟩,⟨⟨Z936,Z5044,Z936,Z936⟩,⟨(R u80 Z1668 80),(R (R Z5767 u63 63) u127 127),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u49 Z2526 49),Z6787,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3460,(R Z7652 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R Z1093 u86 86),Z5289,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1889,(R Z5855 u126 126),Z1889,Z1889⟩,⟨Z2681,(R (R Z7044 u74 74) u94 94),Z2681,Z2681⟩,⟨Z3735,(R (R Z7786 u64 64) u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4560,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R (R Z5541 u63 63) u87 87) u127 127),(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6412,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2891,Z7413,Z2891,Z2891⟩⟩,⟨⟨Z565,(R Z4968 u87 87),Z565,Z565⟩,⟨Z1503,(R (R (R Z5707 u63 63) u126 126) u127 127),Z1503,Z1503⟩,⟨(R u109 Z2322 109),(R (R Z6599 u64 64) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3180 u64 64),Z7571,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z990,Z5199,Z990,Z990⟩,⟨Z1770,(R Z5784 u126 126),Z1770,Z1770⟩,⟨Z2574,Z6811,Z2574,Z2574⟩,⟨Z3528,Z7674,Z3528,Z3528⟩⟩,⟨⟨Z1151,(R (R Z5309 u63 63) u127 127),Z1151,Z1151⟩,⟨(R Z1969 u6 6),Z5960,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u22 Z2749 22),Z7101,(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3797,(R Z7822 u64 64),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3859,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 (R u8 Z1204 8) 22),(R Z5371 u126 126),(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨Z2043,Z6124,Z2043,Z2043⟩,⟨Z2819,(R Z7142 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4646 u63 63) u127 127),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1408,(R (R (R Z5571 u63 63) u87 87) u127 127),Z1408,Z1408⟩,⟨(R u107 Z2227 107),(R Z6458 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u90 Z2987 90),(R Z7453 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z747 u16 16),Z5006,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1583,Z5733,Z1583,Z1583⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6688 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3325,(R Z7603 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z1016,Z5249,Z1016,Z1016⟩,⟨Z1837,(R Z5814 u126 126),Z1837,Z1837⟩,⟨Z2646,(R Z6847 u64 64),Z2646,Z2646⟩,⟨Z3619,(R Z7733 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4098,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),Z5394,(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨Z2061,(R Z6218 u74 74),Z2061,Z2061⟩,⟨Z2856,(R Z7215 u74 74),Z2856,Z2856⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R Z4708 u63 63) u127 127),(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨(R Z1434 u26 26),Z5653,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2245 43),Z6488,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3061,(R Z7485 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5026,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1630,(R (R (R Z5752 u63 63) u126 126) u127 127),Z1630,Z1630⟩,⟨(R u113 Z2512 113),Z6742,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3399,Z7627,Z3399,Z3399⟩⟩,⟨⟨Z1033,Z5273,Z1033,Z1033⟩,⟨Z1874,Z5838,Z1874,Z1874⟩,⟨Z2669,Z6869,Z2669,Z2669⟩,⟨Z3683,(R Z7772 u94 94),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4474,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1293,(R Z5522 u87 87),Z1293,Z1293⟩,⟨Z2087,Z6350,Z2087,Z2087⟩,⟨Z2879,(R (R Z7271 u64 64) u74 74),Z2879,Z2879⟩⟩,⟨⟨(R u43 Z522 43),Z4930,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1453 90),(R (R Z5686 u63 63) u127 127),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2277 107),(R Z6578 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3102,(R Z7536 u94 94),Z3102,Z3102⟩⟩,⟨⟨Z959,(R Z5049 u126 126),Z959,Z959⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5771,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2531 49),Z6793,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3465,(R Z7656 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u22 Z1099 22),(R Z5296 u126 126),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u109 Z1924 109),(R Z5860 u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2708 113),(R Z7073 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3760,(R Z7791 u94 94),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4572,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1368,(R Z5545 u87 87),Z1368,Z1368⟩,⟨Z2178,Z6420,Z2178,Z2178⟩,⟨(R u113 Z2928 113),Z7418,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4975 u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1513 u77 77) u94 94),Z5711,(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u45 Z2330 45),Z6614,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3307,Z7575,Z3307,Z3307⟩⟩,⟨⟨Z994,Z5205,Z994,Z994⟩,⟨Z1775,(R (R (R Z5788 u63 63) u126 126) u127 127),Z1775,Z1775⟩,⟨(R u49 Z2579 49),Z6815,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3572,Z7678,Z3572,Z3572⟩⟩,⟨⟨Z1155,(R Z5330 u87 87),Z1155,Z1155⟩,⟨Z1981,Z5984,Z1981,Z1981⟩,⟨Z2755,Z7108,Z2755,Z2755⟩,⟨Z3818,(R Z7831 u64 64),Z3818,Z3818⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31299 ok31299)
