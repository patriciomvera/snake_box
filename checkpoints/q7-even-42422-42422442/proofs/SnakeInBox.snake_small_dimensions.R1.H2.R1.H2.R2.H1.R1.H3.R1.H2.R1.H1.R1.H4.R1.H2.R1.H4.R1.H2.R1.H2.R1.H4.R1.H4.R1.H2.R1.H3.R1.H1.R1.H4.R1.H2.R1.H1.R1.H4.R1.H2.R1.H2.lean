import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s17312 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 116010826219570) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 140200551833759) (lf 140749837828144) (lf 140200551833759) (lf 140200551833759)) (lf 132506789404841) (lf 7600896311467144855576)) (node (node (lf 1225023082331226124) (lf 12348194828) (lf 1225023082331226124) (lf 1225023082331226124)) (lf 15772278987) (lf 16577880243) (lf 139648580960286)) (node (node (lf 1368103) (lf 1099008059235991564) (lf 1368103) (lf 1368103)) (lf 696403) (lf 3522833) (lf 9371873833230728282170)) (node (node (lf 16174817457) (lf 8707655926492527198244) (lf 16174817457) (lf 16174817457)) (lf 2056395) (lf 3449251) (lf 8265096221399022469198))) (node (node (node (lf 4630618117) (lf 74768132964360) (lf 4630618117) (lf 4630618117)) (node (lf 17248559289) (lf 1153035865762168882) (lf 17248559289) (lf 17248559289)) (lf 15772246187) (lf 8855364980474223640600)) (node (node (lf 10671546515) (lf 765703198936973324) (lf 10671546515) (lf 10671546515)) (lf 114362968260804) (lf 8523800631) (lf 9371810772940340330536)) (node (node (lf 101716705222821) (lf 1044936278150021134) (lf 101716705222821) (lf 101716705222821)) (lf 974937) (lf 3359031) (lf 112163071557696)) (node (node (lf 11437512784544503578646) (lf 1153051257985663012) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 12986944728738600517712) (lf 1144003925751349272) (lf 15033368672))) (node (node (node (lf 4899151881) (lf 8707628889501600137224) (lf 4899151881) (lf 4899151881)) (node (lf 125908377247941) (lf 1071986466035187820) (lf 125908377247941) (lf 125908377247941)) (lf 132507192058063) (lf 7379454321087469649950)) (node (node (lf 2080595979) (lf 140748897206284) (lf 2080595979) (lf 2080595979)) (lf 8781650092016033906830) (lf 16846315707) (lf 7822257256844736544822)) (node (node (lf 7315267627) (lf 101166478606356) (lf 7315267627) (lf 7315267627)) (lf 2023623) (lf 3424585) (lf 1144019866925072448)) (node (node (lf 11585104751532957909018) (lf 1153055656166457382) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1990891) (lf 13691805772) (lf 116011630624780))) (node (node (node (lf 1171471) (lf 1153051256106614792) (lf 1171471) (lf 1171471)) (lf 99135754527527676485877768) (lf 141303419363561) (lf 105563719991326)) (node (node (lf 1843393) (lf 127555697704972) (lf 1843393) (lf 1843393)) (lf 7583965257) (lf 9408965512754617893054) (lf 9371900852629469298742)) (node (node (lf 11476983951) (lf 1098992666072973332) (lf 11476983951) (lf 11476983951)) (lf 14564368537) (lf 3473761) (lf 131954818023496)) (node (node (lf 69823350956063) (lf 8707746001783609655338) (lf 69823350956063) (lf 69823350956063)) (lf 15906676901) (lf 86871619387416) (lf 140752454975524)))) (node (node (node (node (lf 1597573) (lf 129756533555308) (lf 1597573) (lf 1597573)) (node (lf 21475369022) (lf 1153029268558086192) (lf 21475369022) (lf 21475369022)) (lf 1049465172316979368) (lf 7379562404179991855128)) (node (node (lf 12013723795) (lf 134148203380748) (lf 12013723795) (lf 12013723795)) (lf 59928551710733) (lf 66528306159701) (lf 100066832859176)) (node (node (lf 127005875314855) (lf 6125057700878335901710) (lf 127005875314855) (lf 127005875314855)) (lf 1728707) (lf 3473689) (lf 123157785346106)) (node (node (lf 102816619585683) (lf 8707664933691781955620) (lf 102816619585683) (lf 102816619585683)) (lf 6241820749) (lf 3187075) (lf 1080977168320561230))) (node (node (node (lf 13221798021) (lf 101164196659208) (lf 13221798021) (lf 13221798021)) (node (lf 1630403) (lf 936853188446388286) (lf 1630403) (lf 1630403)) (lf 132507057823949) (lf 116558433779736)) (node (node (lf 12282159239) (lf 936839987327189004) (lf 12282159239) (lf 12282159239)) (lf 1695823) (lf 17114783927) (lf 7600977385056530694184)) (node (node (lf 128105521160357) (lf 8707800029585975410702) (lf 128105521160357) (lf 128105521160357)) (lf 974919) (lf 3244351) (lf 113262583201856)) (node (node (lf 7010591510958326464662) (lf 828755801064947750) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101272273) (lf 13087522846) (lf 17046683768))) (node (node (node (lf 756688309476966532) (lf 9002803816279254106120) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1630279) (lf 1153035866567475262) (lf 1630279) (lf 1630279)) (lf 17114718443) (lf 756691606870229022)) (node (node (lf 10551960982613777399830) (lf 1044931877552914444) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 53331750412361) (lf 14093884496544902529118) (lf 102266795671606)) (node (node (lf 3288637453) (lf 101166881308692) (lf 3288637453) (lf 3288637453)) (lf 6510288981) (lf 3359055) (lf 8265060189303468556360)) (node (node (lf 16845856947) (lf 8560081977201117233194) (lf 16845856947) (lf 16845856947)) (lf 1990819) (lf 14228414548) (lf 17181597708))) (node (node (node (lf 10671480967) (lf 765690004797243404) (lf 10671480967) (lf 10671480967)) (lf 128107132035269) (lf 132507057660081) (lf 8265042151815214858270)) (node (node (lf 417827) (lf 17181376524) (lf 417827) (lf 417827)) (lf 132505178595533) (lf 141304291786976) (lf 1144014369366933558)) (node (node (lf 1071961176731369614) (lf 140753863868436) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 1007709) (lf 3228003) (lf 139651399532616)) (node (node (lf 11732696719620923932726) (lf 1153052357899960362) (lf 11732696719620923932726) (lf 11732696719620923932726)) (lf 7449944167) (lf 7379454317788934766616) (lf 950357389318963242)))) (node (node (node (node (lf 1204363) (lf 950373883738456132) (lf 1204363) (lf 1204363)) (node (lf 17248559295) (lf 9003074054247129382960) (lf 17248559295) (lf 17248559295)) (lf 7449960491) (lf 7600959361861928157208)) (node (node (lf 1677893637) (lf 801730896981164044) (lf 1677893637) (lf 1677893637)) (lf 59928551661581) (lf 16443654372) (lf 102265856147496)) (node (node (lf 57727112241189) (lf 8560027918612425900046) (lf 57727112241189) (lf 57727112241189)) (lf 102762974726248130400632900) (lf 3440927) (lf 139650460008506)) (node (node (lf 1089971177395601554) (lf 1062950678135930916) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 778271) (lf 3383707) (lf 8855446078252865290324))) (node (node (node (lf 9597689991) (lf 828740405888663560) (lf 9597689991) (lf 9597689991)) (node (lf 97926681079912863791333380) (lf 140750643200068) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 131957302051020) (lf 1080947481506611224)) (node (node (lf 10330573011789929414664) (lf 792726996127137804) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 100949364644900102929465358) (lf 1693419988264583256) (lf 9371873823335123632168)) (node (node (lf 8560081976655523119240) (lf 765702099425329172) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1777875) (lf 3440961) (lf 8855446067257749012544)) (node (node (lf 9076653868811560468630) (lf 9002803832771928522790) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 106994141370981130044981282) (lf 12482723875) (lf 116009482878988))) (node (node (node (lf 1138699) (lf 936849886690279432) (lf 1138699) (lf 1138699)) (node (lf 13893181639) (lf 1153055658985029712) (lf 13893181639) (lf 13893181639)) (lf 1974385) (lf 7822239229252087496734)) (node (node (lf 12819095695) (lf 101167015542796) (lf 12819095695) (lf 12819095695)) (lf 6510223439) (lf 115457101795695841518534718) (lf 8855337975369133785142)) (node (node (lf 11879669927) (lf 1098975073886666772) (lf 11879669927) (lf 11879669927)) (lf 6510288969) (lf 3473749) (lf 8855365006862502707272)) (node (node (lf 1581243) (lf 828760199379959850) (lf 1581243) (lf 1581243)) (lf 7047258149) (lf 16107724912) (lf 17181597716))) (node (node (node (lf 3288457229) (lf 1044913185854963724) (lf 3288457229) (lf 3288457229)) (lf 8560226109437932765320) (lf 9445818464107210014896) (lf 112160789856286)) (node (node (lf 1466531) (lf 1044949469739221004) (lf 1466531) (lf 1466531)) (lf 123709085556937) (lf 141303352131776) (lf 105565599039546)) (node (node (lf 532529) (lf 828755800930730020) (lf 532529) (lf 532529)) (lf 1007691) (lf 3342697) (lf 116561923440716)) (node (node (lf 12819325111) (lf 8560090987698906873904) (lf 12819325111) (lf 12819325111)) (lf 66528037642343) (lf 756688308335345688) (lf 1062965521945559082)))) (node (node (node (node (lf 7158066364012550996100) (lf 140751650029648) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 17248559281) (lf 1062950679075455026) (lf 17248559281) (lf 17248559281)) (lf 15906726059) (lf 109961363914776)) (node (node (lf 3691192343) (lf 1044925280483049484) (lf 3691192343) (lf 3691192343)) (lf 130306155323595) (lf 16443539668) (lf 8265006128515753967656)) (node (node (lf 57727112224777) (lf 7674611224670521081870) (lf 57727112224777) (lf 57727112224777)) (lf 118761551708356) (lf 3162407) (lf 900825486644019264)) (node (node (lf 7852154901) (lf 8707800041680603316260) (lf 7852154901) (lf 7852154901)) (lf 1826975) (lf 3539327) (lf 9372026969911710318676))) (node (node (node (lf 1677795335) (lf 140746615324680) (lf 1677795335) (lf 1677795335)) (node (lf 125907840344261) (lf 140751448506448) (lf 125907840344261) (lf 125907840344261)) (lf 62129856929871) (lf 139648178307096)) (node (node (lf 12416393353) (lf 936842186350477324) (lf 12416393353) (lf 12416393353)) (lf 8781650092566125297862) (lf 8523833403) (lf 131952670539816)) (node (node (lf 15772115115) (lf 140748494503956) (lf 15772115115) (lf 15772115115)) (lf 1777815) (lf 3547567) (lf 1080969471739166784)) (node (node (lf 105565532897448) (lf 1098979475289178150) (lf 105565532897448) (lf 105565532897448)) (lf 1876163) (lf 1080971125838446656) (lf 116010288283660))) (node (node (node (lf 13624270987) (lf 1153029265873731592) (lf 13624270987) (lf 13624270987)) (node (lf 57729259970569) (lf 1153055660998295662) (lf 57729259970569) (lf 57729259970569)) (lf 13577312605488242360368) (lf 7527136360068471586846)) (node (node (lf 1843359) (lf 140749434142732) (lf 1843359) (lf 1843359)) (lf 6510223437) (lf 9445881521099734106334) (lf 8855364996966898057270)) (node (node (lf 11879637135) (lf 114361557975060) (lf 11879637135) (lf 11879637135)) (lf 5973286937) (lf 3318163) (lf 116561655005256)) (node (node (lf 35738356244511) (lf 1044936280029069354) (lf 35738356244511) (lf 35738356244511)) (lf 15638241477) (lf 17047249022) (lf 950356289404665892))) (node (node (node (lf 3288440841) (lf 90162369560588) (lf 3288440841) (lf 3288440841)) (lf 5302231115) (lf 1990771) (lf 116558836432926)) (node (node (lf 125355601207458) (lf 140751447654412) (lf 125355601207458) (lf 125355601207458)) (lf 1080978823360118984) (lf 3547567) (lf 8855355991966666555450)) (node (node (lf 7583703081) (lf 1153014974101405732) (lf 7583703081) (lf 7583703081)) (lf 1827019) (lf 3482023) (lf 9372026965513663807564)) (node (node (lf 17114325179) (lf 855785096081817648) (lf 17114325179) (lf 17114325179)) (lf 62129453998121) (lf 8855256894083166552088) (lf 116010826203184))))) (node (node (node (node (node (lf 1106053) (lf 140752455090226) (lf 1106053) (lf 1106053)) (node (lf 17114325151) (lf 7674701315354766327856) (lf 17114325151) (lf 17114325151)) (lf 132506789388457) (lf 8855274908481676066840)) (node (node (lf 1225023082331226120) (lf 107756703088652) (lf 1225023082331226120) (lf 1225023082331226120)) (lf 13893197963) (lf 16846315699) (lf 7379517376979811090472)) (node (node (lf 10847144904496058220550) (lf 140753326931980) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 680003) (lf 3375385) (lf 8265096210403906191418)) (node (node (lf 131954281685160) (lf 9002803831672416895012) (lf 131954281685160) (lf 131954281685160)) (lf 137453853360330) (lf 3473785) (lf 116562057658446))) (node (node (node (lf 4630683653) (lf 765686706262343688) (lf 4630683653) (lf 4630683653)) (node (lf 17248559281) (lf 8707908135768241799218) (lf 17248559281) (lf 17248559281)) (lf 1941613) (lf 113259898847256)) (node (node (lf 12282159251) (lf 792724797103849484) (lf 12282159251) (lf 12282159251)) (lf 129756332400842) (lf 17114783987) (lf 7600959370658021179432)) (node (node (lf 97318121808009) (lf 1062950676659535886) (lf 97318121808009) (lf 97318121808009)) (lf 729111) (lf 3424567) (lf 8265069192104676802624)) (node (node (lf 11437512780695877238806) (lf 1153052357497307172) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1585320401457348696) (lf 10603487262) (lf 139653010145376))) (node (node (node (lf 4899282953) (lf 6567833598545164107784) (lf 4899282953) (lf 4899282953)) (node (lf 117111747289221) (lf 1099008063799459948) (lf 117111747289221) (lf 117111747289221)) (lf 140203907735759) (lf 7527028273677414498334)) (node (node (lf 3959676955) (lf 801737494051029004) (lf 3959676955) (lf 3959676955)) (lf 1712209) (lf 16846250171) (lf 8264979114614571089974)) (node (node (lf 2885984269) (lf 1062942977795899412) (lf 2885984269) (lf 2885984269)) (lf 1630359) (lf 3457353) (lf 139650862661696)) (node (node (lf 12819325107) (lf 6567833617236861780010) (lf 12819325107) (lf 12819325107)) (lf 1925315) (lf 113260637388878) (lf 116012436029452))) (node (node (node (lf 5301854223) (lf 1153055654153191432) (lf 5301854223) (lf 5301854223)) (lf 99135754527527676485861384) (lf 141303419363505) (lf 9371810767442782191646)) (node (node (lf 123158188507288) (lf 129754720993292) (lf 123158188507288) (lf 123158188507288)) (lf 7584096337) (lf 141304358904033) (lf 123157516910646)) (node (node (lf 16040419495) (lf 140751447654420) (lf 16040419495) (lf 16040419495)) (lf 15101272265) (lf 3490145) (lf 9372026963314640552008)) (node (node (lf 34638576148511) (lf 8707908131370195288106) (lf 34638576148511) (lf 34638576148511)) (lf 16443547845) (lf 9371657641756916432920) (lf 950352991003951142)))) (node (node (node (node (lf 1138823) (lf 129757338861676) (lf 1138823) (lf 1138823)) (node (lf 175926223028272) (lf 1153035865627951152) (lf 175926223028272) (lf 175926223028272)) (lf 1080992019110232232) (lf 864774699392434200)) (node (node (lf 115460667523219) (lf 17180033036) (lf 115460667523219) (lf 115460667523219)) (lf 59928820162629) (lf 66528306045013) (lf 9371765736944066543656)) (node (node (lf 12282290311) (lf 6272631653468280750094) (lf 12282290311) (lf 12282290311)) (lf 1990867) (lf 3490073) (lf 131953878499386)) (node (node (lf 133603213631667) (lf 1153019372147982372) (lf 133603213631667) (lf 133603213631667)) (lf 794719) (lf 3219847) (lf 131955220676686))) (node (node (node (lf 107763146489989) (lf 1062924286097981448) (lf 107763146489989) (lf 107763146489989)) (node (lf 1663171) (lf 1098982775032021054) (lf 1663171) (lf 1663171)) (lf 1080994218402152652) (lf 1008889887468552216)) (node (node (lf 6715326495144419672198) (lf 1062940778772611084) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 61028331806735) (lf 16577781943) (lf 7822338313941447966760)) (node (node (lf 128104447385737) (lf 8781587005880947834894) (lf 128104447385737) (lf 128104447385737)) (lf 581655) (lf 3350935) (lf 8855392024062220468288)) (node (node (lf 9076653869361651925158) (lf 8707628905994274553894) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 17248821465) (lf 13087604776) (lf 950352988990685192))) (node (node (node (lf 900803497552822404) (lf 1153018270757289992) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 5302198343) (lf 9003074065242245660740) (lf 5302198343) (lf 5302198343)) (lf 17114718439) (lf 92369580261406)) (node (node (lf 10551960982613777399822) (lf 1062946276330831884) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 62127843434569) (lf 14093884496544902398014) (lf 7379562420672666271798)) (node (node (lf 7315267621) (lf 882802288551657492) (lf 7315267621) (lf 7315267621)) (lf 5973385289) (lf 3440975) (lf 8855355999663247949896)) (node (node (lf 16845856939) (lf 8707655929791062081578) (lf 16845856939) (lf 16845856939)) (lf 8929278100447367282850) (lf 14228676692) (lf 17181696012))) (node (node (node (lf 13892837519) (lf 792711602964119564) (lf 13892837519) (lf 13892837519)) (lf 128107668971721) (lf 141303419314385) (lf 8855337962174994251806)) (node (node (lf 1351843) (lf 1062957271447273484) (lf 1351843) (lf 1351843)) (lf 123709085573321) (lf 141304291786944) (lf 139650191573046)) (node (node (lf 1071961176731336846) (lf 7674593222366639472676) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 761883) (lf 3309923) (lf 8855365009061525962828)) (node (node (lf 140200686117051) (lf 1153055656434892842) (lf 140200686117051) (lf 140200686117051)) (lf 7047274535) (lf 7527028270378879615000) (lf 116010826154026)))) (node (node (node (node (lf 1335435) (lf 1062965523690389572) (lf 1335435) (lf 1335435)) (node (lf 1581241) (lf 1153051258790969392) (lf 1581241) (lf 1581241)) (lf 16040960235) (lf 8265042148516679974936)) (node (node (lf 5704458261) (lf 101166075904012) (lf 5704458261) (lf 5704458261)) (lf 100344237589254090412032012) (lf 16443654356) (lf 9371783751342576058408)) (node (node (lf 26940786663433) (lf 8707601871202370748430) (lf 26940786663433) (lf 26940786663433)) (lf 102762089264516544363790356) (lf 3473695) (lf 7600959383852160712768)) (node (node (lf 1089973376418857106) (lf 1098979475154960420) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1843423) (lf 3441023) (lf 1008922872817385556))) (node (node (node (lf 10134560903) (lf 792708304429285384) (lf 10134560903) (lf 10134560903)) (node (lf 97926681115941660810297348) (lf 1044949475108126800) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 130307833233612) (lf 131951596797976)) (node (node (lf 1261056275853262868) (lf 801734195516096524) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 100949364644900102929432590) (lf 1693419988264484952) (lf 8265096200508301541416)) (node (node (lf 8560118009301034123400) (lf 792723697592205332) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1827033) (lf 3473729) (lf 1008911877701107776)) (node (node (lf 106115288719529) (lf 828760199111524390) (lf 106115288719529) (lf 106115288719529)) (lf 1892581) (lf 12483584058) (lf 122606552645644))) (node (node (node (lf 1006739467) (lf 1062950676256882696) (lf 1006739467) (lf 1006739467)) (node (lf 15503843527) (lf 9003074085033454960744) (lf 15503843527) (lf 15503843527)) (lf 62129856913489) (lf 100066161770526)) (node (node (lf 999903581552427150) (lf 882803388063301644) (lf 999903581552427150) (lf 999903581552427150)) (lf 7583965263) (lf 141304358985975) (lf 900819989085880374)) (node (node (lf 12819243179) (lf 140749299908628) (lf 12819243179) (lf 12819243179)) (lf 8120967257) (lf 3539285) (lf 927851482454802504)) (node (node (lf 1573050) (lf 8707664936990316838954) (lf 1573050) (lf 1573050)) (lf 7315693637) (lf 1335416) (lf 17181696020))) (node (node (node (lf 5435940877) (lf 1062927584632881164) (lf 5435940877) (lf 5435940877)) (lf 8560262138234951729288) (lf 8892402629997261095088) (lf 8265069173412979130398)) (node (node (lf 1351717) (lf 1062963868517138444) (lf 1351717) (lf 1351717)) (lf 132505178579145) (lf 3195139) (lf 8855337977568157040698)) (node (node (lf 7583834161) (lf 7674611236765148987428) (lf 7583834161) (lf 7583834161)) (lf 614427) (lf 3342703) (lf 8855446073854818779212)) (node (node (lf 105015911309471) (lf 8707664940288851722288) (lf 105015911309471) (lf 105015911309471)) (lf 66528037642341) (lf 92369177608216) (lf 1098994318964588586)))) (node (node (node (node (lf 872488965) (lf 140753327775852) (lf 872488965) (lf 872488965)) (node (lf 2105537) (lf 1098979476094484530) (lf 2105537) (lf 2105537)) (lf 16846282987) (lf 9371846792941266337816)) (node (node (lf 3691241495) (lf 1062939679260966924) (lf 3691241495) (lf 3691241495)) (lf 130305886871749) (lf 2023543) (lf 8855301938875533361192)) (node (node (lf 97318121824421) (lf 7674638246268285353998) (lf 97318121824421) (lf 97318121824421)) (lf 134154915848402) (lf 3211559) (lf 109964048269376)) (node (node (lf 7852040213) (lf 1153035864822644772) (lf 7852040213) (lf 7852040213)) (lf 1843297) (lf 819744752580083736) (lf 14228062292))) (node (node (node (lf 40133852209159) (lf 1153011673687425032) (lf 40133852209159) (lf 40133852209159)) (node (lf 112713432342661) (lf 1062977067757174888) (lf 112713432342661) (lf 112713432342661)) (lf 69826572574799) (lf 6715371534432717832222)) (node (node (lf 14564139161) (lf 1044928579017981964) (lf 14564139161) (lf 14564139161)) (lf 8191291231262545068174) (lf 17114816755) (lf 11275272232)) (node (node (lf 1053944578863022218) (lf 792724797103849492) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1728711) (lf 3178821) (lf 131954281152576)) (node (node (lf 105565532897432) (lf 140749837746214) (lf 105565532897432) (lf 105565532897432)) (lf 1876131) (lf 12886237248) (lf 122607358050316))) (node (node (node (lf 13624500363) (lf 8560226073697495678984) (lf 13624500363) (lf 13624500363)) (lf 57729796874249) (lf 13577312604388730732592) (lf 7822284265248361283614)) (node (node (lf 15100797081) (lf 104465953177612) (lf 15100797081) (lf 15100797081)) (lf 7583965261) (lf 9445881521099733975230) (lf 927841586850152502)) (node (node (lf 16040468647) (lf 129754720993300) (lf 16040468647) (lf 16040468647)) (lf 8120901657) (lf 3375457) (lf 8855446071655795523656)) (node (node (lf 69823350956091) (lf 1062950678538584106) (lf 69823350956091) (lf 69823350956091)) (lf 15638241445) (lf 6198817661073102192664) (lf 1004399484933111844))) (node (node (node (lf 5435924489) (lf 91262015406092) (lf 5435924489) (lf 5435924489)) (lf 13893214411) (lf 16577896691) (lf 123155906297886)) (node (node (lf 1026913085091496068) (lf 1062977062656868364) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1080987069898670284) (lf 3375377) (lf 112162668904506)) (node (node (lf 7583834161) (lf 6567833613938326896676) (lf 7583834161) (lf 7583834161)) (lf 2056415) (lf 3375481) (lf 13691191372)) (node (node (lf 140200551866527) (lf 936849889374634032) (lf 140200551866527) (lf 140200551866527)) (lf 66527500509225) (lf 819738703118647320) (lf 122607895969840))))) (node (node (node (node (node (lf 1138821) (lf 116011631575108) (lf 1138821) (lf 1138821)) (node (lf 1581121) (lf 8707746005082144538672) (lf 1581121) (lf 1581121)) (lf 132506789159081) (lf 837753101628162072)) (node (node (lf 1225023082331209736) (lf 127550328307724) (lf 1225023082331209736) (lf 1225023082331209736)) (lf 8634004080183119200394) (lf 9224480056519836713138) (lf 7527091329569755938856)) (node (node (lf 88859811120682653817520134) (lf 140753461166092) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 679955) (lf 3408153) (lf 116560715481146)) (node (node (lf 1466419) (lf 1153018272636338212) (lf 1466419) (lf 1466419)) (lf 6510321749) (lf 3506553) (lf 8855446074954330406990))) (node (node (node (lf 11074084997) (lf 792708304429219848) (lf 11074084997) (lf 11074084997)) (node (lf 565315) (lf 1153051258925187122) (lf 565315) (lf 565315)) (lf 7584194637) (lf 8265096191712208519192)) (node (node (lf 10671546503) (lf 801731996492808204) (lf 10671546503) (lf 10671546503)) (lf 129756131049668) (lf 16577880247) (lf 900812292504485928)) (node (node (lf 128104984289445) (lf 140749837549582) (lf 128104984289445) (lf 128104984289445)) (lf 679959) (lf 3506487) (lf 8855365002464456196160)) (node (node (lf 11437512784544503480342) (lf 1153055656032239652) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1585320401457348688) (lf 10940039198) (lf 16107110512))) (node (node (node (lf 40134926082057) (lf 8560081958509419560968) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412634141899923931268) (lf 140753327554668) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 17114734831) (lf 7600815249972386922526)) (node (node (lf 1302559) (lf 101166881308684) (lf 1302559) (lf 1302559)) (lf 44535523156041) (lf 1144052310303654074) (lf 8855274924974350483510)) (node (node (lf 7315218469) (lf 140748897206292) (lf 7315218469) (lf 7315218469)) (lf 2023575) (lf 3391821) (lf 7600977402648716738632)) (node (node (lf 12819325099) (lf 828759099868315690) (lf 12819325099) (lf 12819325099)) (lf 1925283) (lf 113262784872526) (lf 129756532932620))) (node (node (node (lf 10671480971) (lf 738668406630367244) (lf 10671480971) (lf 10671480971)) (lf 114912455614661) (lf 141303419347177) (lf 7600959365160463040542)) (node (node (lf 319523) (lf 130854232637452) (lf 319523) (lf 319523)) (lf 114912858317001) (lf 141304358904001) (lf 131953610063926)) (node (node (lf 16040419471) (lf 140753058463764) (lf 16040419471) (lf 16040419471)) (lf 14564270233) (lf 3514795) (lf 13422755912)) (node (node (lf 69823216705567) (lf 9003074050948594499626) (lf 69823216705567) (lf 69823216705567)) (lf 16443547813) (lf 6862945483724127797272) (lf 950356289807319082)))) (node (node (node (node (lf 1204359) (lf 134154580066420) (lf 1204359) (lf 1204359)) (node (lf 175926223028272) (lf 8707908134668730171440) (lf 175926223028272) (lf 175926223028272)) (lf 1080992018976014504) (lf 105563317338136)) (node (node (lf 1677893651) (lf 765702099425329164) (lf 1677893651) (lf 1677893651)) (lf 44535388872717) (lf 8121131093) (lf 8855274917277769089064)) (node (node (lf 1384489) (lf 828752500919402510) (lf 1384489) (lf 1384489)) (lf 1728659) (lf 3522841) (lf 12483231802)) (node (node (lf 837769598262853778) (lf 855785095276511268) (lf 837769598262853778) (lf 837769598262853778)) (lf 778319) (lf 3416479) (lf 13825409102))) (node (node (node (lf 2617319431) (lf 1098953083653816328) (lf 2617319431) (lf 2617319431)) (node (lf 1613893) (lf 140750240546878) (lf 1613893) (lf 1613893)) (lf 131957302051044) (lf 123155503644696)) (node (node (lf 1253401) (lf 1098969576328445964) (lf 1253401) (lf 1253401)) (lf 100949364644900102929465414) (lf 13872496543863466164312) (lf 7822347321140702724136)) (node (node (lf 101716705222793) (lf 1153035863346249742) (lf 101716705222793) (lf 101716705222793)) (lf 974871) (lf 3375425) (lf 954868682172563520)) (node (node (lf 9076653869361651925142) (lf 6567833615037838524454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 17248821457) (lf 12215148598) (lf 116010825875464))) (node (node (node (lf 900812294652502150) (lf 8707664918298619166728) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 6912860231) (lf 1153055658179723332) (lf 6912860231) (lf 6912860231)) (lf 17114718415) (lf 9371702681051725103134)) (node (node (lf 10551960982613777367054) (lf 1098975073886666764) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 5436465225) (lf 14093884496544365527102) (lf 864791192066850870)) (node (node (lf 7315267597) (lf 1044931877552914452) (lf 7315267597) (lf 7315267597)) (lf 8120901717) (lf 3457359) (lf 112163608428616)) (node (node (lf 138001260109995) (lf 9002803834970951778346) (lf 138001260109995) (lf 138001260109995)) (lf 7852597349) (lf 15033720928) (lf 116009885581332))) (node (node (node (lf 927828394254614662) (lf 101164599328780) (lf 927828394254614662) (lf 927828394254614662)) (lf 8560262142083443769540) (lf 141303419314353) (lf 109961766567966)) (node (node (lf 1368227) (lf 1098986069003108364) (lf 1368227) (lf 1368227)) (lf 132505178595529) (lf 141304291655872) (lf 8855301948771138011194)) (node (node (lf 1450033) (lf 6494019616045590200356) (lf 1450033) (lf 1450033)) (lf 680011) (lf 3178857) (lf 927853681478058060)) (node (node (lf 140200686117047) (lf 828760199782613040) (lf 140200686117047) (lf 140200686117047)) (lf 7449927719) (lf 7822176175558769311768) (lf 950367284923760682)))) (node (node (node (node (lf 1597579) (lf 140751649931332) (lf 1597579) (lf 1597579)) (node (lf 17248559289) (lf 1153055656837546032) (lf 17248559289) (lf 17248559289)) (lf 16846266603) (lf 8855337958876459368472)) (node (node (lf 1237015) (lf 882795691481792524) (lf 1237015) (lf 1237015)) (lf 100344827939109294114947084) (lf 134706416615636) (lf 7379562412976084877352)) (node (node (lf 57727649128487) (lf 1153011674090078222) (lf 57727649128487) (lf 57727649128487)) (lf 102762974726248130400632852) (lf 3490079) (lf 8265042170506912530496)) (node (node (lf 3422855189) (lf 140749837729828) (lf 3422855189) (lf 3422855189)) (lf 1827023) (lf 3473791) (lf 123159530176596))) (node (node (node (lf 13355786375) (lf 1062924286098046984) (lf 13355786375) (lf 13355786375)) (node (lf 97926681115943859833552900) (lf 1062963873617641552) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 131957302001868) (lf 10201530392)) (node (node (lf 1261056275853262856) (lf 101166478606348) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 100949364644899552838074382) (lf 1693419988130267224) (lf 116559507521576)) (node (node (lf 10994736881380117200906) (lf 101166075904020) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1777863) (lf 3506497) (lf 123158187999296)) (node (node (lf 101717107875993) (lf 8707664934791293583398) (lf 101717107875993) (lf 101717107875993)) (lf 1925349) (lf 12482797626) (lf 116009885581324))) (node (node (node (lf 2885804043) (lf 1098979473275912200) (lf 2885804043) (lf 2885804043)) (node (lf 1646665) (lf 1153055660595642472) (lf 1646665) (lf 1646665)) (lf 62129454063665) (lf 102265185058846)) (node (node (lf 1302681) (lf 1044932977064558604) (lf 1302681) (lf 1302681)) (lf 53331750395977) (lf 141304358985967) (lf 109963377180726)) (node (node (lf 11879669903) (lf 101167015542804) (lf 11879669903) (lf 11879669903)) (lf 6510288921) (lf 3359063) (lf 113263120072776)) (node (node (lf 1564735) (lf 1153019372550635562) (lf 1564735) (lf 1564735)) (lf 15906709733) (lf 1597560) (lf 950352990869733412))) (node (node (node (lf 3288457225) (lf 1071934784021839884) (lf 3288457225) (lf 3288457225)) (lf 8560262142083443769480) (lf 9445818464107209818288) (lf 8855364983772758523934)) (node (node (lf 335909) (lf 1071971067906097164) (lf 335909) (lf 335909)) (lf 132506252353741) (lf 3252619) (lf 900822188109135930)) (node (node (lf 925745) (lf 8707628904894762926116) (lf 925745) (lf 925745)) (lf 1007643) (lf 3375473) (lf 123158993305676)) (node (node (lf 140200551866551) (lf 9002812845468741419056) (lf 140200551866551) (lf 140200551866551)) (lf 66528037642313) (lf 9371702677753190219800) (lf 140751649718314)))) (node (node (node (node (lf 1409359877) (lf 140753864646772) (lf 1409359877) (lf 1409359877)) (node (lf 12953526449) (lf 140749837844530) (lf 12953526449) (lf 12953526449)) (lf 16040943819) (lf 8855355973274968883224)) (node (node (lf 10671562903) (lf 1098968476816801804) (lf 10671562903) (lf 10671562903)) (lf 130306155323589) (lf 8523817079) (lf 864783495485456424)) (node (node (lf 101716168335525) (lf 8560081961807954444302) (lf 101716168335525) (lf 101716168335525)) (lf 134154714497220) (lf 3326247) (lf 8265060184905422045248)) (node (node (lf 1499191) (lf 1153049058962374692) (lf 1499191) (lf 1499191)) (lf 53332555800657) (lf 10939990040) (lf 139652204838996))) (node (node (node (lf 1677795333) (lf 6494019600652427411464) (lf 1677795333) (lf 1677795333)) (node (lf 125908377215173) (lf 1099005864776204392) (lf 125908377215173) (lf 125908377215173)) (lf 13503521126143666995278) (lf 6862945487022662680606)) (node (node (lf 972878684850667656) (lf 1062942977795899404) (lf 972878684850667656) (lf 972878684850667656)) (lf 8781650092566125297806) (lf 17114816747) (lf 1144006672785539112)) (node (node (lf 3288686629) (lf 101166210138132) (lf 3288686629) (lf 3288686629)) (lf 2023635) (lf 3195205) (lf 9372026958916594040896)) (node (node (lf 105565532782744) (lf 8560226090190170095654) (lf 105565532782744) (lf 105565532782744)) (lf 1925351) (lf 13087801408) (lf 116010422517772))) (node (node (node (lf 5167489035) (lf 1153035862943596552) (lf 5167489035) (lf 5167489035)) (lf 99135754527527676485877828) (lf 141303419363565) (lf 8855301933377975222302)) (node (node (lf 1581209) (lf 107764488110092) (lf 1581209) (lf 1581209)) (lf 62128917192777) (lf 9445881521099197104318) (lf 113261912113206)) (node (node (lf 16040583345) (lf 134152767569940) (lf 16040583345) (lf 16040583345)) (lf 15101272277) (lf 3408225) (lf 123158724870216)) (node (node (lf 35738356211743) (lf 1098979475557613610) (lf 35738356211743) (lf 35738356211743)) (lf 16443613413) (lf 7379409281792660979736) (lf 116010826104868))) (node (node (node (lf 5436219405) (lf 93461307097100) (lf 5436219405) (lf 5436219405)) (lf 15772262603) (lf 16846332147) (lf 131951999451166)) (node (node (lf 1026913085091496068) (lf 1099005860212703244) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1080987069898670280) (lf 3457297) (lf 8855364999165921312826)) (node (node (lf 12953460905) (lf 828759099465662500) (lf 12953460905) (lf 12953460905)) (lf 1728715) (lf 3408249) (lf 1144026463994839116)) (node (node (lf 12819292319) (lf 1062950678941237296) (lf 12819292319) (lf 12819292319)) (lf 108807456308923179341512744) (lf 100065759117336) (lf 140751649767472))))) (node (node (node (node (node (lf 1204357) (lf 127557510299752) (lf 1204357) (lf 1204357)) (node (lf 175926223028272) (lf 9002893910262034235440) (lf 175926223028272) (lf 175926223028272)) (lf 1080992019110461640) (lf 102264782405656)) (node (node (lf 3422724115) (lf 129749619998732) (lf 3422724115) (lf 3422724115)) (lf 1679437) (lf 2007157) (lf 7822239234749645635624)) (node (node (lf 12282306727) (lf 140753863868428) (lf 12282306727) (lf 12282306727)) (lf 1745107) (lf 3424537) (lf 9371900854828492554298)) (node (node (lf 3959873587) (lf 828760198977306660) (lf 3959873587) (lf 3959873587)) (lf 6510321741) (lf 3539321) (lf 123159127523406))) (node (node (node (lf 13221568645) (lf 801715503818178568) (lf 13221568645) (lf 13221568645)) (node (lf 1614019) (lf 1153055656971763762) (lf 1614019) (lf 1614019)) (lf 132507057873101) (lf 954846691940007960)) (node (node (lf 12282224791) (lf 101166210138124) (lf 12282224791) (lf 12282224791)) (lf 129756332400836) (lf 17114783975) (lf 9371846801737359360040)) (node (node (lf 101716168319113) (lf 8560226076996030562318) (lf 101716168319113) (lf 101716168319113)) (lf 778263) (lf 3359035) (lf 927847084408291392)) (node (node (lf 101717107957927) (lf 6494019617145101828134) (lf 101717107957927) (lf 101717107957927)) (lf 1585320401457315920) (lf 10603749406) (lf 139654083887216))) (node (node (node (lf 110512261243017) (lf 8707655911099364409352) (lf 110512261243017) (lf 110512261243017)) (node (lf 8412670170696942895236) (lf 140753864425588) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16175194319) (lf 7822176178857304195102)) (node (node (lf 10551960965571011592206) (lf 882802288551657484) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 5436465229) (lf 2089087) (lf 837769594302578742)) (node (node (lf 7315218445) (lf 801737494051029012) (lf 7315218445) (lf 7315218445)) (lf 9076798002143725928598) (lf 3539277) (lf 7822338331533634011208)) (node (node (lf 12550824107) (lf 7231916403891613597738) (lf 12550824107) (lf 12550824107)) (lf 1990851) (lf 13826023502) (lf 134154579509260))) (node (node (node (lf 13892706443) (lf 747675606019325964) (lf 13892706443) (lf 13892706443)) (lf 128107132035271) (lf 141303419347121) (lf 7822320294045380313118)) (node (node (lf 352291) (lf 134152767569932) (lf 352291) (lf 352291)) (lf 123709085573325) (lf 141303419248833) (lf 12214796342)) (node (node (lf 1071961176731369638) (lf 140753326931988) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 761931) (lf 3539297) (lf 1144024264971583560)) (node (node (lf 69823216672799) (lf 1153051258388316202) (lf 69823216672799) (lf 69823216672799)) (lf 15369543845) (lf 7084306412609045069848) (lf 1004399485335765034)))) (node (node (node (node (lf 1597575) (lf 17181597880) (lf 1597575) (lf 1597575)) (node (lf 21475369008) (lf 9003056039848619868208) (lf 21475369008) (lf 21475369008)) (lf 7449976939) (lf 7527172385566955733016)) (node (node (lf 5704425491) (lf 792723697592205324) (lf 5704425491) (lf 5704425491)) (lf 59928820162573) (lf 134706416615636) (lf 837761897721184296)) (node (node (lf 22542605918217) (lf 7674584203072756809742) (lf 22542605918217) (lf 22542605918217)) (lf 64327135043605) (lf 3359007) (lf 1144016568390189114)) (node (node (lf 1089973376620322978) (lf 936849888569327652) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1040479) (lf 3359103) (lf 139651802185806))) (node (node (node (lf 2617368583) (lf 140746615259144) (lf 2617368583) (lf 2617368583)) (node (lf 46734412161093) (lf 1062957276547874884) (lf 46734412161093) (lf 46734412161093)) (lf 1080994218402152652) (lf 9371954879332323426328)) (node (node (lf 1261021641035644936) (lf 140748628738060) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 100948774286038799349235726) (lf 1693419988264583272) (lf 113260972589096)) (node (node (lf 128105521160329) (lf 8707908115977032499214) (lf 128105521160329) (lf 128105521160329)) (lf 103367511432038938879508502) (lf 3408193) (lf 116561118134336)) (node (node (lf 9076653869361651826838) (lf 8707655927592038826022) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1153045214564909264) (lf 13087719478) (lf 14160134156))) (node (node (node (lf 900812294652502148) (lf 855785093397463048) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 5302181895) (lf 8707908152260916215888) (lf 5302181895) (lf 5302181895)) (lf 9372026984762366017742) (lf 7600878300367170224158)) (node (node (lf 10671546511) (lf 140749299908620) (lf 10671546511) (lf 10671546511)) (lf 62128917192783) (lf 14093884494345342271550) (lf 105565330604086)) (node (node (lf 7315169293) (lf 1062946276330831892) (lf 7315169293) (lf 7315169293)) (lf 5973385241) (lf 3391829) (lf 9371864833728054919240)) (node (node (lf 1126004372998078634) (lf 1153018273038991402) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 7047258181) (lf 15033983072) (lf 14161477652))) (node (node (node (lf 1006739465) (lf 936826793187459084) (lf 1006739465) (lf 1006739465)) (lf 7969930299079227113608) (lf 141303419117745) (lf 8265060166213724373022)) (node (node (lf 1400995) (lf 140750642249740) (lf 1400995) (lf 1400995)) (lf 132506252353743) (lf 1157564758318907584) (lf 864793391090106426)) (node (node (lf 401449) (lf 6567806592340562624548) (lf 401449) (lf 401449)) (lf 679963) (lf 3211625) (lf 113263388508236)) (node (node (lf 17114341567) (lf 7231925414389403238448) (lf 17114341567) (lf 17114341567)) (lf 1908841) (lf 8855193843688383250456) (lf 1044951123436044330)))) (node (node (node (node (lf 1597587) (lf 1062965524495695952) (lf 1597587) (lf 1597587)) (node (lf 1581233) (lf 936849889508851762) (lf 1581233) (lf 1581233)) (lf 15906726091) (lf 900803496411463704)) (node (node (lf 2080579607) (lf 936838887815544844) (lf 2080579607) (lf 2080579607)) (lf 114912724082885) (lf 134706416615636) (lf 7822284270745919422504)) (node (node (lf 57727112241161) (lf 828755799454334990) (lf 57727112241161) (lf 57727112241161)) (lf 1098997070630109380) (lf 3522847) (lf 8855337980866691924032)) (node (node (lf 7852154917) (lf 8560226089090658467876) (lf 7852154917) (lf 7852154917)) (lf 2089183) (lf 3506559) (lf 131955623329876))) (node (node (node (lf 1122313) (lf 1098953083653881864) (lf 1122313) (lf 1122313)) (node (lf 117111747322053) (lf 1098992670636671056) (lf 117111747322053) (lf 117111747322053)) (lf 1957999) (lf 1143997876692516888)) (node (node (lf 1261056275853246472) (lf 882798990016725004) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 131405666967755) (lf 2056315) (lf 123156577386536)) (node (node (lf 12550758539) (lf 1062939679260966932) (lf 12550758539) (lf 12550758539)) (lf 2023641) (lf 3522881) (lf 9371954901322555981888)) (node (node (lf 864792845495894168) (lf 1062950678270148646) (lf 864792845495894168) (lf 864792845495894168)) (lf 1990885) (lf 13087752250) (lf 122606955347980))) (node (node (node (lf 11476787339) (lf 140749837500424) (lf 11476787339) (lf 11476787339)) (node (lf 57729259986953) (lf 1153055660864077932) (lf 57729259986953) (lf 57729259986953)) (lf 13577312605488510795824) (lf 7379562407478526738462)) (node (node (lf 1581215) (lf 1062947375842476044) (lf 1581215) (lf 1581215)) (lf 5436448841) (lf 140204578824383) (lf 112162400469046)) (node (node (lf 16040468651) (lf 140749434142740) (lf 16040468651) (lf 16040468651)) (lf 8120901705) (lf 3391835) (lf 8855392028460266979400)) (node (node (lf 35738356244535) (lf 882806693443436586) (lf 35738356244535) (lf 35738356244535)) (lf 16443580645) (lf 17046986878) (lf 1004396186398179364))) (node (node (node (lf 5435940873) (lf 1098956382188716044) (lf 5435940873) (lf 5435940873)) (lf 8560262142083443753096) (lf 9445818464106941382832) (lf 113260301500446)) (node (node (lf 92370051022980) (lf 1098992666072973324) (lf 92370051022980) (lf 92370051022980)) (lf 132506252353737) (lf 3293443) (lf 109963645616186)) (node (node (lf 4362477609) (lf 9002776810074652622884) (lf 4362477609) (lf 4362477609)) (lf 104576584825608356753915930) (lf 3457393) (lf 131955086458956)) (node (node (lf 12819325087) (lf 1153019372953288752) (lf 12819325087) (lf 12819325087)) (lf 66528037642281) (lf 6863008534118911098904) (lf 140752455024682)))) (node (node (node (node (lf 4630585349) (lf 140753864745076) (lf 4630585349) (lf 4630585349)) (node (lf 141300197695665) (lf 8707746006181656166450) (lf 141300197695665) (lf 141300197695665)) (lf 16846250155) (lf 112160387203096)) (node (node (lf 12282175639) (lf 140748494503948) (lf 12282175639) (lf 12282175639)) (lf 1062963875027697860) (lf 8121147447) (lf 105564391079976)) (node (node (lf 92919941079177) (lf 9002803819577788989454) (lf 92919941079177) (lf 92919941079177)) (lf 729159) (lf 3162411) (lf 918839885153534016)) (node (node (lf 34638307680295) (lf 9003074047650059616292) (lf 34638307680295) (lf 34638307680295)) (lf 12986944728738600517712) (lf 13087473688) (lf 131956428636256))) (node (node (node (lf 2751668233) (lf 828755799051681800) (lf 2751668233) (lf 2751668233)) (node (lf 117111478853765) (lf 140753059119208) (lf 117111478853765) (lf 117111478853765)) (lf 132507192090831) (lf 7084306415907579953182)) (node (node (lf 2080595987) (lf 1098971775351734284) (lf 2080595987) (lf 2080595987)) (lf 8781650092566125265038) (lf 17114816699) (lf 139649252048936)) (node (node (lf 3288686605) (lf 792726996127137812) (lf 3288686605) (lf 3288686605)) (lf 1728663) (lf 3375433) (lf 12885884992)) (node (node (lf 1531963) (lf 9003074048749571244070) (lf 1531963) (lf 1531963)) (lf 1990887) (lf 13423370312) (lf 14161477644))) (node (node (node (lf 630797) (lf 9003074032256896827400) (lf 630797) (lf 630797)) (lf 99135164195684672269221896) (lf 132507192107185) (lf 864777997927317534)) (node (node (lf 1843353) (lf 114361557975052) (lf 1843353) (lf 1843353)) (lf 6510223433) (lf 9445881518900173848766) (lf 116560447045686)) (node (node (lf 16040468623) (lf 17181376532) (lf 16040468623) (lf 16040468623)) (lf 14564368585) (lf 3440993) (lf 1080973869785677896)) (node (node (lf 69823350956087) (lf 140749837778986) (lf 69823350956087) (lf 69823350956087)) (lf 15906676933) (lf 711652312061558808) (lf 140751649669156))) (node (node (node (lf 1225005487863463944) (lf 96760244633612) (lf 1225005487863463944) (lf 1225005487863463944)) (lf 13758980235) (lf 16443662515) (lf 10604183582)) (node (node (lf 125355399856260) (lf 140753058463756) (lf 125355399856260) (lf 125355399856260)) (lf 1080987069898653896) (lf 3490065) (lf 113262180548666)) (node (node (lf 16174686377) (lf 7674638258362913259556) (lf 16174686377) (lf 16174686377)) (lf 2056403) (lf 3424633) (lf 139651667968076)) (node (node (lf 17114325175) (lf 1098979475960266800) (lf 17114325175) (lf 17114325175)) (lf 108807751456828358694338600) (lf 7379535382582227583000) (lf 140752455073840))))))
set_option maxRecDepth 524288 in
private def p17312 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15ac1d843778aae0dda5aec49d164712e40618b22820b0394082439f87160e7a5adc3d709212d6604d80c9872203225abc35507430e2c1d04b558022064a18bc35f062d133e1c784ce96a7127c5324ac3860e2b0a53dc39714f52a161ca8a8494eb03c453a448586161212045c30d01150ebe1c983ae863b0c1c18e4319860e0c62142c22b05090916113824485770e5415d413b81de04ea15ec39505790ae61ca82b8857f0e5415f42c1872a0b02270c39709c113661cb84d889bb0e5c26e419381e2064a0c8c0f103210636078818c831f03c40c744db872e136a26fc39709bd2c860f98b208a9f128c2a744f581de13d253cc36314f129ae1cc8a6a966f0b5c59b4b51814e07f4069c39901a52d3e04b809301652d360638373055d296e1aa838b016a2bf452d4b4b84f60a8a286c50d0acd15562aa84b0962f024c58b4b49893a06aa5a3c39504a20d1a569c1f3014e06b22a1c397097e2b4a27bc5790652150c130404586b601141fd84f687470e2c1d14b45893e12c25a1c0b5157612ca5a0c391012e032259fc2dd08b12b16562820c8a1f0c8c28745418b02150259ecb31016913de27b80b496330e3c25c8b188b1f16441c7858f09952b5656a8323064229b259dc3530972079456a4b39893e12ca59bc3fb008608bc131453f816e14fa53ec39900d629f2189c30106252cce599820e87f30fe44224b17891a2b5a2acc391162d143e1c8820d0a5a14c42c885810a1e15fc06484f7865a12ca000c0010ab213da571c39115c52cd604b80b2963700fc05a4a618722079c5304afb872e2c6a2a4c25115f514e620685088a0314e428040b78b221522057c0b7064602ba599c0b31663141c2984317860e0c5a560c30715812cbe2b38b2d8a6e083a595c1df041115de2bc8576965314b41064b2785da2a42564c39115912b660ec809704122b1c56c4b25889a29fa591c1e514db0e3c5364b1386b62c4a2bec57d09612b861c78ae096430e6405380d2957b12a41cb8abc963f09ec1c14abd83ea2af425f84e1163b111427841ab86a6298c2468acc835306a41a281aa95ff2bfc2564a6d94da032258dc1f515792c6624e81db15c12c5e28a80c88afb2a242be4b15891a12c22b4c3070ad12c4e0598abb14c914862c8852096231124587455595d215ea197c5910aaa0cba587c4a3094e0f2a586caeb04192c2e1ba8ae49613121c25842f787260bdc1b183ae8a6f14e429b45958b2a15362bc854c960f010405a4a69893e29a2582c35716070fd425940b1812602c21cfc35105ba0e7a580c30b07052bfe194826095e30d4416f83a08ac714b429a85910aca143c2b18af101912b8e57180970ace032428bc5390a2d148e2c0852295fb157c283c5810a0d2b2656480c895cf14b429a85910aca143c2b180c906d60e8a56fc1df15be2b9a562cac50b1d2bee22182b895df2bbc2874af9897a12ec1e5454f861612ec24245158a2a153c1054af7872e12fc0fd84e086370c1c18d4317846e0c5a57ac3d5085929c61838316809f15942b1404d94e202ca001c04d0006013a579c4bf03a52bc619183a28897112422583ca95ab0e3c56a4aef8b22156a56ac3a30ab61644287858f15a92b5e1a7830115ad2bb6531820915d7158c2a7c5650a691416180834f012e024c05985030a0a16442c6850f0a9e03241b5831495d316442c74ae7871e12840ef84ca95cb0e3c25081e709952b8e1aa83a295c3132c56fc58f0b222b76296820895b7094413a4ad98722076406180c895af0c54059854f0b1a141256ac0c9065a132a569c1f909b52b460318082959f159428a4acd89622b2e2b185650b092b261048ac78a1e2b162c8852c95870d7c18c4ac1846e0c6255fc35b01692af625f84a909b52aee2c2850b8aca142a55cc3dd08652ade1e0842c87530cd419b83a8846b08941488234956b03c41db819095670f742484ab1844a0c3c1194aaf88ba10b2279c4f300012ab61f0842c95570a6c1c1450d816a13e627c850c95530f8407ec0eb01f916261f280f981d603e228cc5890a312a9e20a8417070503fe07580ff076a0edc0e38193002204ea07fc0eb01fe001400381c703260f0409d4aa588fe12421f3c0eb01fd091e113802907ce091a551c0eb07b603e228fc5890a3d2a8619c81ae8ad30d7c18d40f781d603da07dc0eb00520f9c07d44f58842016c09d443589ea15a41d8443188620ed421a4a9f8b22143a3a2ca9f0e8a1d2c16387508e8b0b6c1698744953f0b8416b82cd0ed52a7612c8a4c953700b41f58102953312742598a97841a2a562bf85810a610ea61c983ab075213641c082b8881b15e42a1440b881a0ecc2054a9387260c1c1ae834695230e5453e4277898613041e5427184ee0cd41384a8f81d60f9c07f441b883a106c1c14a8d86ca02f2545c55d151316342a74a8784f20a4a542c28305812a0e1cb834709a60e0a349c1f704061a4a193c32d064e132a540c39504a209ec17282ba94ff0e4c1758a7d84a20afa53dc4bf09b929e61c982f1075d29de13d829e94eb12fc241819294e702d4538c50f0b22140a537c391018612e40658a6d899614542b2859694d70284069440787ae101a534c1870341299e1a08337008e09ca532c35b0961298e1c58349070a0e8a530c09b0191297e1c582e306aa0e9a52ec38707160b6452dc355073d) (ReplayFast.packedGroup 6 0x12a4251819086030d6c049830086270e241894b6b87ee0fd42f4405780ae2fc258dc35b1635189e135862696730d6c59c454986b62daa091c025024508d61cb85488043008411a4c4b86ba0c62624c4b903b62dc2623c43b055a133228ac515019530f611383c7077230f24acc27912b131162e084250ba1310e24685ca98830d745384c3f844e0f1c1dc8361187b12445384c3b898a0e0a61cc1e5186f0e3c064c32d019130d661989db02962712619c13d028a27f2034c1e500d130c61b08318985f23144718141116930b605381ae8b030bb42c04c2b820e07c40d74ae38136031a1d3c36906ea2b8a072c0e5074d1fde3fb81430f9530a63fd814d1015309e3ff87cb027e1fda612c0c3168104ae1ed812b004a03f2611c3970726119c2774b43812e2d0a610c02d0209307e01783ed02052f0e1a48bc2983b0ca41c74c1b82062a6e1fe85570a39285e03182d11536032a4acc24b05920aba220c959131e065450b42538882094c15c4c1984f60ba42148241053d0d461a88314974f0d5c1fa8ba6885f10641f0842e982f14042b34c1585ce0eba577c07100fa2bbc063493d833224f2609c13f11a1286e44e899f029a260a4b4c19712d1261e4c2889f029a2682091c12301ed255650d89550336261a608cc11112204f44614c11828604fc4bd496f9166270c0a4896e981f0f8407c4c0d85b20b8c30e4c0b86ce0e82604c35505be010418a8afd16d500a6014831897c3026c24f835303ce2f84585cb0b07450dc62b5837096070d4c16e8b4d160514e607280e90345098e1ad83f5008202d429c8262980f113453d4c0586b602ca1b8cb6f16a50ab61b882ac980712441f1831898030bf417d8ac186be2b025ffc41705092ff658784de9623136c58884dc97f7282c03c88f897f30ce41a18272892b0f0424a4bf7959a0e8a5fac149029e253a292ca690a4a2e72052c38109b9028605280a08afb15f41884a69813629a25f9c28507051496567852496b307bc26f404d813601345ac4bf18276059425e84e097df23340a189cc97db127c24e86ea97d704f40a488be8f270f941f3426b86a609aa312c097009a2d021a3c369074509ae1a6835b0c49099e1358267068d184e3c9862706a60d6c1ab86128f270d241a7834b0c25189e31383550f252fa61f2849497cf151414a4be587c20f9a180c48d07120c02189c22f062515562aa838e97c712c456583a097c30dac1b48a6c97bf12343144bdd84a20bb413a4bdb85c60e925ecc1dd013615e41044bbb97760e8a11fc23f15852f5e11788ee826705f40994bd588322ab25e9c4a917952f4622284dc96172c2c2ad4bcf85d20af25e6c22b07052f2e22284de979313945e3c1eb178b111453d4bc3870a0e825e0c44305712efe0f7844d09bd29861a280d28a4714942918acf0b27164c5304ad58186079425c8ad4977b12742584bbb95962d4a5dcc1ef09b52ede01f8a5a976b11340b54b9980c62e641584bb380c6031a5d8c1ed15f2136a5c9c0c317252826504830f12a52da60318b68973f2e7c0634baf809e0e8a5d6c47d09212eae25f84e09753094415c4b3786360c64243822d166d2e9e2b58541166d01a603180ca80cb034c032806900312e96174827b16c92e8e1258b8a94ef0ba453b4aef95de0e82242c18b09092e8624f81aa973f0cac1574b9d83c6030c5ac4b9b85660ac41958b9986e6031a534c1e314d12e5e116848714e12e561a082c0860315f41804b9383ca2d025c8c50716ed0aee17682ba971f15041304b7586b2121c18e822d16ea097a5c6c0971717018c1c64b89897e136a5c3c54d0a252b5e0498ad687630d541d84b8581662e0e19684b089930dc42644b8186ea0e3a585ca9f15d229865858a60962712340498b1296ff0d741d74281850210fc15c4b7d893a13225bdc1f114912de62b584b096ef14442a5838c81630d3c0584b75865602d25b9c4b916e312741c74b6f890e0c6a15dc25105750ec604983b0950f09e4543806f055d2db613f82a096d7026405a4b6984960aba57fc3f515fd2d9e1ee842c8aff09f41c140a9815215fa5b2c44705792a2e545831087630e141d8440787ae101c5b1c3bf092102860508018848b0f8c122449984f60ae2249c499076e124a2c6c373055d0ec61d0855d15121632045c0a10115000600083b09677041c0d74b37967612b2537c56b14de2cdc1168b61890e0c72099c10702652d7e5af80b4951f00a45474b5f8a0e2bc25a6cacb06292cee194825c966f0fd425a4af18abe0c52573c0c715372a7c2ad831494df15042b583f504ba0ca4259459184f20ab22c6c48d0601162e14c83828b0309441364027804e0c622bfc0a300310e361c68b4c8af30e2c57345638716158a2b9c0c3167515c61a58b368a0b0e44282456583ca29ba2a4c2ed0a91132e1c58af0846b0f4c11a43a7822e2a6a065c39101950c561c583a682070394081413581ce04d2118c225046108ce1128232855f0e34157430186020c52188c30106210e961c583a4871f0e3c26540c78722031a066c391019913361c784cc89930e3c26444d1871e134215ac38d05690ace1c682b2855b0e3415642b1871a0ac227fc56509fd13ce2c584f28a7b162c29e44fd8af213f22b5c5810afd0dde2c683768a8b16342a245278b22149a295c52b0ae5155e29585708763)) (q (ReplayFast.packedGroup 6 0xb56180835b012e1d0c24e84b10b0a15ac28582d5163602d439d872f0d9e1a7c01b817f020e08fc6258405026208f41f3426383a631b404b8b970602127c36582630e5d1b2e38b86cb09c62bea636c0970e8612745cbcb97090e3164635c35d06352e5e1ad84b10b0a142c05a80410e3512d624e8ae484bb15ac2a084b5172e0972620c5070a62317a284c531041913de25481ff09c113562718bca80cf08fc1ae8c3d04a2111c03380a9152612946258569047a124214ac2db00be109414a43a995f213dc28442ef89c6110c17783a9075d0a0e2548393168e094417580a9075e0a0c1c184d50571140e27182f684c7025c1ad804105ae02d413185030e762a7c05b84e317462dfc177872884c7098c55d822d090e310255dc35b00820fd405a8abb095d318e25481ff09bd1b0e0ec86c2963b136c58e84e09877077404b80b30411300e29b8c5e8167127c1ad852d0a6214842b5850703422d4c0cc80b28d8707743614bf787760f2424840a38952111408384e10976028a5eec573179303140714b6387662d8a5ddc48d0f2d2ee61e383c3045630ea2b9c0dd0ae5200e3f087d3032a200a5d9c42508b52ce602f80808ae703842b94b35876a0edc2624573840a031400e8451050e084c2188572848b0d7418d824518952bf62128c5a94d310940ba805f1195194627a83828b27106409d4573884a05d4522822313f914e623e84c48a470ed41e084908717018c157436f8952041c051c1a9035e028c0c9436d812e2eca197c47f18cd0c161ee83df06390c0e10d821314890a4e292860684af026c52e8afd180903f65ce8708809b0f9407e401d803a19ec12b801d18c60a4c3168bc906b6026c24f87a303ce013429182d5034215ac0cc8b5285ab14442c942938a4a1c2212bc01d0cf60074316801d18c61b8c5e981d10f461c2424e8b2280a7300c18d401d8ae600742f0805314ba157c2b58b5317ee19b2029c3530ca215a42438bba803b15cc631801d06a60e1c1d18bdd0ab6148453486068077127c63a401d97720d4c52e855f0a0e2cd42a4801d0ad62d4c59c849f0136156c29085390aba151454f838716160e2c63582d50076095c12c832f06de0db41818305018e0a4c029819909e6068c28d80e498d71da45ce84e5178e1bda5dcca5d0abe15ac5a984870ad229742ad8a9f173a07445dc41eb83d629ea5ddc38717752f761a9838717922c2c31c4a5b96361a422b9ca5b0bc2296c631857306a60e1c33682d50742157c2b5850717ba12c45fbc353070e0b541d0855f0a0e15045fb4bdd86a62f725fbc65100822dd25eec32d160d296e6318a5b0bfa0e1c0e88c7895870d4c1c38c6a94b7318c52d8a5d0abe141c04b857306a602d45e981d1008229742ad8a9f150f1da45c986f694b715cc04b838705b2296c327c0410da915ce2b985e10ae6193c32885691586089c11e8a87090e0d4c1c38bf706a60e1c16c8a5d0abe15ac25884af065a0fbc5db8a5b18de19325d8c49d15992a1e5d884908ca331cc33c464f86a60e1c16c8a5d0762156c2ae855f0ca202dc2a2856b0a0e0d7c2b48ac3090e08b425884af065a0ca41f780b5006e2f74543864e97730c0438246b586021e722b9c38717721ad41af85691586089c11e81d118da181c2488573176218e2636c48706a6025c52e855b0abe2a7c05b856b0a0e02d425884af006e0ca424e83ef17ba12445d8878f05b22e325d8c4a507920efc2728bb08d6b2ee435a8c6d18f531e6303857318f131ee1c38c7915aa181a548c2ed152131e65e9863898db31b43148b490c711ad65dc8353012e29742af8507162e02d401b803f0d6a31de202813298eb0d4c2584c718abe15ac6384c6d89ca2bea5dccc75158608f42b4838703a212445d68c6d08f613945dc4c758bfa1b7c639c2d9076131c61a98bbc95430cdc5504b7383ca2dca637c03702652f4e0f684e517a531b636486530ae61baa59dc2ed1675318e63180d70e7531ae2468a8a98d30d4c1d1855f0ad6141c5c24c6398c61cea545c2d5045e2a2c1d04bf7893a2fda633c3e50921319622682bd89c20e0415e82c104a20bfa631c67d18c603743194c638f3e0e1c04b8a5d0ab6157c54f850718c61b940e8870b15aa030c61287a7018e075403080971636018c35c878b176b041c0be8bb498c72e74630c1d10e1531761b0831a826706cc0994b41866e0ce46154b23812e2c8a180c301065a2c5a56dc36305d62b6a514c3ad14512a660f0858f06462a62287c0c303b2143c62e4add83c22b7454f8ae91681317e0b8820e95cb0784564837515c1013604c80b3009a140c1ba8ae915c9317606181d90ab12c5e1c48b168b1f12740f0820d0ab214b41ba858e97cf08342ac852f06d60dcc5f34b4183c22dc41ba8b40958b076c5628c4898b729141d68a3496872a7c57480cb06ea2dc2259c35b09652be61ad8b42880310042018af898b312343974c5782760ed41f34bf380220c345f94457884a115a62ac245063509a609482690055314e4ca8a01029223a2628c8cd061e21fa4e3c9c7029a04fc4f049c7940a051c4e34c4f910e21e40a5887e989b07e42a18b1d17552c561a68b14895f12bc19084b49677111c5d44a8583fe12a404f81b51675019e0338a84803316942d480188afb0d5c1c4822f091a15f224ac3b509292a462238a9097e3) (ReplayFast.packedGroup 6 0xe541288281160210a411c8a7696030f2c13b8b00973f09e40318b9e96cb01845b24bd985be2f06560876896b32e0c1a08b5896f30b4416f86dd16f21b525acc44316b12e0e13d82e917812de613d8234962f025c58b4b6f840a031400e8776967f0b7459f49bd90b6265c08789bc8e270b3c3894b69890e2d125b1c385012612346344b3f85921c92596c0fb0639040e28c81028a0b12342824b2585ba0c52295c52b0a392c761fa8b3e962b315418c4ac9975e14d23c8c3530f212b1604d81dd01991e46296853515d2013c3c84a9781e203b40d84a8d8026183a53fc48718d529ce29b823c94cf004c3904a49895207d45d581b102c6073a51bc24b058a097a515c1f914f528a61ef83dd14e127e61ef842c877b0ef42164423884630bc0a3814d138923de04b8a73018d1e5623684f08f230d1c5b8455983ba026c2ac4785895207fc58e475d84820c723a2c4ed0e1312fc2a54703818601a2368c06101951b0e598820e8a2b05ec03185148d67090c01380290055188608384a903fe06ba308c3fb095d15f611b8c3082ef05dc107457b86760e0a2b9c35317c5152e22284f68a8f2cb42c3450f85a60b8430844498c2a0b34310435786462e0a131c53104bb0fd41ab856b04ba0ca4582423d83b208220d0c35317b1061655e84ec81fb07842bd401381fa037c00940fd802615f407e8547030a127c0ee8a370eb9061638486e281fb004c2be86d1002615f4131844901fa143c2a380130ae61b8c0b8809b03ba127c0fc84bf041a14b429885210ad60684257818507de073c07781390b9e313458786b70f2a08f453342638a8e05c41a6850f0a8e1d1437140fd8a1e151c0bb82630d8608342968a9f01fa1b8a131c01304c6121c62e8795091a098e08685730a1e06e4224801306ca151c0fc826303ba1b8a131c177021a098c5168a2b13f22eac23d8183068211bc2368493092208f4136450f8892004c384848718ba143c24686b28a1f004c384848718ba23dc224854702ee28a4381854b0a1e018403183f70f021e14593879094531234384c8f70da3151c12287088d672a14359426382ee0834368853106460c7c13146d182ee08343688531065a0ca4131c56b04c612bc1fb878491ef112425484490ae631323c2c445089a1e1235ac48d048911263d18013089215f62438c5d05f115ee24e858f06461b42224c4490a8d098e031827904c5151e2b9873488b712a40fa8baa88af027c0da80bc8893078424e8ae504120c8c5bc85308713027c02381b515190be6246879485130a2422d4245818607641228323159109160ec80c304122b242248530802715cc0098bdc80cf05cc22b401380260be4033863302f615ec1228629071215f4311827900c60b6c02f8547052915f60bd82db0afa181c25f844d09ee17f402f84250d6915f60bd850f0a960fd40308b250c3109162bd82f90026019c2be863306ba188c122861900c605ec2ce859f050e152c30381f916c5152e061851583b21452122c2db06ae092c12283f504ba152a2bec35d060e15ec17c801300ce18cc0bd859d0b3e15f411f82830bfa077404d820d0ab214bc1b583730a8a0a522bec57b05f2004c033863302f60b6c30c83f50a1e181c25f844d09ee07e42fe81bb14f60774514457b85f2004c033863302f60b6c31c84eb0af50bae1b182eb075d15ee0f08ac50b1e15ec303809b149207c42fe457b83c2083454c858f0a5a0fd419580b715d2186462382eb0c45019e17c801311ee181c636863900ce12740f08629162a15f42bd861915d22d0c267806100c610dc53f862280cf0d745b782f9002618e40f0849d00ce188c13c8063168615ec2588323063e098e0668b8704c5019e31c849d0b3a2a5c03385fd15fb026c5724a9783c2127430c8a3786ae12c42c38537041123de2928b190bfa18e426ac4a903fe135246dc3f7095d1d1624f81dd0da32a5c258442188420a1235ac1dd01362f9a281c277070511261968b7885f3004c3064263858e0aba122c2d704f22da2009c01305b609140dd86d0848b098c009817b03a61ad425f84a903ea138421b820f05b623da009c2630d6a091428181d3002606ec0fc805f0e8a236a009c503097e0a1c25481f509c211242268c4106c60e4c1838c3d07060a140098b62848b1ad413181d305f206ec12282db0da3114457e4245897e0a1c0fc8c6d048a113453d86d105ae28a43a2c1dd0dc91b4661d86d0848b1d141228bbb092628da17cc4bf095207d4270843705f20b6c0bd820f11ef14cc2bb845685f32bec27184bf095207d42708287089a0be43a282451776124c02f88f6848b0e4c183835d0706091418d4c6d89c62f160fc8bc4848b124c2918245000a0a12620c3010f2d1ad61318add04c6074c62086b506c60c1c1c98b6f0ad2312c291823d175a12441c1847f18be025c143852d0a622a7c2b58507095e2afc1f7803715b60a1402d81cf03aa0334031878e96c70c1c1c985691896148c5b1823d07962eb423f8383039e04dc1424c5b82e6083a620c263012e12d43b4804118822afa51bca37075a291a2a3c0810a02151a57ec28708622bf25cbc1bb148d2be61258b8c8d97127457c426383a6098c2288425050e10c436582db00be316c0dd8afb075a23ca365c4eb05ab017c481426384c60b54281873a85ab0b54243856918b1))) (q (q (ReplayFast.packedGroup 6 0x114400e810b0c3e042c036803d01ba074424e83530c0e030c0f28565142e01845d28622821701b406e803d0216025c5ae839b040a0314228801d03a21bea085c06d03a2042a0d1c27b179d042e04b8b5d02160d4c05f8ac10ded042e263810a81830c1c1ca827b05d2094c140406d81820374036863882fb0e5458f406d807a0374272806d178e0a4c2fe40c181820e6c06e8205018a00f4228801d0efe030404b835316c602fc5e0879c82d30bcc138413394c60c545ec879c818300f427280970736037410280c508a2007422281ef03022f2c26e8133097a13940f586fb0b6616dc0608b0f080210a42384133818607bc01e84e51796128c19b818100da025c1a98213145a280402988e903c62bbc1c286de818313945ac835314b61bfc28382d115e101b65e9803d81ba01b4319806d007a025c5ae8c60807b025c1cd80dd040a0314036801d007a0d4c3bc8b630f3202fc5608762817f0b7c0208b5e80db07441a982e3062a156c57480bf16e601b406e8606817f00f403680dd0c7101b604b803d06a602fc0608a5f0abe15ac28380b500da12745f084b1090e15a4327406d94be157c283835305c615ac2a0806d0ed20d7c1b886ea818302fc01e8a5f0ab62a7c5b181d1018102fe01e816903a202fa036c04116ea01b205fc09714be157c2838b1b0ad6156c54f835302fa02d401b81a3095e0fbc09980be8347121c2b48a8682fb0d4c59282dd14de157a0b4c1d1007a042e04b8b630e0a2d743ce40c181822f845ce870681831b045c986e0817f025c52d8b930d7d02560318b9a80af05d45d9403d83a203741a9839b0722015c01e80bf0186030460683150ab615742b38561153e14042bb8b9d021607bc30f85fd070e113427b84a9096e0af426f80610442031c04a83250c420ddc2f9817907ee0a24040410b840a031400e861c818302fc061803d00ae03741cd809702162e7461280c703aa2dbc52f855f0a0e025c58d806101821a24226817d02d20af41a084f50581030603080c082172a7c2ad8a5d14be1dda060c4a918c902fe06e86070736037402b80bf007a025c52f855b0aba157c54f85450ad6141c0608b530216018436481ed176a296a085c097018e0dac1b982950df503061cd80dd00ae02fc52f855f0a0e156c290803d012e1bec52d80c100c207bc226817d02d6040408386c9093e095c0cc81a28183015c1cd80dd017e1bec1c38a5f012e15742a2855b153e031c1b98294817f081406280be807b015c06e820506a60e6c06282fb007a030c060801d0ed618741688063012e2b9a060c0c301ba0d4c17183150ab6157c54f85070182188c281861e81832e7406180971636031c03186af0dba05f40d980b500ea27ea01ec2050736031401e80bf803a1be201ec35305c60c542af85070ab602dc54f84c7040a1bfc30386fb00c6140c13c8b8d12b20ac404b8387019a030405f8329049e093437b84390ae616c42da8487007a15a4382406d80822bfa02bc05701ba01b4085844d0bf209242ff83f503d217dc24f8b0283d303742ff81ef0952137c110822303d21794001840b02f2010c422424981ba015c036810b089a17e41a982e3062a157c283809714b61bdc60486c9036607a60f781ad89ee12ec1b7410b86a60b8c18a855f0a0e156c05b8a9f098e081430380970dfe018c5c68ba31732031c0668329049e093437b843906d6030405f85730b6216d424383170e0a00f62458489086a0004294803d0a9207a2036c1ef06a6015c17183150ab62a7c061806d012e031c030810b04f6113416083410436137a085c35305c60c542ad8a9f018601b404b80c700c62e7436e835305c60c542ad8a9f018601b404b80c700c601842af8507163607bc2b085770d5e042c1f78133006e02d2085c17d020e05ac21b817508b101b61a982e3062a156c54f8b9d01ba17f4036844d0bf209ec06181ef06a60b8c18a855f0a82156c54f80dd0952137c1108223035a031c03082c102d60924083810a835b0b8c1a9809506561884085cb6b0c321b642f9406d80da0374311835305c60c542ad80b7153e2e8c1968b0280db0d4c17183150ab62a7c5ce80dd0bfa030c1a982e3062a156c54f80dd00da031c031862280db037430c80dd0c4607bc254809506560d4c17183150ab602dc1cb80dd018a018c159843709ee137c1bf8221044618840d781ad021601b42f9817906da099c48d406d80da004453a436d82f20fdc48e405780ae0b4416f836c8bdf11342fc436d8f1611342fc876080af03741a983150abe141c1b685ef0c06025c06e860316361a340f7844d02fa17e43798c0900ae1b122f7c353062a156c54f8b9d06da157c28385410dca11342fc81ef018609ec06e84a909be088411185ef012e2c6c063806102d6041c35c45ef889a185437e80c700c20b040b58249020e17ba37ec095065618842f7ca770bdd1b6602182608bf309ec1728ba886db0d4c18a855f0a0e156c05b8a9f01ba0db425481ed0bf2180c37e809716362e64346843709be088c02bc4a9020e05ac02b81668bf30d4c18a86330186156c54f8097018e018c3c5436d8ab62a7c38580c3173a17e41b686d897bb01040414b9f8a262a7c2a6855b18160aba580c39504a62c0253bc04307f60982281c2d1070e0e842ad8a9f016e2e7a140cc190a050946174827b04a6) (ReplayFast.packedGroup 6 0x31dc347406980c6030c03480c7064b025c31b42bd8dea010430241e783d200f43c682d10622156c54f82bd06ee079c56a8b9d0dd1079e30286c703ce1c3a15ec03d0f1a07a419283731582018c16883110ab62a7c57182bc864b018c16883110ab62a7c05b838b0656031c061870c863f018c1688457062a0dac1b3831f01962e1c1c542fb889a10fa0f4c325007a0e9c06e82fb097e0e5c1cd84f115f61e9439f86e705c60d4404d81dd0ab62a7c24580cd0f1a018422681e885f70c941d380dd007a12fc17d878d0e7e0b4425b81dd068d0bee22182fa864b0e9c06e803d064a1ea43d2873f05c605ec0f08b0d06a3298c1a8879b0afa1d92267c24117590c9601e83250f5113361258b9e864b133401e85d50ba61e3413d82e9064a2c0421482a2899b0e9c06e803d0e7e0b440f084b788ae122c1bb855b0afa0d443b2448b85a20c5a244c2df06a1115e16883a5062e156a21fc1f917550d1e2a586e681932a7c57484cd099e0dd4064432783c214b429a857915d2013c1a38326887300f431a44358f261d741f344018456089c15243f785c61e221d3c0c50736074407140bf817e1d4a1c8c0410d490e362678329188d0e26540815f0bf10dfe1bf8b3f0e2d0dfe16e871286ef0e143cd436f89ca2f420f3c355012e079c2508b0b074e0dac5364001887200021b6c0970a190d9603182d10ab62a7c04b836506d6031a1b2c097176d0c96261843f05f50c5e05b8a9f00c60334065832b0b190c4618a83550c690bee1ca827b05d215ec24c42bd816e2a7c36985fb15f21b6a023c04702150aee5758314847b28c412c8a3e82170d945fc80bc80db0ce40d8403d818a0e6c00e80e3007a0d4c036810b0576027c54284a90f0a31341bf84bb04a20af41c383a30ab6157c2b38a9f016e15ac2a08537047a1a4438282d90ae212340d586f706ae0ca41b28b4717161bfa15ec6fb0d6a1dc215dc35303420aec36b410b80da042c1a982bb870e0e8c144cc030acd042e3bf81e10f220822036c35307360a242ad8ae9021606fc06182bb0e4201b428184a903fe1e1439483810976113412884df0e5e13c456182350e350aee5b9874282170d4c144855f0ad60e6c15d86f1189a12a425186cf04a2042a15dc3530512157c2b58743093a0aec0d5872e85772c2462e42ab83ba0832144c3a3070e1c82099c1bf03a500f61cd801d007a04cc2548253989a074a128c36100a507b61848bcc83c705c40404133826607b4129803d003a0e6c27681e304a20a242af856b09261e743d3848d148e236c0da86be84a30d4c24e81e103d6156c5748b4316e2133c03084b7086e09445dd843b057a0a4e1ca81e884a30d4c24e8acd03d7298c18a82e30f2d078e1cd801d09da04cc129803d03c60a4c1288353026600f412981ed0736007427681e30512157c2b5855d1512124c0f5879c84a304cc01e82530736007427681e304a20a4e246879c8513298c3ce4251807a094c099839b003a13b40f18251048a1c42128c4930ed20bcc52885d90bae0b44128878e83c70d4c24e81e103c60a242ad8bb115d22d0c2678061086e068c03182bc85130b7c18a41e386a612740f081e30746298c18a836b06d21d64168838f0f06165c13d82890575078e0f08353093a156c2af8ae9168615ac5b88c49099e01841ba84370346078c17984b105260af41558b7a857b12343c1429380c61bfa0f1ca170ea904ce0f6813318ba121c2be835303c60a4c15e8b250f4d0af62be8c5d090e30c411681e30abe1e9c16e8ba6852715f462e84870ed2078e1a98c71062a0b7c1718760826707b41298353052604cc12981ed0afa317401e82930ed20c1c2b38537057a078c17d839504f60ba415184270a720e0a0f1cc31045a078a17dc23d0e010af612981ed0afa30c4113803d05261da4116836100a60f24060878f03c7157c2a0836106a60b2412581e304be0fec01b84570d7d0a4e62e848706a612740f08c7107460da42aa4289959e1b42129c35304a60c54531801d03da1cbc16f823685030a94153827b05f9099e4bc89a1028e227a129c253003a074a0f5c1eb095e291c12c80b910c5094e01e801d07362af400e825303da157c2b5803d04ce124c62c86110d3e06d41cd84ed148d099e04f8c5d06c2121c02984a50c221a7c0da8c2a84af0f8c152425383da157c2b5855d1512156c05b8a9f007a00741a9823718b21c6c397836503d608b41c4869f11b606ac1ab84af0e760ca41f785810e52018c168838c846f30c411b871a83db00741cd8bc883c715042b58361166d00f60f681a1007a0d4c0f182e30629078e062839b003a038c0f683530abe15ac0f1403d83da2f8424f803d003a031439e83970a4a06ac376872b097e0c1c1c1827b0e4a0d4c1cd80e318ba0b442438acd0629093e04b8c04849b05ec12641ed807a07b41a981710dca09361718b2f0629092624686de83db007436741eb870a0c420f4c27b0af60b0201ec01d07360314071803d034200f41a9839b03d2126c5f68b79062a31342b38a730d9107a61a981ab0dbe317456084870daa12c416f8b4c807b0d4c36785bb00da16f404d849f03561cbc62e8ac10182121c38d803d0e522d14031824b0ad62dda0f1c10b16d23172085cc59168901b636785250de100f62dd871b01820b24394401d8736031410280dd007a)) (q (ReplayFast.packedGroup 6 0xa0a134c4bf1491028e0ff80a2825f04bc134405785b6015a224c50f08910c4e26083128a9b24fc0a1887e89a316242684549832a06644d2453f94122852269c991029a224a1d8c41915710d0e4b48938826703e407b83b5000a04ea052c203089a01ac052834309a60e7a00ec3b102661754070801d0b9d0ec62de83b10b9e037c2a68549097e04cc2ea85d915ba167a1d8c5d5007a04ca184c309177104ce29f85cf0b5204cc1d885b68a9b04cc2db43b1876207b42ea85c70bb212741138c3106a60b4418a855f0ad6167c1138b6114c90ec62ea85c70b9603542cf82d1076107b625f839703d904ce2ea854d0266173a2a6c03d0a9904ce07081328a9b16a406b8132871f0c841c7454b9342240c0a189e68a7f03642d4451386ba30f215ec34915150ace03184b905a60aca11bc53f12aa065c11b42b38a2e1664289854d0876079415e82b2853f089c115829e8a930e4c0f6453f92aa25740ca89928a53224c45a814511c514960a7897c879b2a9c57a4023879a0964011450b838e315a157c127009909e64628893027a22d2125c24b045e09e451b853f055d05e60bd81df02f22ca2155c49f02f62c1454a82aa855b092c165843b055a2df21c6c04107ea0b8458285830b0a1034285826081970b4c065417995d202dc21d82d30719032e0f0843b02f2018c065450d80c60b34125809717220dd2284c0290f2501c600f8070892b12541ba45038b122cb225bc34f096d14061f483fd09e615b227fc36114e10f4e08b83eb04b2007c1e9823101ca109454d402380462ac2082c02d07d6045c0824111804a03da017c11107d600bc60d44f38a320392274c3c10865137e0e4848303250ea604b835b07ea0b8402083a906e9098613083748167026405944d181f629c225bc1d9018612da064c1e1019105e628b85990a261534031843b02f1133619080b4864b2cc405740a5814a0c9204ec09d03ee034a040c081074913260ea8b88896f024c31244ad812e163a20ec41d050912562838508890b13fc29a4071879e01c223ac47512d6045c4de447581e604644de4343840601ac270838105820d0c069445781e203bc0e744438616064a0b7c17102de05d434d44399886175221ac67f0837123433c43bd828e25b21d9c3b30779102e24a8b668813316439f43f997761e921fbc41b056e0a12092c12515450256169809487ab048407c4323893a0c8a1d3c321175d0e862bf83ca864f14b4193856315d20c845c0436f83fa0dba15dc355057608221cfca6109c10e2e0f080c916510dde21483ca86eb0d64583436f814e01ac069436d92be065450e42b588760ad21a8c2d900be0894040cc1701010c8e1a983f5073e2b2c2564231879e0394118853d0a35012609680b900910986191832b04c10c7e20f813a818f0b440634311873207b215ac0b715d205e2158c1c70106064c0088c56846f24d40cc8992844b0e1c16c83a484430c1c1858496835b0b7c5ee417985660ac419484c881bb0f5420440cb819a032c195832d06e60dd415a859509a10176112851b0a7a13cc02e82308107001c00281c702760f040c9407184b208c2018c07100620374531823680e301c406e85670a02156c54f831f03d200f41cd86ef173a1b340bc84a9089a2a140ff85f909be1a7438c82df09e2068c030808282f307a401e86ef00d21d02038c55b153e0c7c03881e9007a0e6c06280e300620d445ce81ef062217ec31884a9089a2efc2fc82230442185c0d685f10006102c0bc804307f10d4603881e9007a181211bc489046e1cba04ac0b7153e025218fc03d063e0b443c6431f807a1e3418f835106da037401e81d90e7d020e021816f01050c7e18b855b063d0db621c8071815a01c21b3c21303750d960f7836e8627129424241eb86960c4a0f3c35b1709031e17182df0ea102fe4fc82a080e30d5404b8031018a0e6c0718351018602fc0388ac115020c4403080c7153e156c0f54071817e0d4401e81e700e20d9416883f686cb2a7c2ad836516ad01c601e803106a201c40f38a9f0ab602fc1aa80c50736038c179836507420b442e285c303de0dbc2228181179612f423a8429161d0d96560837683cf030c04b81e680e30d440618097006203141cd80e3007a1394038855b153e079e06380630f1902fe1a88031018a0e6c071803d06ce02fc188836503ce2a7c2ad8b5706ee07bc22684dd09be12ec1a3c33700a5079e13d80c3012e309406381d500c20d1a05fc0c306aa025c0f380c700c602fa0f3c78d06aa079c3b24367818a0e6c10d80e286cb0b8c16f875e86a307a401e870c868f1134192cb9509bd0c462728b58857b0ca426841e785be018c266407186aa297c18a82d10f1101a60618ae9153e12e461c4031806207a401e83770e1a2b543d44031807a07a401880690f1a0c1c1cd84e9018a038c109821702fa2cd45d6831d048610d4629406985a20c442ad8a9f00d21c32018c1e9007a079c13d82e900622cec1bb839b0c260e8c2ad8a9f064a1c32018c03d15820af40f38ac105d209ec062839b01c607a401e834705be085c10d8a0b17f623e4150885d00e2090c025803112590d1e3b3861717261bd2192cb650186032c06381e506490af654f855b09121d920f3c0c50736038c0f4803d03ce1e3416883110ab62a7c034860506aa0db41b28037057a) (ReplayFast.packedGroup 6 0x1bc478410380ee01ec43840db88de119c23184e70206036c36c410f81be03642c0810f02320e442f84119895a17ca087c4710d4d036e06d80df021e06f451a814f11bd043e36d890e81b70fa4228807700f6219443983d1028a036c0a882328207043c273811908de040c4c7410f89ce046403b890d0207037c0de402f88de11b4273802f01f609c4368869e805f139c233846d08de0f5c228802f0206043c03b8871029e24ba087ca4f029e23c2081c91100ee265a017c3e908ea1b4c11981510dba0f4401780db1252053c43740db84b601ec1fe88670ada00b4081402f80ee01bc47988a9081e043c017806304aa18fc06d85e68dbb1b74487807b10c91b7603b86db80de225a369c6d302860514439807711e511d608c81170da611d403b890b02a2242223ac97302a211d2369c6d300ee21940a389128da7225c0a3899887af11bc23186d308c611bc1eb46d987ae1b4e495807b10e90f5e03b806f11e908ce11988b900ee21a2119c06f00f624620c6c33707ad007e00f8232811302240c6433f867e02f2368c0430e35143e170850e8d371a6c19a8c148b7305c42dc424b80c6092a2f3c6950bcd158e16c85628a030f3c28044b5812e004c25a877e8d9f2a3430b46098c12010c2f345818b02177402185da8b0300fc2c044c5876e2ada20fc41f09891b3651482c489d30edc274450986c22a3c28484fe8d932f7c31a46c79136065c46b46c58e76109439046ab86c21aac18d4695808200fc34a46c3871a0cb455d44ab894a062c569410989560422360c9f7032a261235cc163077915d6170825c855b0fd4156449f893e11622a3c4050d7d11662a384b0855b10ec22c8575016e2ba415640b383be02cc59544718082010c2fa43f786fa0fda119c3cf0465017625f84708037006c02e4501822e1402017c3d1005d11d601b84748d6b0ea437b46af80c2018c0d1878e8d5711fc128454f86b615ac53f8bbc88af18e458c860688972b0433640a18cfa1e9c56e863280cb0284032408580820b34042440b8dce077433f42c1845208ac16043a188162c42032c1f700c90d2e2a7844a80cb115c032427784ee0e82162caa70859092e1a582c504951a96223869b85ce1262348c2e716951a3e5358190890b12a41008c2c88e307ec0e7444b889a0074225407f807e083c242807e84eb11cc1d6847084730d8c178827504e20d0411c844b087d1a362a18337075d1a261948b8e8caf10943cb462b89fa0212159c2b30e05109e3158bda810305d40404377884e0dda160c2c10039193e0ef8355041218c656f8369159118ae0bd8b0c87770f141dd8aae8c4f051c4294625927a26ca310c855022e26e2295c94913fe06644f645298a56276c2948143132118760cd89f48c2b22444bd814d1311184e608896e8c2324040cc88d68b8f04fc0a389f3033228422c2c22904560ae400e45798b8e16144be43bd8af20ef2302c13f1291047e012811f01ed180e4a089dd033227422fdc93f029a21f22fcc9cd117e05344f2457b8af604fc0a3894e8af721fc0a088868847108c2bd45f78a1229c22dac13d029223022b8c5b513090ef62b885f7029e0ef22fbc88f028a22c22e3cc350b8d179644e813f12ed171e4b881411321171661485c50f650db61b689948b8b1fec0a5880a8b8725f44a4819513d916d64e78143119d16c6509814f119d165e44f8985027e25e22cac14d0ff1163e109821b07691636269897c876b291c4af819b132904ee1da83b716aa04ea0c7ca0113be04fc4744011831e06341e080110275161661989c48b0705b44c3814b0292240a2c0c0410c81135e25d847b09c10e061c084d7058115fe25f81ce8ae315e44c089cb0286232a295c529028e053c4b844bd93fe25f40cb89ec8887029c0fe8064887b1b0c05a434989c2118c26d426b8c4e09ac1a4834f0c55102e25d84bd08962ff21f6c0ed01de059a084c109035d0f660d9862087af28a423883d907ae29c21d3c67d05c219b2186c35d00a5041e08381b0817f02fc218428f861a110a146c4b903b6082457083a70a69087610e8571102d0876146828e822b0fb43ea840b02560fb43ea840b004a08743f2837d06160c1c18687ef087a1fb43da852b0fe61fac09387cd15520c3c3f882a505221aac08a81990fc61fa40d381908a570c2c1838be8887b0fb454787d488171eac10e840b0fc908761f687d5043a16241f6843d0fa9087610e87f2887b04843f5421d87da1f543f5821d0fde0f6c1ea421d8f9a0fb43ea87eb024203ec3f6830f087a1eac19d833107de0964139821d0f6a0c1c1be805f0e8e0a841528469030510f61f681230fa9102e03c87b487db0fb40cd87cc8463096411843ed8a5610f41f687f30a560c1c205452b8fe2053c3da443d8fca05243da43ed88ce1fd2087c10f07da307c295843c8847108c617813f13b515ee21189fc8af315e40a4814d027e25d22bcc579113604f445e45798282052c446457382e210222b8c291102115961ee8220851f0a3c409456385be0b8c3a5455d860e0e0a2aac7150e3200f432b450f85b60b8c3a440458ad6141c022438798a2231a13cc279070e25f409f8970870f05240a189c484670964119432783c20c9a118c01f0461028e38480a2857b0e1c15e450b8106142a210c47b16b50abe01282ae80b7016c210428386c6)))) (q (q (q (ReplayFast.packedGroup 6 0x9e1708c5b071a0fd434485308003009c10d800101be1832013c0010436009c1cd80d90071009e000821b005e00cc1d683ab015a0364330803709d601dc013808d8946014a03bc0970e7e0d6c397840909262b5c049836b1112258403988f680970b9c04640338002086c1cd873f006600d606c80c08067086c00084e30e861cfc05680d900ee1982000c0d901be0e6c0258001047218d2000c03302f6036405f802f006e316c29885330a0e13f40578093000219fc3cd8ad901520d74029870d0f1a128c17d40018096037c01a80008097012c019817b01b2037c01a802f006e178431a820f0a6214cc27e80a90c460244064835d0aea2b0430c404b80660364017803718b614c428380af0126316c29885070a8215ac025867f0f36025c56083750ec9012e0bd811903da112c1a6403381be00d4319803501b200bc01b81a2804f009c56080330095068e33e81a30f4902fe05f803581be00d20f3c0d90d0100d627180350c721ea4017803701b21a040d1c1710231040e4fe8525118902fe10d84ea816f1ee40a187d8816b19fc3b2877b0f1a092c3cd403581be00d203fc07f0cf2317c0498324806b036401a802f006e18d433f807f82e2040a01ac0df098e036403f4033806600d4549407f8756086c275839b0466095403f8061086e068a054c2d315a100e6060873e805f036410d8039005e1cec1d680390436037c1cd873f0c1a03040548c6b1582121c361871a81531024249872f0126222441b807b12c1025618386cc811b0e4c13d8691017e104c0468aa681230e4c173827b16960a8405f8227078a024202dc48718d60fe202bc2d3062d00e606f80d90071014629984fd0a5a0ad459c876e8073014401c805b016a19fc56c870d18b614b429885330a0e15dc33f809706ea1d9404a878d15b60fbc02b85ef0ef5025633f82d3012a0c5c21b845b0815024613d8b4b054213141d980bf07be09dc209808d8676126202dc02f0f49014631a8039805e02a4000c20509d60e4c1cd83ab01b208e41ad824500b616a42d285a70b4619c4180817b05b619e4107830718d6014c2968531090e148c23c84bb016e15ac283825d06e212bc1ab84b103ce157455f866d0ca60fc41f983290122023401c823f050619dc142859100a2000202dc35b07260e6c009809715b21bec0bd83a9097e07e4599874d01261dc42ae856900a611fc26b857f089a016a122c67d00261dda11cc61f002617820f6c3f500820b8413040a9816a00bc12280d9047212fc1c9855d04fe0d74183817d03da31ac3598ac100a6121c5fb847f049e0d6c0b8820f08b2127c298832d0a0e0dd436a80a904d1093e31986190892098c62f423983da08e41ad8171041e14b4298856b0a0e09d41a683a9049e0c840498758869b10d433c809303cd0c8654f824f012617bc3c18063012a2b1421b845b0dbd09d633e8b4f0f2d08e624986330b3a18a45ef817318b60d3424f85310bfa15ac18984af07de0fd411c8618848b036412240c38c66181c2f0862301861452122c275005e0eb46358ac1090e101c122832115b219f433683a700820fd442d43218e161ad432a42458c0e09142f04275805e036406480cd86b6033456c867d086a19e4049817b16660cb422c40cd8e161954382809702f6024c59940c98c0e17843648244816b0814275802f805e139c39f802f09c6139c3a180df016903065338660816b036401784e7016a19841cd8a66816b02d4273802f0cc102d601784e700ef12742de85bb0c1a0fa404b8b130e5e030456087290a1a1c6a017c0df0192138c3d4802f0c6a0eb406c867f03c2025c56c870d15ca082419084a10a5a14c43738a9f0a0e05c40f880cd016a01dc50140c981be036406480610756138c12a823386b60e6c0b88233041e1a042988097096a141c1ba876915822d3c3ce42558c7217840b881e107222ca2098c45702621a0456c871082632c6456e865481930eac1d6802f09c60e6c09880c908ba068c0b882330d02046425a86af123601ec4354233895a08ca0d1c6390bc205c400981e10c3e082c0d1852d0c46018c1c8413187de04c40b8820f0a6215ac28384b3065a12741ba8b1b0a8e1da2098c6390bc205c454c40c9873609d421b807f02e203243408119096a00fc15386bf151e1ae409840c9841e14b4064823280ff18e42f08171071500be23780df00fe00bc236846709ce05540bf825507560f421ebc3d710510fa63308b230de10f460de85290b1203ec268827108121a5442a425581be01fc273860c81b72b1c562407f805e11bc23384e309ce036c06c80df00c205b40aa817f07a21af431b807f00be09543be43d78c4e20fa1e8c6bb0cfe18d401f810281b7138c0b6802f02fe036403080df01b61afc3408639007e046206dc49d041e14b4298856b0722036c2f0439183c22d0a12ac2a701f606f4294402f82fe00ba119c49d06b61164243831b083504661ad8097087900be23784e7005e037c08c4103812e078410585310a0e040a08cc1bd10a220a40398830821f004c25a861e8207133457240db8a9e10d453240438e320b5c38f402f88de11b4233816d09c6139c01780db01f609c408780fb04e2037c02181bd0205010e06f804307360fec06c82a7007e1b3c2c04043807e010c30b4103946601dc49040db88de11b406d8103124e) (ReplayFast.packedGroup 6 0x38c1888c3d06720e5411480d3070207dc18440098012013428985ce8013013461e835f0b7e12240268c3d06be16fc1138c310b3e0ce42ea8009002e0054007855b0abe02042d780d7003201142d581b300d20f642ec406980d22d042db4081809a30f41af85bf044e30c4604859e809b0004026808107720f0c2e080df085613c462282d481bf01342e085cb0b9e00741158b3b0b7e10e415e404d81c20f0c1dc842d0872020427883c70772123c52b80090772040450a804d13d605141f389a48103173c04085cb0baa007407085c101be0bb456185be81bf037c00e4081810217642e583850baa00741e183b9085a17440988179053e0b942df8439064504c61e183b9085a05d2040c5cb07860ee4098842d010205d602f84010b8102062e581310ba20f0c1dc842d070a175400e817505c62f0c2b0857702f20a7c17285bf163a10dc1608061010105e60ba83c3077210b462289031196087c4714131898e0074113822b026208d427285c10b7e017c5eb416b85221dc2098c01d04522e0c2ec411986de038a087c97b13060664499410182ea16e2070c01d05d2037e223858480b7075c02d81870a5a14d4293804f01be0e8a046c1d1011a3132025c445189a07e4025816a81bf0dac1b481c081b3196401e871e819b1fdc3f040cb828e273a064ca8f0bed01360ab8155058100a61b080fb0052013427f40c38ac6143c3ad82d70ee503063108a3c817f0be43d040b5903a205418787d0802719ec00987748167218c42c830f107102061718080811b0cdc04640b1860e05f2020c181008102be00084f08157159455340a997d61792042c1e1010901fe0f0807e8143198c01e87408133160c2d88986812f15c42da8596812323040a78978810b082c03fc52d064e2a7c574836b06d230da03bc60114fa17fa01cc94f140a0c3c508400b8072002c00e405b83ae0822020c44503de0fb4272844503de2f2c0c683a0806f04fc4f3402f91d228040a68a44800303840004027837614a2005c44d18c5000601b800101be00bc0138393060e2dfc1ae80d900a60c641e084a30976136426d8383056e0fdc5f9800b000a2c541328a9303fe02aa01bc05b0e7e036402d800101be00bc013803700ee019c020403781b2016c00080df005e009c1b182eb075e0b0c03b8afb0cfe1e343bd840b006d01de33f86350e1a12dc3cd405b81b2000406f802f00b62bec03b405b81b2016c06f802700fe1c843068661162e1cba03fc0df004e0e6c066823880b7000406f802f004e0bbc17b80d90082036406f805b00ef06ec2498001073601dc00080270ee2123452340778926004c21a8a4680831d9405a80410c69019e0fc8c0680b71354017405196421a3a025c10109360692021c81510360a443e4403780c60c5c27d805f03c500d624d8ae0805f038406f8027000200dc02580350c161d0437784b9005e010c38c804100a20d6406c865f18962e4c0f2822d0a22145c2a08599183a097a028c04b006a182c0008037005e1c64020802700861c7c396834f045e024c0f585510aa6103427c825f065602c2017c2f705d6036439c802f0e4d00d601a804b809618d4025803701b201fa025c03701b204c201bc0370e7e00dc01ac027073600d201bc0370096009c00086350ef61e341758c5f02e2017c3b2853300820b5c31540378736009c087803703cd012e013804b00b61ea4065805118b5016e0bd839b041e043c0f380518a6615dc169817b055210ec0bc805100ce01843388b210dad012e013800100961e9431a877b02e2017c17b820f0eca14cc27e80848097009c000839b02e2083c29984fd021e00dc3bf86390f4e017c17b80850ed100de048849d02e2083c29885070ad602cc5328487006e0364329403781b20c4c186834c805f1bbc3a082b30cbd009e06f80e1005e009c306402f804e18d40008a79004e00dc02580d9005e186422880c300022bec04c84930376291c21a82ab0491012e01b8451004e036402d804b0c45016e0bd82d3000229e402d8077019618e203bc5e3055a177a02dc61b0196177201bc02700b600dc319405b80b60d7403b8319099e31aa02dc0270c46009c02d863305ea124c16680010d922942048c0d90bc1016e0008a790c3100e60ff83a0804f009c00080390122124c204805b15f6074a02dc367148d00e602d802701b2025c01c409980ee1304186409780821cfc330874307ea1b2a01cc00114f21c6a013c03901b2009c02d409180ee12ec1864027804e19fc04b804106b22cf462d402780820d64013407780020e4c5bf835d0aba0a5c18c4039800229e406c803903a62bec0dd81f9145a19b40ee86d4807303640008a7900721da202dc00114f2036403b809900b61c5c32e802f0a1a1c92017c001005d016e1c9805b01220d7418c8c6b052e09045d6855c812301dc04c800103a62bec24983f9172d016e04c807701b2000453c83af16fe0cdc048804116fe016c249890710c6291c528807d000604b450a40918ebe19ac3ab85050992024204cc00100ee0bd434681d281231d5c25b86f280ef036403b87a501421cea03bc00114f20bd403b407f8cfe2b64386407780022dfc03b86810e861ea43b481710082046203bc039008201fc03b866080731c6c3368add0ec900de0008c15066a1a92019c09903ae1252017c44d0d35)) (q (ReplayFast.packedGroup 6 0x1f1c0cc87bc83eb0cec1988123024a09ca095c12b05e20bcc1be833b06620a945f28c0f004a09cc092812f030e07865ea84f1034904ae19d833104de04ac136417b842605ec0e88419086604ec1f083b1046d05ee0f081d109d205ec1f0803707ce001c1098193009b013430181f5027e27fa0fac04d11cd05ee0f0821304f105d60ba817b028604f43dd41e58fbe1f841c141e1830210c20e6c0f701f2001c55a418983be18c4106406781e2019a005c0ef001503ae24180ea826b06240dd40038926000c204885502031a5430440eb839a107a036c3e717ca082202ac41100aa04d201bc06d03ca319c23f847d03a603ac1028001006e073c0dd81f509d901b60f281d30b1203ac08e82050f260014547850b038a01b40c740e981ca14742ab83eb079e09641188a6907f9006602f80188193252c49d83d3129901b603681ba810f0f4c4574037819200dc0f081010196032454781e1138e03a42c480eb025204743c9802501da211c4d78a0d010e096401683cf0036039201bc229029a00da114c8c10282240a036c33700d9079610980eb81d6086c11440eb800208a427683e50a46074c00080eb03ca3132114c0c9005d089e3df8595101106c6198833e831f0c6424940c9840a15943c9800507ca319c552847b08fa13a424980c906660ce42c5821f0362164c0c741b183a2087c00080e303ee034c0e78161036206ec50088e900fa28e210fc0010436081e12984ec831f074c109818e840b1424249401d828200d400e88bb07a6208a0f4c52316cd07862c488cb118a04a408e88c903c2228a093c127022107861578a8f104a0f4c46341dd83960c7a044c0a7011106ce3b882d9058e1e02087c10f0366251c0cb89508367065430e41a1933a25940cd8a54830b25e44a2819b13d505ce14781b2818b1b044a94015802a262c0628a2681fb266c4b181951441036e4cd8a510336258a062c19b12ad02a60f2843e813700040f0801301361e7c33582c90ce9026e00080a901360b2c33440a985ba0b3c332409b800219cc009872280ff000433780130e3900460e3801080cf1b1400980a880c7276451d814711c1004e03f80010f42019c000807f00c6004c0b88205018a3174243809a818b019c000807f002605c410280bf013703f455e87a2810b124c05f8a4680ff05c40338013040a00040c280670026021457d803d0f51004e00980010dc6004c01e86e680cf08140e9404b954e0f7c2194013802606840ee8205000205c410385590a5a14d41b58a9f0a42013c562807f084e122c0e9804b0f1213c4033404b80c2026c0008445178a012c626846f0682089415f81e90ed901fe00981dd02e2081c2968a9f158a018429a804f0ab20dac03f84270916132c3c787a715222e94112874e80c7031410280578002038a009c00100261e7c0b98205043e1e8c57981dd040e1564296852f06d60dcc54f80570a8a0a5456287870eea01842268292802708140e9821f00021e8c0ee80c50f423134009834117061e1c0b8806301b6081a10fc4a115f9086627a82a4842b121c62e843484230a9c15083e104fa10b20a5c5f91422051c4664101938604040a388c28073052c01c420987b611ca100c8d91116066448341ef92a627dc0cc8a1483cf25cc44b813f12fd053e0f781e681c3007c279853a813f220c43d882104622212034c19501c2053c0344081813e0202032c0df1271002600480648083002402041ed80120dda0f5c0090885079e00483a083cb0024587414580120f2a048c54b04ce0514048405d80ba286a0f1c2490dcd07861bf87150e460b2c39841db89de0db20ecc4f114f506ce3ee880d032e20020c3c21b036505ee0c387b2809b180c026817a817f000405f41b3898a2acc0d983b483af1f843e581490ffd06ce10b8bd507c210b420a84170365070648388ef061e222a0d9c1a5184e0e0a0d2c1150ffa04fc3e441a3934a050c483409594520254216841901990636559831c830f04fc3ed404d833201320bdc605110105e6233899482eb1edc3eb81490fcd059e498813f10f1052e0a585f9003a0c3c2fd414b8282051c1c3413192b628640cc8a42820327cc46b813f13a503c621883030426085c10d88e9029a2802076c57b1285038630a89f30292235a06fcbf5189d017602e814f1422052402e40d792ee267c0a3889c815319f42128670813f05240a78a11032e27ca040c05d0d8e065c034c14b11850176480814b1199013660989ec806b269c0a688a0803b271c45b4019935e28141188a0c802f02a45f78982801f003c2dd83c9003216cc00b859d003a169403480ef01e207540f0857f0bad007601a8017802e00742e48b630ba5007600e804d0b49007600c85b3002e0f2407680f1003a193c2d681f3014e0d1c0d84019802e01742ce8ad90032169202ec0ad0102169402e83c900d102061e481d900d3094400b8aed0b9100d606a859c80330d5402d85ad0032029c0fe85d7152e12e40ed803480bb075c0ed805d01aa168202ec01901aa166a026c017007a174a022c09f0361007607780f100ba175a00cc4a901da03c410080a70361005e00085cc802b15241a1400f801e084410c80ef01da00541dd8166802b003c10a821901de03ac2bc400f842e03bc075809680130024026801d187e144c071806b009a00740048c3f0a26) (ReplayFast.packedGroup 6 0xa40c08033005a000423780510cbe1ccc44f805f00621c7a028c045005a00cc000818100b6014401e849d0356196a02dc1810066000439a40538002266c4ca80e30172227c03d883a808b05fc0c08033005a00a4022803f800213b401f8994808b06040bf81bd18ba05fc0c081bd037201140e98c3107c607c43558bad039d01160a8815302fe06040de836103a6014c0e3847b008900a60c0817f0052016c26883610379016e014805b02fe0604019802d0002303c2c48063081213b4483814714ad023e100814714ae28940cc896680c70004031407793aa25140cc89ea80c7102427689ea80b705fc07c83b70b12044407d8125005a00cc000818102a605441588045066e0d0426882730aaa10242768a55153a218a022c1b9008a06f2014c17f181e16240888125006600040c0801b02a2038c014869f08120302016c033030205fc02a802d00c60cdc1a2834100b6049407d811104e602f4080882880b7060402d80f5005a05fc02a889280b70604019817f0d3d00b60c0817f006600b401fc0f50d3d00b6016818102fe0154222803303a607e421f8a7b066e0d141a0846708da00fc21f84a3066e016c0aa890c80b7014c249840901ad00b6222818102fe015401981d303f210fc53d8337068a0d04237846708da1a7c07a802d007f03ec088850304e602f4001402d80e6266422081c7005900ce0c0817f006603d401f81d300b6111402a81f914f6224c2378467131e14a40aa80731219016e02d803f006603d4000818100ee265444f80e3017220ec03d806f133624542348155012101de0c0806b800213b2031c445030210fc0e9405b806600fc07a804f00b614a44498155121a01cc4c7846f1329016e01f803301ea05e2027c0d5030205fc0de403f82fe044407d8125007e00cc009850300b605dc29a804f0912298c112866702d21dc202dc18102fe016c030c0d50379016e0bf80f9076e303c2c48111024a00cc00081810036054c0a882b1018206a4312805b0a0613b40f18a2d033e287202dc03302fe16240928111181e006c0a880c101ee00140ee815301f2004c0308349086a0cdc049403f8026000433d818102fe01ac05681bd02fe0604019806300d600fc03080f500b607dc03b808f03be2634088884e80ef07dc0008b51095605645508076811f0004371406b81aa0004316406380c20004031806a80c306040bf805500c101ae06a862e80c706040bf80ad00c606f4035818116a205640fe80a700022a840d784a500ef13b4029808480d706045a8815902fe0154242406180c2074a031c0ad030205fc0db80010302074c3d1806183ee06042228af300c60e7c233846d02aa006a019c001006605fc35b405b8302074a019c05b01aa05fc019805b00d601840b6835118be2bac2448a63011e01dc18a408f85a21aa43518ac10d59016e0198061002605fc0b683510c86016c2ed8355041e14cc29a84fd009e06b418a864105a20e24322405b80260282019c01302fe00cc02d808f0bb60286144822514c6122432186470afa1902047c17f0066016c009816d06aa083c29a804f044a0c5432182d1174a191202dc0d516a2317c29a804f044a298c244805b0c9e028202dc5ed0bd22b042f54033802600cc02d407786aa0d4c2f8405b82fe192a019c03302fe060406983450d7e111457984e0806705fc009816d02ba01dc070805b040607f434980b5011e1a2c01982d10d4e2c9c358405b802605fc32681f903fe18f402d863a81c305fc1aa83530c9202d610180d50be901de0ae817f002605b4263808f05860b7c16882d90c9603540fb80b506aa0e741468076816b07541058535009e298c0c481fd01431a1c3428ac10d05023e0ea816d011e082c296853515d2013c1d2831506d20e3a047c1d502fe004c32680d5057617d2044c9a313d2050c482406395e6137202ac44515e613dc0dc405181421cda016c973028e225a00fc0d300a2022200dc52900c6108c00d812307ad006e00d801f084614a40168055028e26a40ac806f122d015645388b50236162407c80f711ce22041db80070332008c0ac88d10a76056c43681930a3e23940df8054805b006c1e9801f8a52007c0a38a8f13ad007e2948a8f11b9006e211852913b6238c0738123151e0f5c5178259079e02d452185890236256c4db802d01ca146c00d853d011e007a05aca8f145e0f3c24380b501f203dc4ad8131076e001c0118193039a14ec0df819d0a32147c08289b702b2056c4918055148102d612c810d023626dc1f5807107fe123407040718ade14f402f807081270edc029404382d6010c111880e8087000405a8093060e0df40958247054a1dc402182ff025d010e183837d054a1dc4097846f008504be10e87c10f8a0a2c3e140b582d602d4057880e816b000404983070256091c1be833b08be119c23482b9054204ba049c3070256091c04985650362024c10b8565060e04ac12380af016906c623380b4812705ac404812306fa0c1c0958247054a05ac0d883070256091c09288050f7e1eb43e7880705220964049860e82d704846078589060e04ac123837d054a0c1c19e821f102a02d43e4816b103504ae547812a825f06cc40c412b83ea04ac0128be5024e089a095c331067609cc1ed826f03ea04ac1f38aa3025e101411380f1085e02bc0d242058f5e))) (q (q (ReplayFast.packedGroup 6 0x23bc1f383db11fe23a4093811d010e20ba00bc14d148a049c03c8860802303dc006c0830401002e000800d002e002400f800d002e0024010800b0436084c269806900c9002e00c8009002e0034000847f005603c410d83bd038e004427a813b00160a8c24b80eb01623002010c009002e0034010802b0426008a015c1d3038e0ef2011c009002e003408140218012005c00680010b86084c00fc4f1013100660048017001a006400f81d3077a071c087401f8032002400b800d0426007c25e40198012005c0068019003f0ef400481c70b1e074a00cc05d010218540cc8c4f029a24da004c017001a00240788213151e0064211401d91ce0664468401983a20862004ca8f001a00dc00b800103a60c7400c81c5038e072c00e820500420e5c0ec83830396071c5478037001e04dc00f834b02c6113420e8287054e0f6c5478009013e008c0cc88d480132a3c0078001024e044401282fd0012011c0714023813e18440cc88d3114a0f4c4134021800213bc100401f951e233448088ed11ce049c416803f11fa0f4c456816100ea21da00ec00d002e00dc547831d003200740a6801f140e0a444ff8127109200844d88231007e283a010c14d02c201bc48f401f801a074c00b8037151e0c7400c801d029a0714000801f023e058c01081d9023a13bc500401f803e003400b8aa302520004278802e803f074c0068017006e2a3c18e8019039600740a68137038e003c000801f024e044401282270012019c153817d01c6011c17e400981160022010c1d3038e0714547803700022a8c00f816303b213bc0f7401f803e06640648832803f27bc4d6884307a627c200ec1d3001a005c01b8a8f063a00640e38131024e00740b7801d02620434094811d0042007c42f8a53137e03a4525402180f220d200fc199143e288c4da80e910990076508894f033227ca00cca8f006e03cc00e801f004203b401185c713fa049c0158847007e0062010ca8f138e00dc00e814b0072051c010893f0a76066428c89c30846049c015883d006a011455181cd139206740824045824e20f454789c7021a04a407489c8803f00dc00e814b151e00e4465887f118e195c0cc88c30846049c0158825114608c401f88c8803b2a3c01b801f003a15ec0a0861111d6108c093882b005622ac08980e911f600fe0948aa28057069c08e81cc803b00dc00f8a8f117a17e443e81991166108c093802b154607340d3801c805704a408e801c803f04fc0a68094802f0034000801f002e2f54556802b03c22a9a015c39709de309a00fc213030d005e218800d03a6007c015803f002e014c1e682c507be0c1402281c90b16012402d80af1309016e0cd854c809301240a4813d033621f2024c00d03ce01f443c889511320c3c22a8796808b005c0878613032e06640b3403f83a6003400f80af005b071c00a402b83a600041cb817509de071c401401f8862018c1ee8b67058a10640ba400d842e007c015802d001a009e0558b66801b085c00f802b005a074c01f8af3001a0e0c19e80a10a85003610b80af042e007c015802d03a60df41e6843104f60a6414d8027007e131457d8217076a005406d819101360034003804904e100fe26284310766074c00084ef002a071c0e48185034600fc1be829b082e0a6413d83cd031a113c06d81a10112114c1fc403f870607940cd87d0805b0ccc1bc837b184607943e9805b0336207a015c027003e10c410b81d300022ab41f08c0f024a2a3c021812109860844162817d05fa011c0494027803e0e640138aad00862a9a013c01f042e014405081e903a6000406a8431001e0ed400a812d0376071c09a811903d6061401582430476068c14e80bf018e036a00fc027014200b410b81d3003e28aa016c0ad00fe085c0e98001013a071c0e5804510060054031838302fa00b405d818f09260a5c560809b01f900b610b8056804f009c00f821703a6000406a81f703b202740e3803f03760112013c01f042e074c000812502462a3c05681f700a2076409084ef004e00b45fc828101860bfc51c4027842e014409081250035007e0ae815702be009c0548c67014202b400f808f00ed02b65478123024a085c000807f00a2038c1408121021502a60ab80a1012102762778090804f055c1db8027024a0f5400d4027842e074c0ae81570982073c0c5809d01aa009a04ec157042e074c0ae84c1039e12041e0830b077e000403f817d189a113a03fc217013a01fc06c80130ce102762188067042e000402f809c8143085c057409d89e2240a011c9e5004625d204ac9e50047250c54789e10332276c4e981271082025455181cd13c606740d38023135614ec1f581170a32308204ac10d0252047409089e301d226aa049c39301c5018e1be82210aca095a030c1dd02ca162c23b405b87ba131404a849680a7045405b813d027e1ec2028c0030305013e0d189ea808b00040ed403f814e00b201ec03d0cc100ce0778139015100c612d8500805b054c0aa80d28053071c0e940038052013c0018181006600b40bf803e800700a40c0812502fe303c019800302aa018400d4003981e044407d812516a200c40a9813301a602745fc81b70a06000a018c01b16a206e2014c02d006600040c0817f008a00a407a86990d3a1a845a48696805300a40188181005a000427680528063) (ReplayFast.packedGroup 5 0x11f4401801f803e024200ec1d101aa00740078005002227ac431800b0026241c2288a8f027e051c5268a1514ae0494028845f08d2295408d8a5914a200c44e04021801e004441d88390336218a00cc0050022025a009c0050022013a007c011001e001404b80030022003c0028091012e0334009812d004e0ed2009c21700a1003e091802517ca0022006c01111d1001e0038009800a00440068a130196233a003c399000a004404b8a8f006e2f9418e8025000e1cbc29f80b300f20702003c011000a025c5f28025000e00dc54781a502e2233c0f7884b0a7e017c26f807b17f6162c3b84005802e002401b80050022003c0098019004210641ee81d3157215940e281cb1556162c24883bf08f603141b680fd0292008c249818f158230c419c80dd020e06ea011c009006e00140e981cb0aca106455c8aab0022162c5b68b6700c201cc48a4021801200dc01040198026002401b802a80270014014400f8022002401b81d68013001400481d2800b084c009817b001e00440c38429029e006400981d10b2600145f2841901d614e411b40198026061c0e88593000a2f9420c801106ca00642b281d70045006600981d10b2600145f2801102e6075c3284013802607442498523060e006401180410015006601b82130b89004e109801300320172004c02f005a2a3c0e3801100120c7400181ef001a2f94012857300f2218a017c1c700220802016c011005900ae00888d9113e065444540238a721942010c0110131005e001800a802700dc00b80ff0845004610d80110026015a008c1d3015e00043a28011002606ea008c001002213b200fcaab0095006e0078aa7181e0f8400f40118022074c000808c8023074c0fd84bf015e124c0088021073e117400d402183a602bc249800f0022033c0108af7066e0cf41a084a3094e2a0c02c801b03da02945ff401b8036071c0018016804311740b2801a802703540008023002619ec011801d002619fc01086530076300c2c34021800213b400984f10056008433c402b802619fc5d0865314c6159c29b81770c9606d405140238e7e000439a80d5007900762438c5d0039008612884bb0f09007e08481448023008400f803f024a00dc008804d0a560534098846517a9007e10d801f08ca02ba00fc023077a086c00f40238046086c00081d309da13c4230803308060152011c21b0042000411b8421040d006600c858c8043086c000806b03a6071c0e1879509e211ac230846517562fc4003806d0779007e0008794803b085400984088033066c06f4017826200440a6852a80230074440400d82da160c00b8229120600dc5478011001a)) (q (ReplayFast.packedGroup 3 0x51c4b3807b07c2258c23482c48003000c2498007000600740e8800f00220004028810d00122a3c0928121023609ac523885711d228c40428a3f1376102411e83cf00e20fac12683fc80130744004801d002206ec1da4009800e00541cc800903a2004418981f3014e002c02884690032008400980db00f6066c44f40198086048400d4007802a07440034015803a074402b4009802e0022001c00500220c1c001831b063a0ccc54780150392007a001c01d03a2003c00280110002000c2818c67006e0cbc090847d01c6073c068885711d201bc49240038016000c00c401d800a004400e8493060e30c412885090d56) (q (ReplayFast.packedGroup 1 0xc09f8a00800b0004109800c8007001400889de8003074c0088001000a251400189390286222a001c0070002003c0028011128a20e444587d30086) (ReplayFast.packedGroup 0 0x2084c00b80050022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17312 : (runProg 6 (evenMask 217) (s17312,get4 s17312 0) p17312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h62 h64 h78 h80 h87 h90 h94 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u77 := (R u94 (R u80 (R u78 Z700 78) 80) 94)
  have u74 := (R u94 (R u80 (R u78 Z709 78) 80) 94)
  have u70 := (R u94 (R u80 (R u78 Z711 78) 80) 94)
  have u110 := (R u94 (R u80 (R u78 Z713 78) 80) 94)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s17312 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6494 u28 28),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1617,(R (R Z7651 u28 28) u64 64),Z1617,Z1617⟩,Z2661,Z5005⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R (R Z6907 u28 28) u70 70) u74 74),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,(R u109 Z1930 109),(R u113 Z2934 113),(R (R Z5312 u62 62) u126 126)⟩,⟨⟨Z936,(R Z7032 u70 70),Z936,Z936⟩,(R u45 (R u43 Z2103 43) 45),Z3399,Z5737⟩,⟨⟨(R u87 Z1236 87),Z7430,(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R u109 Z2325 109),Z3861,Z5838⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6714 u70 70) u74 74),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u80 Z1670 80),(R Z7722 u64 64),(R u80 Z1670 80),(R u80 Z1670 80)⟩,(R u113 Z2726 113),Z5038⟩,⟨⟨(R u107 Z551 107),(R Z6946 u70 70),(R u107 Z551 107),(R u107 Z551 107)⟩,(R (R Z1991 u70 70) u110 110),(R u43 Z3018 43),Z5381⟩,⟨⟨Z1026,(R Z7132 u28 28),Z1026,Z1026⟩,(R u43 Z2213 43),Z3572,(R (R Z5766 u62 62) u126 126)⟩,⟨⟨(R Z1383 u28 28),(R Z7485 u64 64),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R Z2457 u16 16),Z4118,(R (R (R Z5866 u62 62) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z6814,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1774,(R Z7763 u28 28),Z1774,Z1774⟩,Z2819,Z5199⟩,⟨⟨(R u45 Z633 45),(R (R Z6970 u64 64) u70 70),(R u45 Z633 45),(R u45 Z633 45)⟩,Z2048,(R u109 Z3150 109),Z5657⟩,⟨⟨(R u22 Z1099 22),(R (R Z7217 u28 28) u74 74),(R u22 Z1099 22),(R u22 Z1099 22)⟩,(R u107 Z2238 107),Z3654,(R Z5787 u124 124)⟩,⟨⟨(R Z1489 u30 30),(R Z7566 u64 64),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2515 113),(R (R Z4644 u62 62) u126 126),(R Z6074 u70 70)⟩⟩,⟨⟨⟨Z300,(R Z6880 u64 64),Z300,Z300⟩,Z1862,Z2871,(R (R Z5275 u62 62) u126 126)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z6996 u28 28) u70 70),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,(R u8 Z2068 8),Z3263,Z5697⟩,⟨⟨(R u87 Z1186 87),(R Z7281 u74 74),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u107 Z2272 107),Z3761,(R (R Z5812 u62 62) u126 126)⟩,⟨⟨Z1582,Z7614,Z1582,Z1582⟩,(R u113 Z2555 113),(R (R Z4935 u62 62) u126 126),(R Z6348 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6554 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z7672 u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,(R Z2678 u124 124),Z5012⟩,⟨⟨(R u65 Z446 65),(R (R Z6915 u70 70) u74 74),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1953,Z2949,(R (R Z5361 u62 62) u126 126)⟩,⟨⟨Z971,Z7068,Z971,Z971⟩,(R u109 (R u107 Z2139 107) 109),Z3436,(R (R Z5745 u62 62) u126 126)⟩,⟨⟨Z1292,Z7440,Z1292,Z1292⟩,(R u45 Z2334 45),Z3866,(R Z5847 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6721 u28 28) u70 70),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7742 u28 28),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2772,(R (R Z5045 u62 62) u126 126)⟩,⟨⟨(R u107 Z558 107),(R Z6953 u70 70),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1996,(R u107 Z3044 107),Z5390⟩,⟨⟨Z1030,Z7159,Z1030,Z1030⟩,(R u43 Z2222 43),Z3609,(R (R Z5772 u62 62) u126 126)⟩,⟨⟨Z1407,(R Z7491 u28 28),Z1407,Z1407⟩,(R u80 Z2479 80),(R (R Z4248 u62 62) u126 126),(R (R (R Z5872 u62 62) u124 124) u126 126)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z6827,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1784,(R Z7807 u64 64),Z1784,Z1784⟩,(R u87 Z2828 87),(R Z5205 u124 124)⟩,⟨⟨(R Z747 u16 16),(R Z6977 u70 70),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2054,(R Z3232 u64 64),(R (R Z5661 u62 62) u126 126)⟩,⟨⟨(R u22 Z1107 22),(R (R Z7228 u28 28) u74 74),(R u22 Z1107 22),(R u22 Z1107 22)⟩,(R u43 Z2243 43),Z3680,Z5791⟩,⟨⟨(R u94 Z1499 94),Z7573,(R u94 Z1499 94),(R u94 Z1499 94)⟩,(R u113 Z2519 113),(R (R Z4686 u62 62) u126 126),(R (R Z6098 u64 64) u70 70)⟩⟩,⟨⟨⟨(R u87 Z343 87),(R Z6888 u70 70),(R u87 Z343 87),(R u87 Z343 87)⟩,Z1875,Z2882,Z5280⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z7000 u28 28) u64 64) u70 70),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2078,(R (R Z3311 u124 124) u126 126),(R Z5706 u124 124)⟩,⟨⟨(R u87 Z1198 87),(R (R Z7292 u64 64) u74 74),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u45 Z2300 45),Z3769,(R (R Z5816 u62 62) u126 126)⟩,⟨⟨(R Z1594 u23 23),(R Z7631 u64 64),(R Z1594 u23 23),(R Z1594 u23 23)⟩,(R u49 Z2576 49),Z4943,Z6406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6630,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 Z1655 94),Z7683,(R u94 Z1655 94),(R u94 Z1655 94)⟩,(R u49 Z2694 49),Z5022⟩,⟨⟨(R u26 Z473 26),(R Z6935 u70 70),(R u26 Z473 26),(R u26 Z473 26)⟩,Z1962,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z5371 u62 62) u126 126)⟩,⟨⟨Z993,Z7077,Z993,Z993⟩,Z2176,Z3463,(R (R Z5752 u62 62) u126 126)⟩,⟨⟨(R Z1304 u90 90),(R Z7449 u28 28),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u45 (R u43 Z2395 43) 45),Z3881,Z5853⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6738 u28 28),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1754,(R (R Z7753 u28 28) u64 64),Z1754,Z1754⟩,(R (R Z2784 u86 86) u126 126),(R Z5051 u124 124)⟩,⟨⟨(R Z587 u16 16),(R Z6959 u70 70),(R Z587 u16 16),(R Z587 u16 16)⟩,Z2020,(R (R Z3075 u28 28) u64 64),Z5402⟩,⟨⟨Z1038,(R Z7189 u74 74),Z1038,Z1038⟩,(R u107 Z2226 107),Z3616,Z5779⟩,⟨⟨Z1412,Z7510,Z1412,Z1412⟩,(R u49 Z2505 49),(R (R Z4545 u62 62) u126 126),(R Z6042 u70 70)⟩⟩,⟨⟨⟨Z194,(R Z6842 u28 28),Z194,Z194⟩,⟨(R u107 Z1815 107),(R Z7842 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2840,Z5252⟩,⟨⟨(R u80 Z758 80),(R (R Z6982 u28 28) u70 70),(R u80 Z758 80),(R u80 Z758 80)⟩,(R u8 Z2058 8),Z3237,Z5676⟩,⟨⟨(R u87 Z1175 87),(R Z7236 u74 74),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u43 Z2247 43),Z3712,Z5798⟩,⟨⟨(R u94 (R u78 Z1548 78) 94),(R Z7578 u28 28),(R u94 (R u78 Z1548 78) 94),(R u94 (R u78 Z1548 78) 94)⟩,(R u49 Z2526 49),(R (R Z4716 u62 62) u126 126),(R (R Z6230 u64 64) u74 74)⟩⟩,⟨⟨⟨(R u8 Z356 8),(R Z6896 u70 70),(R u8 Z356 8),(R u8 Z356 8)⟩,Z1886,Z2888,(R (R Z5290 u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7022 u70 70),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2086,(R (R Z3316 u124 124) u126 126),(R (R Z5715 u62 62) u126 126)⟩,⟨⟨(R u22 (R u8 Z1215 8) 22),(R Z7413 u28 28),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,(R u45 Z2309 45),Z3800,(R (R Z5826 u62 62) u126 126)⟩,⟨⟨(R u87 Z1609 87),Z7638,(R u87 Z1609 87),(R u87 Z1609 87)⟩,Z2633,(R Z4949 u124 124),Z6434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6670 u64 64),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u94 Z1666 94),(R Z7693 u28 28),(R u94 Z1666 94),(R u94 Z1666 94)⟩,(R u113 Z2714 113),(R (R Z5027 u62 62) u126 126)⟩,⟨⟨(R u43 Z522 43),(R Z6941 u70 70),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1972,(R (R (R Z2998 u90 90) u124 124) u126 126),Z5377⟩,⟨⟨Z1005,Z7101,Z1005,Z1005⟩,(R (R Z2203 u74 74) u110 110),Z3498,(R Z5758 u124 124)⟩,⟨⟨(R u26 Z1317 26),Z7475,(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u109 (R u107 Z2421 107) 109),Z3886,Z5859⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z6763 u64 64) u74 74),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1769,(R (R Z7758 u28 28) u64 64),Z1769,Z1769⟩,Z2790,(R (R Z5056 u62 62) u126 126)⟩,⟨⟨(R u80 Z608 80),(R Z6965 u70 70),(R u80 Z608 80),(R u80 Z608 80)⟩,Z2043,(R u45 Z3121 45),(R (R Z5413 u62 62) u126 126)⟩,⟨⟨(R u87 Z1083 87),(R (R Z7201 u64 64) u74 74),(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u107 Z2230 107),Z3620,(R Z5783 u124 124)⟩,⟨⟨(R (R Z1461 u90 90) u124 124),(R Z7529 u28 28),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,(R u113 Z2509 113),Z4576,(R Z6054 u70 70)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6868 u64 64),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1853,(R Z7852 u64 64),Z1853,Z1853⟩,(R Z2865 u64 64),Z5269⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z6991 u64 64) u70 70),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,(R u8 Z2064 8),Z3258,Z5689⟩,⟨⟨(R u87 Z1180 87),(R (R Z7251 u28 28) u74 74),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u43 Z2251 43),Z3756,(R (R Z5805 u62 62) u126 126)⟩,⟨⟨Z1575,(R Z7592 u28 28),Z1575,Z1575⟩,(R u113 Z2551 113),(R (R Z4732 u62 62) u126 126),Z6302⟩⟩,⟨⟨⟨(R u8 Z365 8),(R (R Z6902 u70 70) u74 74),(R u8 Z365 8),(R u8 Z365 8)⟩,(R u45 Z1892 45),Z2893,(R (R Z5301 u62 62) u126 126)⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R Z7026 u64 64) u70 70),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,(R Z2098 u72 72),Z3339,Z5728⟩,⟨⟨(R u8 Z1220 8),(R Z7422 u64 64),(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u109 Z2319 109),Z3830,Z5834⟩,⟨⟨(R u87 Z1613 87),(R Z7644 u28 28),(R u87 Z1613 87),(R u87 Z1613 87)⟩,Z2647,Z4998,(R Z6454 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6532 u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1618 87),Z7661,(R u87 Z1618 87),(R u87 Z1618 87)⟩,Z2667,Z5008⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z6910 u70 70) u74 74),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,(R u109 Z1931 109),(R u113 Z2937 113),Z5354⟩,⟨⟨(R Z959 u23 23),(R (R Z7033 u64 64) u70 70),(R Z959 u23 23),(R Z959 u23 23)⟩,(R u45 (R u43 Z2113 43) 45),Z3432,Z5738⟩,⟨⟨(R (R Z1253 u72 72) u86 86),Z7432,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,(R (R u109 (R Z2328 u77 77) 109) u110 110),Z3862,(R (R Z5841 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6718 u70 70),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u80 Z1671 80),Z7723,(R u80 Z1671 80),(R u80 Z1671 80)⟩,Z2734,(R (R Z5040 u62 62) u126 126)⟩,⟨⟨(R u107 Z554 107),(R Z6947 u70 70),(R u107 Z554 107),(R u107 Z554 107)⟩,(R (R Z1993 u70 70) u110 110),(R u107 Z3037 107),Z5383⟩,⟨⟨Z1027,(R Z7133 u28 28),Z1027,Z1027⟩,(R u43 Z2214 43),Z3575,Z5769⟩,⟨⟨(R Z1384 u28 28),(R Z7487 u64 64),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R (R Z2458 u16 16) u64 64),(R (R Z4245 u62 62) u126 126),(R (R Z5868 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z6818,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1775,(R Z7764 u28 28),Z1775,Z1775⟩,Z2821,Z5200⟩,⟨⟨(R u45 Z634 45),(R Z6971 u70 70),(R u45 Z634 45),(R u45 Z634 45)⟩,Z2049,(R u109 Z3151 109),Z5658⟩,⟨⟨(R u22 Z1101 22),(R Z7223 u74 74),(R u22 Z1101 22),(R u22 Z1101 22)⟩,(R u107 Z2239 107),Z3656,(R (R Z5788 u62 62) u126 126)⟩,⟨⟨(R u94 Z1493 94),Z7567,(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R u113 Z2516 113),(R Z4662 u124 124),(R Z6078 u70 70)⟩⟩,⟨⟨⟨(R u8 Z309 8),(R Z6883 u64 64),(R u8 Z309 8),(R u8 Z309 8)⟩,Z1863,Z2875,Z5276⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R Z6997 u28 28) u70 70),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,(R u8 Z2069 8),Z3298,(R (R Z5700 u62 62) u126 126)⟩,⟨⟨(R u87 Z1187 87),(R (R Z7282 u64 64) u74 74),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u107 Z2273 107),Z3762,Z5813⟩,⟨⟨Z1584,Z7623,Z1584,Z1584⟩,(R u113 Z2556 113),Z4936,Z6350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6556 u28 28),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z7677 u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R Z2679 u124 124),(R Z5018 u124 124)⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R (R (R Z6916 u64 64) u70 70) u74 74),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,Z1955,Z2960,Z5362⟩,⟨⟨(R u87 Z979 87),Z7069,(R u87 Z979 87),(R u87 Z979 87)⟩,(R u109 (R u107 Z2140 107) 109),Z3437,(R (R Z5748 u62 62) u126 126)⟩,⟨⟨Z1293,(R Z7443 u64 64),Z1293,Z1293⟩,(R u45 (R u43 Z2383 43) 45),Z3868,(R (R Z5848 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),(R Z6727 u70 70),(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7746 u28 28),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2781 u126 126),(R Z5048 u124 124)⟩,⟨⟨Z559,(R Z6955 u70 70),Z559,Z559⟩,Z2006,(R u107 Z3045 107),Z5391⟩,⟨⟨Z1031,Z7160,Z1031,Z1031⟩,(R u43 Z2223 43),Z3613,Z5775⟩,⟨⟨Z1408,Z7497,Z1408,Z1408⟩,(R u80 Z2480 80),(R (R Z4308 u62 62) u126 126),Z5978⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z6828 u64 64),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u43 Z1789 43),Z7828,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u87 Z2831 87),(R (R Z5206 u62 62) u126 126)⟩,⟨⟨(R Z748 u16 16),(R Z6978 u70 70),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2055,(R Z3234 u64 64),Z5663⟩,⟨⟨(R u22 Z1108 22),(R Z7231 u74 74),(R u22 Z1108 22),(R u22 Z1108 22)⟩,(R u43 Z2244 43),Z3683,Z5792⟩,⟨⟨(R u94 Z1501 94),Z7574,(R u94 Z1501 94),(R u94 Z1501 94)⟩,(R u113 Z2521 113),(R (R Z4688 u62 62) u126 126),(R (R Z6100 u64 64) u70 70)⟩⟩,⟨⟨⟨(R u87 Z346 87),(R Z6889 u70 70),(R u87 Z346 87),(R u87 Z346 87)⟩,Z1880,Z2883,Z5281⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7018 u70 70),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2080,(R (R Z3312 u124 124) u126 126),(R (R Z5707 u62 62) u126 126)⟩,⟨⟨(R u87 Z1199 87),Z7405,(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u45 Z2301 45),Z3773,Z5819⟩,⟨⟨Z1602,(R Z7632 u64 64),Z1602,Z1602⟩,(R u49 Z2579 49),Z4944,(R Z6410 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6638,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u94 (R u80 Z1663 80) 94),(R Z7684 u64 64),(R u94 (R u80 Z1663 80) 94),(R u94 (R u80 Z1663 80) 94)⟩,(R u113 Z2708 113),Z5024⟩,⟨⟨(R u26 Z475 26),(R (R Z6936 u28 28) u70 70),(R u26 Z475 26),(R u26 Z475 26)⟩,Z1965,(R (R (R Z2995 u90 90) u124 124) u126 126),Z5372⟩,⟨⟨Z995,Z7078,Z995,Z995⟩,Z2177,Z3464,Z5754⟩,⟨⟨(R Z1305 u90 90),(R Z7451 u28 28),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u109 (R u107 Z2409 107) 109),Z3883,(R Z5854 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6752 u74 74),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1755,(R Z7754 u28 28),Z1755,Z1755⟩,(R (R Z2785 u86 86) u126 126),(R (R Z5052 u62 62) u126 126)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z6960 u70 70),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,Z2021,(R (R Z3077 u28 28) u64 64),Z5403⟩,⟨⟨Z1040,(R Z7190 u74 74),Z1040,Z1040⟩,(R u107 Z2227 107),Z3617,(R Z5780 u124 124)⟩,⟨⟨Z1444,(R Z7512 u28 28),Z1444,Z1444⟩,(R u113 Z2506 113),(R (R Z4546 u62 62) u126 126),(R Z6044 u70 70)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6844 u28 28),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u107 Z1827 107),Z7844,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2846,(R (R Z5256 u62 62) u126 126)⟩,⟨⟨(R Z776 u77 77),(R Z6985 u70 70),(R Z776 u77 77),(R Z776 u77 77)⟩,(R u8 Z2059 8),Z3238,(R Z5677 u124 124)⟩,⟨⟨(R u87 Z1176 87),(R (R Z7237 u64 64) u74 74),(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u43 Z2248 43),Z3715,(R Z5799 u124 124)⟩,⟨⟨(R (R u94 (R (R Z1567 u86 86) u90 90) 94) u126 126),Z7584,(R (R u94 (R (R Z1567 u86 86) u90 90) 94) u126 126),(R (R u94 (R (R Z1567 u86 86) u90 90) 94) u126 126)⟩,(R u49 Z2528 49),(R (R (R Z4722 u62 62) u124 124) u126 126),(R (R Z6232 u64 64) u74 74)⟩⟩,⟨⟨⟨(R u8 Z357 8),(R Z6897 u70 70),(R u8 Z357 8),(R u8 Z357 8)⟩,Z1887,Z2889,Z5293⟩,⟨⟨Z883,(R Z7023 u70 70),Z883,Z883⟩,Z2087,Z3319,Z5721⟩,⟨⟨(R u22 Z1216 22),Z7417,(R u22 Z1216 22),(R u22 Z1216 22)⟩,(R u45 Z2310 45),Z3825,Z5828⟩,⟨⟨Z1610,Z7639,Z1610,Z1610⟩,Z2639,(R (R Z4950 u62 62) u126 126),Z6442⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6698 u64 64),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 (R u80 Z1667 80) 94),(R Z7695 u28 28),(R u94 (R u80 Z1667 80) 94),(R u94 (R u80 Z1667 80) 94)⟩,(R u113 Z2718 113),Z5028⟩,⟨⟨(R u43 Z531 43),(R Z6942 u70 70),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1975,Z2999,Z5378⟩,⟨⟨Z1016,Z7112,Z1016,Z1016⟩,(R (R Z2204 u74 74) u110 110),Z3500,(R (R Z5759 u62 62) u126 126)⟩,⟨⟨(R u26 Z1327 26),(R Z7478 u64 64),(R u26 Z1327 26),(R u26 Z1327 26)⟩,Z2435,Z4074,(R (R (R Z5860 u62 62) u124 124) u126 126)⟩⟩,⟨⟨⟨Z150,(R Z6792 u64 64),Z150,Z150⟩,⟨Z1770,(R Z7759 u28 28),Z1770,Z1770⟩,Z2795,Z5196⟩,⟨⟨(R u80 Z610 80),(R Z6966 u70 70),(R u80 Z610 80),(R u80 Z610 80)⟩,Z2044,(R u109 Z3143 109),(R (R (R Z5415 u62 62) u124 124) u126 126)⟩,⟨⟨(R Z1093 u86 86),(R Z7203 u74 74),(R Z1093 u86 86),(R Z1093 u86 86)⟩,(R u107 Z2232 107),Z3632,(R (R Z5784 u62 62) u126 126)⟩,⟨⟨(R (R Z1462 u90 90) u124 124),(R (R Z7530 u28 28) u64 64),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,(R u113 Z2510 113),(R (R Z4582 u62 62) u126 126),(R Z6056 u70 70)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6869,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1856,(R Z2866 u64 64),Z5271⟩,⟨⟨(R u80 Z810 80),(R (R Z6993 u28 28) u70 70),(R u80 Z810 80),(R u80 Z810 80)⟩,(R u8 Z2065 8),Z3260,(R Z5690 u124 124)⟩,⟨⟨(R u87 Z1181 87),(R (R Z7253 u28 28) u74 74),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u43 Z2252 43),Z3758,Z5807⟩,⟨⟨Z1576,(R Z7593 u28 28),Z1576,Z1576⟩,(R u113 Z2552 113),Z4921,Z6304⟩⟩,⟨⟨⟨(R u8 Z366 8),(R (R Z6903 u70 70) u74 74),(R u8 Z366 8),(R u8 Z366 8)⟩,(R u109 Z1918 109),(R u113 Z2921 113),(R (R Z5305 u62 62) u126 126)⟩,⟨⟨(R Z932 u86 86),(R Z7027 u70 70),(R Z932 u86 86),(R Z932 u86 86)⟩,(R Z2099 u72 72),Z3392,(R (R Z5730 u62 62) u126 126)⟩,⟨⟨(R u8 Z1221 8),Z7423,(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u109 Z2320 109),Z3858,(R (R (R Z5835 u62 62) u124 124) u126 126)⟩,⟨⟨Z1614,(R Z7646 u28 28),Z1614,Z1614⟩,Z2648,(R Z4999 u124 124),(R Z6456 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6542 u28 28),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1625,Z7669,Z1625,Z1625⟩,Z2673,(R Z5009 u124 124)⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z6912 u70 70) u74 74),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,Z1939,Z2942,Z5355⟩,⟨⟨Z960,(R (R Z7035 u64 64) u70 70),Z960,Z960⟩,(R u45 (R u43 Z2115 43) 45),Z3433,(R (R Z5741 u62 62) u126 126)⟩,⟨⟨Z1254,(R Z7433 u64 64),Z1254,Z1254⟩,(R u45 Z2330 45),Z3863,Z5843⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6719 u70 70),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7729 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u22 Z2750 22),Z5042⟩,⟨⟨(R u107 Z556 107),(R Z6948 u70 70),(R u107 Z556 107),(R u107 Z556 107)⟩,(R (R Z1994 u70 70) u110 110),(R u107 Z3041 107),(R Z5387 u124 124)⟩,⟨⟨Z1028,(R (R Z7136 u28 28) u64 64),Z1028,Z1028⟩,(R u43 Z2218 43),Z3578,Z5770⟩,⟨⟨(R Z1385 u28 28),(R Z7488 u64 64),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R (R Z2459 u16 16) u64 64),(R (R Z4246 u62 62) u126 126),(R (R (R Z5869 u62 62) u124 124) u126 126)⟩⟩,⟨⟨⟨Z161,Z6824,Z161,Z161⟩,⟨Z1780,(R (R Z7765 u28 28) u64 64),Z1780,Z1780⟩,(R u87 Z2822 87),Z5201⟩,⟨⟨Z724,(R (R Z6972 u28 28) u70 70),Z724,Z724⟩,Z2050,(R Z3153 u126 126),Z5659⟩,⟨⟨(R u22 Z1102 22),(R (R Z7226 u64 64) u74 74),(R u22 Z1102 22),(R u22 Z1102 22)⟩,(R u107 Z2240 107),Z3672,Z5789⟩,⟨⟨(R u94 Z1494 94),(R Z7568 u28 28),(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R u113 Z2517 113),(R Z4664 u124 124),(R Z6086 u70 70)⟩⟩,⟨⟨⟨(R u87 Z340 87),(R Z6886 u70 70),(R u87 Z340 87),(R u87 Z340 87)⟩,Z1864,Z2877,Z5278⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6998 u28 28) u70 70),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2076,Z3299,(R (R Z5703 u62 62) u126 126)⟩,⟨⟨(R u87 Z1190 87),(R (R Z7286 u64 64) u74 74),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u107 Z2277 107),Z3763,(R (R (R Z5814 u62 62) u124 124) u126 126)⟩,⟨⟨Z1588,Z7628,Z1588,Z1588⟩,(R u113 Z2557 113),Z4941,Z6402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6562 u28 28),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z7678,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R Z2680 u124 124),(R (R Z5019 u62 62) u126 126)⟩,⟨⟨(R u26 Z462 26),(R Z6933 u70 70),(R u26 Z462 26),(R u26 Z462 26)⟩,Z1956,(R u26 Z2962 26),Z5369⟩,⟨⟨Z989,(R Z7072 u28 28),Z989,Z989⟩,(R u109 (R u107 Z2141 107) 109),Z3439,(R (R (R Z5750 u62 62) u124 124) u126 126)⟩,⟨⟨(R Z1301 u90 90),(R Z7445 u28 28),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u45 (R u43 Z2393 43) 45),Z3875,(R (R (R Z5850 u62 62) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6729 u70 70),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1731,(R (R Z7747 u28 28) u64 64),Z1731,Z1731⟩,(R (R Z2782 u86 86) u126 126),(R (R Z5049 u62 62) u126 126)⟩,⟨⟨Z565,(R Z6957 u70 70),Z565,Z565⟩,Z2017,(R Z3073 u64 64),Z5397⟩,⟨⟨Z1032,(R Z7162 u64 64),Z1032,Z1032⟩,(R u43 Z2224 43),Z3614,(R Z5776 u124 124)⟩,⟨⟨Z1409,Z7501,Z1409,Z1409⟩,(R u80 Z2481 80),(R (R Z4506 u62 62) u126 126),(R Z5990 u28 28)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z6835,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u43 Z1801 43),(R Z7832 u64 64),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u87 Z2833 87),Z5207⟩,⟨⟨(R Z749 u16 16),(R Z6980 u70 70),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u8 Z2056 8),(R Z3235 u64 64),(R Z5669 u124 124)⟩,⟨⟨(R u22 Z1111 22),(R Z7233 u74 74),(R u22 Z1111 22),(R u22 Z1111 22)⟩,(R u43 Z2245 43),Z3684,(R (R Z5794 u62 62) u126 126)⟩,⟨⟨Z1510,Z7576,Z1510,Z1510⟩,(R u49 Z2524 49),(R (R Z4702 u62 62) u126 126),(R Z6182 u74 74)⟩⟩,⟨⟨⟨(R Z348 u72 72),(R (R Z6891 u28 28) u70 70),(R Z348 u72 72),(R Z348 u72 72)⟩,Z1884,Z2884,(R (R Z5283 u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7020 u70 70),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2081,(R (R Z3313 u124 124) u126 126),Z5713⟩,⟨⟨Z1201,Z7411,Z1201,Z1201⟩,(R u45 Z2306 45),Z3793,(R Z5820 u124 124)⟩,⟨⟨Z1605,(R Z7633 u28 28),Z1605,Z1605⟩,(R u49 Z2588 49),Z4946,Z6422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6650 u64 64),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u94 Z1664 94),(R Z7687 u64 64),(R u94 Z1664 94),(R u94 Z1664 94)⟩,(R u113 Z2712 113),Z5025⟩,⟨⟨Z512,(R Z6939 u70 70),Z512,Z512⟩,Z1967,(R (R Z2996 u90 90) u124 124),Z5373⟩,⟨⟨Z996,(R Z7081 u64 64),Z996,Z996⟩,Z2178,Z3465,Z5756⟩,⟨⟨(R u26 Z1315 26),(R (R Z7452 u28 28) u64 64),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u109 (R u107 Z2419 107) 109),Z3884,(R (R Z5855 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6760 u74 74),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1756,(R Z7755 u28 28),Z1756,Z1756⟩,(R (R Z2786 u86 86) u126 126),(R (R (R Z5054 u62 62) u124 124) u126 126)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z6961 u28 28) u70 70),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,Z2022,(R (R Z3078 u28 28) u64 64),(R (R Z5406 u62 62) u126 126)⟩,⟨⟨(R Z1068 u23 23),(R (R Z7192 u28 28) u74 74),(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R u107 Z2228 107),Z3618,(R (R Z5781 u62 62) u126 126)⟩,⟨⟨Z1447,Z7518,Z1447,Z1447⟩,(R u113 Z2507 113),(R (R Z4547 u62 62) u126 126),(R Z6050 u70 70)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6846 u28 28),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1837,(R Z7848 u64 64),Z1837,Z1837⟩,Z2859,(R (R Z5266 u62 62) u126 126)⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R Z6987 u70 70),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,Z2060,Z3239,(R (R Z5678 u62 62) u126 126)⟩,⟨⟨(R u87 Z1177 87),(R (R Z7238 u28 28) u74 74),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u43 Z2249 43),Z3716,(R (R Z5800 u62 62) u126 126)⟩,⟨⟨Z1572,(R Z7587 u64 64),Z1572,Z1572⟩,(R u113 Z2549 113),(R (R (R Z4724 u62 62) u124 124) u126 126),Z6298⟩⟩,⟨⟨⟨(R u8 Z359 8),(R Z6898 u70 70),(R u8 Z359 8),(R u8 Z359 8)⟩,Z1888,Z2890,Z5294⟩,⟨⟨(R u26 (R u22 Z894 22) 26),(R Z7024 u70 70),(R u26 (R u22 Z894 22) 26),(R u26 (R u22 Z894 22) 26)⟩,Z2089,Z3322,(R Z5722 u124 124)⟩,⟨⟨(R u22 (R u8 Z1217 8) 22),Z7419,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,(R u45 Z2311 45),Z3826,(R (R Z5830 u62 62) u126 126)⟩,⟨⟨Z1611,Z7641,Z1611,Z1611⟩,Z2645,Z4951,(R Z6446 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6710 u64 64),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u80 Z1668 80),(R (R Z7696 u28 28) u64 64),(R u80 Z1668 80),(R u80 Z1668 80)⟩,(R u113 Z2719 113),Z5032⟩,⟨⟨(R u107 Z545 107),(R Z6944 u70 70),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1981,(R u43 Z3005 43),(R Z5379 u124 124)⟩,⟨⟨Z1017,Z7113,Z1017,Z1017⟩,(R (R Z2206 u74 74) u110 110),Z3506,Z5763⟩,⟨⟨Z1360,(R Z7482 u64 64),Z1360,Z1360⟩,Z2446,(R (R Z4114 u62 62) u126 126),(R (R Z5862 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u8 Z152 8),Z6806,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1771,(R Z7761 u28 28),Z1771,Z1771⟩,(R Z2810 u23 23),Z5197⟩,⟨⟨(R Z615 u74 74),(R Z6967 u70 70),(R Z615 u74 74),(R Z615 u74 74)⟩,Z2046,(R u109 Z3145 109),(R Z5416 u124 124)⟩,⟨⟨(R u22 Z1096 22),(R (R Z7205 u28 28) u74 74),(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R u107 Z2233 107),Z3633,Z5785⟩,⟨⟨(R (R Z1465 u90 90) u124 124),Z7552,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,(R u113 Z2511 113),(R (R Z4584 u62 62) u126 126),(R Z6058 u70 70)⟩⟩,⟨⟨⟨(R u8 Z251 8),(R Z6873 u64 64),(R u8 Z251 8),(R u8 Z251 8)⟩,Z1858,Z2868,Z5273⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R Z6994 u28 28) u70 70),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,Z2066,Z3261,(R (R Z5691 u62 62) u126 126)⟩,⟨⟨(R u87 Z1183 87),(R (R Z7255 u28 28) u74 74),(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u107 Z2269 107),Z3759,(R (R Z5809 u62 62) u126 126)⟩,⟨⟨Z1578,(R Z7595 u28 28),Z1578,Z1578⟩,(R u113 Z2553 113),Z4928,(R Z6310 u28 28)⟩⟩,⟨⟨⟨(R u8 Z369 8),(R (R Z6904 u70 70) u74 74),(R u8 Z369 8),(R u8 Z369 8)⟩,(R u109 Z1924 109),(R u113 Z2924 113),(R (R Z5308 u62 62) u126 126)⟩,⟨⟨(R Z933 u90 90),(R Z7029 u70 70),(R Z933 u90 90),(R Z933 u90 90)⟩,(R Z2100 u72 72),Z3395,Z5734⟩,⟨⟨(R u87 Z1232 87),(R Z7424 u28 28),(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u109 Z2322 109),Z3859,(R Z5836 u124 124)⟩,⟨⟨(R u87 Z1615 87),(R Z7648 u28 28),(R u87 Z1615 87),(R u87 Z1615 87)⟩,Z2651,(R (R Z5000 u62 62) u126 126),(R Z6490 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6550 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z7671,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,(R Z2675 u124 124),(R (R Z5010 u62 62) u126 126)⟩,⟨⟨(R u1 Z414 1),(R (R Z6913 u70 70) u74 74),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1943,Z2946,Z5357⟩,⟨⟨(R u87 Z967 87),(R (R Z7036 u64 64) u70 70),(R u87 Z967 87),(R u87 Z967 87)⟩,(R u109 (R u107 Z2129 107) 109),Z3434,Z5742⟩,⟨⟨(R u26 Z1255 26),(R Z7434 u28 28),(R u26 Z1255 26),(R u26 Z1255 26)⟩,(R u45 Z2331 45),Z3864,(R (R Z5845 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6720 u70 70),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7732 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2763,(R Z5044 u124 124)⟩,⟨⟨(R u107 Z557 107),(R (R Z6949 u28 28) u70 70),(R u107 Z557 107),(R u107 Z557 107)⟩,(R (R Z1995 u70 70) u110 110),(R u107 Z3042 107),Z5389⟩,⟨⟨Z1029,Z7158,Z1029,Z1029⟩,(R u43 Z2221 43),Z3589,(R Z5771 u124 124)⟩,⟨⟨Z1388,Z7489,Z1388,Z1388⟩,(R (R Z2460 u16 16) u64 64),(R (R Z4247 u62 62) u126 126),(R (R Z5871 u62 62) u126 126)⟩⟩,⟨⟨⟨Z187,Z6825,Z187,Z187⟩,⟨Z1781,(R (R Z7768 u28 28) u64 64),Z1781,Z1781⟩,(R u87 Z2823 87),Z5202⟩,⟨⟨(R Z746 u16 16),(R Z6975 u70 70),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u8 Z2053 8),Z3211,(R Z5660 u124 124)⟩,⟨⟨(R u22 Z1105 22),(R Z7227 u74 74),(R u22 Z1105 22),(R u22 Z1105 22)⟩,(R u107 Z2241 107),Z3679,Z5790⟩,⟨⟨(R u94 Z1497 94),Z7571,(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R u113 Z2518 113),(R (R Z4668 u62 62) u126 126),(R Z6094 u70 70)⟩⟩,⟨⟨⟨(R u87 Z342 87),(R Z6887 u70 70),(R u87 Z342 87),(R u87 Z342 87)⟩,Z1869,Z2881,Z5279⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z6999 u28 28) u70 70),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2077,Z3310,(R (R (R Z5705 u62 62) u124 124) u126 126)⟩,⟨⟨(R u87 Z1196 87),(R (R Z7289 u64 64) u74 74),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u45 Z2299 45),Z3764,(R Z5815 u124 124)⟩,⟨⟨Z1591,(R Z7629 u64 64),Z1591,Z1591⟩,(R u113 Z2558 113),Z4942,Z6404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6566 u28 28) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z7680,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R u49 Z2682 49),Z5021⟩,⟨⟨(R u26 Z469 26),(R Z6934 u70 70),(R u26 Z469 26),(R u26 Z469 26)⟩,Z1959,(R (R Z2993 u124 124) u126 126),(R Z5370 u124 124)⟩,⟨⟨Z992,Z7076,Z992,Z992⟩,Z2175,Z3460,(R Z5751 u124 124)⟩,⟨⟨(R Z1302 u90 90),(R Z7447 u28 28),(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u45 (R u43 Z2394 43) 45),Z3880,(R (R Z5852 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6730 u64 64) u70 70),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1742,(R Z7750 u28 28),Z1742,Z1742⟩,(R Z2783 u86 86),Z5050⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z6958 u64 64) u70 70),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z2018,(R (R Z3074 u28 28) u64 64),(R (R Z5401 u62 62) u126 126)⟩,⟨⟨Z1035,Z7163,Z1035,Z1035⟩,(R u43 Z2225 43),Z3615,(R (R Z5777 u62 62) u126 126)⟩,⟨⟨Z1411,Z7508,Z1411,Z1411⟩,(R Z2482 u110 110),(R (R Z4508 u62 62) u126 126),(R (R Z6034 u70 70) u74 74)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z6840 u28 28),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u43 Z1802 43),Z7833,(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2834,Z5251⟩,⟨⟨(R u80 Z755 80),(R (R Z6981 u64 64) u70 70),(R u80 Z755 80),(R u80 Z755 80)⟩,Z2057,(R Z3236 u64 64),(R (R Z5670 u62 62) u126 126)⟩,⟨⟨(R u22 Z1114 22),(R Z7234 u74 74),(R u22 Z1114 22),(R u22 Z1114 22)⟩,(R u43 Z2246 43),Z3708,Z5795⟩,⟨⟨(R Z1518 u77 77),(R Z7577 u64 64),(R Z1518 u77 77),(R Z1518 u77 77)⟩,(R u49 Z2525 49),(R (R Z4704 u62 62) u126 126),(R (R Z6194 u28 28) u74 74)⟩⟩,⟨⟨⟨(R u8 Z354 8),(R Z6895 u70 70),(R u8 Z354 8),(R u8 Z354 8)⟩,Z1885,Z2886,Z5287⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7021 u64 64) u70 70),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2083,(R Z3314 u126 126),(R Z5714 u124 124)⟩,⟨⟨(R u22 (R u8 Z1213 8) 22),Z7412,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,(R u45 Z2308 45),Z3794,(R (R Z5821 u62 62) u126 126)⟩,⟨⟨(R u87 Z1607 87),Z7636,(R u87 Z1607 87),(R u87 Z1607 87)⟩,Z2628,Z4948,Z6430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6658,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 (R u80 Z1665 80) 94),(R Z7691 u28 28),(R u94 (R u80 Z1665 80) 94),(R u94 (R u80 Z1665 80) 94)⟩,(R u113 Z2713 113),(R Z5026 u124 124)⟩,⟨⟨(R u43 Z519 43),(R Z6940 u70 70),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1970,(R (R Z2997 u90 90) u126 126),Z5376⟩,⟨⟨Z999,(R Z7097 u28 28),Z999,Z999⟩,(R Z2202 u110 110),Z3467,Z5757⟩,⟨⟨(R u26 Z1316 26),Z7474,(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u109 (R u107 Z2420 107) 109),Z3885,(R (R Z5858 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,(R Z6762 u74 74),Z141,Z141⟩,⟨Z1768,(R Z7757 u28 28),Z1768,Z1768⟩,Z2787,(R Z5055 u124 124)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z6964 u70 70),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,Z2025,Z3105,(R (R Z5410 u62 62) u126 126)⟩,⟨⟨(R u87 Z1082 87),(R Z7198 u74 74),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u107 Z2229 107),Z3619,Z5782⟩,⟨⟨(R Z1460 u90 90),(R Z7527 u28 28),(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u113 Z2508 113),(R (R Z4548 u62 62) u126 126),(R Z6052 u70 70)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6847 u28 28) u64 64),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1847,(R Z7851 u64 64),Z1847,Z1847⟩,(R Z2864 u64 64),Z5268⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z6988 u70 70),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,(R u8 Z2062 8),Z3252,(R (R Z5685 u62 62) u126 126)⟩,⟨⟨(R u87 Z1178 87),(R (R Z7247 u64 64) u74 74),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u43 Z2250 43),Z3735,Z5803⟩,⟨⟨Z1573,(R Z7590 u28 28),Z1573,Z1573⟩,(R u113 Z2550 113),(R (R Z4730 u62 62) u126 126),Z6300⟩⟩,⟨⟨⟨(R u8 Z360 8),(R Z6899 u70 70),(R u8 Z360 8),(R u8 Z360 8)⟩,Z1889,Z2891,(R (R Z5296 u62 62) u126 126)⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R Z7025 u70 70),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,Z2092,Z3325,(R (R Z5723 u62 62) u126 126)⟩,⟨⟨(R u8 Z1218 8),Z7421,(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u45 Z2312 45),Z3829,(R (R Z5833 u62 62) u126 126)⟩,⟨⟨(R u87 Z1612 87),(R Z7642 u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,Z2646,Z4991,(R Z6448 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6712 u64 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1669,Z7714,Z1669,Z1669⟩,(R u113 Z2725 113),(R (R Z5034 u62 62) u126 126)⟩,⟨⟨(R u107 Z548 107),(R (R Z6945 u64 64) u70 70),(R u107 Z548 107),(R u107 Z548 107)⟩,(R Z1990 u110 110),(R u43 Z3009 43),(R (R Z5380 u62 62) u126 126)⟩,⟨⟨Z1018,Z7116,Z1018,Z1018⟩,(R u43 Z2212 43),Z3517,(R Z5765 u124 124)⟩,⟨⟨Z1371,Z7484,Z1371,Z1371⟩,(R Z2456 u64 64),(R (R Z4116 u62 62) u126 126),(R (R Z5864 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z6808 u28 28),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1772,(R (R Z7762 u28 28) u64 64),Z1772,Z1772⟩,Z2816,Z5198⟩,⟨⟨(R u45 Z631 45),(R Z6969 u70 70),(R u45 Z631 45),(R u45 Z631 45)⟩,Z2047,(R u109 Z3147 109),(R (R Z5417 u62 62) u126 126)⟩,⟨⟨(R u22 Z1098 22),(R Z7215 u74 74),(R u22 Z1098 22),(R u22 Z1098 22)⟩,(R u107 Z2234 107),Z3652,(R (R (R Z5786 u62 62) u124 124) u126 126)⟩,⟨⟨Z1466,Z7562,Z1466,Z1466⟩,(R u113 Z2512 113),(R (R Z4616 u62 62) u126 126),(R (R Z6062 u28 28) u70 70)⟩⟩,⟨⟨⟨(R u22 (R u8 Z263 8) 22),Z6879,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,Z1859,Z2870,(R Z5274 u124 124)⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R Z6995 u28 28) u70 70),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,(R u8 Z2067 8),Z3262,(R (R Z5696 u62 62) u126 126)⟩,⟨⟨(R u87 Z1184 87),(R (R (R Z7256 u28 28) u64 64) u74 74),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u107 Z2270 107),Z3760,(R Z5811 u124 124)⟩,⟨⟨Z1579,(R (R Z7596 u28 28) u64 64),Z1579,Z1579⟩,(R u113 Z2554 113),(R Z4934 u124 124),(R Z6346 u64 64)⟩⟩,⟨⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z6905 u70 70) u74 74),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,(R u109 Z1925 109),(R u113 Z2928 113),(R (R (R Z5310 u62 62) u124 124) u126 126)⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R (R Z7030 u64 64) u70 70),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,(R Z2101 u72 72),Z3397,(R (R Z5736 u62 62) u126 126)⟩,⟨⟨(R u87 Z1234 87),Z7428,(R u87 Z1234 87),(R u87 Z1234 87)⟩,(R u109 Z2323 109),Z3860,(R (R Z5837 u62 62) u126 126)⟩,⟨⟨(R u87 Z1616 87),(R Z7650 u28 28),(R u87 Z1616 87),(R u87 Z1616 87)⟩,Z2652,Z5003,(R Z6492 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17312 ok17312)
