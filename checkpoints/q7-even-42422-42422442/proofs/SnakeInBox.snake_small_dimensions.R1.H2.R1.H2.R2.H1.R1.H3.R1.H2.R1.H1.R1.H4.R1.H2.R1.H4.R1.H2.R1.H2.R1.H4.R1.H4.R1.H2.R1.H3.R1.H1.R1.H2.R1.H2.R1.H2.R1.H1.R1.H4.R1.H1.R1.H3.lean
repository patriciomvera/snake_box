import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s26817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212584779800) (lf 8707664940288851722288) (lf 57349)) (node (lf 59926403964965) (lf 1143997876691910680) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062963875027697860) (lf 1144027563506270286) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1080995317913796814) (lf 801734195516096524) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 110512261177481) (lf 107214598045750) (lf 9002947961154144174142) (lf 110512261177481)) (node (lf 133602945163411) (lf 8855256897381701435422) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762974726248130400632852) (lf 1004396186398179364) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023609) (lf 8707908115977032499214) (lf 2023609) (lf 2023609))) (node (node (lf 6715326495144419672198) (lf 900803498022076440) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550824107) (lf 927836086473179180) (lf 12550824107) (lf 12550824107)) (node (lf 778271) (lf 1098994320306765886) (lf 778271) (lf 778271)) (node (lf 3522841) (lf 6272640672762163413028) (lf 3522841) (lf 3522841))) (node (node (lf 26940786663461) (lf 112159850332224) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377215173) (lf 1144014369366474806) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282160193960348811304) (lf 8707655911099364409352) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3260771) (lf 8781415882289246978086) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1335443) (lf 107212987285534) (lf 8707800048277673082928) (lf 1335443)) (node (lf 15906218149) (lf 918817891968090136) (lf 15906218149) (lf 15906218149)) (node (lf 114912858300559) (lf 950373879711924232) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510795824) (lf 855781789896425484) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1207006482449645572) (lf 102265520914490) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1387172460663029780) (lf 7822338308443889827870) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1777863) (lf 1004399485067329574) (lf 1777863) (lf 1777863)) (node (lf 17114816755) (lf 855775192826560532) (lf 17114816755) (lf 17114816755))) (node (node (lf 3959644171) (lf 954849992085504030) (lf 3959644171) (lf 3959644171)) (node (lf 69823350956087) (lf 1144008871808335916) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876131) (lf 765686706262343688) (lf 1876131) (lf 1876131)) (node (lf 3162411) (lf 8560054952304818077732) (lf 3162411) (lf 3162411))) (node (node (lf 31339370061833) (lf 1144026465202847820) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893165191) (lf 8855337977568157040698) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 8707745983091911983112) (lf 7315742763) (lf 7315742763)) (node (lf 3277175) (lf 7231979452087373643814) (lf 3277175) (lf 3277175)))) (node (node (node (lf 13221798021) (lf 1144003926154002462) (lf 9002866889763781591090) (lf 13221798021)) (node (lf 61027123585067) (lf 7822347312344609701912) (lf 61027123585067) (lf 61027123585067)) (node (lf 53331750412361) (lf 122607894986764) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986913395) (lf 1098982770468175884) (lf 7986913395) (lf 7986913395))) (node (node (lf 927820697673220230) (lf 918844288233209928) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015642841239) (lf 8855211866882985787432) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385241) (lf 1071979318270083114) (lf 5973385241) (lf 5973385241)) (node (lf 14093884494345342271550) (lf 1044931877552914452) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 303139) (lf 837764098355052588) (lf 303139) (lf 303139)) (node (lf 140200551866527) (lf 102258876825646) (lf 140200551866527) (lf 140200551866527)) (node (lf 7315693605) (lf 1044909887320129544) (lf 7315693605) (lf 7315693605)) (node (lf 3440961) (lf 9002812838871671652388) (lf 3440961) (lf 3440961))) (node (node (lf 101716168319113) (lf 7526983234382605828120) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147913) (lf 954875276826345536) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722466349) (lf 93461307097100) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539327) (lf 7010555475006696325162) (lf 3539327) (lf 3539327)))) (node (node (node (lf 40133852209159) (lf 107213927219244) (lf 8707746009480191049784) (lf 40133852209159)) (node (lf 11216124826914795126824) (lf 9371702681051725103134) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 132505178579089) (lf 122606552645652) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523800679) (lf 1044913185855012878) (lf 8523800679) (lf 8523800679))) (node (node (lf 46730922074131) (lf 116561319559252) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737953558553) (lf 927833887450071080) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608356753915930) (lf 950367285460631602) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3350935) (lf 882809985133166612) (lf 3350935) (lf 3350935))) (node (node (lf 1026915284114751620) (lf 837769595913191478) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 565315) (lf 116554675683374) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 7010510420318724866056) (lf 7047274535) (lf 7047274535)) (node (lf 3391829) (lf 8707800041680603316260) (lf 3391829) (lf 3391829))) (node (node (lf 90067113590792198824411146) (lf 774702701878804504) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15772262603) (lf 8855355999663247949896) (lf 15772262603) (lf 15772262603)) (node (lf 62129856929871) (lf 936838887815544844) (lf 62129856929871) (lf 62129856929871)) (node (lf 112163273441356) (lf 8560145027595900534826) (lf 112163273441356) (lf 112163273441356))))) (node (node (node (node (lf 1106053) (lf 918841536568459288) (lf 7231952435987167510576) (lf 1106053)) (node (lf 59926672416781) (lf 7527091320773662916632) (lf 59926672416781) (lf 59926672416781)) (node (lf 129756332400836) (lf 122604673400840) (lf 129756332400836) (lf 129756332400836)) (node (lf 62129856946281) (lf 936842186350477324) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7379454317793297612932) (lf 107214598307894) (lf 9003074061943710777406) (lf 7379454317793297612932)) (node (lf 1089971177395601554) (lf 7822257243650597011486) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134154915848402) (lf 1004400584444756004) (lf 134154915848402) (lf 134154915848402)) (node (lf 16443580601) (lf 765702099425329172) (lf 16443580601) (lf 16443580601))) (node (node (lf 10330573011789929414664) (lf 83572548173848) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001528610987) (lf 1144008871808188460) (lf 138001528610987) (lf 138001528610987)) (node (lf 12986944728738600517712) (lf 1062965523690389572) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490079) (lf 7010510435711887654948) (lf 3490079) (lf 3490079))) (node (node (lf 31339370061863) (lf 131951059927104) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670172896167502018) (lf 9371873831031705026614) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257865) (lf 9002812823478508863496) (lf 15638257865) (lf 15638257865)) (node (lf 3309929) (lf 7674638259462424887334) (lf 3309929) (lf 3309929)))) (node (node (node (lf 872488965) (lf 878304192522305566) (lf 8781695110963702595632) (lf 872488965)) (node (lf 26941189349391) (lf 1080947480969347096) (lf 26941189349391) (lf 26941189349391)) (node (lf 113813078204559) (lf 1062965519663857672) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194349) (lf 1071954575231434764) (lf 16175194349) (lf 16175194349))) (node (node (lf 1207006484530044932) (lf 1080971125435793466) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 93694038668630720082395158) (lf 8855364983772758523934) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023635) (lf 1098994318696153126) (lf 2023635) (lf 2023635)) (node (lf 16846250171) (lf 801734195516096532) (lf 16846250171) (lf 16846250171))) (node (node (lf 10551960982613777399822) (lf 774711504548495400) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638576148527) (lf 954857685445673004) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990891) (lf 882780298318807048) (lf 1990891) (lf 1990891)) (node (lf 3391789) (lf 6567833613938326896676) (lf 3391789) (lf 3391789))) (node (node (lf 97318121824421) (lf 1144027564714475598) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535120453641) (lf 954865382027067450) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726091) (lf 9002947931467330224136) (lf 15906726091) (lf 15906726091)) (node (lf 3375485) (lf 8781532975879558823974) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2617368583) (lf 918841537642201128) (lf 8781532982476628590642) (lf 2617368583)) (node (lf 61026049777679) (lf 954846690329395224) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843418185) (lf 116012436029452) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577880243) (lf 1098986069003108364) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956873) (lf 1080973874818842696) (lf 9731956873) (lf 9731956873)) (node (lf 135802505322663) (lf 92363272077352) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368585) (lf 1004403883784994864) (lf 14564368585) (lf 14564368585)) (node (lf 17114718399) (lf 828760191729549332) (lf 17114718399) (lf 17114718399))) (node (node (lf 1351843) (lf 954857688666898476) (lf 1351843) (lf 1351843)) (node (lf 1144019321196298398) (lf 954865381221548078) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15906709733) (lf 6272631650169745866760) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 8560118002699601379364) (lf 3547567) (lf 3547567))) (node (node (lf 128105521225897) (lf 8855148807692109463576) (lf 128105521225897) (lf 128105521225897)) (node (lf 119310502109321) (lf 954876376337989696) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873069) (lf 104457765552140) (lf 132507057873069) (lf 132507057873069)) (node (lf 107212585435160) (lf 9002803834970951778346) (lf 107212585435160) (lf 107212585435160)))) (node (node (node (lf 79791760605869319544422404) (lf 102265520603182) (lf 9002947957855609290808) (lf 79791760605869319544422404)) (node (lf 132503030800529) (lf 774706003769131038) (lf 132503030800529) (lf 132503030800529)) (node (lf 1080978823360118928) (lf 116010825220116) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023667) (lf 6567779558648170446862) (lf 2023667) (lf 2023667))) (node (node (lf 1237015) (lf 131952334995552) (lf 1237015) (lf 1237015)) (node (lf 35737953443865) (lf 1144006672785080360) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056403) (lf 1098994319501459506) (lf 2056403) (lf 2056403)) (node (lf 3293449) (lf 1098982770468175892) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120685952419553314) (lf 954863186225037366) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1613893) (lf 139646433230894) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 6494019600652427411464) (lf 15638257863) (lf 15638257863)) (node (lf 3359063) (lf 8781695104366632828964) (lf 3359063) (lf 3359063))) (node (node (lf 90068884532267569981440010) (lf 7527046284777389129752) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634004080183119200394) (lf 8855365006862502707272) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856700463) (lf 765703198936973324) (lf 62129856700463) (lf 62129856700463)) (node (lf 13087408224) (lf 8707746001783609655338) (lf 13087408224) (lf 13087408224))))) (node (node (node (node (lf 1597573) (lf 89620398997528) (lf 8781478938181588418608) (lf 1597573)) (node (lf 11879686315) (lf 837753097870065688) (lf 11879686315) (lf 11879686315)) (node (lf 61028197523471) (lf 1004392885984198664) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856913457) (lf 801737494051029004) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1006739467) (lf 900822190994817082) (lf 8781713136357328388164) (lf 1006739467)) (node (lf 7852204083) (lf 900806791725056030) (lf 7852204083) (lf 7852204083)) (node (lf 729111) (lf 1004417077119418404) (lf 729111) (lf 729111)) (node (lf 1777849) (lf 855774093314916372) (lf 1777849) (lf 1777849))) (node (node (lf 10268893321) (lf 774706006990356510) (lf 10268893321) (lf 10268893321)) (node (lf 1523884) (lf 8855256905078282829868) (lf 1523884) (lf 1523884)) (node (lf 1585320401457315920) (lf 1099000918584492112) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227941) (lf 8781397866791225835556) (lf 3227941) (lf 3227941))) (node (node (lf 57728185999399) (lf 954873081829687368) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670172895966150788) (lf 900822184887844922) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241481) (lf 8781478916191355863048) (lf 15638241481) (lf 15638241481)) (node (lf 3342701) (lf 8560090982201348735014) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1409392645) (lf 918841536971112478) (lf 7010591508201761865778) (lf 1409392645)) (node (lf 61026184060967) (lf 900803494800850968) (lf 61026184060967) (lf 61026184060967)) (node (lf 8191291231262545068174) (lf 122606552645644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177961) (lf 936849882931986444) (lf 16175177961) (lf 16175177961))) (node (node (lf 43433863667727) (lf 113262784528448) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015777091763) (lf 1080950779504492574) (lf 105015777091763) (lf 105015777091763)) (node (lf 1826967) (lf 950360687853895722) (lf 1826967) (lf 1826967)) (node (lf 208915397509212) (lf 1044928579017981972) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 12819095703) (lf 92368640933928) (lf 12819095703) (lf 12819095703)) (node (lf 69823216705583) (lf 1144008871808598060) (lf 69823216705583) (lf 69823216705583)) (node (lf 8929278100447367282850) (lf 1071931485486940168) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506485) (lf 7674638258362913259556) (lf 3506485) (lf 3506485))) (node (node (lf 101716705222823) (lf 131951059927136) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729796874249) (lf 1144016568389992506) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 8781713103371979554824) (lf 16040943787) (lf 16040943787)) (node (lf 3473789) (lf 8707908129171172032550) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13355786375) (lf 1144021519011135528) (lf 8781695112063214223410) (lf 13355786375)) (node (lf 62125695688749) (lf 1143997876692320280) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858317001) (lf 129757338238988) (lf 114912858317001) (lf 114912858317001)) (node (lf 958579) (lf 1062977062656868364) (lf 958579) (lf 958579))) (node (node (lf 114910844559503) (lf 1080976073842098252) (lf 114910844559503) (lf 114910844559503)) (node (lf 9076626847213796245654) (lf 6863008542915004121128) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564270233) (lf 1044951123838697520) (lf 14564270233) (lf 14564270233)) (node (lf 2081008) (lf 1098976173398310932) (lf 2081008) (lf 2081008))) (node (node (lf 1351717) (lf 100065222246446) (lf 1351717) (lf 1351717)) (node (lf 35738356228145) (lf 109955995140142) (lf 35738356228145) (lf 35738356228145)) (node (lf 16443613413) (lf 7010501413119470108680) (lf 16443613413) (lf 16443613413)) (node (lf 3293509) (lf 7674701308757696561188) (lf 3293509) (lf 3293509))) (node (node (lf 8560081976655523119240) (lf 6862945483724127797272) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7969930299079227113608) (lf 116554675683392) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057627309) (lf 134148203380748) (lf 132507057627309) (lf 132507057627309)) (node (lf 94567664214060) (lf 8707664936990316838954) (lf 94567664214060) (lf 94567664214060)))) (node (node (node (lf 92918464454791) (lf 112163272884270) (lf 8781713129760258621496) (lf 92918464454791)) (node (lf 131953274978448) (lf 86865713938462) (lf 131953274978448) (lf 131953274978448)) (node (lf 1745107) (lf 122608700391444) (lf 1745107) (lf 1745107)) (node (lf 17114783987) (lf 6789167509130851991566) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671562903) (lf 1144046259834699888) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 7822338313941447966760) (lf 12416524441) (lf 12416524441)) (node (lf 6510321741) (lf 1044957721445335096) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 1062963868517138452) (lf 3244301) (lf 3244301))) (node (node (lf 127005875314855) (lf 102264245583930) (lf 127005875314855) (lf 127005875314855)) (node (lf 55531042086981) (lf 837769592691966006) (lf 55531042086981) (lf 55531042086981)) (node (lf 15503777959) (lf 7674611221371986198536) (lf 15503777959) (lf 15503777959)) (node (lf 3375457) (lf 9003083054849314373668) (lf 3375457) (lf 3375457))) (node (node (lf 1053936882281627786) (lf 8855211858086892765208) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928820162573) (lf 927853679867445324) (lf 59928820162573) (lf 59928820162573)) (node (lf 110620845065368920025317422) (lf 855775192826560524) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 139651064135806) (lf 8707908131370195288106) (lf 139651064135806) (lf 139651064135806))))) (node (node (node (node (lf 1597575) (lf 1144003925751349272) (lf 8707718983484380266544) (lf 1597575)) (node (lf 15906218155) (lf 837753100017549336) (lf 15906218155) (lf 15906218155)) (node (lf 100949364644900102929432590) (lf 950357387037261832) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722499121) (lf 1044931877552914444) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13624270987) (lf 927843788759089210) (lf 8781713142954398154832) (lf 13624270987)) (node (lf 3825508373) (lf 7600959365160463040542) (lf 3825508373) (lf 3825508373)) (node (lf 974871) (lf 1062972118612672548) (lf 974871) (lf 974871)) (node (lf 1007731) (lf 1062939679260966932) (lf 1007731) (lf 1007731))) (node (node (lf 2080595987) (lf 86871082795038) (lf 2080595987) (lf 2080595987)) (node (lf 35738356244511) (lf 927836086473326636) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892581) (lf 1099008065611399276) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 6789167521225479897124) (lf 3211559) (lf 3211559))) (node (node (lf 57727649128485) (lf 927853683088670796) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893181639) (lf 1080966172667019322) (lf 13893181639) (lf 13893181639)) (node (lf 15638012073) (lf 8560145008904202862600) (lf 15638012073) (lf 15638012073)) (node (lf 3457393) (lf 8560118003799113007142) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630683653) (lf 89620801650718) (lf 9002839868166017318962) (lf 4630683653)) (node (lf 34637770743847) (lf 7822338305145354944536) (lf 34637770743847) (lf 34637770743847)) (node (lf 1712209) (lf 116010288283660) (lf 1712209) (lf 1712209)) (node (lf 16175145137) (lf 1098979471933243404) (lf 16175145137) (lf 16175145137))) (node (node (lf 113810124972175) (lf 13087014976) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015777091735) (lf 774711499179786280) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002143725928598) (lf 1044951123436044330) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2089087) (lf 828759092217905172) (lf 2089087) (lf 2089087))) (node (node (lf 1302673) (lf 1080956279210246184) (lf 1302673) (lf 1302673)) (node (lf 69823216672799) (lf 954863182198259758) (lf 69823216672799) (lf 69823216672799)) (node (lf 7047258181) (lf 738665108095533064) (lf 7047258181) (lf 7047258181)) (node (lf 3506491) (lf 6789203550022498926628) (lf 3506491) (lf 3506491))) (node (node (lf 128104447402121) (lf 711652307095502872) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614661) (lf 109957605818432) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 828740400519954444) (lf 1941613) (lf 1941613)) (node (lf 3383707) (lf 9003074048749571244070) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208417415) (lf 107213926957100) (lf 8560145035292481929272) (lf 11208417415)) (node (lf 35737416605737) (lf 6862945487022662680606) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912858284177) (lf 950363984509779982) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443547861) (lf 1099008059235991564) (lf 16443547861) (lf 16443547861))) (node (node (lf 14027202705) (lf 1144027568137027662) (lf 14027202705) (lf 14027202705)) (node (lf 4362543159) (lf 837761893963087912) (lf 4362543159) (lf 4362543159)) (node (lf 761883) (lf 1098994319367241776) (lf 761883) (lf 761883)) (node (lf 3227907) (lf 1044936275599491092) (lf 3227907) (lf 3227907))) (node (node (lf 774711505958748292) (lf 116557896908846) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 175926223028272) (lf 109957605818414) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443547813) (lf 9002749773083725561864) (lf 16443547813) (lf 16443547813)) (node (lf 3359055) (lf 9002866882067200196644) (lf 3359055) (lf 3359055))) (node (node (lf 1400875) (lf 7600815246673852039192) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 139646433230912) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080994218401956012) (lf 801730896981164044) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 107214867136570) (lf 7674674290458467172394) (lf 107214867136570) (lf 107214867136570)))) (node (node (node (lf 110511187370117) (lf 131954482479150) (lf 8560172060188781084734) (lf 110511187370117)) (node (lf 3691405331) (lf 1144001175226794014) (lf 3691405331) (lf 3691405331)) (node (lf 1744981) (lf 127558314950676) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 8707664921597154050062) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 83572547764248) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957843482) (lf 1080956277062631464) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 761933) (lf 1098994319904112696) (lf 761933) (lf 761933)) (node (lf 3326223) (lf 1099005860212703252) (lf 3326223) (lf 3326223))) (node (node (lf 1035920284480454790) (lf 102264245846074) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681115943859833552900) (lf 927841584031465526) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282160193960349040712) (lf 6789194527430081380360) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490145) (lf 7231889380094826070054) (lf 3490145) (lf 3490145))) (node (node (lf 26941055131685) (lf 918817891967942680) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 9371900864724097204300) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773485263) (lf 1062940778772611084) (lf 140203773485263) (lf 140203773485263)) (node (lf 819744752580083736) (lf 9003083058147849257002) (lf 819744752580083736) (lf 819744752580083736)))))) (node (node (node (node (node (lf 90117) (lf 900809545872900120) (lf 8781451916583824146480) (lf 90117)) (node (lf 59926403964941) (lf 6863008534118911098904) (lf 59926403964941) (lf 59926403964941)) (node (lf 114362968260804) (lf 1144030862041153620) (lf 114362968260804) (lf 114362968260804)) (node (lf 1144046262788374734) (lf 828755793682972684) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 110512261243017) (lf 918841538581725238) (lf 8707908142365311565886) (lf 110512261243017)) (node (lf 133603213598867) (lf 9371765731446508404766) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704738771141) (lf 950356289404665892) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007273) (lf 8781695092272004923406) (lf 2007273) (lf 2007273))) (node (node (lf 1253401) (lf 918817896531591192) (lf 1253401) (lf 1253401)) (node (lf 16845856947) (lf 954857684640055340) (lf 16845856947) (lf 16845856947)) (node (lf 1827023) (lf 1099000917376532542) (lf 1827023) (lf 1827023)) (node (lf 3359007) (lf 6494001601647080685604) (lf 3359007) (lf 3359007))) (node (node (lf 31338833174565) (lf 113259361976384) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111478853765) (lf 7527172402059630149686) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282160193960214593576) (lf 8781442887394336833544) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3309923) (lf 9002776811174164250662) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1597587) (lf 819744752982736926) (lf 8781587024572645507120) (lf 1597587)) (node (lf 1062946280693907620) (lf 927825091357048856) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912858267791) (lf 1004417075240370184) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488242360368) (lf 882803388063301644) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9887797121270128132100) (lf 102261024383034) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1499191) (lf 918821191845249054) (lf 1499191) (lf 1499191)) (node (lf 2023641) (lf 1004403883113906214) (lf 2023641) (lf 2023641)) (node (lf 17114816747) (lf 1044926379994693652) (lf 17114816747) (lf 17114816747))) (node (node (lf 1302559) (lf 86871083057182) (lf 1302559) (lf 1302559)) (node (lf 35738356146207) (lf 7527172396562072010796) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925351) (lf 792708304429219848) (lf 1925351) (lf 1925351)) (node (lf 3195179) (lf 8707628904894762926116) (lf 3195179) (lf 3195179))) (node (node (lf 57728186064937) (lf 954876380364570702) (lf 57728186064937) (lf 57728186064937)) (node (lf 8486430125394151096454) (lf 927843784262795322) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960491) (lf 8560226073697495678984) (lf 7449960491) (lf 7449960491)) (node (lf 3449251) (lf 8560145025396877279270) (lf 3449251) (lf 3449251)))) (node (node (node (lf 107763146489989) (lf 1144021518340046878) (lf 7674728338052042227762) (lf 107763146489989)) (node (lf 61026049810447) (lf 927825092565123096) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843434569) (lf 116011227922444) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577896691) (lf 936856480001851404) (lf 16577896691) (lf 16577896691))) (node (node (lf 927828394321764490) (lf 927851487487967304) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 135802505322675) (lf 9371720700947792756776) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288969) (lf 1098994318964588586) (lf 6510288969) (lf 6510288969)) (node (lf 115457101795695841518534718) (lf 1062946276330831892) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 319523) (lf 94567664189484) (lf 319523) (lf 319523)) (node (lf 140200551833759) (lf 900822184887795758) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852564549) (lf 1062924286098046984) (lf 7852564549) (lf 7852564549)) (node (lf 3473729) (lf 7010591500505180471332) (lf 3473729) (lf 3473729))) (node (node (lf 128105521160357) (lf 7600770210677578252312) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035269) (lf 112156629106752) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315497005) (lf 96760244633612) (lf 7315497005) (lf 7315497005)) (node (lf 107213658325027) (lf 7231916403891613597738) (lf 107213658325027) (lf 107213658325027)))) (node (node (node (lf 40133852209157) (lf 1080971124496269356) (lf 9002893914660080746552) (lf 40133852209157)) (node (lf 97318390276241) (lf 774706000413687838) (lf 97318390276241) (lf 97318390276241)) (node (lf 132505178546321) (lf 116009617113108) (lf 132505178546321) (lf 132505178546321)) (node (lf 8523800631) (lf 1062927584632930318) (lf 8523800631) (lf 8523800631))) (node (node (lf 5704425491) (lf 1080980471888609364) (lf 5704425491) (lf 5704425491)) (node (lf 4362543145) (lf 954855485616947240) (lf 4362543145) (lf 4362543145)) (node (lf 1827019) (lf 950373882530496562) (lf 1827019) (lf 1827019)) (node (lf 3547567) (lf 936853181466918932) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 100065222328374) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 1080980466318344238) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 7674593206973476683784) (lf 7449927719) (lf 7449927719)) (node (lf 3424597) (lf 8781587017975575740452) (lf 3424597) (lf 3424597))) (node (node (lf 90068884532267570048622626) (lf 6715389545532692463640) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13758980235) (lf 9371864833728054919240) (lf 13758980235) (lf 13758980235)) (node (lf 62129856897103) (lf 1044925280483049484) (lf 62129856897103) (lf 62129856897103)) (node (lf 116559172468820) (lf 8707718980185845383210) (lf 116559172468820) (lf 116559172468820))))) (node (node (node (node (lf 1138821) (lf 927848735823216664) (lf 7674674293757002055728) (lf 1138821)) (node (lf 59926403915789) (lf 7822239225953552613400) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 116007603699720) (lf 1695823) (lf 1695823)) (node (lf 62129856946257) (lf 1044928579017981964) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7379454317793767399558) (lf 1144014371850010678) (lf 9003083069142965534782) (lf 7379454317793767399558)) (node (lf 1089973376418857106) (lf 837756398552432670) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134154714497220) (lf 950360687451242532) (lf 134154714497220) (lf 134154714497220)) (node (lf 16443449529) (lf 792723697592205332) (lf 16443449529) (lf 16443449529))) (node (node (lf 10330573028832560988180) (lf 1080947483117223960) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 138001260109995) (lf 819749694476828716) (lf 138001260109995) (lf 138001260109995)) (node (lf 12986944728738600517712) (lf 1098994320709419076) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522847) (lf 7674593222366639472676) (lf 3522847) (lf 3522847))) (node (node (lf 26940786663433) (lf 139647641436224) (lf 26940786663433) (lf 26940786663433)) (node (lf 7822338331541218279556) (lf 954863183003811894) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257833) (lf 7674674271766769500168) (lf 15638257833) (lf 15638257833)) (node (lf 3342697) (lf 8560081975002093977638) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1409359877) (lf 89620801388574) (lf 8781713125362212110384) (lf 1409359877)) (node (lf 61026184060971) (lf 1143997876692058136) (lf 61026184060971) (lf 61026184060971)) (node (lf 131405532717199) (lf 1098994316682887176) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192107185) (lf 1098976173398310924) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1171471) (lf 1144016570873266234) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 954849988864278558) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728663) (lf 950356289807319082) (lf 1728663) (lf 1728663)) (node (lf 1144052310303654074) (lf 828755793682972692) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10551960982613777367054) (lf 92368640786472) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 34638576148511) (lf 8855392013067104190508) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925315) (lf 936823494652559368) (lf 1925315) (lf 1925315)) (node (lf 3178801) (lf 6789194542823244169252) (lf 3178801) (lf 3178801))) (node (node (lf 101716168335525) (lf 116557897007188) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874309) (lf 8855392020763685584954) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 8707908112678497615880) (lf 15906726059) (lf 15906726059)) (node (lf 3391869) (lf 8560226090190170095654) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9597689991) (lf 92369916264488) (lf 8560226096787239862322) (lf 9597689991)) (node (lf 61027123585039) (lf 8855392002071987912728) (lf 61027123585039) (lf 61027123585039)) (node (lf 62128917192781) (lf 127557509644300) (lf 62128917192781) (lf 62128917192781)) (node (lf 16846315699) (lf 1044949469739221004) (lf 16846315699) (lf 16846315699))) (node (node (lf 97316511015049) (lf 1144024269602144328) (lf 97316511015049) (lf 97316511015049)) (node (lf 7010591510958326464662) (lf 92365419561000) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777877) (lf 950363986791481392) (lf 1777877) (lf 1777877)) (node (lf 140204578824383) (lf 855781789896425492) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1368227) (lf 94567664451628) (lf 1368227) (lf 1368227)) (node (lf 139650796044446) (lf 102261024309294) (lf 139650796044446) (lf 139650796044446)) (node (lf 16443580645) (lf 6493992579054663139336) (lf 16443580645) (lf 16443580645)) (node (lf 3178821) (lf 8707691955289546227748) (lf 3178821) (lf 3178821))) (node (node (lf 128104984289417) (lf 9371657641756916432920) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595131529) (lf 113256140750912) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 107756703088652) (lf 130307900154029) (lf 130307900154029)) (node (lf 107212988088350) (lf 6789203553321033809962) (lf 107212988088350) (lf 107212988088350)))) (node (node (node (lf 9740205152083657170950) (lf 107214866432046) (lf 8707908139066776682552) (lf 9740205152083657170950)) (node (lf 97318323159184) (lf 9371720695450234617886) (lf 97318323159184) (lf 97318323159184)) (node (lf 1080978823360086160) (lf 116011227922452) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2089207) (lf 6789140487533087719438) (lf 2089207) (lf 2089207))) (node (node (lf 2080579607) (lf 131954482479200) (lf 2080579607) (lf 2080579607)) (node (lf 101717107875993) (lf 7822320299542938452008) (lf 101717107875993) (lf 101717107875993)) (node (lf 2056395) (lf 1004407182856798264) (lf 2056395) (lf 2056395)) (node (lf 3326217) (lf 1062957271447273492) (lf 3326217) (lf 3326217))) (node (node (lf 88859811084653856798556166) (lf 100065222590518) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 1144046255204073518) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 6789167505832317108232) (lf 15638257831) (lf 15638257831)) (node (lf 3490135) (lf 9003056033251550101540) (lf 3490135) (lf 3490135))) (node (node (lf 102815948431499) (lf 7600833261072361553944) (lf 102815948431499) (lf 102815948431499)) (node (lf 1679437) (lf 9371873840927309676616) (lf 1679437) (lf 1679437)) (node (lf 69826438324303) (lf 792724797103849484) (lf 69826438324303) (lf 69826438324303)) (node (lf 131952335257712) (lf 9002893906963499352106) (lf 131952335257712) (lf 131952335257712))))) (node (node (node (node (lf 1138823) (lf 107212585041944) (lf 9002839867066505691184) (lf 1138823)) (node (lf 130304007577771) (lf 7379535382582227583000) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644900102929465414) (lf 950352988990685192) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856716849) (lf 828759092217905164) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2885787659) (lf 900827140340645946) (lf 9003074065242245660740) (lf 2885787659)) (node (lf 3422855189) (lf 954849988058808350) (lf 3422855189) (lf 3422855189)) (node (lf 778263) (lf 1044951123033391140) (lf 778263) (lf 778263)) (node (lf 1108019664322756792) (lf 882795691481792532) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12416393367) (lf 86871082647582) (lf 12416393367) (lf 12416393367)) (node (lf 1564735) (lf 837764095133827116) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 1062977069569114216) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 9002758795676143108132) (lf 3309861) (lf 3309861))) (node (node (lf 57727112241161) (lf 109960827240520) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 927843783054721082) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 9002839845076273135624) (lf 15638241449) (lf 15638241449)) (node (lf 3285391) (lf 8707664934791293583398) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 927848736225869854) (lf 7231952437086679138354) (lf 2483134469)) (node (lf 34637904994319) (lf 8855337958876459368472) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092566125297806) (lf 116009617113100) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177937) (lf 1044936275599491084) (lf 16175177937) (lf 16175177937))) (node (node (lf 9961448981879698046982) (lf 116559171977280) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101717107957927) (lf 1144001175227203614) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023623) (lf 1004407181917274154) (lf 2023623) (lf 2023623)) (node (lf 208915397443676) (lf 1062942977795899412) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 12819095695) (lf 918826692624613416) (lf 12819095695) (lf 12819095695)) (node (lf 69823216705567) (lf 837769590141796398) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 1098953083653816328) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 8560081973902582349860) (lf 3359031) (lf 3359031))) (node (node (lf 97318121824393) (lf 139647641436256) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485877828) (lf 918844280247222336) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846250155) (lf 9003074032256896827400) (lf 16846250155) (lf 16846250155)) (node (lf 3506557) (lf 8781695105466144456742) (lf 3506557) (lf 3506557)))) (node (node (node (lf 10134610055) (lf 94562295316515) (lf 8781713126461723738162) (lf 10134610055)) (node (lf 35737416622121) (lf 6346436652957855711262) (lf 35737416622121) (lf 35737416622121)) (node (lf 132505178595533) (lf 134154579509260) (lf 132505178595533) (lf 132505178595533)) (node (lf 958565) (lf 1071984262045827084) (lf 958565) (lf 958565))) (node (node (lf 11879456905) (lf 1144026468625399884) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651826838) (lf 819747495453573160) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777817) (lf 1044957720908464176) (lf 1777817) (lf 1777817)) (node (lf 3187075) (lf 855785088431357972) (lf 3187075) (lf 3187075))) (node (node (lf 3020234789) (lf 102264245534766) (lf 3020234789) (lf 3020234789)) (node (lf 1441187619047669808) (lf 116553870213166) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676933) (lf 7674584199774221926408) (lf 15906676933) (lf 15906676933)) (node (lf 3342661) (lf 8560145024297365651492) (lf 3342661) (lf 3342661))) (node (node (lf 8560118005452542083208) (lf 756688304577249304) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560226109437932765320) (lf 1080980466318344256) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307497500845) (lf 747687700647411724) (lf 130307497500845) (lf 130307497500845)) (node (lf 10939924526) (lf 9002812842170206535722) (lf 10939924526) (lf 10939924526)))) (node (node (node (lf 84122371432581) (lf 116561319460910) (lf 9003074058645175894072) (lf 84122371432581)) (node (lf 1080961228892078224) (lf 900806791724908574) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1728707) (lf 116012436029460) (lf 1728707) (lf 1728707)) (node (lf 16577880247) (lf 6789194530728616263694) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893319) (lf 711652313672171544) (lf 10268893319) (lf 10268893319)) (node (lf 101717040758936) (lf 918826689403387944) (lf 101717040758936) (lf 101717040758936)) (node (lf 794717) (lf 1062965522885083192) (lf 794717) (lf 794717)) (node (lf 3293453) (lf 1098992666072973332) (lf 3293453) (lf 3293453))) (node (node (lf 127005875298439) (lf 900822189719748666) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412128261) (lf 8855274924974350483510) (lf 46734412128261) (lf 46734412128261)) (node (lf 9076870068535266164902) (lf 8560054936911655288840) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408225) (lf 6494019617145101828134) (lf 3408225) (lf 3408225))) (node (node (lf 8633913990596238000266) (lf 9371720692151699734552) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928551661581) (lf 8855365009061525962828) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192090831) (lf 882796790993436684) (lf 132507192090831) (lf 132507192090831)) (node (lf 734173610880778264) (lf 9003056036550084984874) (lf 734173610880778264) (lf 734173610880778264))))) (node (node (node (node (lf 1204363) (lf 1144021517937393688) (lf 9002866888664269963312) (lf 1204363)) (node (lf 11879686309) (lf 8855274908481676066840) (lf 11879686309) (lf 11879686309)) (node (lf 100949364644899552838074382) (lf 1004400582565707784) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129454063665) (lf 1062946276330831884) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624500363) (lf 927848738104918074) (lf 8781713156148537688168) (lf 13624500363)) (node (lf 7852204069) (lf 900806793335734302) (lf 7852204069) (lf 7852204069)) (node (lf 103367511432038938879508502) (lf 1098994318561935396) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1007723) (lf 1071946878649925652) (lf 1007723) (lf 1007723))) (node (node (lf 2080595979) (lf 900806796556959774) (lf 2080595979) (lf 2080595979)) (node (lf 69823350956091) (lf 954857684640202796) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925349) (lf 74768132964360) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 7010528450110397169700) (lf 3227943) (lf 3227943))) (node (node (lf 31338833158153) (lf 954875280852942924) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503794375) (lf 1144016568389730362) (lf 15503794375) (lf 15503794375)) (node (lf 8855486620552901755048) (lf 8707718961494147710984) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3482023) (lf 8707691956389057855526) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 107212987695134) (lf 7674701316454277955634) (lf 4630814725)) (node (lf 25841409253391) (lf 918817893310365720) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523156041) (lf 122607358050316) (lf 44535523156041) (lf 44535523156041)) (node (lf 132506789224625) (lf 1044939574134423564) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 113810124955787) (lf 131954482479168) (lf 113810124955787) (lf 113810124955787)) (node (lf 101717107859607) (lf 7379472340983537303592) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 1044957720505810986) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529118) (lf 855780690384781332) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10671562897) (lf 1144006673993547816) (lf 10671562897) (lf 10671562897)) (node (lf 69823216607263) (lf 100062001020974) (lf 69823216607263) (lf 69823216607263)) (node (lf 7047258149) (lf 801715503818244104) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 7010564478907416199204) (lf 3350935) (lf 3350935))) (node (node (lf 101716705222821) (lf 6862900447727854010392) (lf 101716705222821) (lf 101716705222821)) (node (lf 128106595147973) (lf 1080973869248479296) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194667) (lf 1098956382188716044) (lf 7584194667) (lf 7584194667)) (node (lf 3408255) (lf 9003083055948826001446) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13356032135) (lf 918828892922937388) (lf 8707718987882426777656) (lf 13356032135)) (node (lf 62126769446957) (lf 756691603112132638) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178595473) (lf 1004407180038225934) (lf 132505178595473) (lf 132505178595473)) (node (lf 134706416615636) (lf 1099009158747635724) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 936845489248256136) (lf 116554675683363) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3825655849) (lf 7600896320263237877800) (lf 3825655849) (lf 3825655849)) (node (lf 1007691) (lf 950360688390766642) (lf 1007691) (lf 1007691)) (node (lf 3252619) (lf 1062950674377408532) (lf 3252619) (lf 3252619))) (node (node (lf 1026915284316102818) (lf 9664462894) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1441187619047669808) (lf 1144024264971190318) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15369543845) (lf 6272640657369000624136) (lf 15369543845) (lf 15369543845)) (node (lf 3457359) (lf 8781532974780047196196) (lf 3457359) (lf 3457359))) (node (node (lf 32438747504683) (lf 7822176175558769311768) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 7600977402648716738632) (lf 1663051) (lf 1663051)) (node (lf 1067481769849749676) (lf 828752495148040204) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 10939924544) (lf 8560118005998136262698) (lf 10939924544) (lf 10939924544)))) (node (node (node (lf 110512261111941) (lf 139651063988270) (lf 8707746012778725933118) (lf 110512261111941)) (node (lf 7717969971) (lf 6863008537417445982238) (lf 7717969971) (lf 7717969971)) (node (lf 64327135043605) (lf 129756532932628) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023669) (lf 7674674275065304383502) (lf 2023669) (lf 2023669))) (node (node (lf 10671546503) (lf 819738704729260056) (lf 10671546503) (lf 10671546503)) (node (lf 12819325107) (lf 1144006672785342504) (lf 12819325107) (lf 12819325107)) (node (lf 794719) (lf 1044957721847988286) (lf 794719) (lf 794719)) (node (lf 3375385) (lf 1071986461069115412) (lf 3375385) (lf 3375385))) (node (node (lf 8486322021408760414342) (lf 1080966174814896186) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747322053) (lf 954863182198341686) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282160193960349040680) (lf 7010555456314998652936) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3514795) (lf 7674611237864660615206) (lf 3514795) (lf 3514795))) (node (node (lf 26941055131661) (lf 954846689523777560) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323595) (lf 1080976068271931468) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773452495) (lf 1071947978161569804) (lf 140203773452495) (lf 140203773452495)) (node (lf 837759151089598488) (lf 6789203556619568693296) (lf 837759151089598488) (lf 837759151089598488)))))) (node (node (node (node (node (lf 90119) (lf 900827138058944536) (lf 9002812845468741419056) (lf 90119)) (node (lf 26941055082509) (lf 819738699360550936) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756332400842) (lf 1144046255204073568) (lf 129756332400842) (lf 129756332400842)) (node (lf 1144046262788341966) (lf 855777391849848844) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 6198790635083801870468) (lf 927848737836482614) (lf 8781695118660283990078) (lf 6198790635083801870468)) (node (lf 837769598262853778) (lf 837756396404949022) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098997070630109380) (lf 1004399484933111844) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007257) (lf 9003056021156922195982) (lf 2007257) (lf 2007257))) (node (node (lf 31337759285257) (lf 927825095786348568) (lf 31337759285257) (lf 31337759285257)) (node (lf 16845856939) (lf 94564442816556) (lf 16845856939) (lf 16845856939)) (node (lf 2089183) (lf 950373883738456132) (lf 2089183) (lf 2089183)) (node (lf 3408159) (lf 6567788577942053109796) (lf 3408159) (lf 3408159))) (node (node (lf 22542605918217) (lf 116557896908864) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377247941) (lf 8855355989767643299894) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175145191) (lf 7674647250169005228040) (lf 16175145191) (lf 16175145191)) (node (lf 3178857) (lf 6789194543922755797030) (lf 3178857) (lf 3178857)))) (node (node (node (lf 7158066364012550996100) (lf 878301993499017246) (lf 9002947953457562779696) (lf 7158066364012550996100)) (node (lf 26941189349415) (lf 954846689523925016) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967695) (lf 1044951121154342920) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312604388730732592) (lf 1044932977064558604) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1207006484530044938) (lf 107214866743354) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 31339772796967) (lf 8855355976573503766558) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777815) (lf 1004407181648838694) (lf 1777815) (lf 1777815)) (node (lf 17114816699) (lf 1062940778772611092) (lf 17114816699) (lf 17114816699))) (node (node (lf 10551960965571011592206) (lf 1080950781652107294) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956079) (lf 7822320301741961707564) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990887) (lf 801715503818178568) (lf 1990887) (lf 1990887)) (node (lf 3244331) (lf 8781415881189735350308) (lf 3244331) (lf 3244331))) (node (node (lf 57727649128457) (lf 113259362123854) (lf 57727649128457) (lf 57727649128457)) (node (lf 1646665) (lf 8855364999165921312826) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 8707800026287440527368) (lf 16040960235) (lf 16040960235)) (node (lf 3187075) (lf 8707718977986822127654) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 107213658374184) (lf 8560172053591711318066) (lf 1006706695)) (node (lf 34637770711055) (lf 8855364980474223640600) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192783) (lf 122608297689100) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846332147) (lf 1044942872669356044) (lf 16846332147) (lf 16846332147))) (node (node (lf 927828394321764486) (lf 954873085252239432) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 100617327796375) (lf 819747494782418984) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288921) (lf 950357389721616432) (lf 6510288921) (lf 6510288921)) (node (lf 17114816751) (lf 1071953475719790612) (lf 17114816751) (lf 17114816751))) (node (node (lf 352291) (lf 918828891647868972) (lf 352291) (lf 352291)) (node (lf 105015844192414) (lf 918836583665713198) (lf 105015844192414) (lf 105015844192414)) (node (lf 7852564517) (lf 1098953083653881864) (lf 7852564517) (lf 7852564517)) (node (lf 3506497) (lf 7231952429390097743908) (lf 3506497) (lf 3506497))) (node (node (lf 128104447385737) (lf 7822131139562495524888) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 1080976068271767616) (lf 114912455598217) (lf 114912455598217)) (node (lf 110016382146554406048989228) (lf 97859890479116) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 13086605347) (lf 8560081977201117233194) (lf 13086605347) (lf 13086605347)))) (node (node (node (lf 40134926082057) (lf 100066497314862) (lf 8560226100085774745656) (lf 40134926082057)) (node (lf 132503030833321) (lf 774706001621647390) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080978823360118984) (lf 116009885581332) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7986798647) (lf 6125057700878335901710) (lf 7986798647) (lf 7986798647))) (node (node (lf 5704458261) (lf 1144030864524427348) (lf 5704458261) (lf 5704458261)) (node (lf 4362543129) (lf 92365419708456) (lf 4362543129) (lf 4362543129)) (node (lf 2056415) (lf 1044951123972915250) (lf 2056415) (lf 2056415)) (node (lf 3178761) (lf 1062953972912341012) (lf 3178761) (lf 3178761))) (node (node (lf 30239724216359) (lf 900819990696493110) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 1144030862041055278) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 8560036922513145774088) (lf 16040927463) (lf 16040927463)) (node (lf 3490133) (lf 9002947946860493013028) (lf 3490133) (lf 3490133))) (node (node (lf 90068884478223274941366282) (lf 774702703086764056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772278987) (lf 7822347338732888768584) (lf 15772278987) (lf 15772278987)) (node (lf 69826572574799) (lf 1062939679260966924) (lf 69826572574799) (lf 69826572574799)) (node (lf 116561319952468) (lf 9002866885365735079978) (lf 116561319952468) (lf 116561319952468))))) (node (node (node (node (lf 1204357) (lf 954852741401444376) (lf 8560118009296671146032) (lf 1204357)) (node (lf 11068532859376786292772) (lf 819738701508034584) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 61028331806735) (lf 122604673466376) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856946225) (lf 1062942977795899404) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7379454317793767399556) (lf 102265520652346) (lf 8707800059272789360708) (lf 7379454317793767399556)) (node (lf 3825623077) (lf 8855274911780210950174) (lf 3825623077) (lf 3825623077)) (node (lf 729159) (lf 1004403882979688484) (lf 729159) (lf 729159)) (node (lf 1908953) (lf 801730896981164052) (lf 1908953) (lf 1908953))) (node (node (lf 10330573028832560988168) (lf 1143997877900525592) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1126004372998078634) (lf 7822239236948668891180) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401457348696) (lf 1062965524495695952) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178789) (lf 8560036937906308562980) (lf 3178789) (lf 3178789))) (node (node (lf 57727649128487) (lf 918844284810657864) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412634141899923931268) (lf 8855392018564662329398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175145189) (lf 8560117987306438590472) (lf 16175145189) (lf 16175145189)) (node (lf 3178861) (lf 8707655927592038826022) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2483101701) (lf 107212987432990) (lf 9003074054247129382960) (lf 2483101701)) (node (lf 34637904994343) (lf 7527172385566955733016) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405532684431) (lf 14160134156) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194345) (lf 855785088431357964) (lf 16175194345) (lf 16175194345))) (node (node (lf 43432789794827) (lf 109964249595968) (lf 43432789794827) (lf 43432789794827)) (node (lf 93696104730989123407855638) (lf 8855392005370522796062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827015) (lf 1004399485335765034) (lf 1827015) (lf 1827015)) (node (lf 1711434936395595868) (lf 855777391849848852) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 86441664369572064459407374) (lf 819747500822282280) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705591) (lf 9371900847131911159852) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990851) (lf 1044909887320064008) (lf 1990851) (lf 1990851)) (node (lf 3211569) (lf 7010555471708161441828) (lf 3211569) (lf 3211569))) (node (node (lf 92919941079177) (lf 1080980468466057300) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120437257) (lf 9371900854828492554298) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846282987) (lf 8781695088973470040072) (lf 16846282987) (lf 16846282987)) (node (lf 3416479) (lf 8707800042780114944038) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134560903) (lf 107213658783784) (lf 9002947954557074407474) (lf 10134560903)) (node (lf 1450033) (lf 9371900836136794882072) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 127558314950668) (lf 62128917192777) (lf 62128917192777)) (node (lf 9224480056519836713138) (lf 1062963868517138444) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697059465) (lf 927853686511222860) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651925158) (lf 1080956277062221864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368537) (lf 1004407182319927344) (lf 14564368537) (lf 14564368537)) (node (lf 9408965512754617893054) (lf 936846584397053972) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1400995) (lf 1080958478233501740) (lf 1400995) (lf 1400995)) (node (lf 139650796011678) (lf 1080966172666970158) (lf 139650796011678) (lf 139650796011678)) (node (lf 15638241477) (lf 6567779555349635563528) (lf 15638241477) (lf 15638241477)) (node (lf 3195205) (lf 8781478931584518651940) (lf 3195205) (lf 3195205))) (node (node (lf 6789194545579406164104) (lf 6346436649659320827928) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107668971721) (lf 1080977167783411776) (lf 128107668971721) (lf 128107668971721)) (node (lf 132507057823949) (lf 127550328307724) (lf 132507057823949) (lf 132507057823949)) (node (lf 107213659177000) (lf 7231925411090868355114) (lf 107213659177000) (lf 107213659177000)))) (node (node (node (lf 9740205152083657170948) (lf 13086752814) (lf 8781695115361749106744) (lf 9740205152083657170948)) (node (lf 131953275011240) (lf 819741997224280094) (lf 131953275011240) (lf 131953275011240)) (node (lf 1080978823225868432) (lf 122608297689108) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023655) (lf 9002749776382260445198) (lf 2023655) (lf 2023655))) (node (node (lf 3691192343) (lf 139648916504672) (lf 3691192343) (lf 3691192343)) (node (lf 12416639145) (lf 9371846801737359360040) (lf 12416639145) (lf 12416639145)) (node (lf 137453853360330) (lf 950367285863284792) (lf 137453853360330) (lf 137453853360330)) (node (lf 3178765) (lf 1071964470836232212) (lf 3178765) (lf 3178765))) (node (node (lf 88859811120682653817520134) (lf 1080963975791640630) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55530505183301) (lf 837769590544482358) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911047) (lf 7010528434717234380808) (lf 16040911047) (lf 16040911047)) (node (lf 3490139) (lf 8781713118765142343716) (lf 3490139) (lf 3490139))) (node (node (lf 837764100167843978) (lf 7822194189957278826520) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 59928820162629) (lf 8855392028460266979400) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438291535) (lf 801731996492808204) (lf 69826438291535) (lf 69826438291535)) (node (lf 131954482741360) (lf 8560226092389193351210) (lf 131954482741360) (lf 131954482741360))))) (node (node (node (node (lf 1204359) (lf 1080953530968047640) (lf 7231979457584931782704) (lf 1204359)) (node (lf 11611234469) (lf 7527109335172172431384) (lf 11611234469) (lf 11611234469)) (node (lf 100948774286038799349235726) (lf 950356287525617672) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722695761) (lf 855780690384781324) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2885804043) (lf 918836589504331834) (lf 8707908152260916215888) (lf 2885804043)) (node (lf 7852154917) (lf 86867861569566) (lf 7852154917) (lf 7852154917)) (node (lf 974919) (lf 1044957720103157796) (lf 974919) (lf 974919)) (node (lf 2056315) (lf 936838887815544852) (lf 2056315) (lf 2056315))) (node (node (lf 12416393353) (lf 819742003264143390) (lf 12416393353) (lf 12416393353)) (node (lf 35738356244535) (lf 900814488306450476) (lf 35738356244535) (lf 35738356244535)) (node (lf 876647) (lf 1062977070374420584) (lf 876647) (lf 876647)) (node (lf 3326245) (lf 6494019616045590200356) (lf 3326245) (lf 3326245))) (node (node (lf 31339370061861) (lf 1080973871396290632) (lf 31339370061861) (lf 31339370061861)) (node (lf 5302198343) (lf 954865381221597242) (lf 5302198343) (lf 5302198343)) (node (lf 16175145161) (lf 7231979435594699227144) (lf 16175145161) (lf 16175145161)) (node (lf 3342703) (lf 8781451911086266007590) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630618117) (lf 954852741804097566) (lf 7674674294856513683506) (lf 4630618117)) (node (lf 61027123601455) (lf 9371846792941266337816) (lf 61027123601455) (lf 61027123601455)) (node (lf 8781650092566125265038) (lf 116009885581324) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177905) (lf 1062950674377408524) (lf 16175177905) (lf 16175177905))) (node (node (lf 9961593105863866925062) (lf 116561319460928) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101717107957911) (lf 774711497971826728) (lf 101717107957911) (lf 101717107957911)) (node (lf 1630359) (lf 950367284923760682) (lf 1630359) (lf 1630359)) (node (lf 1711434936395595868) (lf 1098971775351734292) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 999903581552427150) (lf 954855489643642920) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 34638307647519) (lf 100059853537326) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315726437) (lf 6789041405042750504968) (lf 7315726437) (lf 7315726437)) (node (lf 3359035) (lf 8707655926492527198244) (lf 3359035) (lf 3359035))) (node (node (lf 128104984289447) (lf 6198817661073102192664) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135164195684672269221896) (lf 927851479636181056) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15772246187) (lf 78066667864076) (lf 15772246187) (lf 15772246187)) (node (lf 3539325) (lf 9003056034351061729318) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11208351879) (lf 94568939257900) (lf 9003074055346641010738) (lf 11208351879)) (node (lf 62125695688745) (lf 756691601904173086) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912858316945) (lf 1004396184921784334) (lf 114912858316945) (lf 114912858316945)) (node (lf 958549) (lf 1099005860212703244) (lf 958549) (lf 958549))) (node (node (lf 14026940553) (lf 954876383787122766) (lf 14026940553) (lf 14026940553)) (node (lf 9076653868811560468630) (lf 7600878305864728363048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 1071972721602969648) (lf 761931) (lf 761931)) (node (lf 3195139) (lf 882806686598234132) (lf 3195139) (lf 3195139))) (node (node (lf 88255274378863047984037892) (lf 9664200750) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047669808) (lf 6442975278) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676901) (lf 8560027915313891016712) (lf 15906676901) (lf 15906676901)) (node (lf 3424585) (lf 8707718976887310499876) (lf 3424585) (lf 3424585))) (node (node (lf 8560118009301034123400) (lf 7379454317788934766616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262138234951729288) (lf 1144030862041055296) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080994218402152652) (lf 765702099425329164) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 13087408174) (lf 7010591503803715354666) (lf 13087408174) (lf 13087408174)))) (node (node (node (lf 92918464454789) (lf 10939531310) (lf 9003083065844430651448) (lf 92918464454789)) (node (lf 1466419) (lf 954849988058660894) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 122609505796116) (lf 1990867) (lf 1990867)) (node (lf 17114783975) (lf 6789203537927871021070) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282175639) (lf 756688309945958424) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 7822347321140702724136) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 1071972722139840568) (lf 6241820749) (lf 6241820749)) (node (lf 3326221) (lf 1062977062656868372) (lf 3326221) (lf 3326221))) (node (node (lf 819747502366670982) (lf 918836588229263418) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 97926681079912863791333380) (lf 9371783759039157452854) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 8707628889501600137224) (lf 1908841) (lf 1908841)) (node (lf 3440993) (lf 6789167522324991524902) (lf 3440993) (lf 3440993))) (node (node (lf 1053944578863022218) (lf 837753097467314200) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827939109294114947140) (lf 954875277631717452) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192058063) (lf 936839987327189004) (lf 132507192058063) (lf 132507192058063)) (node (lf 878288798956634136) (lf 8781713122063677227050) (lf 878288798956634136) (lf 878288798956634136))))) (node (node (node (node (lf 1335435) (lf 756694358199435294) (lf 8707746005082144538672) (lf 1335435)) (node (lf 130304007577765) (lf 9371783742546483036184) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858300615) (lf 950360685572194312) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488510992464) (lf 1098975073886666764) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 111062084075659) (lf 954865386523361338) (lf 9003074085033454960744) (lf 111062084075659)) (node (lf 7852204053) (lf 8855337962174994251806) (lf 7852204053) (lf 7852204053)) (node (lf 1777875) (lf 1099000915631702052) (lf 1777875) (lf 1777875)) (node (lf 1007675) (lf 1098968476816801812) (lf 1007675) (lf 1007675))) (node (node (lf 3959676955) (lf 918821195066474526) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211759) (lf 94564442964012) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990885) (lf 738665108095467528) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 7231889378995314442276) (lf 3309863) (lf 3309863))) (node (node (lf 57728185999397) (lf 112159850496076) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490512007) (lf 7600959380553625829434) (lf 13490512007) (lf 13490512007)) (node (lf 1925227) (lf 8781505937789120135176) (lf 1925227) (lf 1925227)) (node (lf 3506545) (lf 8781478932684030279718) (lf 3506545) (lf 3506545)))) (node (node (node (lf 11074084997) (lf 1080953531370700830) (lf 8707718984583891894322) (lf 11074084997)) (node (lf 61026049810471) (lf 8855355973274968883224) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750412365) (lf 116010422517772) (lf 53331750412365) (lf 53331750412365)) (node (lf 16174948529) (lf 1062953972912341004) (lf 16174948529) (lf 16174948529))) (node (node (lf 113810124955783) (lf 139648916504640) (lf 113810124955783) (lf 113810124955783)) (node (lf 135802102669479) (lf 7822194198753371848744) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288981) (lf 1062965521945559082) (lf 6510288981) (lf 6510288981)) (node (lf 14093884496544902398014) (lf 882802288551657492) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1253521) (lf 94567664042028) (lf 1253521) (lf 1253521)) (node (lf 105015911309471) (lf 1080963973643681838) (lf 105015911309471) (lf 105015911309471)) (node (lf 7852630117) (lf 828737101985120264) (lf 7852630117) (lf 7852630117)) (node (lf 3375425) (lf 7674647265562168016932) (lf 3375425) (lf 3375425))) (node (node (lf 97318121808009) (lf 711652308303462424) (lf 97318121808009) (lf 97318121808009)) (node (lf 110514274869385) (lf 1144024264971190336) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194637) (lf 90162369560588) (lf 7584194637) (lf 7584194637)) (node (lf 3473791) (lf 6567833617236861780010) (lf 3473791) (lf 3473791)))) (node (node (node (lf 7305658333200028598407) (lf 918841537910636588) (lf 8781505964177399201848) (lf 7305658333200028598407)) (node (lf 62126769446953) (lf 7822176178857304195102) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178579145) (lf 1071979316391034894) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523800691) (lf 738668406630416398) (lf 8523800691) (lf 8523800691))) (node (node (lf 12013723795) (lf 116559172075604) (lf 12013723795) (lf 12013723795)) (node (lf 3825655833) (lf 9371783751342576058408) (lf 3825655833) (lf 3825655833)) (node (lf 614427) (lf 950363986925699122) (lf 614427) (lf 614427)) (node (lf 3293443) (lf 1071957873766367252) (lf 3293443) (lf 3293443))) (node (node (lf 8412490009117514285188) (lf 131951059927086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926222979120) (lf 927853678659469358) (lf 175926222979120) (lf 175926222979120)) (node (lf 1892455) (lf 6494001586253917896712) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 9002893903664964468772) (lf 3211601) (lf 3211601))) (node (node (lf 25841543503883) (lf 756688306724732952) (lf 25841543503883) (lf 25841543503883)) (node (lf 5302231115) (lf 7822338331533634011208) (lf 5302231115) (lf 5302231115)) (node (lf 1080994217999302828) (lf 855774093314916364) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 13087408192) (lf 8707691958588081111082) (lf 13087408192) (lf 13087408192)))) (node (node (node (lf 92919001391241) (lf 837769597188259894) (lf 8781532989073698357310) (lf 92919001391241)) (node (lf 102816619585683) (lf 819741997895434270) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726248130400632900) (lf 1004393987374891044) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896633) (lf 8560117990604973473806) (lf 16577896633) (lf 16577896633))) (node (node (lf 12282224791) (lf 837753103238774808) (lf 12282224791) (lf 12282224791)) (node (lf 12819325099) (lf 94562295332908) (lf 12819325099) (lf 12819325099)) (node (lf 778319) (lf 1062972120357503038) (lf 778319) (lf 778319)) (node (lf 3408153) (lf 1099008059235991572) (lf 3408153) (lf 3408153))) (node (node (lf 1035927981061849222) (lf 1144016569598197818) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840344261) (lf 100062001102902) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807456308923179341512744) (lf 7674638242969750470664) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3539297) (lf 8560054953404329705510) (lf 3539297) (lf 3539297))) (node (node (lf 59926672416811) (lf 83569326538776) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871749) (lf 8855392031758801862734) (lf 130305886871749) (lf 130305886871749)) (node (lf 9372026984762366017742) (lf 1098969576328445964) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 878304192119652376) (lf 7231925414389403238448) (lf 878304192119652376) (lf 878304192119652376)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918823944382414872) (lf 7010591507102250238000) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 7379517368183718068248) (lf 59926672416805) (lf 59926672416805)) (node (lf 129756131049668) (lf 116007603634184) (lf 129756131049668) (lf 129756131049668)) (node (lf 1974385) (lf 882798990016725004) (lf 1974385) (lf 1974385))) (node (node (lf 7379382255801213173892) (lf 100066497658934) (lf 9003056047545201262654) (lf 7379382255801213173892)) (node (lf 1089973376620322978) (lf 7527109338470707314718) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 118761551708356) (lf 950357388916310052) (lf 118761551708356) (lf 118761551708356)) (node (lf 2007225) (lf 747687700647411732) (lf 2007225) (lf 2007225))) (node (node (lf 10330428896601853558792) (lf 954846693550620696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015911276715) (lf 1080958476085477420) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826975) (lf 1044957722250641476) (lf 1826975) (lf 1826975)) (node (lf 3473695) (lf 6789149506826970382372) (lf 3473695) (lf 3473695))) (node (node (lf 57727112241189) (lf 9664462912) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747289221) (lf 7822347328837284118582) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789404873) (lf 8707664918298619166728) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211625) (lf 7010555472807673069606) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1089541) (lf 837759151492251678) (lf 8707908134668730171440) (lf 1089541)) (node (lf 34637904994347) (lf 83569326686232) (lf 34637904994347) (lf 34637904994347)) (node (lf 131405532717255) (lf 1044957718224109576) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192107241) (lf 1062947375842476044) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887797121270128132100) (lf 1080966176089964602) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 65425170178103) (lf 927828391100006430) (lf 65425170178103) (lf 65425170178103)) (node (lf 1728711) (lf 1062965521677123622) (lf 1728711) (lf 1728711)) (node (lf 16846315707) (lf 792726996127137812) (lf 16846315707) (lf 16846315707))) (node (node (lf 10551960982613777399830) (lf 1144001176435408926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956063) (lf 927836087681400876) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892547) (lf 828737101985054728) (lf 1892547) (lf 1892547)) (node (lf 3309867) (lf 9002776810074652622884) (lf 3309867) (lf 3309867))) (node (node (lf 57728185999369) (lf 1080977169931173966) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 9371873833230728282170) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 8781587002582412951560) (lf 16846266603) (lf 16846266603)) (node (lf 3219847) (lf 8707745999584586399782) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 900827139132686376) (lf 8707746006181656166450) (lf 2617319431)) (node (lf 61027123585063) (lf 9371873814539030609944) (lf 61027123585063) (lf 61027123585063)) (node (lf 53331750395977) (lf 116011630624780) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662515) (lf 1062957271447273484) (lf 16443662515) (lf 16443662515))) (node (node (lf 927828394254614662) (lf 109964249792584) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015642742935) (lf 837761893560336424) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973286937) (lf 950360688256548912) (lf 5973286937) (lf 5973286937)) (node (lf 17114816703) (lf 1098975073886666772) (lf 17114816703) (lf 17114816703))) (node (node (lf 417827) (lf 927836090902626348) (lf 417827) (lf 417827)) (node (lf 139650796044470) (lf 927843783054671918) (lf 139650796044470) (lf 139650796044470)) (node (lf 6778560549) (lf 6125057697579801018376) (lf 6778560549) (lf 6778560549)) (node (lf 3522881) (lf 7674674287159932289060) (lf 3522881) (lf 3522881))) (node (node (lf 101716705222793) (lf 711652310450946072) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107668906181) (lf 1144026463994478656) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057873101) (lf 101158828015628) (lf 132507057873101) (lf 132507057873101)) (node (lf 89620399390744) (lf 8707655929791062081578) (lf 89620399390744) (lf 89620399390744)))) (node (node (node (lf 9740205152082650513412) (lf 107214597963822) (lf 8707800052675719594040) (lf 9740205152082650513412)) (node (lf 132503030833297) (lf 7822194193255813709854) (lf 132503030833297) (lf 132503030833297)) (node (lf 941365585509941392) (lf 116010288283668) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13798732086116386390070) (lf 6272631653468280750094) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 5704425477) (lf 1144030866671910996) (lf 5704425477) (lf 5704425477)) (node (lf 3825541145) (lf 1080956277062369320) (lf 3825541145) (lf 3825541145)) (node (lf 1728715) (lf 1062965522482430002) (lf 1728715) (lf 1728715)) (node (lf 3211529) (lf 1071961172301299732) (lf 3211529) (lf 3211529))) (node (node (lf 88858040197222780681601030) (lf 927841588460765238) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 131948912312366) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 8707610875103090622472) (lf 16577798375) (lf 16577798375)) (node (lf 3539285) (lf 8707908128071660404772) (lf 3539285) (lf 3539285))) (node (node (lf 90068884532266470469812234) (lf 7379472332187444281368) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893197963) (lf 927851480844189768) (lf 13893197963) (lf 13893197963)) (node (lf 69826572574767) (lf 1098968476816801804) (lf 69826572574767) (lf 69826572574767)) (node (lf 10939924576) (lf 7674728333653995716650) (lf 10939924576) (lf 10939924576))))) (node (node (node (node (lf 1335429) (lf 954870333587488792) (lf 8707691961886615994416) (lf 1335429)) (node (lf 97318390292645) (lf 8855256894083166552088) (lf 97318390292645) (lf 97318390292645)) (node (lf 61028197556239) (lf 950349690455752712) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856913489) (lf 1098971775351734284) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1138699) (lf 107214866481210) (lf 8707908145663846449220) (lf 1138699)) (node (lf 3825623061) (lf 9371783745845017919518) (lf 3825623061) (lf 3825623061)) (node (lf 974937) (lf 1004407181514620964) (lf 974937) (lf 974937)) (node (lf 1908921) (lf 828752495148040212) (lf 1908921) (lf 1908921))) (node (node (lf 10330573028832560971784) (lf 756691608480841758) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1532077) (lf 819749696624312364) (lf 1532077) (lf 1532077)) (node (lf 1585320401457348688) (lf 1098994321514725456) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195173) (lf 8707610890496253411364) (lf 3195173) (lf 3195173))) (node (node (lf 31338833174537) (lf 927851484065415240) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670170696942895236) (lf 1080963973644025910) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789388489) (lf 8707691939896383438856) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309933) (lf 6789203551122010554406) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4630585349) (lf 900827138461597726) (lf 9003083061446384140336) (lf 4630585349)) (node (lf 26941189316623) (lf 7600959361861928157208) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297862) (lf 116009482878988) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194289) (lf 882806686598234124) (lf 16175194289) (lf 16175194289))) (node (node (lf 43432789794823) (lf 112163272884288) (lf 43432789794823) (lf 43432789794823)) (node (lf 93696104730989123407757334) (lf 9371900839435329765406) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023647) (lf 950357389318963242) (lf 2023647) (lf 2023647)) (node (lf 208915397509228) (lf 882798990016725012) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10671546511) (lf 837761899331797032) (lf 10671546511) (lf 10671546511)) (node (lf 34638576082975) (lf 1080958476085887020) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990819) (lf 1062924286097981448) (lf 1990819) (lf 1990819)) (node (lf 3326257) (lf 7231916400593078714404) (lf 3326257) (lf 3326257))) (node (node (lf 128104447402149) (lf 1144030863249358932) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 1080966172667281466) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 9003056017858387312648) (lf 16040943819) (lf 16040943819)) (node (lf 3441021) (lf 8781587019075087368230) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11208302727) (lf 1144006675268616232) (lf 8707908135768241799218) (lf 11208302727)) (node (lf 35737416622125) (lf 1080947480969609240) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396716465226540220488) (lf 129756532932620) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2007157) (lf 1098992666072973324) (lf 2007157) (lf 2007157))) (node (node (lf 11879456911) (lf 112163273048140) (lf 11879456911) (lf 11879456911)) (node (lf 9076653869361651925142) (lf 1144006672784932904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777865) (lf 950367285326413872) (lf 1777865) (lf 1777865)) (node (lf 2089201) (lf 1062947375842476052) (lf 2089201) (lf 2089201))) (node (node (lf 1466531) (lf 1144008873016803372) (lf 1466531) (lf 1466531)) (node (lf 1144019321196298398) (lf 1144016568389681198) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15638241445) (lf 6789140484234552836104) (lf 15638241445) (lf 15638241445)) (node (lf 3227973) (lf 9002839860469435924516) (lf 3227973) (lf 3227973))) (node (node (lf 8560118009301034123428) (lf 6715371531134182948888) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443769540) (lf 1144027563506122816) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507057823917) (lf 129749619998732) (lf 132507057823917) (lf 132507057823917)) (node (lf 94567664025635) (lf 8560090984400371990570) (lf 94567664025635) (lf 94567664025635)))) (node (node (node (lf 84122371432583) (lf 109964249595950) (lf 9003056044246666379320) (lf 84122371432583)) (node (lf 131953275011216) (lf 837756396002197534) (lf 131953275011216) (lf 131953275011216)) (node (lf 696403) (lf 116011630624788) (lf 696403) (lf 696403)) (node (lf 2023607) (lf 8707610878401625505806) (lf 2023607) (lf 2023607))) (node (node (lf 3691241495) (lf 139651063988320) (lf 3691241495) (lf 3691241495)) (node (lf 12416639129) (lf 7600977385056530694184) (lf 12416639129) (lf 12416639129)) (node (lf 6510321749) (lf 1044951124375568440) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 1098986069003108372) (lf 3195149) (lf 3195149))) (node (node (lf 100616656707719) (lf 1144014370574942262) (lf 100616656707719) (lf 100616656707719)) (node (lf 55531042054213) (lf 7600896327959819272246) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911015) (lf 7231889363602151653384) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 9003074047650059616292) (lf 3318163) (lf 3318163))) (node (node (lf 1053944578930204834) (lf 774702705234247704) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 44535388872717) (lf 1080973869248675912) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438094895) (lf 828753594659684364) (lf 69826438094895) (lf 69826438094895)) (node (lf 139648916652158) (lf 8707800044979138199594) (lf 139648916652158) (lf 139648916652158))))) (node (node (node (node (lf 1335431) (lf 1080971123154092056) (lf 8560145030894435418160) (lf 1335431)) (node (lf 130303739125925) (lf 7822257240352062128152) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465358) (lf 1004399483054063624) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695729) (lf 882802288551657484) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476787339) (lf 918841538850160698) (lf 8781695128555888640080) (lf 11476787339)) (node (lf 7852154901) (lf 1144001175226941470) (lf 7852154901) (lf 7852154901)) (node (lf 581655) (lf 1062965521542905892) (lf 581655) (lf 581655)) (node (lf 1040507) (lf 1044925280483049492) (lf 1040507) (lf 1040507))) (node (node (lf 972878684850667656) (lf 837756401773658142) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35738356244527) (lf 918828887084367916) (lf 35738356244527) (lf 35738356244527)) (node (lf 106994141370981130044981282) (lf 1099005866588143720) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 6567806592340562624548) (lf 3162407) (lf 3162407))) (node (node (lf 26940786647049) (lf 1144024266179592264) (lf 26940786647049) (lf 26940786647049)) (node (lf 6912860231) (lf 102261024358458) (lf 6912860231) (lf 6912860231)) (node (lf 16175145129) (lf 7674701293364533772296) (lf 16175145129) (lf 16175145129)) (node (lf 3375473) (lf 7674674288259443916838) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2483200005) (lf 954870333990141982) (lf 8707691962986127622194) (lf 2483200005)) (node (lf 61026184060943) (lf 7600977376260437671960) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092016033906830) (lf 122606955347980) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175145169) (lf 1071957873766367244) (lf 16175145169) (lf 16175145169))) (node (node (lf 113809185431691) (lf 10939531328) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015777091751) (lf 6862963506918730334248) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023575) (lf 950373881993625642) (lf 2023575) (lf 2023575)) (node (lf 208914994790492) (lf 801737494051029012) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1302681) (lf 92368641196072) (lf 1302681) (lf 1302681)) (node (lf 69823216672815) (lf 927841584031383598) (lf 69823216672815) (lf 69823216672815)) (node (lf 7852597349) (lf 7674485120582419595272) (lf 7852597349) (lf 7852597349)) (node (lf 3391803) (lf 9002803831672416895012) (lf 3391803) (lf 3391803))) (node (node (lf 128105521160359) (lf 6346391613663047041048) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485877768) (lf 954873077803057216) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9224444023324234301610) (lf 801718802353078284) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359103) (lf 8781713119864653971494) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13355835527) (lf 94562496806956) (lf 7231979461982978293816) (lf 13355835527)) (node (lf 62126769446959) (lf 6715371534432717832222) (lf 62126769446959) (lf 62126769446959)) (node (lf 132505178595529) (lf 1004399483456716814) (lf 132505178595529) (lf 132505178595529)) (node (lf 16443662549) (lf 1071986461069115404) (lf 16443662549) (lf 16443662549))) (node (node (lf 114910844559497) (lf 113262784675918) (lf 114910844559497) (lf 114910844559497)) (node (lf 1515577) (lf 9371765736944066543656) (lf 1515577) (lf 1515577)) (node (lf 1007709) (lf 1071979318672736304) (lf 1007709) (lf 1007709)) (node (lf 3219847) (lf 936849882931986452) (lf 3219847) (lf 3219847))) (node (node (lf 95119098552453) (lf 109960827043886) (lf 95119098552453) (lf 95119098552453)) (node (lf 175926223028280) (lf 139646432968750) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443547845) (lf 8707601867903835865096) (lf 16443547845) (lf 16443547845)) (node (lf 3391821) (lf 8781505953182282924068) (lf 3391821) (lf 3391821))) (node (node (lf 8560118009301034107016) (lf 7527028270378879615000) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443769480) (lf 131948912312384) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080994218402152620) (lf 792723697592205324) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 107214598701110) (lf 7231952432688632627242) (lf 107214598701110) (lf 107214598701110)))) (node (node (node (lf 110510650499205) (lf 13087014958) (lf 7674728344649111994430) (lf 110510650499205)) (node (lf 3959873587) (lf 86867861422110) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 127557509644308) (lf 1728659) (lf 1728659)) (node (lf 17114783927) (lf 8560090969007209201678) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671546515) (lf 774702708455473176) (lf 10671546515) (lf 10671546515)) (node (lf 11585104751532957909018) (lf 954855486422417448) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761941) (lf 1071979319209607224) (lf 761941) (lf 761941)) (node (lf 3293455) (lf 1071984262045827092) (lf 3293455) (lf 3293455))) (node (node (lf 1035927981128999074) (lf 954865385248292922) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 97926681115941660810297348) (lf 918834384642506806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129453998121) (lf 8781415865796572561416) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473761) (lf 7010528451209908797478) (lf 3473761) (lf 3473761))) (node (node (lf 1417261) (lf 83567179055128) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 8855392030659290234956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735759) (lf 1044926379994693644) (lf 140203907735759) (lf 140203907735759)) (node (lf 107212584632344) (lf 9003074050948594499626) (lf 107212584632344) (lf 107212584632344))))) (node (node (node (node (lf 1597579) (lf 89620801241118) (lf 8560226095687728234544) (lf 1597579)) (node (lf 15906250925) (lf 900803493190172696) (lf 15906250925) (lf 15906250925)) (node (lf 131405666967755) (lf 1004403881100640264) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577312605488510992432) (lf 828760191729549324) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1206988890263601156) (lf 102261024309283) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 7852040213) (lf 9371846796239801221150) (lf 7852040213) (lf 7852040213)) (node (lf 1827033) (lf 950352991003951142) (lf 1827033) (lf 1827033)) (node (lf 8523833403) (lf 828753594659684372) (lf 8523833403) (lf 8523833403))) (node (node (lf 3959644179) (lf 927828394321231902) (lf 3959644179) (lf 3959644179)) (node (lf 35738356211743) (lf 1080958476085624876) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876163) (lf 747672307484426248) (lf 1876163) (lf 1876163)) (node (lf 3326247) (lf 7674611236765148987428) (lf 3326247) (lf 3326247))) (node (node (lf 57727112224777) (lf 1080976070419546188) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503843527) (lf 900822186498523194) (lf 15503843527) (lf 15503843527)) (node (lf 7449976939) (lf 7674728314962298044424) (lf 7449976939) (lf 7449976939)) (node (lf 3252619) (lf 9002839861568947552294) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 1080971123556745246) (lf 8781505960878864318514) (lf 13221568645)) (node (lf 34637770743823) (lf 9371864807339775852568) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843434573) (lf 116010825220108) (lf 62127843434573) (lf 62127843434573)) (node (lf 8892402629997261095088) (lf 1071961172301299724) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 711647915559436422) (lf 139651063988288) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105015642841255) (lf 774711501327269928) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385289) (lf 1062972119015325738) (lf 5973385289) (lf 5973385289)) (node (lf 14093884496544365527102) (lf 936845484885409812) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10604445840) (lf 819749699845537836) (lf 10604445840) (lf 10604445840)) (node (lf 140200551866551) (lf 1144014369366392878) (lf 140200551866551) (lf 140200551866551)) (node (lf 7315693637) (lf 936823494652624904) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 8707664933691781955620) (lf 3408193) (lf 3408193))) (node (node (lf 128104984289445) (lf 7379409281792660979736) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035271) (lf 927853678659469376) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584194605) (lf 91262015406092) (lf 7584194605) (lf 7584194605)) (node (lf 3506559) (lf 6789194546121779052586) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1122313) (lf 94568939520044) (lf 9002866893062316474424) (lf 1122313)) (node (lf 91882494649641645491191848) (lf 756691605259616286) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 114912724066449) (lf 116009482878996) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986896951) (lf 828740400520003598) (lf 7986896951) (lf 7986896951))) (node (node (lf 115460667523219) (lf 116554675683395) (lf 115460667523219) (lf 115460667523219)) (node (lf 35737953558569) (lf 918826688061112360) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007643) (lf 1004407182454145074) (lf 1007643) (lf 1007643)) (node (lf 3318163) (lf 1098979471933243412) (lf 3318163) (lf 3318163))) (node (node (lf 1026913085091496068) (lf 139647641436206) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1597507) (lf 954875276826345518) (lf 1597507) (lf 1597507)) (node (lf 7449944167) (lf 6789149491433807593480) (lf 7449944167) (lf 7449944167)) (node (lf 3244369) (lf 8560226089090658467876) (lf 3244369) (lf 3244369))) (node (node (lf 58827026571307) (lf 9371702677753190219800) (lf 58827026571307) (lf 58827026571307)) (node (lf 13893214411) (lf 918844281589432392) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 882795691481792524) (lf 1957999) (lf 1957999)) (node (lf 109964250185800) (lf 9002839863767970807850) (lf 109964250185800) (lf 109964250185800)))) (node (node (node (lf 110511187435657) (lf 100066497396790) (lf 9002893917958615629886) (lf 110511187435657)) (node (lf 133603213631667) (lf 7822239229252087496734) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762089264516544363790356) (lf 950352990869733412) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023657) (lf 9002839848374808018958) (lf 2023657) (lf 2023657))) (node (node (lf 12282159239) (lf 83572547911704) (lf 12282159239) (lf 12282159239)) (node (lf 16845889723) (lf 918828887084220460) (lf 16845889723) (lf 16845889723)) (node (lf 1040479) (lf 1071979319612260414) (lf 1040479) (lf 1040479)) (node (lf 3424537) (lf 1099009158747635732) (lf 3424537) (lf 3424537))) (node (node (lf 1384489) (lf 109960827043904) (lf 1384489) (lf 1384489)) (node (lf 112713432342661) (lf 1080963973643763766) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282128667113555558440) (lf 8560081958509419560968) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3195235) (lf 8707628905994274553894) (lf 3195235) (lf 3195235))) (node (node (lf 24741897609229) (lf 1080947480969199640) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 1080977167783559246) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144046262788374758) (lf 792726996127137804) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 89620398735384) (lf 8560090987698906873904) (lf 89620398735384) (lf 89620398735384)))))))
set_option maxRecDepth 524288 in
private def p26817 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5646b881e91afa153c6d18da50c2e1674299885b1b3e00d404983f321e6171212fc25f0da7051c36b82f50621097e0bf814703d235f40fb82151ae2097c6c581ab0386358c8668da30ac208846958da50126168429a861721aa079212fc25f0442369212fc25f1b520a7469f425f842a35c40fb87911b0a34ac04985a102fe051c36b82f503d235f40a48647050e43840f287210da61cac12f8afe8f2308546b881f7028e1b5c13b82211a56369404985a1222635c40bf81e90356070c6b190cd1b4615840b4910d03c91b8637087908f1b1e9438b4147828a35c410a81471b0a05143c68d7082b308540ac46d783d235f40a486d721d607dc88a815aa1d71b5c0a490eb0aaa08840ad50eb8dae216c6cf81491b4a16740ac82151ae2445c0af80271a56024c1f990eaa22f1b5c36f8da902b208546b8859d1b4a14f442d8d9f03d235f42a78da30c2e34ac855c09307e636740f3485b829201042ad815e8e4714f41b0803507e619541bc41598dbe36a46d281e91afa052486e815b02b2367c28c80091a56102469f83f3052e0a7442d8d851b160acc0be459d9b4a05242ce85a11ae2085485581588dbf36940f481490ab2056c0af8027008234ac6cf87230dbe168488b47238e46369236fcda50a7e0fcc2e2878f0dbe1bcc0538093222f08546b846d78dae361488b91128e4735f430b86831b451c6e39187168db71b6c38d51178dae361469f82970d0e36a288acd2b0aaa08246d251139b160a3c69f442d86ca015c216856d07451b5e36b8d3ea2230c046b8510f8b42078a87fc5d521c7169c2d484eca1c335c46be90cd044e0afc6cb425f835e0afc6d18d970c2e0d4412f50d78e2e1e9439541738a6200940b98531004a19e407f82d28daf1b5c6b882150f1907ae00d81eb05151e360a481610a361474180828b003607ca0b0c14902c2002c0068301051614a40f946d783d235f436b81fb1a551b5e36b82a30f1a43646d4829d1b16070c6d181d903d206ac8668d6302fe35f486b85551b4a168430b81e30e421b4c3958260a1af15840a48161001a009c02082891a56367c29490d707d60fcc2ed8da4a1b305242ac864702c20034144478d83b205fc0f48d7d03ee1e346c581ab0386358c8668da30ac208846d285a10a6a185c0f190d58e421c8e36987850af51b5e0ec817f03d235f4391878d0dae362a3c6c1f702fe07a46be829d1b5208846958da5012616840f387210da61e143c68aff035e368c29a86170b8a0fac1f98d9f220a0e942c04aff85ae1a0c0ea47238e46362c14e8aff1b511c8e0ec817f03d235f436bc1ab0386358c8668da30ac205a438c86d70e4634ac04981fb03c12bfe0bf81e91afa05242ac864702c200340088027008243946958d9f05f6024c0fd8d97044e078439087230da61b5c395871921aa358c0d581af1b16368c1a8825f15fe181c30b83eb21fd43560b4855d0ac62bfc2988da707e616946d241e98292086c8708d8b1a7e0a3c86c829d21c636146b88da902fe06a40df8647028a15646b18da302c2158400690e5051234ac17a82fb0546365c86a816903d2443638c910b8f4e1c8a87cc1a90292442c0ae85190a3643e2885c009001605e429181f0a1c7086c86e8d9f0292056c87181588c5716ac0f841e9812607a42ce85a30b42369c6d2862b0bad435611c8d71048e091486a510982920582883d0fb0dd917760a485dca20b0d8c020855b0719440e1b180410ab60e3a880c3070c0943fe2ec8da4a1fb05242a7815aa1f71e9439050f982f2004c0f850f7894a0b4a87ac3e3080943ce05390f18f1e43be3b786f2a1db132424450eb83ce439e8738720a1d31bc43a7c79f0e9d439e3698afea1cb191c14550e18376052486e8d9f21c2056c871cd3f1a56009c00583610292146c29985550ab236946d483f308f60de43a786db0de207c46b880930406029a870c1bb21bf05240ac50dd829201042ad815ca1b71e7c38850d99a7e43646c581bb02b6056428d8559001636a40f982970602361286cc28f053a36146d483010ab2191c145800d02c1435e0498aff0da61c5c390816903c20a8c13b82f5050a361257fc6ed014d216e6b1885b049a2bfc866822f0462435669b8da7012e434e2d881f09b3b171439087a50f19177617d8285050e003428e81608bb3176428d85dc9b070514024823b02d503163dc87028187030c00980c49af7011c2b0816a9adb35b46ce8d7b0482360a6cec22b044e36726b6cd691aee08d46b650d1813613b2867c9e101ca2c0a866cd631afa08946b850bf8c7a09c26acc18d0302355269ccd391a8a0a4c6ac4d39852e0a5469c43c78a0642fa1ddc3c7077612e2621cc43188a12e2865d0cb0c36186483550cba01a185480743d98d521a9c29843d387b212841e950c98292156c0b045ad8b5e16b427650c789a2045a862c7730b071eb43b045818b06144c2c050c38f5a1dca249c49909261af2860c50307320f7c2288430a17f0e6421a50bd87be100285dc6a50c960a2a85ccd5d1af206446bf46058b6207d2301c6050a46180a85bc7030f721bea85ac677069542ce35e90b18e121dec3df50af8cf214c2856c1f10b6616d4276475d8e9a1e9c3ae50ab801607c2854c0f702690a8613b82a0a14f0c7c85150a589f612f4277850ca14703bc09350a1898a142284fc14102a9) (q (ReplayFast.packedGroup 6 0x1a8c3508530958311d4350864c8e131c248aa8358957b141435283410d992aee05c8430956f2afc27986cf158224a48a3917b027204f43ba8a53139a1e8c26280eb0dfe2adc2268abb099e45f255bc929027a273455f8ab709962af489bc65522492ade3678ac1226e2ada8bec2e5021603948bc8abc956f24a409c8a53228e2afc279917b0d9e2adc560448586f612128bdc4fb214a143455e84bb22f311c4244517788aa0f7c20151758a92175a8b9c3db080d45c62388484a2df1dec3bc50b7a16e042a046c0fb073a12e2045c08b001202328b6c6a506212ade3bc877b0e8a1e743358505228e0d641ae831306320b5c55b86930d4a15d436685df0c4545ae248850ca2d30394240516784ae0d6a8b2c69d0d61458e2f386bea2bb13fc8ae51618f721dc288fc4ff223d457e3818126a2bb14343b887b9223f1c0c3db911ea27b13fc89e5121898211bc890515ba14a45661ab91578ef245563bd8744a2a71a5c852914922a31dc48a7c7b90f6d453627f866306421af28a5c7712149452627f866306721af28a3cabf2232273426284f309f6193c28687730ef21eb43bd87ab0e8a1ac434b8ac315720b941ae86cf226e2b028a2c4c50a19450e35e91418f6e1ee439e8356a27f0c9c280913d89e6365c89187ab091e1eb43b9850ca277047434e850101de09dc19582f70e6e1eb43828126a273198c1909122a26f095c55a513587320f5a899d0c30d6144c63d687aaa24b130423784ef224944be2808319023a049a892c0e5224944b63b2877b0f661ac2895c6b121864292894c27705ed1d8e3d18762a24f11bc25e912589024314852512389fe1a5c6cb86bd0f561eb43dd51218902042c37ec7610f5a1bf288fc12709321af2861d0c30f55446e23886590b5a14c288cc13d1251444e18f9113222b0b641ab51138a021cf439f87b90f5a1c0c3d590a709be1ac2888c64f0d61443e3bd8708a2030d5c875c703219b1ee439e4da981ea19dc1674d978d2e1ac20aac03b02a91e9626484868e2f0dec24342bd80ce1c5c3d286e483c3052c6cb82bd097215c40f04d97829605dc6b1c66d21d534de2a885da800b0014695cd8b028e354c14c8d3e984714a42eb41b58ad606d43694c21813210a405f805309711d4604a823b03c91c8631782708d1704cc1a24213899e166434941e180b605e20bdc09703e105a61b083f306f100160bd82b31ac60ac46cb816905ea00140a783011ae208e434581e11b4a34ac0a38d530282365c6b18239221e1c843d29113222907860a38d53028234ac019821303c21c9c379c76f0de6027a345c1690d1634aa0bdc1471aa605ec88a814f0c8e0a22388c76f0ea11a2e0a38d5303fe4442109c08f012635c4109862a8b3b053c28e828882f705a40a38d5302f60c04866417b828e354c69f803702d20a0c00a82f5000a053c0a08c211846447c18082fb060635c46cb859d053e36a469b8da5221e1c943cf871102aa05fc344868b1b4605ec6d3c1871ac534de10f85510cb61a2c24384ed1b3a16a42ed459d8472358c0d8817482d335f40a781471aa6050488d82a305620acc6cb8d63223244046d1853b0ac2061c0aa870d0f4a1c5c0b68169009208e41238d371ae216746d35101a2021a246d45101828e44046a9511d8126027a88acda922030a7c69f50cd9ae207fc6954d7d83ee0c4212fc39d0049078e04980a6836f0d8423d8376800b35f40a38d53000a06046b1817f0566053c0cc825e800b35f400290cd05ea0acc0a781471aa6445488e817502fa06dc2b78da31b4e14ec88881471aa605040fc822b0b4644040f1511d8566445e0a780150511445617a82b3029e1494323817d1b52015469b9111028e354c2a28141045207e404a81e122031c943cf8711222d433600282b3029e4334292911502f943360a782b3050d00166be814f1ac6001411790cd046208b469b8da71b2e025c88040059afa051c6a98141000a1e94386911d222e447e0a38d530a8a36a40a38d530a761a246d15117a22e055288cc1471aa6445e0198d2a800b358c6be80052231059e048809e800b1c8438b814f028e354c0a082a3222e059c28a8563000a01246d38d37223a07946b885b1012e0c040fa511d828e354c1028d2aa2331c846be814f028e354c69f911d2232051c6a9911f03f2444288fc2f5028e354c0a081e3222144760a38d530e421c5c6b18d7d028214540b5800522360bd4888814103f2078288dc1471aa634fc0a79119850e191c14f8da8a22f051c6a9814105460acc6b1818102d1445600a8284a227358c0a38d530e1a00cc2a0909f030e368c0c186891b1543ce26484b88cfb0eec2cd417b8566052c323867d0512005406e817b21d715c425c50e78b4a175a377c7a70ddd1b5636a8006a1c315542eb50d58abe18442bd4d9f86c2150c23d83789b3b0ff42764701821a1b8e371870095ff13ac202415f8292153c0af47918aaa1cae0a4815e87230d8c1c846df80b612e236bc5650b3505662d0814501260fcc0ac46d380aa05e22cec0970c09097e0bb856b1b4507a62ac815b8292056a0accd9d03c9051e12f86d303ee051c6d482210dbd051e12f814902b2057c69f8d2b004e003436981f710b6367c0a386d705ea07a414b8d85050a085411090e11ae236942ce809307e6439c0f241599a561b4c0fb825f0aaa) (ReplayFast.packedGroup 6 0x154c1da838d07260e541fe8431163142a601f8486a14f03fc028c051097135ee1c291709ab30f5c1e991c307260dec58c8b1707ba10f420985ef15f91ee607c80248f5b0f4c8e1836906f647023d3c4fd22e51e8632b911a8f3f13f48e247958a7e42aa3c9c4f3225513ee27d917c8f1713ec8b54783829a42b23c0c4c522bd1dfe277912682b3080c0ac41558a8e0552046c50701191d460a1875082d314fc0b4477b831635620f5c01d03d51dbe0c98d7a82531404094451189f614420b5c14302d507960a281e483cf05140f3437586c20dd21bbc36106ed0de61b08378882b13f420a448188de120223ec46f08f9143e27d850e8d7b13fc35e412d8a0204b2092c501024904ae280812a8d7f13fc35f46bb89fe1aea361c4ff0d85106e27e841a883313f420c441389fa104a20bc4fd082d13863bd84e089371dec24d40078f3e001a36cc7a70db11b563d386d48e9b1e9c3a6470f8f4e1c3a3abc7ad0ead1ca63d687288e6b1ee439a473b8e761e523b6c73b0f151d4e39d87528def1dbc37b46e98ede1ba2333c7930f42199a28bc7810a2d1dae3c185168db31dfc28b44e18eda138224dc76b0935001e36c80069b3f15840b6c14302d9142627d85089b0b03bc093c501024d354e262850b89f6142a183c30703de14a40f68ac180360a2a242c4c909091b0627f86c08f57140485347a588e21e923d1c0391b3d05ee0a6817a8da7052c3694779829e43923b0c14f217518160a6860487130d8c1c4438f86c60e3a326c4750c99037e23b80de82bb05240ae417d829605f20f6c14d03d905e60a5817882ef052c0bb4175829605d2245c4710915121e238848687d30d9c1f4438b86c60e2a1c6c363071910c6281843087470d941d141f5829a07d20f7c14d03dd07ce0a681f283e305340f844338a0610ca217c503085d10d62818434886f140c21b46cd8a0a1b320a3c1471aa51d260028d848517053c1454289829e0a22142c14f05090a1e0a782868e670cf488c47178ce22b020dac14b0369083e10790f88a1b141c854447f899e165434942afa36e27941578942826b141c09a42af963a131427d8703055e2c5403282e709e647243a442af88fe16542678b1d098a13ec3678b2109e61a5c28687730f5a1eac1578b1b091311c48888488855f2c7438182e708de131427d84f30a1a1dcc3d687710f72133c1578b0b0cde46c48b446ffa352042a23fcb1f163a1c0c23f8b1b05ce472426284fb09e614343b987750f5a1e8c3ab86ff09e611c426784c5021a017c24487a50e2e1a0c8df447fa38e2c7c58e86d10a0a11fc21c844508962c6458b839907be101421784030aa617e42eb447f81d61c0c23f82e7237511fe58f847f0e0642943bc877b0f3a2c7c22f8b170b7a1ccc0d391a288ff1c0c85287790ef61e743b987ad0ec213bc23784c50e6604140d381a108fe18941b485b90b7a102458b51cf81ca042a8e6c39b097146de58e82d713ca1ccc58d8b1d236e472e23886870911472607591c7827229928dfcb1706d2470c22591bea38b049426e8414a37b470c58c83d707aa117c1b491bd162d470e1cc845907ad470658b91bf963246f62de83dd07e9428626284fb021a461c85051bb898a1c0485251b987be10128dbc4cb1636279416b87328e031c043be4733898a429407287750f461bfc08580eb14ca04e44a142af8e6603b433182aea36b0a7c69e51698ec245a23a4c10d0e921bfa8d9c503073212e28d8c64f0d2546be1e084b8855f0abc57e51ad88f633628d5c3690b7210228d4c0ed1615469e19a8afca34b1d643d951a3834218928d0c4fb0a19467e28080eb024d0ede22083b6a33b43341aa519b8e7a0d623aac7a30ea9466637f87a30e820d5a8aed15d0922123c85951738c3a104c2dc91729577141c1cc84591575465e237847ea32b139c25c43b7872a0eda8c9c44b089a111458b8b1521822c6236ec0070ede1b728a2c5012289434e0a690d2a32303ac0854b0986462c22851c5010672428a8c7c0b115f91d96280833521451d663bd87648c571ee43ac410f829a18aa083c10f0922041a157c337055d12162388484a31b11c438b479b8efa1d1c1ae47998f361e628c5c253064a0d6a85ccf8b034e42e2157c165055d44062809100a2f70c64075916386ae43ac8975147a2621cfa859c4ff2165450e27f9142a233141c07e813494a70f7c27642cd89f613cc34b8a5285970b2c25b82cca16742cc09350eda1d60d6a039c425018501be039806f00492b0e23890ec8e6f1eb439b4abf8f721cca3b4c7b90ed2126a55cc6710cea14c255bc4df22911d263d187750a191d1e3a48746956b1ef43adc79b0eb5294e35e91510a191c0e3818abe939b0394084492989fe0cec8b147b7853a0422284c4c3089a1422381cab9156e2b0c27f91471252294c1939119139a1314075917d0d2e13cc8bd87710f721c0c3db812b0d7e2ad411b82e506b5462623a84ec925304e4494516b8e7a1d143dc877b0e061de48b58126a28b4514075877d024e1c2e3a4870aa30f1dd48c2c7a30dfd460e33686690a6146061ab869f023a1cf488fc7b9223d44068808126a2ff1eb43d586b2a2fb1cf43a287b90ef61c0c3bc812709b214328a0c32122824532866d0cd0f6d2ade55b8ab8a2bf13ec08e850b0ee21ee4075832f22bd45868b08702a2ab))) (q (q (ReplayFast.packedGroup 6 0xc7c07791e189f60d5a3d2c45f01b50e0e1c187a4a3bf133c2ca83cea3af03b432a91d6a3bb15ac0be51dba2621ac28ecc097004916ee2dd8666a1c316ac8704b15962a10628ebc2dd2241475607291d385ba042a8e8ca650ee1473e2298432a3970d9c27651c989de142a2fbc5f7085d471e32a9164a38b16d404d81f0a2bb0474199869f22b9470e8748374a38305740048178a37f46fc4f684c5165146fe26084bd13dd46f63a98714a37717ec2fc8530a36f0e8c25c51b1a15204928d4d16f2341469e35286cca3470e6421751938f6645bc287518f88c21012326c6690c9945f627784bd088e0dac3d65173a2ee0f7c8b5c38f0aa610128b4c05502f942f622990bca24f0cfc366511184fe193287cc4a1096a045a872c6630f4d164e2c98530a1930f7c21b50c589a60bc408b50bb8ab60e42855c75b0eed42a624b84148a2f10f428b49438cd20a1a030c943027a0182851d0a903ad356622b885296431d541da4b1b89ee039458d4b1f81fa19dc1a182ce963b05c433c857288cf0fe42334b1b8caa120258cc67706861b3258bc04b010d2c563ad87068bcf179c35f4b0b807e102237ec6fd020d2bf61f08530956f137c35e4a65818a453c4f2cab7214524a6298885987ca17cc217406180c2250a1b9c33906e6452242ac5ad08560fa2429c39908611ee607682dd02191b662bd86d90f0d1d9e2a885d68dc70f84276450181fe1ee21b9c7bf06e3443c09542afa18a11f2084c08110a9018658e84f313ca13140308439055e0dc458c850110b22c7c2cb8853162a111c58b83df06e6017c06484330bbe17dc590869723421dc43ba914f230a1aec24c810886e72c742798371163201841578859163e165c4298b15088e2c5c28089e5098a0f7c157859710a609a4030843913ca04e48bb8a6501b6101407580ab0b9a2bf43718b1b070e44240eb82ed06e62c2c37d8335018a04aa371c369055e11e48cb838f0ece0104371837303ad21668c9844d01922c5442ac4cf0b32470a280c50300c210e4157885510b2140458f859710a62c542238b1707be45dc4948405019201d42e6843108660e3c250839f139b1e848bc492987be0abc2cb826900c210e48bb84050b9a42ec58d84cb22f20e1c88488578d0e075a429c081099e470a280c061089a112c58a8501162d0dc64f284c500c210e41578441087a2c5458b808101c20dc41b48b1b0a02465c2c1877323411406157808100c210e41b885008f5b465c2c187730a1503de07b80248f4f1a5c35e43a7899e16641d383d48f3f15d4349476b8aae0e323b4c3df085d1bfe1ee84148dbb03dc06f46d58b5a1802333c6dd0ed5190607591ce8bc7010486445e1818a45a228bc3dd0825140685d8b1a874f12cc3494373855e279416b82ed0dfd0dc61bd80e0854f0fec27640e18b320f4a030c9e50272299458e80eb098a0e9c06a80e11636018436a40e1874e036406a8b1d09960384153848686df1a5c49442a793ca2c5c2788d530ee61d5c26582af06d20a9c882836f163e165c8b5436f89e2354c3b991310eae449a153c4cb055e118c2cc83b9237a2c7a070c3a713ca2c74262813914ca03ac22f8455162a2c641ca85110ee2031431590e480c327942628b1b09de354c3b887730eea160c8c28061162e0dbc07091111629038631580c508de27940758501055e05fc42b8853074a118c22c84cf0b320f5458f8b1907260f743cf87690826011405680e1232e1204085837106e61904153436f963627941b490f880c327942778d530eee1e643ba91850ee6160c3b8862b018a11bc26280eb0a02215c429845f08aa118458a8b19163e018403183950f3e1da405690bb232e1204085836906de0ebc32087a7054f178c2f285e10a2e199c3b582a70dba04648cf43a793ca2c74262813914ca03ac15783a7139a132c3d68b1709e2354c8508775230a042414c9179090e051c32c803f01020e323d6c9e5163a132c85584c5055e1eb406480811ab2121a8afc3e3004942ae26287550eea14426acc369162a42ac1da8405072a0f7c58c47ad963a04e453282af0f5a165c134915e939b279458e84c5027229940758b1b0dab13bc6a98775230a2732003c0070de10e9e4f28b1d02722994157805f0daa165c13483a71636132c8af8b1709e2354c3b8862b1ab2121c26582af04d2165c882916ba396075a6acc4cb1ab21b3c590515f8996121c06d89e5098a03ac1578387070a44240eb82ed1616457c8b4c7710a21457e05580c5234e04aa1d3c9e5098a0e9a36ac05f13ca2c74262813914ca1b5426585110ee61d5c89887ad090e2c5c2788b1f06d2449a895c66f0d25449e2de911b87ea136c35947ad963a27942628b1f0a221dc43d68b15027229940759127223645dc58c5127963a2c7c3d68b1513ca04e453280eb0ee2446c58c83df080a140c1c284710bae169c6ce511b8c5603141ca90e48f5b132c15789e50b320f4c1bd8b1709e2354c3b987570f591b564f284c516360e9e2778d530ee21dcc062862b0b061b5458a83a7162e44461b590f981ca465a1d3c9e50daa2c5407590bb232e0da41d39177163243968c7879ea17703944f246d580be279407582af02fe215c42983a5099e16648e183d707a62c641c983690f3e465c05680af01c300ac07080670daa1b9a856c399079d42ae58a8369007e) (ReplayFast.packedGroup 6 0x3c340cb8d64a5070d8c1b284d107a94a0608e927f866649f635e926b8932049a466c67724d5230e466843d088e230a466c8cd0882230293dc4cd090d49e61b1836500fe13441e8527788b649ca93ace131c6a07f4701527386ce0d942fb52719a9635fc79981851f15477e1b1836523bd49be2658486a4db134c23983650cde49ae07a84b8a0bb03f4169503fa0ba3d5c146903ea4d322bc1b588b4816f02dc1f384308d6f115c85645938b16164a357c6af09ae1ada932c5bf0c41498626b84df228930469308c10a38315ac0d4854f238133fe1218cfe99e307b40f7800b24c91dbe0a1876e982330446785267a3fa15ea932c51b02b933f63cd90a4997f323c25684af0962127c67e8c4298a332fc61b820118a132fe0ff820b197d32666188c8104063262931c0cf018549862b58176a4bf004c0f8406f909a212c037525d823a467a92dc5970da1496603386e90e2533f61058cfca49f07ec91a4273839618ec1394c958a0a18f43684c278a0a18d43684b2387e62c8a608cc11184e065c64a4c118332304224ac3dd0d2e1252678cc85182e067c6694247848e2a5a66bc33316d9056629f8158999316840f24c5d8a0e3174664833b06622a12664c5050a0e2a5c1978b9a982306946084cc18ade05da62ed24f18b9328e19d8b9a9943167c2e24c7d864e0ce459a4c5d8a0a141c62e8b4f064e29ba62ec5050a0e0c6418d8a78983f33c463e8c1f1992060c0cd8c5c98fb33c40bf8c85191a06240d08c7d14ae304260fc17f030206540cb8ca314ae307a62ec17f19e2328452b8c1698ab013c0bc4a61809e05d252bc04f048315ac0bc42378a0e090411b8a5506722b12120c5050a0e2984567833515ad08de19d833714ad08d611a8c550496330211ac241047e317202accd7046e08d402a4237846e333266bcc5d19fe08cc66b5257864e0c8418d8a7a8de71bcc38952558a0a1b42929c4c323a1491619c832d150932961a582ce98af011c922424786562e6a02ac24b048e315c02a8ca0846f08dc1188c5b00aa3292928c56f02f1493e2828507064a0c8c18b8a8ea49b011c0b646038a061414301524b8b460792924c6110abe15f2923c049049249162b1816aa48714144af52418b9614c291fc0970c09472625e91c8a2c345840954ae195ca2b8421e8adea47b15f43b6871ea05f15bc36940558a06141c04b8055018d33c68178cf119920664646502fa05e334c0ce8c84a05f06540d18c9485570aac80d8fc9048240ba91dcf4f20de0664809508ba11606740cd8d98a1173d4c0d38d50a10f3d4c14d908685570aac845822b1fc90aae11382351ff10aa615584990551022626784d3011148e601a837521d2028291bc02d213d48d6049872ca46700cc84f50d7a20a0e3401f81d68e5b168c11582610e5a0792117c0490ac208bc13090d702d5144e28985150b8948be03386eb8ea61baa81ac093044a07925f9c5ef0d7d10561ca84410829105e2f48445082d2fa69178ed71e8e0a4c81a4be197d22f842208bf2a4630a641478f28a45f48bc76682991e7948be146828f1d2948b69168299051e3cfa916cf4b052640da5edc44b17b52f7e21f844317bd2f6e222844d17b52fa621e844717d148ae2d285d49de33bc47b0829920cd17d62fa839f085d0e161ef84530b9a0e1420040bb817602721e5c3cb0a9a00fc1c750ab8986110428547bd8986144235dc0552415125622285e50f7a1aec24784950a1642ac20947bd8f7a1efc3ad916f082612342855229a0ce402c30b90649aab48a47a48f0d031e3552914d2290306066c6b252299b1a06147cc4f398f321dda6aec3ab17c1352e6a58199031a06946a34d4b9a96067c0c38d5c9a973ce46a55227830e06347964037806e00ec0198dcaa44b113422388d0a44708247f1522183f6387a81ccf271ede07f479b4f419bce3dbc1048f369e73064c7814f17837a437a768ced11e2e08040ff8e269e2f3cfc1018dd89da33f4478b820b1c013b267648ed1200207e479f4ed183fa08047944ec99fa23ef41038f169d1b3b247688f41053a3a32768c29b05323b42764d0391d920a7c79c521fa43e37640fc8e10a43f07fc0fd8f28a43b38047de82051e2d486e2aa815aa2d315bc8b45219882e1354285521789e2142a90ac4f10896142a909c0bd01760092908c041090d483e293852b0c01483628d8600a41705f433a856f0d99482619a80b1025547468e891a087ef0fdc3b9520788d6463423452058a1a04d425a80fb0862480e1f38024a31b13248c643978b520fa203ac3970ccd01c603a80710049480626291a0a3ff147414351fd8eda1c528fdc4a5096a0f528fcd1611aa51dfe32a877ea37b46f41ba51f78afa019c8fac6e90f1147ce1ee8416a243039489040f781f603da896c5bd0d3a1aca885c0e522152c561f484ec825b2c5409644e189c21eca890c4f7224112068968480a3e31a8c36647af9c3a07fc7e44763a1b61bc2398c4c109ee195458d87630f5e4592150c731054147be0fc82051c1d45462ac9108a16f03ac85b919e8ad3135c8d043cd8d82454428543bf879a0efc25c45678ad2159c25c43f78eae0fda8f6c27712d547ae2288402869f141c282834ea3d303b408551e789e646828cbc36b232d47968d28d96a3af002c0f8510b89ee475a398c7590e611cb6885872ca3c7)) (q (ReplayFast.packedGroup 6 0x1aca9cac69d09e6479c9c9d0c30d654e461918950a71f430c384538d89de11f2599c31916654e2e1ef933d086d4e262df86b2a70f02ac8e7c3df239d0e16238850307be114c2fa838494a7140c52951b18c56031426f84db23614e161c38486a69b0f7c228934ca7071d343c34965a31a2592585cb0b010d4e061979144a6ff0f7c22891a2a6fb0f7c2fd9188a6f7140c2fa9188a6f302c44af531fa31a265a1c2c385263d216622983df0bea140c1cc8859231217341be90bca31314c41ec91889aa71dc46a952198e0e03143ad8771243117de22d85f6a6ef09f406f5371889a4dc26d1cda31ebe06147d55375888a2ed29b9c39f09714afe22592be976711342258bb2a6e311045e6536f8aa60e429b6c32f13ed4dae42d848aa6d30dac52451278cee449a9b3c25b06b14a9695289ff049e27c29b1c44d26c54d962268510a6c71dc43de5295a52a121a28bc3950f7a1dc43158516a6c346a43a2517388aa45ca9afc323064e2cfa9aec0ef063e04aa9adc14f02960b52599c31f1665495e19392569e733ce43115359890a28528b3c32322cd4d5e3848060a6ab154c2a89170825b110c1ca80b102594d4e2028bfd8aa6175a5d2cbbd06762d425d0c5230bad2e765ce844d08822e925cecb9d088a2e825f2cbe5089a11045fe4be597da11145f25351a18642aa096c32f0bd204b29a7c5b924ea080c1048fbea61f13dc987534d86f6100a8a2c4f322894a9e27992a6a2d745ac201534b8a3e00929a4c32306b12cce1918b32a35746ac357534787be1154202531ba6361dca9a2c74706b12c462e185bd16214d0e12683588e1316fc35741278e12049a901c3230162095c901534191f2095c485533f86f649ea99ec4a709d94cee31f83cb08114ce63c5933784ae0d62590cb210ee94cd618893338ba21012998c90108862412997c25b24c94cb619382cca23713e488d532b84ba0d7237fc43d0dfd4ca612b895899af0ce466b53278cf24732992c677067e469a991c0f505d6045a4d2c39908b22692863c0f501060bac863532189f2459236dc6db0de14c76193931ca63f0f64276531d8646280212fc36504bd4c6e89886aea633096c1ae53178676255298ac5530a920f3a989c32f16ad4c4636284eca61f039424050d18d2e1a745cd4783a1a21e0a986c76f008e0af257ccaf904ae096c5824af996ce093c5974acb95f22d9c12e8aca95f3094c12b8af8a61709641ae530989f2170c983c357220245fe39f84df22fd4c1619393048ceb19d43664b3b86460c7c59d530586462da28f9c43f016247ca981c09b09d94c0604083d6a5ff4bfc5cb832717614bfe18c833317b14bf6191831916954bee1978b54a5f3031409352eb8a324baa77ccec71dfa185c77c52858a5a14ac1b39284837b149c1b2852b06ce06f2843d08720b141061499040a5ef012c05f50bb808242ea97ac17502ee01646b152f382f20164167506fa0e6404c30b906e8137026c0fa4173829e09f40b952f1a45a3b6a965d2d525954bbe976855309da1aa42ea52ed8aa616a42ea52eb8a461752974c69d0901128e25184a5059d4b9e32286aa810b012c04252e585960b4c07c828aa5c714940bc52e1a01e41ac3089070a563073c95881d6a5bf48b476d8e9925bb0a3476752db85860b0425c52d98d3a1a5c5d852d7893e13b296ac5510aa6122a969c51d0a521752968c43d242d4b3e2aa9108a59b156439552cb95860e3424552c98a060e6487952c7888e2402962c32f24b94b0e8619164a57719cc29792baa583172429850f7894643da95fc43d17994af609e8988816f0e6405b42af888e0dac157850aa5770e648d980b70a014ae62198437073211b28f8d22b23e2175295bc5c30d5d4ad603d8042a56711b421752b1809e05f2957c44713294ab632792ab899a45e20edc1db05f14aa693086bca54f46448c3d18724014a9612b825b13c1495e18f831916e948a692b9229151d4a8e1aa91470d5d47ce2f491f2a543451c1ac529f8012002c05f529d864e440426f9142a53716f4357529986ca11cc25c5297803611dc58a52958ed645e281cd039252a081c0fc8ff6a52b40b41008fc8a527387423d8dc29f873f0c10481fb1fd13f0e80e82031f854a461f3809ca517373c6de82071b854a060a7814b05a14916254847524470a2c168439d83f6488a02ec39d00b948a618c9228934b0f5c1e8854d072101b6225843f134901ae035800100d9465e41188250049214e22c885289eb13d48cb5229862a0c6c541422f831a08ba865d0cb2451448632a9120a25b13e4896437381de0dca3c9c6550f2509ce06b8272a29b0c849224c7d867631f281ac1fb20692f865ed8be097bf11145ef4f178a0a4a2a58dc697229902ee1f380ba8f7700f478b415589822c6a0a0c14102a905a601a81688c93192429485250c02192c36647ad897a13bc3d6473985ee1ce439b910f0f764a02901c70902510e8621a84330742480a879c47121e54a3e22083950825109e2138600a51b13b442ac09910a94a2e239836509a619ac25c5289898a1304470486386c60d9c230840289031954240485d90ba16f42e1886290bb23442df885ca50f117c93c52858d5613b2938c36306ce101a84bd095203e183484b4e9d88be100a6a5ce8d1dbe0a3474e41bd8bfe10da0aec1bd02b91dee6a592710ef6) (ReplayFast.packedGroup 6 0x13cc4b2915323a20dcc26189678156268c6ac899092cb0c9c4b484bd214a4cb43b88499018a453c09586bf0156177c8e7896690b3262c27989e312c6454c45988b510b225924f2c173027a1b044f249eb8ba2117420246c189e64aac93d933f0c9e0d8c36089eb227e444c4458385171127ae4f593df09e629943d493e093d721fc1c28b788d8311e436047a582e604f43d289eb13ca26a44b3c9a322a6259a4f2ca1f135e27948524a47863e0c8c59f4a1fa68625648a9895093d70f7c229933d0c5210124f1c9e3179127964f2877093c7454c5bc496596f6494c5db47a589e605cc09e847908e24aac93d933f0c9e0d8c52986c10f4a1ecc8b791e70986259c5da913917d51e9623c93e122262e1a360c4f30d82479c28790ab0922123c4b2931f12fe0b6494e46c189e61dcc8988d971316444c4b742cd85b2478a0b9c2cd0d4a1e949ee86c102e6287c4f19127061e177c52390cf23561dcc89889eaa35742949d793c2a19f11548bb83df0bf24d4a4f5c7770f3227ac32a89ed14822f36222932e93d71dcc2c187710c5613cc35886af0e12136c2dc91bf13da27ac9c6928f06d2279c22f8408948f292c25e90a50f2619543b8877309b618ac2c19131271a1abc1b485b922ee1024522845f251e28ca4f1c30f09e6278c077831f05b2444c1ab91e32202195439f91bf09be292c898938893c7282c50789e3214a19549c74a1f944a28a43cfd0a50caa1dcc898830f26ad05ce16686c10f4a05cc50f438784b616fc38493190c4a193c16b879e82e71a94282847109da0f841f184f323960c3c8c693cb24de193c32c8657070e444c523833f224e1a1c0b990d306192eee880835716af137c8ed873e948f283c4f18a070e12130c8619364943f0b34352850508e213b41ef86c10f4a13cc5118a29088a143c3b99131061e4f2c9f280608f4b13cc16684c524021dcc3be85830e8e055450f86cf0f4a0b949538b5706460c3c5b19319219d1e9616684f324021dcc2c1815527ba287c367866b0eee1e643ba918522621dc431580c5098a03ac5e9830f279a018426f84db24c21c2409283130f6e02ac8d3805f0bbe291c5db87a5218209349d48bc8948f11349479265179209349e94a1fa7ba13cc900877d0e8e1dd48c2877322621dc431580c5098a03ac16686a50a0a11c427683db07be1b04187918d0cd64f2c937864f07f21ac435784df24c2049418980ab234e177c50f82e506ba04341269208943f01842df8bcd251e2eea360c6cf05990dbe062914f0d7e1b0426f926a859b1b44166812306de04fc2308a1f148e293425e90a50caa1dcc2c1913123564e32523c36f024604fc50f82cd10c6291c279918d279628d4327844121561dc43b991310d6246c40588a008ad3156432d44fb864e1cf43a284fb229e45bc2b48492859b0dbc091813f143e1a5c89f87930c9e4fdc8a08a0b0cde0b3425d8491091e4d3494e859505ae1a4a166c4f3064e479c16687710ee61df424c80c5229e44c43a3933aa2831a5c16c9140a7ef0dbc9fad13f27e7193c9e5534da27e193c248848f09864a7416b82e30d26165c4ea4a1f943e1b425abc4c501d6478250fc46105ca131407584f323ce44843b887730eea1df40629131230a1d1c086835d06ae017c1268323064e036c055812509be1ac432793cb16c90dbe5ab8a2b27e628a4279869706de2894852877322624f321b7c4f327e628a44fb836f26861efc511916f269a142450f53f389e64fcc51290a50caa1dcc8988d96a7e71ffc400838514464d0c4fb53f186d2122a9f7c6550e114fb62428900a7d7164c0eb53e985f60b4a9f3c5510cb52d5e5ab86d0a7cb193c38444178c560314058812509ba105a9f1c6a70d52164c1ec866d0d254e5e34b86b296af4f7443184c509e6479c3b887730c56160c898815516ae4f845ea8bc90d2e0f7c9cb53e1a796193c6cb93df917a0e145e74b5796ae2f549a18b5296af13cc8c693cb0c9e365c3588b57177a136c05884148f6f1edc086534386764d0a9eec123027d2e1e5c48b8727964f6e3278d96a63f110498f89ae92cb11044b28968a7b31e849e553d78a0a1a948e584050806154c8c453b381624eca9a1c69717e60dc43df849122de479a1b8c37117e54cee193934326754f56327913ea677118419386970d7e04ac35985df015616e499d80daa79f131417091e286e31efc0588370a6eb1a5c35f46fb8df646140628775279d4dc69ba937117754dd62269374a7a7115406d53a98b7e4ea29e8d16f221e4f3e90084d9233d42ce33190b2a79b0c3c9c48060a797132c8bc53c98b2a0f4a9e3c4c5254d482602f80da8b23164434944018aae10024f2d14f018a4f1c07789e52412257a9e3c96f12a21a5c9e2c33b17e54f0e279850ea7831aa42f9933ca77f006400f8365017e10c29dec0eb02554eee26291e6a67b140c1ef8453267a1da29dcc0832769455e8ab8510a76f12d4169458f815a17b433340b788b202da2c3c58f0b0d4ed626891fb022d4ece191812aa7630cbc5b645878b0e14c29d7c44514814eb622289a2a7570f8c04e53a9888a18828e5c47323954e9e1278358a74b13cc3594a4790320e14523539da73a25fa9d1c56d0c014e86203840907be11aa9cfc44113050bae07a82eb19494e762268988a73713cc6cb53998aae101a9cbd18f0b72)))) (q (q (ReplayFast.packedGroup 6 0x16462c889848fc70b8c99547a585e2084a2c8c9ab026e24842c88969245201d44cd84f1063e03bc16c910106ae137c39f91310d6616f436789ac8b23164419189588b230bbc4d584d30fca1f8c335925312ee4c9419f86cf1b5226b4279827f26520d6439f87450f1644c48b784df0d6214243d2864f132216448dd5253823a13cc3c583590d9e4ca44d6522992420c7c07782d922c625da90cc6b90c0e1b4227dc73d09f61e2c8a78ab7891e2ada8abc2e5098a455c1ab50ed8d92332a6c2c2d921da3612817c4dd0cee40bc16a520b920e24d40328990a41315341c751ed87da0eb41ba51e98c16103422741e1857607828f1c21b02b5079e2d081e6a3b7182c65051cf85c22c828dfc2e123d146de05880ef025546c627b92e88dfb039437e8154a35747b44bc517b899e11b28b0c95d04ba25528afc01500360302608cc1125e90fde1ee843d0b7a0fdc28746eb8a720ebc03586eb06e9454e3d9916f2391449e0a4934b0e55447e3238286a2270f7c2299332a2230114887c02900cd433e29c876f06ea1d3438c4097812e07d2025c04b010e002c06046bba4161aec07d8134a17b141c8e550b385ca4482856d0d3002605e26bdd26f0cb52ff601e815e97d706649194037806e2fac6de80391bbd2fae01880351d252f3e7958f49031a3c1a5dece8f052e3d3a3cecd63236d1e5e2d981ee88a31144856448d8f2e1e74315916f0a1e144426a848d08252ad623884750cb5137633b86cc892f04ac09484970932137426f841b156a1b0a5d3c0290a6a0fcc5c4c3af06e92e1e10b92ce96f30a1414380150a4a05f2590c31506ad1206240848f2245287e19389e585ca0d5a4f1c5ab02f5268e16585250ce64bca4b3c0ff059d25961938400928f03d4337894692930b641a9494785de4a02200d14f018a10023adc75b06660c645e7475b97260c9c5d34707802607d220cc70724321d6c24684188fa319642658d7a8bc3178492e47cf85ca45ea3cfd25724511e5625e938c8b6b19cc88844f587fa4bb204dc4bf09e901f62da809a80df01f4037477f828a1e52360cbfd08051a6e1f085b68d3313cc96191e6882f191c32d438789e64e4a1b9c4d91b2d05ce08e914f018a1a7c93f40e78a0a4df2071c0ef216501d61b98173027a19ac35284f3082e1b0407a833f224e0bbc9ad85df05a615bc3cf807507be17e49eb84390a1e1df43bb87470f324cbc187893d06464cda03ac79f06e61a94360912702e604f4335833f01ea0bbc169856f0bbe4d6c20b84f309a614148e5830f27b21e943b88773070e18ac2c19131097a4fbc4a387cf0fa211143c9877f0caa46c426d869b0d32038c073938d0d5e02b405784130a7e01d23d2c50f214a4eb21c3c7770f321df43a387732262268c4a48445070d1e7e360817306e60cfc09e87a505de36a413e827f0cd603d4169935b0d4a449c20b850523961e7c1ef8a53237611c44ae89ad06461954680855127311e7e2b785df09a6472c09e89a727b2045c4d6804f097a42943c986550ee21dcc26d862b0b0644c4947938d0d5e26541b485b900f2457c20346c1882e0dcc0b9813d0f4a19ac35286c114a61e7c4b289670d9204f4187826f1996095c12d893c92cb13cc8d389650626124407791e712a21df412b93448f3f0dcc3528173027a1e9420b86c114a611c44b686bd13591b06279879f0d82259e18f93908f3f13cc4b6831f0f3d1b06360850f214a142422289a3267e263a360c7710efa03143a3933709e625443d586c109be1e4c4ac479f934e25b44ae80ef016204ac0628771214a42ac4d6933f1329105e1b98173027a1e9433586a50a0a262420b80f5067e449c17782d312ce294c238879f1309259e2b789890fb613cc8e58983088a143c187877327b2018489893ef1309105e0b987a5027a262427983730d4a258c07784171306294c2388985214a1dc43b980c5226225543b284df027a11c44c286550d6125963528505234e0c4c4b2441789e611142878771082e25524b2ca53094e4e2c3b480ab0872458428747a58d9e0dca360d2ab0c9e444a1b9c3730da11af68528771018a1eac26f8792892716343494415864e447a200c1290256137c249437382e604f41b9841508020bbc33780f52502134c09189a907be114c9e093bf26f616342e686930aae42f2200c40102e60dcc20a813d0d821a5c3c983270d2e1e948f38491091e130c35e87bf221e268c09583df12cd1e9619386970ee203148a784930d7e268c09585df270d10060b98373082a04f436082ef0cde03d494084f309a6100425e90a50ee6160c89887a5179e195423e86af06d216e485e47a58caa365a200c8b51792140c1ef8453278217d48c4858d0b9a1004349441582e604f436087a512ca0bbc33780f509e6134c1878117135e42943b887730efa18ac898874713c6165c04186930c9e1ac426d9379082a265a4f1c94f12760964171835c92cb1a5c3c9934302e604f44ac47a582e604f44c58173027a1e9242cc6370c6210223d2d34312a91b06177866f01ea4a042698479255649ec99f864f06c60da408b838500be1b044c1913f13511b0627986c1227e4c7c28787710ee644c4358937923611b0627986c1263e2ef428784c3072a2c82360c4f32686365c9a88b5086e705cc09e87a50d2a13ac36089e510b20dcc3c989ae86e7) (q (ReplayFast.packedGroup 6 0x233c17588eb10c61fa2175c12906e2204c419880f023a0c6417a82eb111203bc16c910085d7181c26980c10a5614b4239802306ca149c466926d05de19bc47785fd0bca0a2c67b82eb05c6213241bc655227120ce0948371026e204a16fc2df04ba0d52407c83b0253030440781290d3a13cc41b8319023a1cde3c5873706ae12448f387710ee61cd4419483791361a74269836310860c6c89e864f22e21e4c41b489b9e2e03a41b2847309a623340088023003e006439b9197062a226c3be87472229226e27990ab0a1e20bc21c92790f951cde279869d06320474880912f0e0a1cdc419d13105ee0a448b24129901e0dc406087f509e604a4855889b0a1d04a608e83190ee2031409480b10fed203e1b880c1106613cc1db8487101e22c49ef8772916342ac8e4889b900a10e422291df102d20ce17a852b0a5a226a1dbc0f11e2d0dc641980c11162235418d869d076e03ac08e8371228a21da1dbc69d063620ec26283b723cd23563e78842916314b441982f50a56226e35590bc910b118c8ef43b78ee2453c5f98820876b0e5422083b7021a0ed429c82e90db120ce39884870d9e238c470928923ce1df43a387e510e5202e13b83152061121e2658363090d1af6265866f2531030606088d911621af440588d7098a479c3b8914f163622143be87470ee6160c0aa8a1f11aa20cc26594008183235c060889b1e9f1a9428291ca81831af440588b1003e00647a7883312ee221407e83430272030409a4f4f8d7a202c3e788b08d7b235c1b1927b11aa22c4239836509a63d3c46c8f17119a03c444286bd10653d3e1b1927b11aa352e34b879297fb3a346a5828f05263d3a0e2c1c517f95006337850701fa4a62272c4e909ca12e21dbc4c3076d4ffe9ff820503fe3f029ffce1503f238129fecddb1c06080471a53fb96d20c5c5d853f9843607a2960c5cf258102d62cf80b4a2eb438c8ba41b78a6e0ebc0db53f78ab2105a857c647223e1de49728023215d40d62d09034a7c317642d285d70a32154c8bb8600a2a713cc8a991c6a3a703b48e953dfa262471a9eece131bb607e470153d3a2de4f0a8ffd1e7091e1e9a395d1ff0e554e0e3248288a3bb07348ee81d6a2d30f5c1e9837f04bd060e0c1900ca29719cc13f82ce9cfb0dbc8a54007800e027a320c2e50c8108a67ed900d044a08a47cc91691cf94dae908915093370b644cd479d8dbe1e7252bc1b914ad3e3e78382931f1d19c633882868ea300bc3a841018032008c080929885431954072815505ba0a826c1cf9903323e126aec45f0809283e0cc8f088e7707a49b546f98982283a313c5490c4e175a37bc045075e019c8fa85808be30fbc6ae40b3847601246c180b30dee1c722bcc5390756183c1ba93830af1158e2af857d0f0a1e3411e876e816b182c2b1840d016a17c439d86f8a79b13348b8523d832615841d7802f0a7e433c3b785c124794f060fb90de836f00e40db53af83ee178a9d6c0470ac2064c0b653a983ee00f486f53a383ee1eea9c8c30306211c6e2b0871a82bb00f40ae538f8a52196a9c6c57f23ea01a29c5c55903ee132c9089108a7134e0c2c053878a52176a241d1510cb635ec2419210a7031a743c9530f89824c3a507c319023a283a1b7c32706dd4d4e07b84b8a3370c9c0b9919aa16f133408b4b8f83ae020486b4b8d8b324d4a5c2c66b04252dce24c87a6967b094c1a94b118ace166a540c38f2741283e17280e5216d25b64b68b8f027a283c26291e70ee644c42c18b3d16e605545c68139150201d45c2830f09962c448bc937d8c9e1aba5bfc5af07d1138634e846f09c2471a59ecb7f26fa2a045c79381026e283c26291e7167a1df29c0cb7f05ca04dc5074b3d8e8e494c59e537d971e2dfc3e78a0f0d3a13cc3c98b8d2556193c9bcd1650f521ecc062916f225e4d8624891e6a6af133c8d95353899e0f5a5c4c14f02960b2a3a8c539171114563c690fb1b0614543a85351895a128425a84a70ace072c1e0859a9ae335c478581931b4535c60a8819f1b451c6e38d816a99833f9c1d78d708ceb05dc6608674a69b15242ea534b8a064e2a9a2d25b0d254cee18b93a6a66f1b1c27651078b42024c053910703c94cce0a7814d06194cbe23a828aa65b18343574b338132030253dcb33265a29ec18b8a6ca65b0c5418e8a6ea1d343a4053532b875e48e2466c50511994ca61f99238a63f080c78a4ba18a322e82195cb4114e20cac59a52f3897216b49d152ed81ea03c41a252e9837e43f22f9c5f323454b0e27391b2a4c704cc93152a7805614dc1d7847b06ee4a069c1857ea4330c143c151e38376478a90bc21b0f7507860f092f4935f0c0414549ad8b8616f459549ab81ea0b3a4c8d16f24012616225850e92d316444c249598a3215ac32d86929243430c90b47398d3e04741998738920f04749c041db8d3a076a2f3c6970bcd16462c889af12b226ac9408907124225a417789ab0b2226bc4ac8325227a193c9408907243226b4279866f09a61a4c2cb8595126a264412984c3253b4d841ac51a9891e46a2940c32524ff13cc932c4c523421df43a389e4924324842c8c9590d9e26b412b89ab0b22241c92bc4c505ca1e6c8f35253862e0d5a914c6e30a61473e02d817893370c741a990eb236d25de27984c526c2473a490d141135d1f9612b831706b1) (ReplayFast.packedGroup 6 0x21ac3ec87fd086e177c30e86210aee211441483af01aa203a414c5bd2235203e1b2800706ce10dc43686c90f860c7c1a8886705da363a3fec007015610949ae932510cd1f66003836306ce0d94218842f211a177c064861d075e36923e2c4f3000e0d8c1b3845910a649e405587f701d648043b880c522ee049443884df0b7a0e1a2fbc00706ce0d942fb845510f216f443847c386c641ec1b3800706ca10c442987c320321f141d780d51b351f16437825711591f0e003836706ca03642184377875e0dda27dc32709f50cae53d832a8dd700bc8674473805e1baa01dc03b08e51eae10a8cf08f0314fc8f6477f840a2faa157c4f1055d17ae23b85ea8bcf080c2f34217842e4382313c5a50c4d17ce1f285f28b6b0d9c2da41bd837a001a37dc4e710a91b7e93980068db349dc00345f98da6148c0bd40e78bf2039a353c5b12605197623a92ba8bdb4cc448545eb895649122f3c5a10efd16d69df80068b2313dc8e3458f89864d922a3c4c52321145e1938cd680b30d3c0be80590dbd125635385b4891b3a9c0ff8dc280d3041403444738a8e46f40a04419926a23d4885892c882b2d8c4ff910b12d9104620884151e6206347af4415830e060480f44119f563e240cc8f0a832b3d2c1048dda831306240ca90b9034606846b241958312357c7c281a51f3106260c48195031606346c64195831235e40c9900c831306240c8818f1afd060e0ca8183179e06240c88f32832b10446c18195033a3e2a208cf071e06068c78641838302061c0c1440f8b5634da1fbc51b271d0f7621e89a6876f4134779828f20d10ed66c98d45051e36221b6d2c712110d7e6e38dd105223712094c541246d0406149829f05323fec88f9012819b0c942f340c1888a12345e640af88e64a12056c36306ca0f3c06683d480ff04e44b4406389ee20da003c007025222940318f4f11dd018e00388b9000e018c41d80c1064e0d8c03f926f11c101fe34b84f70caa365c3d4914f17e621da031c781000f164409c8591076e018c03f800710e2030446884450252225c2f487d9241e234c058866b264a469c44183130159001e1db859100c601fc09480c109e210f41b680070a1e1dc431591f310d5001e1db859100c60db4080807f0cd603049079325234e0c4c00340ad883246da003c5bd087a13c41ee835f0a1e0fdc3b887730efa031431587570e8e47cc1fa886d0f8a219c01a936726ba1eac05780ad0232001a1b6c101018210f4278807f025222a445d850f0ee203149078879264a02c49ae896c8203030421e807f020223c43ec88788203030421e84f100fe040428787710c5647cc43d4101892a030203fc83f10620304080884300fe17a44104101892a20fa03fc36d018220c441f85050cd6203c21e836306ca145c246882f0c3a133c2ba810100fe0f521b6c52b0a4e20fc0608831025220a430093250ff9018e2c883b701822214461884d00c61b3c419884280c703041db8591110a230c42686cf110a181c1af889b098a03ac45887c302fe211c3ec85ed0bd60c9c930851127a21bec3b887730eea1efc4b284150eae1d5495480af0822103c26c81190cba21bc3e28871076a1b6403183b306da163a423c8d325a21dc406293b310f51f0e07587c311a6232c42884f100ca0ba485047c381d613141af87d90bda17ac19392610a224f4437d87710ee61dd43df8965082a1d5c3aa92a9015e02b4208840f09b2046432e88d51092211c3e186d9076a018c333836d07652356174810d00ca21ba458c8bf0fb221b244dc6cf027a206c3ec87f6909b22c446a8517109a226a46ac8850d9e232c3ec886e916322144188517105d226e36788d291271ef41b787708b230edc2c8484d8fb221c2419c5ef1041203e2de88308ffb125442146d98db214e429a83f48bcb133c1ea45918fc216442f287ec8fb302c42f7833b0832125a2f2c0c1087a0f743ee85e50f964f0c3b880c50c561f5405890a92765179606086cf0fe21f7421e84f10a1e1dc48a785e50f9b352c4b445e58996500458d87d68b2303043f0843d02521f641b1852b0a3e181c23485d50b7a423424a87f10d4a1f742c88969217a49ec09f459186c60d948e4836b0eee1f7c3cc84cf079e15d42cc862504ba1f3224ac4f109290ede2f283b70f961ff406087d52686203a1dbc7fd0bca1f741db87c9098a479c3b88773229e160c2c887d71636203e7a787f08b23141c07e86bd02aa16421dbc507076e49b43f887dd22821f5a3fec5e502521f622f2c5e50252223c2f28129027a1ff4431880f11262e743de8771106603ac09c88289067031409480c1027220a49d9886a8bcb04e47a780c106c60d9c43192710b72100c03a8439108620b441f85e5091a188412b88208f0304e43f4412d823a04b22fec34322310abe25e82ae85d72ff47468291052a2ef2094c2eb0252030445c88010fba20cc456844109e621b43c085fc90670bac094880111721314060888511761114279850b0ee644c4407912d115d203e1b183671d3917f609c882c89fb3edc7d6840d1cdd13869ff8f2d1e3607ec6ee42eb85d604a43ee43718106166494142eb8252030445c836305d622bc94388ad088249ec8a988b485d722e41b1927b116a10f48a941299066203c0948371018213f440982eb07ba13e408e836324f6138447042eb8252))) (q (q (ReplayFast.packedGroup 6 0x39340ff8f6090df251c443486d88962484896486b82e20b4a285d3930a15219e32a869890c70a6479d4855a5421aca02ccd6300b121462b683a2909b216c423c5591af51b0636085d8906f1cd439e480f85de36a23e1c477265d1eee8ce90e48f4f49ac3d347918d3e0c6c1ab914323521d12344c6890f8634323aecc7b1a3211ec68447538ea606640cb8c248ea7303c0d28c928be3186c2f846e5839e060c381468987de203a239c1ad18a90f16115924a80d31d7463f8473038a1d7463f8473007a01a465584e708ea11c423b8cb9078a32d461a851319861a240e08c650f2211ec65e840707e62bc40c68297193e32bc15982888d131d7463f8513093a12a4349451388ea11c42b443c588e21d7463f910308e60f1485d84e7080a08842f1447380d232ac3ae8c7f18261b94658851302061a2465c87bb034a088461a8cbd08e632d4178885a88e70fcc23946898eba31fc37286891961144e3ae8c7f0dca32c428986898d12070c0b68cc321fa216c0138c3503ee088465a8c65197a0fcc3d187530dea02a2289c75d18fe304c0348cab1972069461a87bb03ee088465e85350c2e20dc65a83af174e0fcc388878f0f12144c2be48378eba31fc27384712176440c202845d08be3194485882981ca25a23ddccb90eba31fc60984a7093a178c65a83d5075e20a44108cc30f763192414ccb5186a01a465584e7197a101c1048b228f77304c3ae8c7f0dca32c42f18cb5075e01a465581a508e211ec0db8aeb164a1d2c0d5878d176e327c127876e8dcb30d43728cb918261d7463f82d718ca041424e84ab022e01a46558471094e1eec85d91030bc60f5c110845d08be32f430b890a8f7701a46558c130dca32e46328105034232d423983f3197a0a744108cc28dcb304c3ae8c7f05ae3194082849d0956045c0348cab03421b940d78c350eba31fc27390fd10b6088465a8407197a0fcc4eb46e585ae1b941478cae8dcb11d423b84a909560a2c9f48288831f0324042416d8386057a034c75d18fe086c3ae8c7f031e07a43dd8c130eba31fc0c78c65005605fc0d481bb037e327c6588cb9008e15844148cb5075e01a4372878d02da0a8c15290d9195d20a63ae85e318fd063e661875d18fe063c65888291972153c8f1482998ca1d7463f818f196206ec86e8cb508f620a42388833827a25a2414c4a7093a1eec2ba83d5182632d41d784e708e2482c06c8c35196e100c1f78bdc831f1eec6098c6500561d7463f84710956127416b8105022e063c0bf81a9037e327c65c80470ac214dc9538cb522060e949c6418f8f76304c082875d18fe11c486e8cb508f6276c0c781a7193e470465c47fd8ab21a4a3ddc75d18fe1eec3ae821b18fd1f1601f936e8f4b14ec0c385610af91d763ae829f18c91bae1d786ea8ebb330c3ae868719611d7e02280668ebb0a64632472188ea11dc17d828a8d97127496b444f86ea1d7422744d187da1d7a1c8d34f24ea07ec7ee42ffa69e403a039c073040a08240fd8f2280e701cc6f281f91c1901ce0fe82071ba9014e93180cf026601cc029937f0c5e1b24137830f0695014e09980cf027e498c039839900a604cc067929f0a06134417f8421217e20cc04183d503ca43cc1c885570f490bfe26886cb0e421f12039c13300e61b1c17f834a80e704cc0f280cf00e604fc26992631052140c27684a7106e20fc3fe88458c5e1b4241fc63d08d920de36486cf256520ce25580f5266e0d32414c50309ce30823e1c3f31a0901ce099926307be140c067813f00e60d141a592ed05de1b1c3678271218a06cc3e148218aa22ad2039c82105fe04cc067926307be4a7c28187f7105201cc8b54829867e498c99e86d0904304cc067834d0d9e0c3c137480f87e234223fec5eb085d1fde23884ec8fb30bec17547d592ca1dc23e2d1a3226a0f9c97b4781a2b625a2365c4d1010644d22f5c503094e10a427645a38a064b6c273842e86b70d6c86686be839738c40e58e3480a718e4067826f061e014a0e5c3ed1c5d02fe00a801b017d014e067826f043e09c40e481cb036a04cc94f926300a60d2c1a28503027e43e497690c7216e17ac90484ed080e1b2c959405382661e0406792630a06139c1f38429017e014c2d147c38bd613b23ded3a108d91e0685a83448b4712e4269813e816b168c11e80b483cb19bc335834c816b315c88681e48093012405a475f8f020eb43a7875f23d102d6124809101691b7e15f8b788d7b256c12b89b08c3b4a4c70b4387870e14422ffd3dd0bfe3cac0fd8f188bff08140ff8fbe8bef0bb4143413b8276001c2fb845b0fa917de2ff85f70fa917fe09d86df10f621dc436800706ca0d9c21880ab0a061a5c8ef886f0f7a1dc48a789651636208443380fd24da1af43fb930f10e517de09d887723be21bc223886310e104ee43c800706ce14ac1b2852710ee1f54436813b0bfe06f443d842f015602e422c882110de25949b1413b90da1f5428f852b10f221dc003836706ca1f1441080b9157610dc218886f0bbe10e422a85f709861ef443885d50ee61dd43bb8757226246143cc912d0c3a1884435813b068220a409a87f70f860ebc074835102191f163ea800706c61f148bb88708f8b147c295887910ee1f5443687c510de11343de87770f321dcc89887570ee20314003836706ca0fac89685bd0baa) (ReplayFast.packedGroup 6 0x16fc2e18a3c97f3379414a8e26925316fc2e18bc4867346949f740e38672038a329c93100ca25fa2ddc6530b75115e22b8929259121ae33c886a96eb140496448d7a60a2dd455941bd8a0e235a05cc007017207b40de4a099ebe2fe24adc95b04a624da503ca0706d628227c7ca6f04ae2a325a2c5bd16892d5e5ab83589f17094c8b0465d8a5a19721d0cc21074122c629a88b089a300bc26843778a720dda65ac6a51969226e016889a914b0fcc452440f8432103a3bfc53b0efd17ce22b85f28df7138c37d42bd80520af24acc52512b133c667893ea8ac7064c2b14f89861e486232ec4590cb92d2e5a593fa8907156424140b3812a02ca6b8c05f1ae12c265848a6a925312cc33989289f0b0f8c8c44f5f862a0c744a9442789da16b4213410785ca041a7aac46121e93d3e281867926e53cd690882229e174f4c3a2465186ca0d9c32846d594a61b5274ec319024d3a361bd840882df03fc0b782d09ce7095c9514913864a244a737d141136537de003845b1841124e26586590925330e07582e522010c866618321063a29e26ecc3232671375612b8a769b8b143c2c7844b26b2284a6d4d15f0a1931f6283866f18f9361623887d107b30f6491446e38cda460c1ec86e2859f19bc26584711b0a0b3a6d2c66f09960bb49a242e985d24c2a6cdc47126aa43fa6c2c2d505da0782218c431000d2f062de8bc09b07438c2eb4d7f8646093c94e4d7985fa0c0416746698cda19a49604cf79a0a0b4a5bac325064e29da536c32514d92cfe67b8b75062e2cfa67bc31d19ed359622389969abf0c944ad4d45929e257e127895e80d716048fa806a9a3f165c17681d696970c945a54c7d94ae1cca536c32118fa29b24d5c66f135528e633780f514712bf668282d092c30c8418d896086fb32f4204840506fa2bf2682c4b91ac6473a5a5c31b169533de18a8b4e99e3052c0a481cc8f4f03148a787a699af095c94e4cc395060c945364cbd8ba6490265cc07b03a132de33b834320b932d61a0830c8af3157c2bc4cb1844a0562657c2d9141932ae89991e697ef14945fb4bf992c20c5c4a84ba384ba24da41bc2d9106d2e7e18f8d84973b2e745d78b9d173e2e742218ba2946711045194bf78a5218025fac56d0ade12e434882d28c47095c22586229783112c3104b5f85c246648df485584ae16f442a4aa18b7a187a52bcb33097116de1f285b68a1713cc34e850a906f0c5413b8355106e0bda51cc4d305de1a4c08b8a5705a5239e47388e500491ff618d927e8f6f153c3fe466180ae031a328c437000d167e9e987b282332f0408c807f15410dbe172835c8237133c961411982362fe41938bf524fe046208dcbf50d9e2fdc5af832304ae0d643a293d1023320cc51c404581d60c9c34b8a1f0ca2194c172873d0e7e1d048a19101018a0dbc8989185091e198408c811b277a4e5c3db91910b3e0114015866685930b1c164879c994348448514b3380ae129c27685eb16652b4e1018d8e939f2b4c17282d9139d2b4e56982dd13a5327e7c78e9e993b0fc40e54c979da63d0c149903099273ae480982971ff5236646c8fdd27fa07fc7a54c89800e140c8e54c87853e4012560cdbd15823a2a62fcc5f190e0a5c64d4c619912318414b8c9c98ff376479482091e7d319690f921c98af396414b8e26986b07ec1019001052e40b25e7cabb179d3096023856123ed1bde01786f683db0d9c0f64c2186ca0d9c2178006982715bc37241ed86ca07b40034c0f981e06340c58d2c981f347c0d28df6967b348c6f581931c3124d673980911c2507be59e8e8a83db116c218401383da07bc009801b0a4614a40bc828b059501ce039893497fb07ec75b8ec705223ae25f5c2091f792f765ee8eab1fbe0a5c7e54bdd97ba3ad41478fd297bb0a741488ea8979f3acc5e6cea7041237025decfc91c1e08247fb4abb957607ec1018ec29577370c0fe8dce87230a7480d41619576058217fc39105fd2e9e9b59170926b24d45d3820b263d2e9e6eb82011bfd2d6e6f381fb1e4d2cf619b81fd1d312c9696e92f09647020c2cc81d695e3358c2b3818295bb2b745788eb905263fea578c299051a3ada56ecf2b24623a2a568c291190d2b1e1048cc6958b1f0c2764195832a3caa560c1fb1d112aee28d851d158207ca54fd05f1da60a7c7a14863953e218c7654a9f851a0a3c7484967850e0a14294801b03e5190e1008ec2866f3acc75382071d110686165856f03410cb635086430d990ca607891b2834305dc0bc867712cd066e0cd8ac5158e0cb4567419b83360cc41948ad683372b4419b8adc832f065c0cd81a11e65065e80681971e9129ee279912d0896464a539c4cb22552596352830c926b01cc79a8fc703fe386a496c3590e7a1d14490d14f22de47fa405c2d910150cae53d832b12420ca419a8a8492434ec453e48f191e2248478d82031bb9248610582011c0923c671e8f5503fe3f8a46cd3fd0406082c78c48d7a51a04d246ac11d06321e2c1ab48c385c62cf2458c6091941229629f803506e91bbe3778325064e29ca377cb5b06462a7a0aec555043a05741ff88a48dcf1b9c37780a0914b087488190dd037e0f5a44dc53b033e427a44bc193047a21ea05ac093030a07fc05a488383fe325a43dc029261921e626584b890ef153c0df859a90e7133c1e848719fde)) (q (ReplayFast.packedGroup 6 0x2cb4279806109ae0c9c490806105de134c3378d9706ae193c171869324b61c0a581c0610d9e2cac2798b030646095c94e8969098a04f44f643c9849a2ed462843bd877a0f2425c4a91849211345c88b51065e2a42124cb9725f62a52121c2491e02090c7324249849208f47334c999932407c813860b2051326664c86150c1e40aa64cd0232041314684b86130c32426a5dac6110c36426241fc0d9107d051e6b88da31b4e051a4bfc97f17690fa62918f4f07d12e9e6288c9880e30354064843100e12dd62828b74946728cc1ea45e38bc62e9a2cfc59f273528de51b918d145d4736279869712421ab28e5ca8b0e622aaa8e3ca61030545de0038459184141ee1b19177000d29b6536899320f626c28e1c58b03a9445629f9114a383132c8505187802a003404391dca147024c8514959839e2564958517186ca0d8c1e74e8d898a1a6222ec45d1d19445e0c49139030519b6267866c96233ce45884c1189e213bc08c4b8b941a1cc45c54a13a31a284a395d1710e5505de3a98c6682eb05dc0ba8525222d151e8c3854694c32984608427f84fe268a51ec66f14791c0626280eb0e0248028dec4c5195546be27286cca32b25640bc497fa73e25fa88cc68f0ef53ce633f91ae8aef142422685771e71408e30490228cdb19b48e64fe388e2294a522cda9270528f67e482d2946703541e74a2f945e11145194a2f948a11345174a37946e112c8de4a37947a111451b4d5987323564267919494fb3f8c53e50b5830e44620f1c60f03c53e161d690b48f4b07e43d24bdb88624812591c2f1164501460c2805088772f6c21d475f834a1d7a4d5c2ef135531f607e8c7c8dc712a4371485589f221525fac01d1f090d3e3368bf480b30d3c02c4c25832630928dfc82121c5256633689588b5b1f0c2d64b33895a2cca59ecc0f167921ee0c9887a82bb057485d4b5ba3de2d6a8dec43d148913ee19384faa36f111c4bf44d7864e135a490c7a912421eca199c31b066513ee1ac84d78e7a13ec062914f09b2135c93e4cd78646335a8d2cec3203a11ec816514d829e053465a888ca10305348ec8134995713cc6554fc988e2132c68241db823a076a556d2ab1751076e19781da8ecb1d944aa4a8d93922a343988aac9d7b039475e4f51823a44a23cfc4f90f3d3b8e35a91a502a91e7e1b584bf0caa479423e42478f3e091a6c6c5bf0b862a9217cc69f05f133766338cc5052e336261cc29719b9308e61c81ff190529c634a830c816b36348368e331fb63d2405a8f988a2f4204771829f1ea1091e28b824717010cce1998a7096eb11c47e44a7d9846246228bc51714f902de05b8b7494fb453453e51b386fe010a8bfc323024d43ae8b390eb2765049e2df825b26ce049c26c917ea35303ac12b84f90646215426f812694f30c5c53c4fe3864e3f8a88dc7572262446a8ccc65522c34c648a387089a7f193c9f84749828e34fc1498748a14305544b44e9da14213646614d6b894e1da222bc0eb1d390e061c0845694e30cc453843738f520dca569cd2715a635aa68ecd1d1a5e080469050a987e242a25f7c44b13012f8607287ac87bb0f744d84bb597864584223843d17690dde017837688772f845f78bfb08762ffa4a8c96912a6254415088f897bf03741424bdb97b62f7a8c9c08b010a133c01f83ce88630d941b38430a2e300341425161977210ec5e551458956045a856c56f21591c3628c851b24be05e20f8c1f703e101461008050825304a402392588a2b0ebc9c4875080a314543868128809b01340285139807a4b32887c047221d437e0ad90df0a36475a899c4cb099e440a897c54f0dad0e2e1c58389133f00244cf495792ae23e285bc093216d42be0a790aea233158429d857b23fa48ca44dc53b033e499c44d487988e221e25d2c9ad023102460488ba4a22b0fcc85b51118caa25a249cc9391f162622886cb7d22162f4287cc0eb216543d64b1910b11fd43ce2839352a1cb03dc09a4309839e15bc95840a98c8a0c2419b40a5801a1de2050c0910141000e0528003015143865e9910b145122c6099813e8ebf0ebc3af403383fe00ca36dc0330ec60502050c0290141158e01987632465078e1d88562806700cc0f1462783ee189a050d2470db602823c7c535116242a43c7800321de0292867c23104c11b9e01480910dce44420b5c22502d5433601686f311350f0e1e191048f4b0664112853b0ac21e943c287870f1a1c3c0b58001213d1d7e01785390ebe47d4924499f8a3205e21eec3dd133d42f604890a2a17300d41f791c3015142de01a90e906e942d61f79238a15707dc9674a6d94da112c95750a38756428a854c0a921e2476a851c3ef0a7248e25d2c53507e64caa2ecc1f70bb129b64cf844d1319291e5d28a90864329b45238320995f0b94657464189821902850c0451b2e451c50f4bf181d64c22565cacb15ca2f5c12a8b54974726c45d1898697cf14e42b1408d899e023204bc5b3012d2f7e5ef8be708922fc283dc449133924be4b98065125d255e4ab80651255417651d936914613a7608e8e9ca06301f4276501b89f221544fe4fe38636245a611c33312e11c6e30b85350e35190e28e8c22866f16cc35541ef83de0cdc0fc86429fa707dc1374fc9a6aa360a7dbc697261d3eae60f8d049ebf14749c344cd899a178c9b593cc9bcb) (ReplayFast.packedGroup 6 0x22a204dc06f0276018c83d8257013602e492b88088173095c27c80b90a121df43a3836f09f202e4261806319ae04e43fa40b9889613e428782570efa1ddc3a3879901720dbc40240b980c6001c267845922ee45c42ef85750c45026e09d825700de018c83d8007119e204c17280b911c2026c07288c71d72133c22c868f22e102e6031907b119e147c295801906c6122c2ea85bd0d0e403a04dc81306c623841b58ebc80df04f4031402381ca4f1a00fc1ef1d920a5c81c401980de008c00f801900c604ec0f680ab0db202e483d88b9105a22bc19d84f9088e47e49de406f8032018c36c88be8047006445c801f0032001c031813b0db202e422d850306c641ec011926d24f60d3444088af24d2111c83b83351059008e00c8800803f00640318885115900660318df70bbe1b6405c888506c60064463882f1196044c73e880524f6231200cc0630db2026c00c813d1035006604d806302760c9400c80231bee177c36c80b920f6007a011c09b000e018c09d83250032130c6fb85df0db202e428184f9088e224c1e687f50cc649b4412401f86c62024418927b1cfa046200cc4ff000e018c09d8df70bbe1b6405c845b0a060d8c011801f0a4e0064409883b24da49ec83d869711120c440be834d11c2233c07786c308de0dac25f87bf1f4241dc24d8165075201bc6ca409b80c604ec0f680ab1bee177c36c80b9098e026c192845310764ef438587c126e9114e031813b064a37dc2ef86d90172044c83d883109f246843b8914f26e9026e031813b03da02ac36c80b911de210c83d8323277a234c06284f9088e354a031c7e900c6131404d87dd0226479c3e587710ee6453c2c18b1b0fae4704a00409b8fe21b3c04d4113898a0c9c9e892610f7e1afc2ef8c210ca210e405587d50a21026e04d806380c61f22083c0e5020d026e08987ed0fd2131404d84530fc214b490a89690ee644c42de83708a5b13143ee90a50eea4614320893d0f9650043eb4453800e0d8c1b391ea81371fa43f687df0b1e1dcc2c19131013649c42dc90a106e30d8c9be848a81371fa43f687df0b1e1dcc898858306c61f8404d89690916193c94d409b81ca026a089c4cf0fbe1fb43f4858f0ee6160c8e040338ec600ca057c2e50f364682031c137000e140c936836324f6018c003850324da0d8c93d80af0a3e14b432d80230512004400f80191e2e044c17586cf224e0dc423685b4815f147c296836324f6196c003850324da008c14483670a5649c420184530bae0c3c11080af1e2e044c17546b99e523cdc14b8e8a855f1954157406392d21fc43eb80630fb90c46444866311dd0b861708a6f169e0c9c5a042e185c20c8c65142e1951e0c94542426f863229e2030c0610dca04f4372813704de27b435c8941129d09be17083110dca133413786e50d7204f44a7426f84de0cfc09e893e84df19ac352850524f60d8c8d393330d9e253409e826e85c30b8416c8703092212f44f686e52556193c17084f3122204dc47b4911863e2eea47bc9110dc91c0e17082cd05b21b948f3877d0e8e0d5c18e813714c51b9618886e5027e1c0c37288f7068219ac8d386a505c213148f3877d0e8e1dcc2c193330a0e0184172815506ba27b412684cb1912178c4a647038dca0b8403086b913e6131417291e70efa1d1c6a2835c8dcb1b9438186b912960b8426291e70ee6160c0aa89ed0996178c030877d0e8e0b941ae824d06ae0c4c28286a50cd6322499991a7129b132c8bc89cd0d0e1a0c60947038dca04e44db46e58dca1c0c35c894d13e51c0e3728703129b03ac03090b3279627b2381c2e109e6018436789f113d219544f689e1254a0c8c6ec929d09be130c42a87028dcb193c4f7894d0dca1b3c4f4c9f105c213cc03089e1254a0c8c5ab8dd88dcb322432782e1098a32ac93083132666193c1708061098a32ac9308323062603ac33586850d0e1a0c36791a713d2141403082e10cb2195c2f187a1237615bc5838b010dca0b941268a1e929b193c170812300c21ae44a649ef8d720b8434a916d195613144f9494d93e613146558b0924c1244609e8910928b13cc9bc494192220b848528773226212f432a8699128201d44a286cf253625324f4d0b313d9279e8ac91e688c7118c9e4494b827229aa49ec0ed23a9218626b832706ad1ae635c893d12220b844a584c510c227b434b93f31955252e35c893d027a26da49ec86113da0b849fa80608e0727a48c689e68d7304e435c813711ed1ae617084c509e6479c3b9913127b60b8426291e70efa1d1c43089ed00c21ae44a58da50e060b8c8c5893c92970b8426291e70ee2453c58d893e90c3352c170485f897a13bc8d08775230a1902170c85f10c229a4170806090c304e44a5485f827a252a200c35908021cf2170c9ef05c2217c3e78b1285c3048c1708b0e90bf299c28289ef01d6217c430932505ca1b3c5978b0521664f644f64a678246299c5984b058bf62c148758b2685c327bc53480eb00c20b8418f912113da0d5c8808b0389961cfc26c84df22621222533c69714d227bc98789ed099627bc0758061064e0b94880835709b21cfc89893db22f1287e2228f0b06b9235627988d4892f4f14858849693db2ca44f6807f14cd27b60308b03165a27b48a08b0c93db018459589ed098a479c3be87471606287c5964b2b9606))))) (q (q (q (ReplayFast.packedGroup 6 0x3b3c1488eda82cb31fc80082051c4d0336066820b205a0814066414f85360a7c76d414b82963a2209dc13b1e4d052e74c82031b7904ee7b782031bcd04ae0958293053248b41008fca82572c941008eab051a3aa2089c205041640b414a9000821703345fc8295040e3842066ce59040e387204dce211c5a0a346ee406da4423fea010c3dd00da0084222899c804301b44cc401fa37e34da00ecf73041237a200ccfc31c0d005e5ad87af1e6d003e00780191056026c00b87ff098a13cc8f3801d0ee6039489888b3099645e43278699229a365c45e401d898a479c3b88775229e461400e91d310fd00760a5814f0cde044c07e88bd05a24d6c16b831316e6042a00cc00f002e1ffc04d801f01d6448445984cb22f2193c26284f30d32223400e887f23a222f400c82ae803b193c34384c50039007e2628149029e0b5c16e82eb10fe193c00ecb8900330c4c9308caa802f003c09e87da801f026c010800f003a005c066801902560c4c0b2831b22820c9400f813b0676465a09dc9470fe603f409d401f8d2e13cc26282e5234232ac3b9877d0c9e44c43a3939706ba16e4126801f00c20c3c434416589e6210409b8819098a46843b9858302aa23949f9814d029e1a646558a71115504ae00c809b09e605240a7926502ca123c0f68697227a04ac8a141ed803203340f7884082cb13cc0a4814b029e468494e877d049a1d1c1ab82d705c60bac3278683227a073c42740cd813614bc0a48521029e0c440f6865b05d60b5c066816506260c8c43482af829a053c4b24165a2b60d5c3a293d110662032066c149029e0abc0b280cc855f05340a78313064e23944558a710f2507b60a7814901360c440a681ed06260c9c18f80191156222c18686950996251c8bc88190c9e46f20f6c14f0292026c0b280190199059626b913f06ae04ae32782d705d5033616f82e505b204ac40c40198d9e0062056d2ab12d1006604d816503da229c1578869019a095c4558019104e02b418e84f3055e0d543a2916f0a1222448ad929d2786227425d84c5088a11c433587fb0652226200cc25709e6287c8b383231bb2335c44c801909be130c05588551122430444a41ed813607b419a83630da10d4e279835286c713cc0a6814f12ca0c3c189806106a7049c12d849125390cd604d81ed029a053c3688965067e25b49e78815027a1faa0f6c1ed107a04e43f541ed813607b419a881e83db095c36884f3029a0084007801d029e005c65a8965061e0c4c19f8061253a465c2df84bd098a0b640f692a2819b095c192919d01990b7e2798021001e007400b835722b61cfc3a2878b11ce44c49e884df0d624ab440c41ed8fe64ab441a416585be026c0b286d1022607b419dc1370ff107b627981ed0d3a0b6419a8137102a095c1aa873f0e8a44c48b785910d6244b4284880d0c9e201c2428802866b04e43e941ed862a0c5c18d81ef022621920b2c4f3098a0b943c889e703da044c0b242df813605240a782df0623235416b89450c9e0baa16fc09b107a0b7c3f982e5098a25dc8f389e710461df41898b890e8e0bb43f1881c85bf1b440a5814f05be0c4c18a88230cee03d416a42df907a0bd4010800f003a053c00b8947232e0b7c1a2880a85bf005c00e8021001e251c8cb868705e24aac40e883505be451c2c842af85ca1fec4a382d910f907be09b881883db04e43f74165862a0c5c432413b8cde4d6a095c9471115032e0c98d48815b22ac089887c8137026c45b80ad01961b3c47440ad829e053404d88b7025620e465a88a10226221c18a869d015a20dc1aa84d90e7e44c42c8916527e62372095c14d029e04ac45086a5061a0cfc1878313110e018407786cf024e23a2095c7cf102244ec43741138cee052c0a7834301fa0b52068c3b9074502e616c87ba813722dc476809b064a21d204dc8b711da026c1269141015a0d4c39f91310d2e21bc40880b90c9e365c26c8cc3107204e43f340ad85b202b444340cb84ae21d200fc14d0292053c00f409b91da1a5c45b914101361a1c05cc86f10224c3c9e588dc815b0b944a38810813722dc0a480ad00c2026c171815304b23caa056c14d0292052c04d86d1030618c4111409b8292052c42586d10b2e073a037c741230a1cf48a780c5233e2adc8c840638a32483200cc73d0e8a03148b79361025500461878060800f121c04d8011000e018c83d80190232238c46284c301a1001e0378063000e0d8c1b3836508b2214c06588728137004405c85df00de0934031907b003223ac46788e1099616f41b887b10f3218845508439089215d421880ad118d0046037806320f600641b1852b0a3e11e4008809b118e23ac467844906d617542de883f2119026e23c80110172177c031806f049a41ec00c84ef0136230446892250a1215dc3bb88490f32098c42e8620813712f423c80110032034415788c8802301bc031907b000e00441b3809a81a302e42ef806f049a48543bb8799178102e6037806318420344328409b899e214c06589a480df018c037809b027a200204dc06f1172131404d801900de22ec031907b115e22e426292150ee644c42c1830f10ba05541b888b4813701bc031907b115e22e400c88bb10da223a037c019027601bc04d881700320b9447584c500c641ec46884f923421df43a3836f06ae093c18b8061061e) (q (ReplayFast.packedGroup 6 0x35f42c4806086830d0436390308b6314d42b081930af907ce2d881f288ab155422a41d58ab21a1c34181d5007a175a403d10d144d201680c8f8d04723f1a400c0d908091fb62aa87ec87c31024201855507c211523ffcbbd205a080c70e436586ca46921e4cc990792185c62846518ca221e23fcc5970c7d17363cd84088b8f14e41d78c248b273c7c6f081fb1e61116e22d800f07be4d1c2e385cd0b264cd23d7c7af0ff11fd63d787ff13911ebe51481db1002286c03a87f51496132c4028de522f2193c3d748059002004450d47f59002286c00881db097a28a427987f48f5f1abc3da874713fe1ebc9a44803a14a195498d480183b628a434e89450f26193c9e58a4a883b139c20e917b09711ffe09c890a8ff711dc8af84230db11fe609c89c88feb35fc4ff47f385ce2b9a3f8cb991756217c50d440189a611bc895894283ef07dc200479183ee1e420b0c1f702c11fbe0fb8ba48fdb07dc873473b83ee3d7a00fc1f7003d0df60fb873a80c30df403047eb83ee2dd22f1c1f70bc51fa64f580608fcf07dc5d047e383ee437a386c1f70e19190e0fb8642899b07dc26647e19e6a0182334c66900c11afe35f80608fbf07dc6c1410f83ee043a3eec1f71359004e0fb80128fb707dc4b345f983ee17e23ebc1f722e9188e31180608fab07dc87e47d383ee278a241c1f709051f2e0fb93908f9307dc97441e983ee07a23e0c1f722d91efe88980608f7707dc8e247b183ee45423b3c1f70ecd1ebe0fb92a48f0707dc3c1427383ee09ca3d0c1f721a51e6e0fb921a860f07dc183417b83ee05ea360c1f721b907ae0f580608bbb07dc2ee45db83ee43622e5c5cb00c108861108060843b0874030415782ae01822ebc1f72211087e10f80608437086c03042198432018210ac21500c10846108806082b707dc0ad426b83ee09aa136c1f704d917262e4806084cf099c030426584ca01822e8c5d100c1174e0fb85da83e707dc0f94223844601822e7c5d300c1169e2e7806088ab07dc2eb426384c60182187c0fd264d076e0ed806108aa0c3c5d7445597ae1e6c55887cf08aa26c2022c0450d61076e5b38bd70f362ac44d8832303b62fec09e8a4f05ca2fc222ac13d149d076e0fb89b103b610069a3845507be1ec42d386c083b72d9c5eb81db13621e8409c8ab1064607dc57c8bff01621ebc2008c048f5f19bc0fb85050d4a0cfc99293e117ee1ebc3c186d512ca23c41a785650906129415a86928f5f43b40678c588f4326c45eb81db03ee2be45b3896d05b20c743d786a502722ac43d087b1a68e115452993e11ad5076e5d78bd716ce4cec5d78b670e7a1cd40ed879b15611ebe60287bb17ad1e864cd8bfe8f3704e44d847978a5a3f8a240c4f70caa0c9c34b84808f2344240ad8289007a4c8a3c5c13d026e2492385d0251d7e0a7c79847038ca21a4a259c22d2479044e25084b509662bf2085c11302151bbe2d8852a800f001c4e6437d800e0df2372c00724251b8e0039080816f001c05b4381800e0e0236cc00721e51b0e00390e487b3001c1ec4669800e19a235fc007197919de00386e28cc7001c6c24651800e460a311c007258103de00380f68b0f001c2c340e7800e039a30ec00727c5184e0038cf08b6b001c8c44593800e4dea1c2c0070709140600385008b1f001c2c94577800e46ea298c0070f4114be0038ab88a5b001c8aa452b800e14c2012c007004903360668f40896f14ac25b84b10956129418791750d2514ae5ef82ea8a431b3420f864885b7273c16d82e305ce281228fc00717e9135e1999313152d0276003935508e2003c93784f50da2495426b830f013a447c3bc8ac501f21a8c36391551ac642ba04ed35524aa135c04e8d9a89af46fc2eb409d800e49bc1ff8be9270a463434192550cf61b4427a86570c9e11c4007830f043e086465e8add09ae147c25a85210ade1da45ce87f70d8e0274293880b12da184c195903e8a4f4dc45dc8bcb08862f5a290c4b50d0619ec2b986c50fed147e2388af110f2358c1cf81cf173a1fdc3638acb26e2202c4b6844515a9135e23884d709ff358c16844d7a31a1b4425a80f50fee1b143b48b1d173a2b2c7468a36898f11c46ce92ee813b001c25c90f3025e0272243c2e31f16121a25fc551082d126e0bf91c6890f3cac7df90092026384c2a290b6890b4e744c3447988f2322c67c829519b511e623c8ad1193511e6146829b19d110c62188c3088df134c349406d97ba01b41254453999e46b46334235846a32cc67f8c5a886307ec642440d9f963c641498eaa87bb319456e85ff051a0a3c1b5406d853a0a5c036424b97fa0d7a122c3dd081a092c06c8f471e8609a4133824507b9092e0678e6a848b0914125440d84ce322c64691c505fa1e5c27643dd84ce01841e6c63511b1092e055826700c210e48e2862f1e9a10cc20686351e96463c2e18b5c848b08fc78c824504963c1c8568f4c82531bbc523402d805a061409443a9986e32041028cac86e30a74560436b9d1207ec6de436786da28ea1b2c365177a006423d8bcc86cb07f4101861c86770cec1b1828f17990d8e5f58e0086772aec0fe8203051e384219ac3af10f50ca617f82df051e07ba188c5291af507b60f68311206e0a5c839431183da0a74147905485bf400471381fb1fa10abe116887a83df2aec75941ed9dfa) (ReplayFast.packedGroup 6 0x13ec269866f05de049c6bc86cf003e04f408b9217039a06cc06141cda7d20b42061c01112760b8c1e6401f80de02e402284fb002219bc07a82ef1af2134c08b827d00e601d409380c30a06203400f912a8187004433780f505de35e40e684d3024601d409e80c3022e09f44068add00e644ac17d801f046a490a13ec03d0f6e175a0e6c2ef09a603d431686292256045c039803d0f61049e36880ef8cde03d41778d7909a6004428286a5067e4c94407914b05a609f42b7813d1fa603bc21388cc81df134c07787b70f2103be6638c830532123205cc0ad01720114060c13d12d502e605680b901821b3c4b640c1817219ac03786a5002202b400785bf06a6200c18983230d9a177c0608b370a0a17ec40f8b38817302b49af806f015a004402280b9027a25ba05cc0ad1a9644fc496864f049e4aac59c406f808a04f403784f301720114367895312f60c8c6ec8cd709be12f4261885512d225cc99f89748173011405c813d12f902e6037804501721f349ea92aa817304f4022406f808a04f44bc404581de049c02281cd01720c8c172886100de00445b293bb0efa1b3c3a3931916c507360378011008a07345268327125a093c4fd41cd8d9e1fd41a9832313f501be0228011097a13bc6bf90a51a961dcc898885f14021b3c9f787f4808b01140ed801100de03ac17293190e824614320917f16c101be02281db0022096c52489fd27de0c8c95040458d9e073409188d7008a29244fe865509ee1a5c4848d9722461ea43d987b5091e453c3ac8747278a11f44618a4313ba116c084905c808b0b94661835709b2137c39f806f2262039446f88db0089073652890f91805049e07781cd024e0b343679304859b03bc16681cd024e1b3c52880110766136418f87a70e790ece0e681270d9e294434b80112796193c35887b50e8e0c7e1ac824f13f90b3626582e506ae1cfc8988cc309be13642444127839a02b40ed82cd141a03ac0088b3b024d0b360e6847100220b3426585e30da2141419f87eb063e27f2166c011039a076c17293190e7e44c426593e522f1073616682e50172218419193bb0efa1d1c0e683b305ca004498c8b6a8767073416693bb0efa1d1c1b7824d05ca13cc380805f10c202b41d984cb002245e42f182e915ae165c42b43b3839a0b349dd877d0e8e0dbc12682e509e61c0402f80b90646218400882e90996178c68f8ace839b1b3c16693bb0efa1d1c1b782e509e61c0402f80b906460c4c40d824d09961414172800f0022207c8bc82e92632178c2b78687039a2b3218fcf89064623c2166c0112796193c89f82cd063e4adc03a8a3e863f193c89f87b50e8e4c749d38a00859b4f2c32c86570c9e004400786cf0fea0d4c38483130f66206c8b78577146e4f0a092d0e30aa6174a077c0ef059a049418f83b30fea28542de844b27861dcc898911b1a7e4a6a1d9c0b906460ecc5a6832316890ece9dd877322624fcc357431f824a0b3407787f118220c7c262885f19ae2d2218fca15142e16f44014125859a03bc09287f509e60c7c50b84bd19ae27d218fc125059a13cc07787f513ea335c2618a12824b0b3407780b906462d3417284c501720c8c430885f01d602b49dd877d0e8e0dbc5a4877322621dc4062800f231a49bc9e583690c9e4cb465586af09be136c34a85b90c32185c09280ab16861dd43aa87710c560c4c94783b307260c7c864875b09ba2dba18fc6570fa22d1c9a3857712f90b3650c80eb05ca42cc5d492fd19862c0c1ab40ef8d9e0b3497f80ee859b1b3c09182e1015a02e45018a1d10c244fc6a582e30c9e285c6d289d081df2ec444f88a31d3a286205cc4c501d60b948f040ad815a1b3c16640ad903a1ebc05c801105b203bc18f93cf22b6440426c89110c9e02b450d92ab175502b605c881d0f5e004407782d9063e440426c93cf22b60d5c488864f0e8a45bc056813d1b8a2092056c0ad11f9207616c80ef063e458a3d7d13b017200443d78a1905b203bc8908ba9063e330c26c93f312211ebe16c80ef063e458c05c801105b203bc18f910109b22444327865515590b368a080b900220b3489d8bb0859b02e400882d901de0c7c8b193cf143a02e400882d901de0c7c8b1915b22022eb426c88228173207409e80b9279e209c16c80b910c22074077831f059a456c279812726124c1c2618a4d0f5e28fc2dc845d1469209e413881d01de0c7c09386cf0f5d209e9e780b8904b4f3c50b4823a556193c488481d904602e440e8b9f09be136407782d912221e4c40448238172208c36780b9063e03bc09393cf1215207605c881d049e4f3c47c482385b24f3c430890c903b207412c824d01720b6418f82cd10c2456c261893b12d2265c2668b22903b096c12786cf12b902e641180b8870b1b3c0ed40b99cde208c40e813d1afa0b64077831f0546048c007834d017244848a08b69049e266c6018c0108e2132c2f18503070a3e248bc801f11e102e64fe8a51049e02e2411c6cf1039207e2658006903b03bc18f812703b5206e33591a69033134c08b44178a0a134c55a84170226233240bc6cf0695205618c9180902713dc6cb4811a75e101a2f0c4c50bc12036318863900e51e5e26591790cb219ac23886d907320e7c3cb9294898f11c400886a51f12131c2f18fd300e5202695689688b13133c335800f0d26))) (q (q (ReplayFast.packedGroup 6 0x59e3688505002200cc3e190e3044212fc114813f0cd6086410f85b925a64bac9a685d505161a4c2998553002a12ec267816702f2060c1a98503003e4e5456c416782fe184c06a80c90692059c12f8299053637447778eb507de158a12fc25f053a3a5c6de8e93075642e212fcf6b1e6e3d742f88de682cf00dc0d281671e923d1479585f11bb5059e84f829f0e2643bc0b341a59daa371c76c90bd1cbd059e71c81671cfd02261108033097e0044114813f0f861b443358505043e003c2e7825f0d8e1a84296876125ca005400680f91ac615ac0b880890cda45cc13e86bd0782065e91d8197236a353a0cbc197034a067c79543c185c6422c173860526da284212fc7c30da219ac282800f1b3a13b41538a5307c60d2413e84cf0426162434982810c920b0496d8b110086097a114c7c30da219ac282846f09a6152487f808101ea030c4668a390ace0f04363841681031f0c1a282870c921a8452940338da2004410c8221043e0bac32088210d061a14322852525a6020411484db027e136c10f82210432004436882eb10421a0c34286410c8a1494969808104520fac56e8505163e256416d82a714a62b2c226803289b704e410f82210432004436882eb10421a0c34286410c8a14949698081045219ac28284db0cea073c36a8a5305920cb233ac50502262bf44d182c70d92060c35e84390ed209f226dc22105d6208410f8add068a256424d867505b60cac35e8c9f20b238b47a1861b216908a609b8417027a08a220bc66b0a0a030c46690a714a60e8a114cadd0cd60d144ac849b06561b3411489388103088432082eb0c8a1a1434185511042087c56e86d10cd6004410c8081026e2c8c09e841712720d1424d832b0d9a08a635e88631256186c11440818c824b4c1f582eb0c8a208456e866b0a0a020458f895909360b6c09c82a714a62b2c26d8033088a24e2040c52505d619144108505027e367415386d5079e0f4c19684b501022bf41a247a385ca28bc657479197a62e643fa869d09ef195427b8ee28ef700d487487a280673d1c8058e311fb24194019877e8ec71d8c001475b97d2447c1a447558c8e35ea39bc1d10e6d145e6488c75053e34421a4c3491d2a3d9414e8f4686930d24779829b1dad0d2614c829f20d1091e12383490a2d1ce6142800d2595045608a80d5027d1cde3bd86bc8e03472c4e3454789de151a37cd153138d181630289bc8db30adc17946bd86a61af400f8ae322a62b6235eca5d22a62962320c2eb0d0a02749f34605950a1cc4549450394ba296439889b48a0314047ac82971e75140614f904089f73b2c74882951dd1136e4ec8adb0e622bd20d2c1a5032d12262448f651e7a0a5c74a4489891241341498ef289130a5414f8ecc890b2e2c5b8444d890a17442268995088a263a226c44d0882269a242c99908822632240d1b7130d115e2398457090911ce4c3844b1311115e22b845b26fe2fbc5e2445b867e262222bc1db17864dfc19f4443898a4e52213c91b089a24921e6c47109964e1436c43b3867e007c0e68445123d0d4e52f801f15c90d46484873112f10cfe4c3844513050c8e4b4831f9006076a18cc01f0f162a32166c2cd063208d421f825a86334afc2228bbe859b076c95f8bc484fb149c00f827d03b62a742208aa884fb09f412d8443153509f622684451531096e553801f179508d6551801f17850736491801f130d06e618087da83673c8475882931f9d06b67898e87052e3c120b9c2392479049e69c8d4c81df24a400f8d8c818302b4790820b1c1502b610082031bc501567ed906b040638ca022ce5f1cd60a4c73a401f808a007c08e83190d3a13cc39b4045803e1f3c02a8909008a076c02a801f015a29242c887b50e8e015400f80bf8fca27f2056c01f05ea35f402281db00aa04742659179015a28ec05f8a43240627f205fc4cb268e0884343809c815b007c34e80550632406a022c01f00aa011422b919b0d9e2942022c055003e011405686f90d9e29442408815051e1ce2056c055003e1f3c5244045849a0114367801f00aa132c17a80ad0cde048c0078a51102a1ce40b982d705c609d414887a913ba4c843578597194a328451d85b90a023d5448440ad80aa007c05687cf1419015602a80ad018102e631886d080ab015406182ef01ea19bc269801f05ea048c1a585050d9e02e4168804f017e090457e81792256146455a40bf818603d433782ef05a204f40d981ad0d7a2b7205cc055003e0bd4091834b0d9e04f435e8275023a0c641ac873d0e6a1a7417b405585de03d433784d3003e0c6417a89ab05a61f0c09e80551a0a33ac171893680ab03d4177866f05a6030c00f82f5027a35f44d587c304ea134c18c8123001e21ac0d981b9035a02e489586bd0c8e1de43678623003602fc111807d0c0a0cdc39c84ed00aa2da2061c2ef01ea206205cc47303663cb4803806f85323aea022c7cf003f01bc05c8045003e004406186cf03b6096c07740c3808a02e4037801105de03d43378d7909a61b440618127039a1edc0ad41cd85de0f342ff41278186011400f82e3027a24da061c06f002202e402280f505de19bc0e68d7909a6007c982811704fa06cc27082fb07b9007e022806f0172007c126801101ea134c33782ef1af2045c13e83dd0bfe0bec1a884e0803f01bc02280b901ea) (ReplayFast.packedGroup 6 0x298205dc08900761a1c09b821f044200143198be90d0a18c4008808b0ba208640bf81d70f8a04e405d86b712d202f41a8843d13523edc48240bb811204e404589690112088410f80050c6200ec34381d70272174404587c502fe04dc3198be9043202ec05ec98112060b940728ed505ca03942068e8f0db6371a05dc48106da0b940728ed507de371a04dc0fd1f55022e10f800500762084044800f0cd2195c31180bb0b0a132c3038219044218a4367868715ba126c0088139017a0d1c045886301363f54927903e8117258404540bd868e25f44b7880b131502ee265850701fa1a1c27f40b780220d2a044c03b0c9e00142e882190442087c2dc800f002219a404480bb003e003c35788030f661ed48b787472786479c9dd84c3020e02f409f89c1031e26fc21e8383016e270a083c3450656218c1ab40bb803e02ec07dc13d124502ee002801f0ba208d427c864f0b722a2c34e86b50f6a1d1c53b831713ca271a044c64f0b72022454a8235172e2d5489d84f90d3a2df435a80bd01761ea2044c64f0b72022405e80fb0d9e2e6c17091cc811313cc32785b9068a0cac8e686cf01122a5a07dc4f30d3a1ad43d9916f01f648044fb832f239a1b3c51540fba77626f205ec8171355022632785b921a21ad43d48735229e02247a89149173502260448b34817703149628a268113218c314868715ba1034115903e810313c4932407b8112243a01dc221000a01ec09b803a80f701ec09c822105d61a448bc80050d9e00442dc80810096022c5a5809d900625a2045c97113160cc44aa408184420bac3489179000a18cc367862900f600440078669043e169c2e885b9068e0ae415b82ed0626122436e850705d60b5c027813301163564040911900be25a4401895b063d02060408ae081170b5c00783890116010c1d0897f01031e044ad407b800a088401dc0110d9e0d2c025803385c2135c199826e800b088410f85b90066004400286910d0e45e401d804f00f60d1417782ed06322b2a03dc13700761b441a1821f044200140198687009e0c4c348917902720272027c6b9009e3adc14a8ec6809f0a4c643403b8da2141401986810d2200140088221043e00ec176804f01fa04d416a902f09d20782027c2ed05de1a1c34891790da21414340868f0b7201ec16a81e109d2317c3669251009e0c640bb835280f70bbc09f85b90d0e1a448bc82ed00961b4438b86810d1e12ac25a82bb00f6041c08a831907822a4203dc505001e28cc87184f50aa614ac27686c50ae500ee11080330d0e00140258011065608840198687000a012c34086910d1e1b440088219043e003c09b82f30102173c09c803b095612d409793ab01ee02ec03d837f0bc902ee05e90c908d602ea05ec6d10e2e141400786c50aee0a9c05dc4891412149a025c50109f500ee10f82210432001436880330d1e1a443408687026e0bcc0408139001e1c5c35f8135017600ec2b8839b0096074201dc6d100661a44340800f000a1a1c38b821f04420864347813705e6020435f80bb026a04e41f5817f22f2141400885b90972139462f86bb03a2012c1d2803b017a0ffc244832304ae0cfc5048cca817b33841498c6e817717ec1cf91ae81031b7400792eb23e204e4040813501f602f4372817d197211b405d40fb804211a424440bb94da1222040c00f096a03ec0be81d1010211a423680bb00f603da040c489262a29b2002c0110066088410f86910d0e45e400286d105ae16e404082ef05660bb418c83532232017c18f83c1803e1c0218fca270dfa2f4218cc803031e007c51284431729063e4e284431511045635e8411022a1cda083c3190f210206143808125a5001601986910d0e45e436885050d0200443e18221043e16e40078139026e041c15a82b105da12e409a8b330d2a13ac3628761003600346d487fb031e468c8b58a6d0e160014565920b097a0e1a083c011026e1b4409c80330d221a1c8bc85050d021a3c3e182d70442087c179828716f2149432592d303a21b54153805f0d9a0c4c04e870b08ae0d7439f87410e8a44c48c2916f12d2429408385911431027600885b904ae1e4420a809d12d1095e4b4895104ae43d2114c6f30efd0696159817482ef05dc3a982931989027601982d70b720c7c32a8e728113007c4984033844200cc265809d22f101be3f987f480671b44335850500220864110821f006612fc3e1808900de0d2409b81a50d26152409c83c107d6172c11484b7050a0a1c2b384b9002a1a8436a8a531b3a115c1d183a50426121c20c42298a0a003c1a180fd0452159c29684ec87834b4c5368021245647c414383990b4506960448139099e1a342528089026e088401984bf00de0d2400887c30da2087c53685cb07820f7c1fe82290a4e17b445883430f460a145bc9187034a060c0728be515ed0f06365916b001a1d82114c66b0a0a13ac1ef86cd148a0d3c300406f8112004401987c3097e1b4433585050432088410f85b9001e10e409c90e30452173c15386950d8a1b1c350852d0ec20a1c00d800d01f214343fd866d10d612ec09b8b1700de0f043298d6d04be0b9c56443c185ca097c987920a84bf353c69e829f1b2501be0b3934111fa097c54f806f1e59097e18b850b13f908a68bd934d0d25059e5128a1122a6289a044c0330da200440b380890101)) (q (ReplayFast.packedGroup 6 0x165c30393af039e4e2c9fb8569051e09840cd852902fe002c1f5824703f605f43d0817b04ae18cc035419b82fe40047fe819b0e76181c2cb83eb0a2a3ffa130d38b01c2156455a87b1007a4fdc2b48c1b0c8a13b2035c28f07d6181c082806b1ffe14547fe406b8c0e0fac12381fb02fa1f4c0359045209639dc1d686e680d7145403583b12085091e71285151c4505f67e785151f9903869d787b1007a07a412384830e760fec07083df0a4a15643aa84eb09c62ad4005817d1af9091e2ac93af0eaa073c04e82d7048d095e8278d87208e4004829875f1cf1091e3dd83288453339c1478c7a844307c419441cf84421ec400581ce844316e404e833b0c8e120a04ec6870139019e3b7871d0dd2011c1d78066843f3e3419a90268433301c60484ec83ab305c60a84ec83a3334466984ec813b1ec4005809d05fe073e9d78559062207c20d1cc3f158e33ca078c49d228902760f487b1007a16e40d184cd218a04f4078809d0399068e41084830c8a1cec52985250ab24ebc3aa819b0f6200f400581e91afa068c20180e109c605f6087830d0f6200240f4868503aa0b240be41a3854e1184283813e8337190c93793e6803307f400e80191c0a382c2598d2083331594377418f83824ea20bac66f08dd040e20f8b7e818f040c172806f04c62622047c863192d022e06982228113345465d8d070bce3132038c0710112403c800828f1d850226044808b051e3b143048ec08117403430490108113400c3048ffe80e301c430686171dee4144147906c80e34b84038828f1dea184477d4071a09e1844829403b9fde38241f98fe6800b0ebc035400180e200142e4803b0002191c00782c30d9e095c31184bf099620840c785d10432088410f8011223e1de40198015003603e41f48f4f158a031c62d8cb318da31146478cfb199a0254018822880e300142e4803b0002191c00786cf04ae188c25f84cb1042174428380110fee045488f8779252e0f9c1f44001831e00ec000801100e20bc42004071802205d4000817f0586063c01d80050b4e17442e486070432088410f800f0cd21b3c0198089039e075c381821316f218cc31484a521ae21ac3118281027e06641a48a9f00e2023c04580bd87223aea045c08b017902260ba8011000a0b0c3678033000205fc0c7803b0ba2181c10c8221043e0bb45bc873903a21f1401b8199010a066c0448633048d02260458088833718a4002408ba49e022a0cccead1fca0a7c78d408ba0fa022c7ab40899c7602246ee419785e211ba0bac507058600ec00285a70b92003c0088137022a04e409a81750a5e18cc31486cd09d61d8429685f522bd05d601d87c3058600142d385d10b9208842dc800f01362ccc2768099072e1084334865109724d5c25d8691069205d4240898082eb05d45a5836705ca2a7a0bacc1123421dcc898939510064e5c5d6400180220002042c319202d000600286cf000101fe00d8015018e04e48af4001800a18cc01d87c30586063c2d385c90442003c33480010a0e04dc04d8115027204d4042807f0a4a2ccc36984b90ca2464c34884cf1aaa098208ac0fd17bd01fe0428525000a172401d809b000204dc283800f0cd21f0c369807f0d220bcc15a8a5680ff001400786690586063c110821f0d2601fc0c190f70335021600282c3000204dc007866900761f0c0c78221043e188c1458287001a03e42868da9010a3d3c34882bb032e0b8c17388fe8137192c355407f800a0b0c000800f0cd2063c110821f0d2611fc03f82b68003001400786690586063c01d85d10442087c019800102ea0acc200847f04de421c03fc07f03460674796407f9e86066480340018066001431482c3031e181c10c8221043e00047f090171f463d4c71d90850302493a000c033000a003c33486290c660b0c0c7803b0ba2181c10c8221043e0c64187811508de0bbc9558285048e00349b7803700fe14ec000831f013501fe03f8ddc863f42d404443199c2a3cb485a8f86822b00cc002862905861744303821904420c3c13783a50b021e1c08a870f0efe38143d28df084df4f2c137430f831a283a137c26f06a61af42818447003e2b7a170cf8304623fe215fc2bf02e90b0e16186cf00090b0e01d82fb0f8600140c785d10b92088410f800f068e0d2c15882c305820afc2838183039e0aec25f86470ef24b9c34287f70c46006c1f442bb800a063c895847f056f132c130c005031e00ec200826f0c661744110813904c2046457b844706910986137826101ca0d241b689d684df2bac5768fb713a909861308af315f61e7c57b426192d245f4499425786061aaa0c7c631000905de1f7857882d70fbc227407f80fe3c7491a8f5a828303f419e82d4826700441a241158eda1cbc08a8f111e4a08941304115822a3c049278dd2822b1db439790ce820f141c18740bd8e5a38fa04dd0d5013502ee7fe90491c46493c7e6409b8c6618a47d78dfb01163ea2000c53b0f0a1e1c3c6870f028248cc84f809b1be6381c000856102d5026e0a092331c2d022e1f78763028100ee00286cf007501fe1d5807e811314ec84f87150eda15ec2c08561075637ca03fc539217100ee01d80050116003c33480891042193c110821f0b72004431886850d0e04dc05d809b00fe2bdc4ee92d909ed01fe03f8139224a23d204dc1830136) (ReplayFast.packedGroup 6 0x5149d6876f0546077c2ed903703e309e413d866683d30cfc83085390c9e07a40ad93c11db607b428c8009036e0aec3a582a30f1a4eb40bc8f9a83d30ebc0bf81a91f3607662b0857f03830ebc3c486e9221d06fe29c85370a6a424a0d1c92f11f9066e32a881282df006c086890c8037006c36789090fea05bc4b488030b7e00420b7c13f00362424279866b157a177c47f86cf26821fd4352850511f21f1c23884cb0fee31f447d831d12921d0c3a2879922de2f04284890312024e1411083e301ee19b200dc13f0cd614143e388fd0d3a05bc1a180fd026a24243c98969059e21e45998761003600343cb8da882df23e447f88fd062e23ec48484f30d9e1fd49a089490e7e1d14898916f22ca164489685090c9e25a49f68902821b04340b781bf11fe352c4b493cb0c9e44f419288f882df05bc086816d026e066c89e416f82de04dc48c416d8c9e05b20b7c01f262e05bc00f86970022043403a89211302170c9d2416f82de068c47e81bf8d2e06fa0d1c16f12e2007c09b891682df1a7c086816f026e06fc47f831b0f26068c89e41bf821a13147db8cab03474fcc4b4416f821a13cc53e816f22ba24620b7c69f021a007c3fe88f30f26202489e410d8d2e003c0d18011130e07344bc91410636141c09b896b12120d4407e866f05ca25a41ab9143099649bc9e5873d0e7e1d0424c848f0c9e1cd48989185021a459499084d9133a0bdc17c938506f609d40ec89930dba019449b82cf05da05bc45882de8347068c4bc81cd026e24247db8969130e45044b580fd26ee0cf439985070cde132c43c93cb00ae193c6af85e3026e242417283570e7e44c495b86af133a16e49c286e311e1068e17a8d7c82e70c5c4f3416da5564442078c49d094e12a40208471220605cc07884e7080e04640d1816d037e11b40678465086e052423a87b70aee1b420dfc47109ce101c08c863d03471a246238c4f07da3122078c0f102e70874254849d02da1f24410869281e305cc078816d08e20104881847508ee12a4255821b135e1c84144806905a6080c0d48c47185a07a423d8c5282e703c4238804122064fdc3ae40f182da03c41148cf281e303c40d4820f00d2086c9fc8203066903c690b84e708e201048818407043605b407884a909560b44238804122061f240b98ced187e30746348cef07e60ebc0728a2c82e705cc16e81bf034630f20dfc28f054a318a0d1c4710082440c6708c1919ca0fcc1d78a2c82e711c4020910302e6068c072828f140e33820d1c4710082440c6378c7718160fcc1d78b8282e711c40209103188e30b40728a0682db06ec23880412206057410d93f9242e1f540b681bf034613a4273847508ee129c25484ab093a311c19a8219189626bc17d8289056601a46218173186506fe2388041220611d423b8d09066630a43ae8d1305120acc1d78ca703262baa0d1c1bb04364f0400591e30a36080c0f8806882db11d423b828b0f560ccc19a820300d105763cd821c808306fc02081bb02b9010623881a32176129c24e81bf10b60704020816d07ae0ffc9d7833b0356156c23a865b08ee004410a828b00d20ccc66e847112d219546158ca91a2e0894023826e837f068c109885a82bb068c36084712176139c253849d02ba06fa19fd3af0435084e23881a30ab611d4254865b04250cee253849d08be4c020dfcd5d0fd209c20d1c1bf067600f41b387b12156063c0d18347067e30b414e8c5286cf0e9423a84770a26000410a806900220a2c198833504960cca19dc49d094e0f5419d85990fa90d1e0d18c7b053a346219fc5b90412068c633829d19b10cee24e84a707aa153c1d2847508e211dc0088001042a0a2c32d806906620ccc29f833501264ca219acc2d18a60a5c61e433398f6346414b8ce68663342c637829719c106fe253849d242e0f541e8863b037e0c9e06c82708497024c88a406d80da2f74125832703f640141479012864f01b41938e3886530ea421881ff03f230ea193c06d06be0a3c7154323991a322c276431f8cf24edc2b9431985b62a7a188d34b25710c361d883ad1c890c2e87b912a821f1eec087881085e310e401083c714d90b7e9d58024859333cc67a860919dd0b0e71a8e371b7238bc69384d11c610aee9e0815b001a1672087c10f00162e1a15bc5f308e213249648f4f0ce60e042c386b6856b13c44c24281801e1872137c18d0e3509860ff8562822712b40894199805e171a04ec64b013905360a6819882c3058410a425780e6088a123c7670001088630186d4839f12bc33b40b1816217bc24b419b864e244a0bec1871ac105ee2e88408809334d46c78d911a4e01246c541059f3237bc7cb8f9b0f1e3e72070c6c10b990276185833680d70eb40b540058ab21ec401e8ab501c24e2c2b48645000a01ac60684ec80d7073c9c593f70ad214a404e82d70f62002c0358767044101ae002938b0ad214a49fb81cf013a0b5c0f4817f275e181c2cb806b07d61cec1948eeb1dea05ec37b8e6280d707a42cb8607000a4e2c2b4864501c2156455a817f275e01ac28a8c7109d901ae002938b0ad219140708559156a31e42764005a71615a429493f7039e02743d8800b051e00143b381f105bd00160f493af039e4e2c9fb8569013a0a3c130810502fe181c2cb806b0e76413c002904680d707a43d8803d013a)))) (q (q (ReplayFast.packedGroup 6 0x3bc3f7850708a61e0a0d5cd7d01be00f400293af091605a418082fd03da063c3f1818b03da05fc0e181ab03b200c40ea8db3213a3ee484981c12111076677a8eeb1dca350c75283af055d07560188297208e413c7c9903d1b0e07061168066831740b47618297200105a66be93af000a05440ae87ff03163f0c0b481ef038230d414e82fb201e063c0dd8d81100a074410f4169a75e3f0c0028d7d02ba1ffc1b2820302d23a9c3a58297053a1e347de82ff031e06ec6b4801d03aa1f5415d8fc505464eb20eac18f1ad24ebc7e1854302fe070c0ec8fc4831700140ae87ff275e0d9470d8dff1b86385c3ee8297053a384417f82fb031e06ec70a8d231bd608e437581d11c3105769d7800501ce057455d81fd18ae391c72c82fb00720a7471e82ff044e063c69781bb1bf2062c0338e5103a3070c3ea41bb856606ac15d415d800a039c9d78e0d177a370414b829d1c020bfc17d818f02ba1f5415d82b3003105760e181ab0031039e0fd8209036d00f606f8d7d01ce085c22a87ed215600143cd93af0d5216a401e817f02ba01b40e1925521c60cd4198806903f6074466a81d508a6157c15e415d9afa0bec40d86d081cf17641f580df1afa039c92a815d002e0a243eb87df0a66154c96a819706060a9c0dd870b03f2375c7998f151e5e024c1d5923883f30a7c24641bb837607de10281f9053e37020ddc03701be164c0dd8dbd1bbe378c23d83ab06ea186c3888bd30f1209642c041bb83f63a247908f1d08f6186c85e83ab12d2399c5f680c907a5065e00b804f18ca0a5414b836a82bb037c6be80e70602013c0ae8c5f040a0cd20aecd7d060a03ce92a878281cf17641528551048e1f7c2d5832881bf037c61380e7237e091a073cd7d01be065c0ae8c270da21f040dd84ed094e12a436585d90fce16e400780e70d1e03cc06c80d303ee4f5c1eb85a504fa206c17d84888377037c0cb815d184e1b442ec87e71afa139c1fe85a907f60f7c3eb866b01e6034c1e9827d09120bec300881a82bb065c06f85d91afa11540ae87c9275e03c40dd86a907c2294c06c846b277204fa06fc0df032f04e47e940df8452065c3688fd301b2034c9a3840507c6139c33585051afa003c13687bb00aa09f4267859922d22e3425a92f301be0bec40d4197a75e4e8c3e4822908120364135813f274206ec9da405590e20b3c105805481e709ac0cb813e81cf19ac1148d7d001e1a4c3e487d905d6206c18086270aca2364128854d01ce03cc2d788011fa503ce2a682eb0cd61414007852b0a3e16d423a849505060fe4778827d06fe16641dd802501e60b6a128c40901b209cc13583a7274108a66be80ef045208d4368850504a2007c552880302324f2c93784cb0c9e131c8b0813d05ca2702128c6d10a0a08d40778d7d178a13cc4018119279649bc265864f098e1c2409e87b313222882114cfd301de093409e822903b61fd427884c523421dcc3be91310e8e0dbc40186af27e62f4a114c13d01a6036436887c10bb203bc12682b504a208a400f89c715560b948cc422997a20ce411442518da21f0428287f70996178c3dd8250856b19ac28284f108960ad43a48d0d0ee61df43bb84ed0eae1d1c3cc83db07ea18943108369075e15d42ef83d324de1b34189835910062eda128c1cd0bb208d407780d9027a21c421f844904b609b40848a9b17722d648d48a3083b30ebc0ec41c19e4606de7fb8eb3275e3fa42a1829d052e3f747e8818f1aea07043ea82bb1fe20a8c15981b71efe1d2c2b081930f1a49320e0c03502fe070c0d581bb1fe23dfc7e383af0ac2019c0e082510af9080670782011cb10b3e6f08e4d0402382215ec3af0a724a041bb42a589ce2ad441093988543007c52e428980d2308c0fc81fb185d004e46c92f106021f6c183801284270c4c26e832a82fb05f410940c5818a0a2487a896885130a244b881dd0d9e26244c380c502de13148f3877322624f2c327870900210a264b180c502de261c150896904f713149f98698818b258c0628971026e44ec48c40c592c607740b68987026e246403a89810d9e261c2798989056a16f43b88773018a44c435684df0ec909e686182b482e30bb40b891c304ca1b42137cfe312d108a65e88155144d087608681a712d2454c4be4065932e24ec032816e833f0ec45f34187830e3df40c28d72830f067c0c38d5a82fb05f47d181851b3105f60cf817c8433067c0c38d6684273d4c78481931aa107c657281f1041f193c32a93cb15c5083679080ad1ecd07c62cf8ae883d3315c6e741dd821a262a065c729226208342e18bc703360462060c10d124d02460a180910182080c0658f00834f04344d94191821a24ea0a2c191034e351a0a1cf0f1ece064c6ab40919bc6374c0c98d1c80ab3c7c1018de0805f236402a82ff005e485c569402f828a07a417f88d9005e050c1018f750352056c28c86d3012239c20a1cdef0352056c4cf93c0805f05140f4802f06c214d446c81430ac2011c91e81df275a0a8c1078e030b4208e40ee8e2d0bba07c470f420f828a07a40238193075e00bc91788a483d30bfc46c81e904060cfc7eb41e985fe236419f8e2e83bf1c7c3b687190e9a0ebc3a885c10b61051617f88d91fba38d40499217067e2b4c83083af00520d8429c81e920e64fe40bf81a91f36011c15e80470ac2) (q (ReplayFast.packedGroup 6 0x1b4431b85950b2e033417540998132036c368867f08fd036e00580b9018e0bac04c86cf0b32057c1c180a303562e8c9c089688133036c05c800b05d6000436793cb22061ef404c824681b702e4005801105d61b4431b8597019b216c245817b0439031e05c800b04361a0c06340c98a96153c00580c78d1e0baa05cc00b017207443e4800501e601b40b4820903da18c410b40b98016003c06380b90a9218c432187e70a0a1a3c6be85d90d0611e41ec40c78d06002c17580c7021603340e0804e818f18e40e4826c813b04ec10081ff04163fda03bc29b02b100de170822b044a3eea005c09d0a0a1a3433f82310022000401b86c900161b1415386cf0d1e1a0c9e58111002203242b2821104361f0c000813f04c633dc06e82c5051614745fb859b268e0e9422c865d069201dc06d80c70fea045c2258133944e007c4e3411793ae0b8c51040c7818e0b9c172835308962b7a06dca9f04be0a0c08b8f4b1bb6036c1f880e50231045e14f9073005a3e7a06dcf071e323d2c6ed823907e227e2064c21b0f860a1c5ef851d09724d4408b813f04c60cac18c403780161a3c04e8037019232dc0da85fc819300dc34786832796027411880110016086c00086cf050a003409c82710b3248241144099881229b201bc09d0462004400086cf0a0a044411880110f86027406a800b0d061a34282856704360004367868f0cfe04fc13180c9006e03641a4809905761fd4063814e8193153433e4099806e0aec0a7829b05323bf43058efe80170274118801100161f0c00086cf0a0a1a0c9e5811101320a1c325825909da0c4c099813900fa088c128872b0b324e84536816f12d203148ab83508133027411880110d1e19fc00780990d421b1c351876125ca163c00a824081330a8c341809d0a0a1b3c11880110f86002c06a80c9000204449e5868d0cfe12e4347825909da2c6418986df027e01f4111825101b60264214866081b74f2c00880db0872081c0ca801f038a1784930930f172907165cb873117a10656000860505ca455c0ca8dd503b5035606e8bdf04e61d8426e40c98d1a19fc02693cb0796071400080110d1e159c25c8f39074608a412b80d5019201f421941118f861a3c346868305020714088428181862f7c08b41118d1e04f49e5868d0796044479c8229a74211b4157400b846200443e18001013a1414362800b0d4e095a005c231013a1b14364800100221b3c347867f0d1a1a0c9e582510015081e0b3801f13761be4103410385ce0b8c0b3400b8a0a0a9c0e2854f0aca1f0c00785ad09da14ac15586fb0452057c897800b02060a02114c1c5045204fc29080da855715943e1822084a3094442d42a78f86045425c8135085a4a341df83bb081108c604e81d98d9e00f20acc29d0295027615a80b9013a0c0400886d10b1a165c0ad8256813b1a3c34182b300660d2c04e80b927960a9c36886070c5a16542cb80bd04ae057c881800904820aac0ac829d03b238b40498fd482b33b9c7508dc91dca3b84756823102b10aae155907f21123f940ac8e40817b02f480342a785fe05843ff829d1d7505861ce8e3d03fa381204ec2b30d061a3c04e81610f860a9c818414f829e41cc71c90750a8242a20a7c545053e053c76e90a91b8d0aee01b82bd0576376c7a68f4b0a7a42a215ecde71ee23dbc7ae853f21510aee01b829d1b7a3a4c74c8e9b0a8642a2159c2b505660c043e1809d0a0e40c215ac6390da10ace05c82570d060acc00886d10b2e165442d848b10b204e410ec10d034e26846b2821c8567153c92d815a824f049c69c8d89053e34ea080cf2b02023ae2157ca6d06910a9e1a58033191e33ac14d8d028507097c74f8e8f005a3b6a140c40910e612b41cc8b1484e70b045ef42598d9a1374338403b87e200ea128c599220507ce8318ed5052e40ca0f3c00f0b32163c34d85b708c9028e0008215038a03cc0f68bdd0126079c39287270e9e43bc0f982511a7a3b7c014872301463b541f583f107863b5a128c00103da08545ee80f30126071412882911a7600a404f4251876a00a405183eb07e20fcc1db83c31ddd07ce079821517ba00c488e41698356324a0aec00505fe05740b4416582ca2b72079c0f306bd05363ec828705d505262b2862d10ee153c36b868305ae05240a681f28293153c31685650d06052436887170a5615dc2d780012796440c20384650876091e16b83b7053a0a4476641f38a9e175c036800b03e5053634686830a9e0a04008864d029a01b2114c11726462f7a103c20714fe04dc5054207818632dc4e241959c2624d48098eb92012065480741d99da6416c82f90571c5a06561f9877a81df34ac7ec8f971e8e39ec0289066807b037c01e80ef03b208a4123868702cb059496f819518fe0824147928a82cb08141038e35051a0592123c0ef007a037c0ea422981be00f407781d503b203bc06f868715b90766077803d01be07646be807303df0c0402741d981de00f406f81c303ab01cc1808d7c8387033408581c198fe0a5c94582091d3106ae0d5829d051e40120d5cec705223ada0b4c7ff053a2aec75340f381e638ac1478e3881e70a7414b8e1e81df4ebc06f8005007a35f4245816906020c14077833501e5043e7118ded247a3492077cd7d01be00f400293af091605a418281ab041200149d7848b021e) (ReplayFast.packedGroup 6 0x213205fc27100e20cb449c884d020102be00e82f305b609c436880791afa0004283800b06261b2404b82c900e20d04395825681573e5c73d90652016432c11740978fea076c4b6915721c209ec5cc4047941205bc81d91572355001e0978006808310e436884eb0d8a1f04217800115fe0082003c6d100f2001c1a1868a8037055408c4007800e006c03c8d7d000204e40208047087211cc8dc8bc517de2f0a023c6d10082141c03c8007003604e40238d7d003a059c0e280970d8a10ac21284ed105231ca04bc0010cd61b3427484eb26ae10bc3de836917c225a2020c5070da201e4003801b0272011c6be80010cd60074005845b02ce010436684e50d0a1a44267846b0692086c1e4807f97321cc45e940418a0e1b4403c8d7d0002001c09c801b008e116c03f86c5247e13b43e18069012e11a423583eb054a010419a833318be088c138854102fe098204bc5070da21b14276847519c6101463980e705260a3c3438569064501fe33584e709d612e4366928d0d0a1a4426793a108d6440c1a4404781561b44335801d0726129c02386cd09da17ac2ef83db08b6059c0e284c50a221dc4315841b1726454c5e440479afa0004368801d0d2a13ac362845702ce0714262930f070e2f4c2de811915fe108c060846a800f1b4403c8d7d000219ac283800f001611c426588790272011c8bc926f000e1a1c32c86cd09d614b41cf85710cda481c18f8405004244143ad40478d8e2cca003c4cb0ada001a00dc01d003601e409c835112d100ae17280ed22162ea446f88db0d3a0c5413b8b210e7a1cfc3a08abf0e6a44c48c282a9055a44a4247865f0cca136408f81210f722d7c35886b30056011c2dd406383b6292450c85910f6a1d1c05f401b803a04e445886d100f235f4000806300fe46e40718c1100361314057407f800219ac21c842508461b34274809709ca4d5c25d87bd0a220da489987730efa088c2c18747049a0dbc1ae87f500fe13bc23e829d0f5901fe50b87e513f5018e00e813911621b4403c8d7d0cd6002c03f84f301c6018c21c846b2786133c3b9877d22621d1c1b7835d05ae0b64349864f0ef2459458f8a0281c74d04061d13712d1018e000866b0a0e030c07186cd17ee018c145865b01ce102420284e709721a4489982ea81cf06f40108c7319c60a5c68740e3800219ac3b084e515fe1a1434880210912086c0b440c381560e4c599869515fe1e4c010811927861dc43be862b0e8e1bfc1b78a40818311a41dc840680f7494c53b401d803a007c005807b026e03043c584d3003e1954061813d01c603d43d980e681eb45bc3ac91c90f2a0ecc213836908a1039e00f93ef0b22004448b40e38caa007c852877322624fbc2c8929b00222a1a061c01f01f501ee09b813d018225a4368801f0f160734955864f003e01ec8b08011122e29ec34c891d09864cfc48d407ba556193c93d850509a6007c17182d900f62454863891b098e130c34c8916818304dc09e801f0d9e030200ec13d003a261a041c69701c629941b9401d82da13cc00e81dd0d9e4e74287877303ba1b3c27991310d5e45940874079807a004200ec01d0546031200ec01d09e61ecc8b7850f214a01e436892bd08ae116c5f786c504dd01e636781dc803b039c279800b021603d400e82ef0cde030c327807901064e6c8b286af259a16e408786cf173600446bc826b00e5043e95e85bf002225c2085cb77267e2dec0cd859117022db4367801127de4af2073c0c50016007432781dd0d9e4af42de82790d5d019e71c8fdf006a418a01cc86b0a550076177817480330a8c9d7818f056206ec01c801901ce080c7e1801d1f8a35a40c9806681cf37ac59e8e191c2e348c033c04703be367a00cc209003100e69d7810b01ce303c0b08e0d1ca2391c6978df9044e00e403340f3979e03cc0c580e718ad03ce5e7810f040607f4079410f977a0a5c1b1410b9c3640746c08805043d03ce7088e1d052e370a06dce251b9a0a5c72a40cd81e62f7410181ec80ef01dc04e40c9886a09f2053c09d014e3b4414b814a818f3abc1018dca81773a8c7c882971f6902e60878e24814f054476882950139028e05180a720aa0a4c77e40a7853e0a5476740a39ede3a6414b8f3e813f424c7758297208d02666d98d43052e361a01bc0370c2a183c7b640379ec218247b140358b42028a005c68f014e02e404c80c70002004400581390d064f2c17581ed02d203cc128821517ba024c05d815f0012009c04f86ed21f6332481a83c5048200d416d82cb06961b2401b82911f2902ee347800b0d0602e4175821517ba4f2c12880f3018e05a400081ed0192003c0bf8599035e055c2c585970da21c5c2968035029202ec0f38619048d00d604981f3006a027c37886ed0e9e43ec81a87231f3d02ee000800f03da05a4079871717ba14ac2d0924f0d36028c1c681f301760a3c77640a7827a0266341868f0131028e29f83f30b8a43c400140998132028c1d28ac30172000400582eb03da08541288bdd01e6092c0f940a3819a1b3c04c80b90002002c05392ab05d607b409b80a3220603cc0f983f3274208d408c8a6d22a5029e04c80c70172000400582eb03da05a49e582152206028c5ee80f303e6024c2d080350a7e0fcc05386f10dea1d3c37083790b8a1cc430c91531211033605c80110016))) (q (q (ReplayFast.packedGroup 6 0x17618283010f06317c105833480b7007434393cb0d221a0436782f31afa001c00584b1095a138c28b8ba7197e0f5c8c78301025200ec630812705aa082c1c5830c80b312ac2588f8880af037c003801d04d204fa026c0691106313a023c153012100ee96f8687014500b6016863501bd00b606f8047005a4e8c9d78151002a35f417e82fb06260934003801d0016181c31e813f04d24fe41be93c1019a009c36c86cf00a600ec04c809f009a066427e403b819a0b5c204805700b2080c01d8235023242948ad80cb0ee5016602c805b052e3804714823d0171016e72d8e491c9e383c0cf8d3280b3031c0cc8d1a80af015c6df8ded052e37f202bc20300763e047bd85791ef101360df81e90132027c1d7819902d63eb2023c007003a037c09f802d274603c49d78d7d05fa0bec17a8007003a002c303863d04d202241e993f92782056c0668009004e146429982f303ca1a4415c84b90746102c02380db04063f3c75882971fe5011e04f8e51212a01ac6d5402d9afa0bf401682fb0d0e029a016cd7d05fa0bec768800b005e0a34147814a802b1b244224007809a001c00a801d008e1b3c16b8139005a00444b480c5021a069c4af8cfc809b0054024c6872795011e00a8007003a011c34386cf279604e40164047802a0bb409c873300220054005826b0d0e1a043488047060217e40a040478272004400c879b0512065c1818c7c803301cc5e7801901e500b60b78969021a1cc44be40259b6a36ec14b8db68043397473482971cd9005609c801d02de00b4010804700b2001c00e800b009a016c6be84cb2256195c000805f01fa19bc2838879002a124c09c84710c0e018c1f5938508ba021c1d188510f3a49bc2ae817100ba0b4c02b802527f20c4c1268211020a02d4024895703460194329889b0d3e090c1ad40639afa132c89586570002017c07e866f0a0e21e400a8471001e018c083853100f22bf413287f9077249ba03cc4cb2256195c6be805f02721de46d4831324fe0772031c47107464a5405284fe80bf19bc249850701fa132c2388001001e3d3c29583e509da0cdc031800d0fc20a2c1328afc80b7008403c4057802a11c4000800f0c7e0ee402e8056802b005402d922280bb148c27f8f4f0136119c562405788e214ac1d183e50f7e13b494a80a90fc1009633788791162015c51e886b04ca00943fc404d804201e409c80c2805b011c33780fd00b2001c283800b00220cf46bc8139005a17fc31a802e808f008402e8021003a011c026800b00be01e609c81a680bf13cc26293bb24ca1dcc3ba877d0b0646143a3815506de093403c87b9063a017c59f801105d22d9426581390bc6075c0c84079827225ba02cc01d0042016402e406381fa1efc15b929480bb04e40ee405985ca013609c816e808f04e4086404195c207c201fcd55033a051201cc9db13ae1e7c4ef40379b3a0492016d14b0cde35e4169848322561274015815d035209aa015c00f21c61e6c2aa8038804b21e4937842301a1008636780078272001c368866b0a0e0074007800b00f235f400085fd004a10e401584a501d212ac25a8131008213b40108a5308120f8c22d86c3079a0dfc2f687a3224225a2010c439004229b45ed83cf007e44d2015c0250da2001c00e813506261b2422b802b0fea49fc0ed402b8da2001c03c81351afa000401284390d920bc4202807d09ce1024363934b07d6115c18985fd0cd6141c00583c9049a09c410d835902fe1d0c3cc802b2796011c1d284cf077a0164016804d006e183c29d8e5704c23fd2026cfb11ca2187c74080a11b5500b630a860b1ed236b40168fb2808f05fc00584390792141c09180470d2206c425c804d071e002400683a3050a157405186150c1602ec0d980b31d0501360bf851d0a6617dc05186150c16394c7b482610365011e175814d050a1474006838e805735f410d827100021b44335801d00161a1c342805903a60ef40268b0a804b1b4400385fd00f235f4000866b0a0e007400580ab008e04d418986c70d92025c01283c9005611ac02e8687223e01c202ec0971afa00049e5805d12d2195477c80e501cd00ae9a5841d0621009600e86d1000e01e42fe8047026a0c4c04b86c90d8e02ac6be866b049a084410d8025050e447c142851d0a524f2c03180af00561d6a031c507001a35f400092971502017604b8b8500570b5c06283550e8a45bc9e184850056018a012c00f0dba023434381c703621224057846908d64eac02e91b30049023636e8be905d60234057d34b0622046c41f408d801e11a423593ab054a02340578024808f02ac368800700f235f43358507001e045409880470422086c0608be901c611a423593ab017d03063358507001e002c34381c70912038c234846b275647ec1bf86c2808f04c4368800700f2045407484a5015617f46be801d001e002c06082d70d0e45e40768047009d03b64b4912101cf4d0447f40e381c613ac20f86cc81c712d42559311086d030603c8115096a12942fe8d7d00020304184822317d2256403e8437240d03060988079022a17f46be800f008f055c10a80f725224eac2348047018902fe36180af86fe4ad2055c6d1000e17f413886d1000e01e46be80010cd6141c00e800b05b60bcc0578135094a12ac08a869325ea02ac05f86c50d4e13b412b841f17ee) (ReplayFast.packedGroup 6 0xbcc00680191afa1a443408007007a45e4014830105f607541818289002e0ca42708633006e00cc2c980351e663c5479790a31bad00d61168655002500ce0fb81f88053065c17e805905a900960058003003a1a1c179800d003235f4348800700521b640d2804b009e065c0e1870d0bf216ac2e9803302a608141a9802500ea08cc52a4033834a318462f81e0805300a478181ad1ba60c040fd8f00805300a40ff820503de3dca014cdbf053e37f200cc7e30f360062006c01d0d0e0b5c0038011001a4f2c011c023026600a400f802f944a4e0450840298c0a33f44e240238042039426080230c0a33f48d88a8a8047039400f8547038900860098021038a007c5554021898a005430281731511005600f89071729004e53a801f16a50036008800d05ae001c00e8acb00260124018825504ba18144fb802316a5004e008800d003a1a1c00393cb005d003600e86910d0e000c003800b0c0e1b3c006801122f20d2c019803100260054913808503023d4a00ac0010f56216c00a818d210638ec83c8cb11fc1005670a90191f8200d480a401380023e1c7d18df11f4a0c3c3d5885b1eee00d47d0400d803a1a1c00386d9034a004c00680110066337c681829718d9004e008803318d630e4680400d8d220782001c013043608440008007003a002c006801504ce098c34382f30d22022c06c80cf002245e4017803900420ac40188029028e16f40014029828608640148ef480630d4c013801f0a0500a67b3829f2139000e30a803f0006378c14f8e54800700fc00186f121b600ec0188029220e3c8201fce611d2e3a8c6a080511d6100ee01d8541246605f40c38029047e3982014c29f005236ba01dcf0d1ea608e479040298a8248cc14f81851f690086000800b0076049c244861501b606cc05d83f10052441c11d80211d0a0a7c7304039801a004c00a82670d221a1c003917901b2084410d800101161b44282826305ae093400581a503c200ec24484a709ce0cd41eb840507e200e2017c7f500fe007c546400d8026001c00e800d04c604fa006c01304360004003801d001a00fc0178011005a0b8c17389f7144e28444de869d274a047419787a90e6a0bdc13a92de807f0074009821b000e002c21c8c95217e035c00882db0cde00b417182e7020600fc4fb8a11137a3f2419782c7211500be006801304360844003801d0016005413380010116004401682e305ce00fc03789f7144e28444de85bd065e045c8459347057e288c2228be8805b0d4c013801f05ca26d2013cad913a62b244838a5a802b0074003813e801b009c0098007001a1b3c05b400d84e20364009801104e21b442828007004e079400a83130026086c1088001049a0074007800b068a00b439080d50dbe022c02980b501de00bc34986470ef2003402083a526ae4c9c03082cd003e010c30a81db0fea020455240439fba41c471a8d8f112e3e6a020c27d23724a543b5803900820b0a017c4a1099e0322016c027000e0d1436886c70a0a0054009821b00160bac3428211043610345f482710002022c0298045012a00b42738113086a010a016c4ed064633bc61f90cd1839009e009821b0422000400380270da209c43358327005a206c36684eb0d42022c0678433005e0cac143808e805f1b4433586cd09d2206c28280070016011c06a802f19ee0d24267827c808f2fa408984a300870f5c13e402d800e004c01386d1064e086c008802d0026004401386d10d8a19ac282821b00020934003800b0f8600bc54f93cb0d260d2419584a5099e43dc1a78221071600e40e5804187de32748304039823208d467e8bb3178900be3e186850ef2447c06e8cf6805b023c0d0832a804f004c003801d04ce04fa009c00b003a35f401680df0c6a015c013805b04d600e41228013041630fc017403980ba002c00e80071afa00b406f86350c5e18f402b80270d9e1a1433d806500b60b6c13f80630cb614642ab803905a631541e98ba700aa23c467b812900d2013405682030762347201cc05d001600740038d7d005a037c31a862f0c7a015c01386cf0d0a19ec03282db04fe196c2ab806300b609ac00784b501fe03e41e780d3232a102447881290086011c06783a100720b94020406580b609ac2388657019e034c01782db00c62e9c02a88f119ee12d41eb84350252019410683b11aae34741018d4880cb003c0a9812b06a60b142238441063e198c577406380b235e2017c26b048a004c017820b18823e2202ec00b003a00b406f863500ae009c02d8d7d00ba017e18082ea80bb002c03b802e80b71f8c9fc93c102b600bc004851905b605e4185402780ae09ac06f863d0c5e18d4303801d00161a1c367805b275e1f8c9d180e106fa4f040ad84630012009c28c853302f2017402f874900ca080c0318e4280cb3fb47bd8cc11849018e6fa81991c95017e02f806307da019469885791a5901961018d7702ee35ca031cd6f040634a202fc05f00c619542e1811880c73fac1018e4880bf0fb41d68119145a3edc5f1405da75e017402f8e571c8e38346fc8e51033e34ba02fd3af036e017c6d88dab02ee368202fc0931f0a42447d381e3211d01763a48fad212a0664846405b80ae037c343826b0c7a18d40168d7d000e002c069805b00be0c0402e803a80bf4f2c04e80a7034a011c32a82a1041d)) (q (ReplayFast.packedGroup 5 0x4e6c5428a9703b20042000c005003a0024001800b0002004401e86cf001a003c03a801309e600543b990a52402289200ac583226200542e1801b144100562798803272e2f52009c007003a00040028011007a1b3c0058003001200340078075027e132c93793cb0bc6155c3438b8e801f201c5ec8b7d2796193c0414001803a001c002800f144e07149e5864f172e1a740758d7d000204fc1248b5524ba1c14898916509f208d48c693471772096c058812d070a2f62007c005003a001c00a93cb0c9e1a1c33d84f3001e28444fb811d0d324594197849125f21ea2007d3cb0c9e004c00784c50d3232ac5a0869521a2498462e83130656084c40f856f25c9005601784f324021dcc2c18155002a2d4a009c6572795001600f801d000e04fc00480051afa000400b864f00320b94009802115162aac34e80230e7a1cfc315914f22621ac499084d5046a46349a38a9b04b60e5453b831717e62acc36781db04fa17a42094023803e01ec5454021800e007c002801d001204fc00b864f00324eec262877d0d3232ac3a3869706de2a3c3678f8e8033007c09989bb09e61a7434c91650f26130c3d989c5137e45bc084918d2786270c21e89c0802f007c9e58017026626ec9c089c4802f007c172802100271cc432a91251515001600f801d000e0024001800b002200f4367800d000a1a1c9e58013002e3edc8858a82800b00140084017955e450453f4013803e04cc4e58d4b138900161a683210026006400281b9011d004e00f93cb017a093c0098a77226e26e2006c01105da19bc03180190d2612540368017093a127c25282fb00560572004c007003a008c327802d00120d4c013801f136a3a3452c400980460034001800b222e00a401684710046193c0128001001a000c00e800b0012307c111807d09da1a5432285b30d5607d436281eb00e22b743678acb237a1fd2004c85b259a211c00492e2805b00940084029804600940068003000e0074005868500220fdc0008031005244e4966818900124652014c183232a1c1c1114023804a00340018007003a002c019801100524f2c0188023005a48ea019c85b09160044014885b042a00040188023006a00b6016801f04a600cc5374035a0de019c8394033803e094c4dc8731002500b632a8021144900a616d802d005244ac17182e70976289c5088867144900a653982da804b00340018d7d004a005c3f1879b02b9005e02f80170bfe0a6c1b840258006003400c8d7d05fa0c040018005001e05940478059081e20842a88f89039e307c6bc8236803300141948257051215441ee87cb006e1d52006c02502c6002c001801d0d0e) (ReplayFast.packedGroup 0 0x740038005000226f454a84c523ce1dcc2c1913102aa2a4c9e5864f0d32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26817 : (runProg 6 (evenMask 217) (s26817,get4 s26817 0) p26817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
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
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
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
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h62 h64 h70 h78 h80 h87 h90 h94 h112 h124 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u80 (R u78 Z700 78) 80) 94)
  have u74 := (R u94 (R u80 (R u78 Z709 78) 80) 94)
  have u110 := (R u94 (R u80 (R u78 Z713 78) 80) 94)
  have u96 := (R u128 (R u94 (R u80 Z1667 80) 94) 128)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4084 u96 96),Z7639,(R u1 Z3 1)⟩,⟨Z1102,(R Z4978 u87 87),Z1102,Z1102⟩,⟨(R Z1990 u110 110),(R Z5846 u112 112),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R Z2836 u87 87),(R Z6960 u70 70),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z186,(R Z4476 u96 96),Z7806,Z186⟩,⟨Z1296,Z5254,Z1296,Z1296⟩,⟨Z2178,Z6300,Z2178,Z2178⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7163,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z559,(R Z4742 u8 8),Z559,Z559⟩,⟨(R u94 Z1497 94),(R Z5424 u87 87),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6622,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3439,Z7398,Z3439,Z3439⟩⟩,⟨⟨Z990,(R (R Z4860 u8 8) u96 96),Z990,Z990⟩,⟨Z1771,(R Z5671 u96 96),Z1771,Z1771⟩,⟨(R Z2653 u60 60),Z6825,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3771,Z7498,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4200 u87 87),Z7674,(R u65 Z31 65)⟩,⟨(R u94 Z1139 94),(R Z5013 u96 96),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2026,Z6006,Z2026,Z2026⟩,⟨(R Z2864 u64 64),(R Z6984 u70 70),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4534 u112 112),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R (R u26 Z1330 26) u30 30),Z5286,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u107 Z2228 107),Z6356,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3143 109),(R Z7207 u74 74),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4778 u8 8),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1579,(R Z5472 u96 96),Z1579,Z1579⟩,⟨(R u113 Z2510 113),(R Z6718 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3517,Z7418,Z3517,Z3517⟩⟩,⟨⟨Z1006,(R Z4882 u8 8),Z1006,Z1006⟩,⟨(R u107 Z1828 107),Z5721,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2688 49),Z6865,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3855,Z7539,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4250,Z7710,(R u65 Z71 65)⟩,⟨Z1163,Z5036,Z1163,Z1163⟩,⟨Z2054,(R Z6064 u70 70),Z2054,Z2054⟩,⟨(R u49 Z2895 49),(R Z7014 u70 70),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z349 u87 87),Z4592,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1398,Z5323,Z1398,Z1398⟩,⟨(R u43 Z2246 43),Z6440,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3236 u64 64),(R Z7233 u74 74),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4802 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1614,(R (R Z5532 u87 87) u96 96),Z1614,Z1614⟩,⟨(R u49 Z2529 49),(R Z6759 u74 74),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3616,Z7442,Z3616,Z3616⟩⟩,⟨⟨Z1029,Z4929,Z1029,Z1029⟩,⟨Z1873,(R Z5762 u96 96),Z1873,Z1873⟩,⟨Z2750,(R (R Z6904 u70 70) u74 74),Z2750,Z2750⟩,⟨Z3886,Z7570,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z150,(R Z4352 u112 112),Z7750,Z150⟩,⟨(R Z1224 u8 8),Z5207,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2091,(R Z6176 u74 74),Z2091,Z2091⟩,⟨(R u43 Z3016 43),(R Z7048 u74 74),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z463,(R Z4676 u112 112),Z463,Z463⟩,⟨Z1419,(R Z5375 u96 96),Z1419,Z1419⟩,⟨(R u45 Z2312 45),Z6506,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3328,(R Z7265 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R Z934 u90 90),(R Z4838 u8 8),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5572 u87 87) u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2579 49),Z6798,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3708,Z7475,Z3708,Z3708⟩⟩,⟨⟨Z1063,(R Z4952 u87 87),Z1063,Z1063⟩,⟨(R u109 Z1924 109),Z5792,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2790,(R Z6940 u70 70),Z2790,Z2790⟩,⟨(R Z4020 u8 8),Z7607,(R Z4020 u8 8),(R Z4020 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4092,Z7645,(R u65 Z19 65)⟩,⟨Z1111,Z4994,Z1111,Z1111⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z5956 u70 70),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2841,(R Z6965 u70 70),Z2841,Z2841⟩⟩,⟨⟨Z191,(R Z4496 u112 112),Z7813,Z191⟩,⟨(R Z1304 u90 90),Z5262,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R (R Z2204 u74 74) u110 110),Z6308,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨(R u124 Z3093 124),(R Z7189 u74 74),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4746 u8 8) u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1507,(R Z5430 u87 87),Z1507,Z1507⟩,⟨(R Z2456 u64 64),Z6638,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3465,Z7403,Z3465,Z3465⟩⟩,⟨⟨Z994,(R (R Z4864 u8 8) u96 96),Z994,Z994⟩,⟨Z1778,Z5692,Z1778,Z1778⟩,⟨(R u124 Z2662 124),Z6837,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3799,Z7506,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4212,Z7679,(R u1 Z36 1)⟩,⟨Z1151,(R Z5017 u96 96),Z1151,Z1151⟩,⟨Z2035,Z6014,Z2035,Z2035⟩,⟨(R u128 Z2868 128),(R Z6989 u70 70),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4540,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1381,Z5294,Z1381,Z1381⟩,⟨(R u107 Z2233 107),Z6394,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3151 109),(R Z7216 u74 74),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4784 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1583,(R Z5494 u112 112),Z1583,Z1583⟩,⟨(R u113 Z2515 113),(R Z6724 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3528,Z7423,Z3528,Z3528⟩⟩,⟨⟨Z1016,(R Z4888 u8 8),Z1016,Z1016⟩,⟨Z1844,(R Z5738 u112 112),Z1844,Z1844⟩,⟨(R u113 Z2713 113),Z6872,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3873,Z7549,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4284,Z7715,(R u1 Z100 1)⟩,⟨Z1167,(R Z5042 u112 112),Z1167,Z1167⟩,⟨Z2061,(R Z6078 u70 70),Z2061,Z2061⟩,⟨(R u113 Z2934 113),(R Z7020 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z384 80),Z4608,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1404,(R (R Z5330 u87 87) u96 96),Z1404,Z1404⟩,⟨(R u107 Z2270 107),Z6456,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u128 Z3246 128),(R Z7238 u74 74),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4807 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1621 u96 96),(R Z5536 u87 87),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2549 113),Z6780,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3620,Z7448,Z3620,Z3620⟩⟩,⟨⟨Z1033,Z4933,Z1033,Z1033⟩,⟨Z1878,(R Z5768 u96 96),Z1878,Z1878⟩,⟨Z2764,(R (R Z6909 u70 70) u74 74),Z2764,Z2764⟩,⟨(R Z3976 u8 8),Z7576,(R Z3976 u8 8),(R Z3976 u8 8)⟩⟩⟩,⟨⟨⟨Z165,(R Z4378 u87 87),Z7757,Z165⟩,⟨Z1246,(R Z5217 u112 112),Z1246,Z1246⟩,⟨(R Z2099 u112 112),(R Z6194 u74 74),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7071,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z512,(R Z4694 u112 112),Z512,Z512⟩,⟨Z1430,(R Z5381 u96 96),Z1430,Z1430⟩,⟨(R u109 Z2323 109),Z6526,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3357,(R Z7270 u74 74),Z3357,Z3357⟩⟩,⟨⟨Z958,(R Z4843 u8 8),Z958,Z958⟩,⟨Z1731,(R (R Z5580 u87 87) u112 112),Z1731,Z1731⟩,⟨(R u113 Z2604 113),Z6806,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3716,Z7480,Z3716,Z3716⟩⟩,⟨⟨Z1068,Z4958,Z1068,Z1068⟩,⟨Z1939,Z5798,Z1939,Z1939⟩,⟨Z2797,(R Z6946 u70 70),Z2797,Z2797⟩,⟨(R (R Z4032 u8 8) u112 112),Z7614,(R (R Z4032 u8 8) u112 112),(R (R Z4032 u8 8) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4102 u112 112),Z7649,(R u65 Z23 65)⟩,⟨(R u94 Z1123 94),(R Z5002 u96 96),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z2015,Z5972,Z2015,Z2015⟩,⟨Z2847,(R Z6971 u70 70),Z2847,Z2847⟩⟩,⟨⟨(R u1 Z195 1),Z4518,Z7827,(R u1 Z195 1)⟩,⟨(R u26 Z1311 26),(R Z5268 u96 96),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2214 43),Z6328,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z7194 u74 74),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u80 Z596 80),(R Z4769 u8 8),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R (R (R u94 (R Z1567 u90 90) 94) u96 96) u126 126),Z5450,(R (R (R u94 (R Z1567 u90 90) 94) u96 96) u126 126),(R (R (R u94 (R Z1567 u90 90) 94) u96 96) u126 126)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6668,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3491,Z7408,Z3491,Z3491⟩⟩,⟨⟨Z998,(R Z4870 u8 8),Z998,Z998⟩,⟨Z1782,(R Z5708 u96 96),Z1782,Z1782⟩,⟨(R u124 Z2668 124),Z6845,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3817,Z7517,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4224,Z7689,(R u1 Z40 1)⟩,⟨Z1155,(R Z5024 u112 112),Z1155,Z1155⟩,⟨Z2044,(R Z6044 u70 70),Z2044,Z2044⟩,⟨(R u128 Z2877 128),(R Z6995 u70 70),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z320,(R Z4564 u96 96),Z320,Z320⟩,⟨Z1387,(R Z5303 u112 112),Z1387,Z1387⟩,⟨(R u107 Z2237 107),Z6410,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),(R Z7222 u74 74),(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4789 u8 8) u96 96),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1587,(R Z5502 u112 112),Z1587,Z1587⟩,⟨(R u113 Z2521 113),(R Z6728 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3569,Z7428,Z3569,Z3569⟩⟩,⟨⟨Z1020,(R (R Z4894 u8 8) u112 112),Z1020,Z1020⟩,⟨Z1856,(R Z5746 u112 112),Z1856,Z1856⟩,⟨(R u113 Z2720 113),Z6878,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3877,Z7557,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4312,Z7724,(R u65 Z118 65)⟩,⟨Z1205,(R Z5050 u112 112),Z1205,Z1205⟩,⟨Z2076,(R Z6088 u70 70),Z2076,Z2076⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z7027 u70 70),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨Z389,Z4636,Z389,Z389⟩,⟨Z1410,Z5352,Z1410,Z1410⟩,⟨(R u107 Z2277 107),Z6474,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 (R (R (R Z3314 u96 96) u112 112) u126 126) 128),(R Z7246 u74 74),(R u128 (R (R (R Z3314 u96 96) u112 112) u126 126) 128),(R u128 (R (R (R Z3314 u96 96) u112 112) u126 126) 128)⟩⟩,⟨⟨Z883,(R (R Z4814 u8 8) u87 87),Z883,Z883⟩,⟨Z1630,(R (R Z5542 u87 87) u96 96),Z1630,Z1630⟩,⟨(R u113 Z2553 113),Z6785,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3639,Z7462,Z3639,Z3639⟩⟩,⟨⟨Z1038,Z4941,Z1038,Z1038⟩,⟨Z1885,(R (R Z5774 u96 96) u112 112),Z1885,Z1885⟩,⟨Z2776,(R (R Z6915 u70 70) u74 74),Z2776,Z2776⟩,⟨(R Z3991 u8 8),Z7584,(R Z3991 u8 8),(R Z3991 u8 8)⟩⟩⟩,⟨⟨⟨Z173,(R Z4392 u87 87),Z7763,Z173⟩,⟨(R (R Z1252 u87 87) u96 96),(R (R Z5225 u87 87) u96 96),(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6208 u74 74),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3037 107),Z7097,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z545 107),Z4720,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u124 Z1459 124),Z5391,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2331 45),Z6552,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3375,(R Z7279 u74 74),Z3375,Z3375⟩⟩,⟨⟨Z971,(R (R Z4849 u8 8) u96 96),Z971,Z971⟩,⟨Z1748,(R Z5658 u112 112),Z1748,Z1748⟩,⟨(R u113 Z2617 113),Z6812,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3758,Z7486,Z3758,Z3758⟩⟩,⟨⟨(R Z1091 u87 87),Z4962,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1959,(R Z5818 u112 112),Z1959,Z1959⟩,⟨Z2810,(R Z6951 u70 70),Z2810,Z2810⟩,⟨(R Z4048 u8 8),Z7623,(R Z4048 u8 8),(R Z4048 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4118,Z7663,(R u65 Z27 65)⟩,⟨(R u94 Z1130 94),(R Z5007 u112 112),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2021,Z5986,Z2021,Z2021⟩,⟨Z2856,(R Z6977 u70 70),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z233 65),Z4526,Z7837,(R u65 Z233 65)⟩,⟨(R u26 Z1321 26),Z5278,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2224 43),Z6336,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7198 u74 74),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4774 u8 8) u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1575,(R Z5466 u96 96),Z1575,Z1575⟩,⟨(R u113 Z2506 113),Z6694,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3500,Z7413,Z3500,Z3500⟩⟩,⟨⟨Z1002,(R Z4876 u8 8),Z1002,Z1002⟩,⟨(R u107 Z1815 107),(R Z5713 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2674 124),Z6858,(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3829,Z7526,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4234 u112 112),Z7695,(R u1 Z44 1)⟩,⟨Z1159,Z5030,Z1159,Z1159⟩,⟨Z2049,(R Z6054 u70 70),Z2049,Z2049⟩,⟨(R u128 Z2884 128),(R Z6999 u70 70),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z335,(R (R Z4572 u96 96) u112 112),Z335,Z335⟩,⟨Z1392,(R Z5317 u96 96),Z1392,Z1392⟩,⟨(R u107 Z2241 107),Z6430,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3211,(R Z7228 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R Z4795 u8 8),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1591,(R Z5526 u87 87),Z1591,Z1591⟩,⟨(R u49 Z2525 49),(R Z6749 u74 74),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3595,Z7434,Z3595,Z3595⟩⟩,⟨⟨Z1025,(R Z4923 u87 87),Z1025,Z1025⟩,⟨Z1864,(R (R Z5756 u96 96) u112 112),Z1864,Z1864⟩,⟨Z2734,(R Z6891 u70 70),Z2734,Z2734⟩,⟨Z3881,Z7562,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4332 u96 96),Z7743,(R u65 Z128 65)⟩,⟨Z1212,Z5197,Z1212,Z1212⟩,⟨Z2082,Z6138,Z2082,Z2082⟩,⟨(R u124 Z2986 124),(R Z7032 u70 70),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u80 Z399 80),Z4672,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u26 Z1414 26),(R Z5363 u96 96),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u45 Z2301 45),Z6486,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3321,(R Z7252 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4820 u8 8) u87 87),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5554 u87 87) u112 112),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2557 113),Z6791,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3680,Z7466,Z3680,Z3680⟩⟩,⟨⟨Z1042,Z4945,Z1042,Z1042⟩,⟨Z1889,(R (R Z5782 u96 96) u112 112),Z1889,Z1889⟩,⟨(R Z2784 u126 126),(R Z6935 u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩,⟨(R Z4008 u8 8),Z7591,(R Z4008 u8 8),(R Z4008 u8 8)⟩⟩⟩,⟨⟨⟨Z182,(R Z4408 u87 87),Z7798,Z182⟩,⟨(R u26 Z1257 26),(R Z5234 u87 87),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2155,(R Z6216 u74 74),Z2155,Z2155⟩,⟨(R u107 Z3045 107),Z7124,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4737 u8 8) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1490 u30 30),(R Z5408 u112 112),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6562,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3390,(R Z7285 u74 74),Z3390,Z3390⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z4854 u8 8) u112 112),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1756,(R Z5665 u96 96),Z1756,Z1756⟩,⟨(R Z2649 u60 60),Z6819,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3762,Z7494,Z3762,Z3762⟩⟩,⟨⟨Z1096,(R Z4971 u87 87),Z1096,Z1096⟩,⟨Z1970,Z5827,Z1970,Z1970⟩,⟨Z2827,(R Z6955 u70 70),Z2827,Z2827⟩,⟨Z4074,Z7630,Z4074,Z4074⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4086,Z7640,(R u1 Z4 1)⟩,⟨Z1105,Z4991,Z1105,Z1105⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z5856 u112 112),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R Z2837 u87 87),(R Z6961 u70 70),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z187,Z4484,Z7808,Z187⟩,⟨Z1299,Z5257,Z1299,Z1299⟩,⟨Z2195,Z6302,Z2195,Z2195⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7164,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z565,(R Z4743 u8 8),Z565,Z565⟩,⟨(R u94 Z1499 94),(R Z5425 u87 87),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6624,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3460,Z7399,Z3460,Z3460⟩⟩,⟨⟨Z991,(R (R Z4861 u8 8) u96 96),Z991,Z991⟩,⟨Z1772,Z5672,Z1772,Z1772⟩,⟨(R Z2654 u60 60),Z6826,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3773,Z7499,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4206,Z7675,(R u65 Z32 65)⟩,⟨(R Z1144 u70 70),(R Z5014 u96 96),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2029,Z6008,Z2029,Z2029⟩,⟨(R Z2865 u64 64),(R Z6985 u70 70),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4535 u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1360,(R Z5287 u112 112),Z1360,Z1360⟩,⟨(R u107 Z2229 107),Z6364,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3145 109),(R Z7210 u74 74),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z724,(R (R Z4779 u8 8) u112 112),Z724,Z724⟩,⟨Z1580,Z5473,Z1580,Z1580⟩,⟨(R u113 Z2511 113),(R Z6719 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3519,Z7419,Z3519,Z3519⟩⟩,⟨⟨Z1007,(R Z4883 u8 8),Z1007,Z1007⟩,⟨Z1833,(R Z5733 u112 112),Z1833,Z1833⟩,⟨(R u49 Z2694 49),Z6869,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3861,Z7541,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),Z4252,Z7712,(R (R Z87 u70 70) u74 74)⟩,⟨Z1164,(R Z5037 u112 112),Z1164,Z1164⟩,⟨Z2055,(R Z6070 u70 70),Z2055,Z2055⟩,⟨(R u113 Z2921 113),(R Z7016 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4596,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1399,Z5326,Z1399,Z1399⟩,⟨(R u43 Z2247 43),Z6442,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3237,(R Z7234 u74 74),Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4803 u8 8) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1617,(R Z5533 u87 87),Z1617,Z1617⟩,⟨(R u49 Z2530 49),(R Z6760 u74 74),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3617,Z7445,Z3617,Z3617⟩⟩,⟨⟨Z1030,Z4930,Z1030,Z1030⟩,⟨Z1875,(R (R Z5763 u96 96) u112 112),Z1875,Z1875⟩,⟨(R u62 Z2754 62),(R (R Z6905 u70 70) u74 74),(R u62 Z2754 62),(R u62 Z2754 62)⟩,⟨Z3910,Z7571,Z3910,Z3910⟩⟩⟩,⟨⟨⟨Z156,Z4356,Z7752,Z156⟩,⟨Z1239,(R Z5208 u87 87),Z1239,Z1239⟩,⟨Z2094,(R Z6178 u74 74),Z2094,Z2094⟩,⟨(R u43 Z3018 43),(R Z7049 u74 74),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u26 Z469 26),Z4680,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1424 26),(R Z5376 u96 96),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2319 109),Z6510,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3339,(R Z7266 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z936,(R (R Z4839 u8 8) u96 96),Z936,Z936⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5573 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2588 49),Z6800,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3710,Z7476,Z3710,Z3710⟩⟩,⟨⟨Z1064,Z4954,Z1064,Z1064⟩,⟨(R u109 Z1925 109),Z5795,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2793,(R Z6941 u70 70),Z2793,Z2793⟩,⟨(R Z4026 u8 8),Z7608,(R Z4026 u8 8),(R Z4026 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4096,Z7646,(R u65 Z20 65)⟩,⟨Z1114,Z4996,Z1114,Z1114⟩,⟨Z1996,(R Z5962 u74 74),Z1996,Z1996⟩,⟨Z2843,(R Z6966 u70 70),Z2843,Z2843⟩⟩,⟨⟨Z192,Z4510,Z7815,Z192⟩,⟨(R Z1305 u90 90),(R Z5263 u112 112),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R (R Z2206 u74 74) u110 110),Z6310,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨(R u124 Z3094 124),(R Z7190 u74 74),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4747 u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1510,(R Z5444 u96 96),Z1510,Z1510⟩,⟨(R Z2457 u16 16),Z6646,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3467,Z7405,Z3467,Z3467⟩⟩,⟨⟨Z995,(R (R Z4867 u8 8) u96 96),Z995,Z995⟩,⟨Z1779,(R Z5693 u112 112),Z1779,Z1779⟩,⟨(R u124 Z2663 124),Z6842,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3800,Z7507,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4214 u96 96),Z7682,(R u1 Z37 1)⟩,⟨Z1152,(R Z5020 u96 96),Z1152,Z1152⟩,⟨Z2038,Z6022,Z2038,Z2038⟩,⟨Z2870,(R Z6990 u70 70),Z2870,Z2870⟩⟩,⟨⟨Z300,Z4550,Z300,Z300⟩,⟨Z1382,(R Z5298 u112 112),Z1382,Z1382⟩,⟨(R u107 Z2234 107),Z6402,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3153 u126 126),(R Z7217 u74 74),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4785 u8 8) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1584,Z5495,Z1584,Z1584⟩,⟨(R u113 Z2516 113),(R Z6725 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3545,Z7424,Z3545,Z3545⟩⟩,⟨⟨Z1017,(R (R Z4889 u8 8) u112 112),Z1017,Z1017⟩,⟨Z1849,Z5739,Z1849,Z1849⟩,⟨(R u113 Z2714 113),Z6874,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3874,Z7552,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4294 u112 112),Z7718,(R u65 Z115 65)⟩,⟨Z1168,Z5043,Z1168,Z1168⟩,⟨Z2063,(R Z6082 u70 70),Z2063,Z2063⟩,⟨(R u113 Z2937 113),(R Z7022 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z385,Z4620,Z385,Z385⟩,⟨Z1407,(R (R Z5335 u87 87) u112 112),Z1407,Z1407⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6462,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3252,(R Z7240 u74 74),Z3252,Z3252⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4808 u8 8) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1622 u87 87) u96 96),(R (R Z5537 u87 87) u112 112),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u113 Z2550 113),Z6781,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3632,Z7449,Z3632,Z3632⟩⟩,⟨⟨Z1034,Z4936,Z1034,Z1034⟩,⟨Z1879,(R (R Z5769 u96 96) u112 112),Z1879,Z1879⟩,⟨Z2770,(R (R Z6910 u70 70) u74 74),Z2770,Z2770⟩,⟨(R Z3984 u8 8),Z7578,(R Z3984 u8 8),(R Z3984 u8 8)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4380 u87 87),Z7759,(R Z166 u8 8)⟩,⟨(R (R Z1248 u87 87) u96 96),Z5221,(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R Z2100 u112 112),(R Z6202 u74 74),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7072,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4696 u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1447,Z5384,Z1447,Z1447⟩,⟨(R u109 Z2325 109),Z6540,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3359,(R Z7274 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z959,(R (R Z4844 u8 8) u112 112),Z959,Z959⟩,⟨Z1742,(R Z5583 u87 87),Z1742,Z1742⟩,⟨(R u113 Z2605 113),Z6808,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3722,Z7481,Z3722,Z3722⟩⟩,⟨⟨Z1076,Z4959,Z1076,Z1076⟩,⟨Z1943,Z5801,Z1943,Z1943⟩,⟨Z2801,(R Z6947 u70 70),Z2801,Z2801⟩,⟨(R Z4034 u8 8),Z7616,(R Z4034 u8 8),(R Z4034 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4104 u112 112),Z7650,(R u65 Z24 65)⟩,⟨Z1125,Z5003,Z1125,Z1125⟩,⟨Z2017,Z5978,Z2017,Z2017⟩,⟨Z2850,(R Z6972 u70 70),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z200 1),Z4520,Z7828,(R u1 Z200 1)⟩,⟨(R u26 Z1315 26),(R Z5271 u96 96),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2221 43),Z6330,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z3102 124),(R Z7195 u74 74),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u80 Z597 80),(R (R Z4770 u8 8) u87 87),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1572,(R Z5459 u112 112),Z1572,Z1572⟩,⟨(R u49 Z2490 49),Z6674,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3495,Z7409,Z3495,Z3495⟩⟩,⟨⟨Z999,(R (R Z4871 u8 8) u112 112),Z999,Z999⟩,⟨Z1784,(R Z5710 u96 96),Z1784,Z1784⟩,⟨(R u124 Z2669 124),Z6846,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3823,Z7518,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4228,Z7690,(R u1 Z41 1)⟩,⟨Z1156,Z5025,Z1156,Z1156⟩,⟨Z2046,(R Z6046 u70 70),Z2046,Z2046⟩,⟨(R u128 Z2880 128),(R Z6996 u70 70),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4566 u96 96),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1388,(R Z5306 u112 112),Z1388,Z1388⟩,⟨(R u107 Z2238 107),Z6420,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),(R Z7223 u74 74),(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4791 u8 8),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1588,(R Z5521 u87 87),Z1588,Z1588⟩,⟨Z2522,(R Z6729 u70 70),Z2522,Z2522⟩,⟨Z3572,Z7429,Z3572,Z3572⟩⟩,⟨⟨Z1021,(R (R Z4897 u8 8) u112 112),Z1021,Z1021⟩,⟨Z1858,(R Z5753 u96 96),Z1858,Z1858⟩,⟨(R u113 Z2725 113),Z6879,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3878,Z7558,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4329 u96 96),Z7727,(R u65 Z125 65)⟩,⟨Z1206,Z5193,Z1206,Z1206⟩,⟨Z2078,(R Z6094 u70 70),Z2078,Z2078⟩,⟨(R u62 (R u26 Z2964 26) 62),(R Z7028 u70 70),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R u80 Z396 80),Z4648,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1411,(R Z5353 u96 96),Z1411,Z1411⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6476,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3318,(R Z7249 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z4815 u8 8) u87 87),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5545 u87 87) u96 96),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2554 113),Z6787,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3641,Z7463,Z3641,Z3641⟩⟩,⟨⟨Z1039,(R Z4942 u96 96),Z1039,Z1039⟩,⟨Z1886,(R Z5775 u96 96),Z1886,Z1886⟩,⟨Z2779,(R Z6932 u70 70),Z2779,Z2779⟩,⟨(R (R Z3994 u8 8) u87 87),Z7586,(R (R Z3994 u8 8) u87 87),(R (R Z3994 u8 8) u87 87)⟩⟩⟩,⟨⟨⟨Z178,(R Z4400 u87 87),Z7764,Z178⟩,⟨(R Z1253 u96 96),(R Z5226 u87 87),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6210 u74 74),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3041 107),Z7108,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4734 u8 8),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1460 u90 90) u96 96),(R Z5392 u112 112),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6554,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3378,(R Z7281 u74 74),Z3378,Z3378⟩⟩,⟨⟨Z982,(R Z4850 u8 8),Z982,Z982⟩,⟨Z1749,Z5659,Z1749,Z1749⟩,⟨Z2626,Z6813,Z2626,Z2626⟩,⟨Z3759,Z7489,Z3759,Z3759⟩⟩,⟨⟨Z1093,Z4965,Z1093,Z1093⟩,⟨Z1962,Z5819,Z1962,Z1962⟩,⟨Z2816,(R Z6952 u70 70),Z2816,Z2816⟩,⟨Z4054,Z7625,Z4054,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4120,Z7665,(R u65 Z28 65)⟩,⟨(R u94 Z1132 94),Z5008,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2022,Z5988,Z2022,Z2022⟩,⟨Z2859,(R Z6978 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z239 65),Z4528,Z7843,(R u65 Z239 65)⟩,⟨(R u26 Z1322 26),(R Z5280 u112 112),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2225 43),Z6342,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7199 u74 74),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4775 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1576,(R Z5467 u96 96),Z1576,Z1576⟩,⟨(R u113 Z2507 113),(R (R Z6714 u70 70) u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3501,Z7415,Z3501,Z3501⟩⟩,⟨⟨Z1003,(R Z4877 u8 8),Z1003,Z1003⟩,⟨(R u107 Z1818 107),(R Z5716 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2677,Z6859,Z2677,Z2677⟩,⟨Z3830,Z7527,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4236 u112 112),Z7706,(R u1 Z45 1)⟩,⟨Z1160,(R Z5031 u112 112),Z1160,Z1160⟩,⟨Z2050,(R Z6056 u70 70),Z2050,Z2050⟩,⟨Z2885,(R Z7011 u70 70),Z2885,Z2885⟩⟩,⟨⟨Z341,(R Z4576 u96 96),Z341,Z341⟩,⟨Z1394,Z5318,Z1394,Z1394⟩,⟨Z2242,Z6432,Z2242,Z2242⟩,⟨(R Z3232 u64 64),(R Z7230 u74 74),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 Z808 80),(R Z4798 u8 8),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1592,(R (R Z5527 u87 87) u112 112),Z1592,Z1592⟩,⟨(R u49 Z2526 49),(R Z6753 u74 74),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3613,Z7436,Z3613,Z3613⟩⟩,⟨⟨Z1026,Z4926,Z1026,Z1026⟩,⟨Z1866,(R Z5757 u96 96),Z1866,Z1866⟩,⟨(R u62 Z2736 62),(R Z6899 u70 70),(R u62 Z2736 62),(R u62 Z2736 62)⟩,⟨Z3882,Z7564,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4338,Z7744,(R u65 Z130 65)⟩,⟨Z1216,(R Z5198 u96 96),Z1216,Z1216⟩,⟨Z2085,Z6140,Z2085,Z2085⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7034 u70 70),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z402 u70 70),(R Z4673 u112 112),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u26 Z1415 26),Z5366,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 Z2309 45),Z6494,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3322,(R Z7253 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R Z931 u90 90),(R (R (R Z4821 u8 8) u87 87) u112 112),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5558 u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),Z6793,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3684,Z7471,Z3684,Z3684⟩⟩,⟨⟨Z1044,Z4946,Z1044,Z1044⟩,⟨Z1890,Z5789,Z1890,Z1890⟩,⟨(R Z2785 u126 126),(R Z6936 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨(R (R Z4010 u8 8) u96 96),Z7592,(R (R Z4010 u8 8) u96 96),(R (R Z4010 u8 8) u96 96)⟩⟩⟩,⟨⟨⟨Z183,(R Z4420 u87 87),Z7799,Z183⟩,⟨(R u26 Z1258 26),Z5247,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2175,(R Z6218 u74 74),Z2175,Z2175⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7131,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4739 u8 8),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u94 Z1493 94),(R Z5411 u112 112),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6612,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3432,(R Z7287 u74 74),Z3432,Z3432⟩⟩,⟨⟨Z986,(R Z4855 u8 8),Z986,Z986⟩,⟨Z1768,(R Z5666 u96 96),Z1768,Z1768⟩,⟨(R Z2650 u60 60),Z6821,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3763,Z7495,Z3763,Z3763⟩⟩,⟨⟨Z1098,(R Z4973 u87 87),Z1098,Z1098⟩,⟨Z1972,(R Z5828 u112 112),Z1972,Z1972⟩,⟨Z2830,(R Z6956 u70 70),Z2830,Z2830⟩,⟨Z4078,Z7633,Z4078,Z4078⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4088,Z7641,(R u1 Z8 1)⟩,⟨Z1107,(R Z4992 u96 96),Z1107,Z1107⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z5865 u112 112),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R Z2838 u87 87),(R Z6963 u70 70),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z188,Z4488,Z7809,Z188⟩,⟨(R Z1301 u90 90),(R Z5258 u96 96),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z2202 u110 110),Z6304,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7165,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z579,(R Z4744 u8 8),Z579,Z579⟩,⟨(R u94 Z1501 94),(R (R Z5426 u87 87) u112 112),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6630,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3462,Z7400,Z3462,Z3462⟩⟩,⟨⟨Z992,(R (R Z4862 u8 8) u96 96),Z992,Z992⟩,⟨Z1774,Z5683,Z1774,Z1774⟩,⟨(R u124 Z2659 124),Z6833,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3793,Z7502,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4208,Z7676,(R u65 Z34 65)⟩,⟨Z1149,(R Z5015 u96 96),Z1149,Z1149⟩,⟨Z2032,Z6010,Z2032,Z2032⟩,⟨(R Z2866 u64 64),(R Z6987 u70 70),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z4536 u112 112),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1362,Z5288,Z1362,Z1362⟩,⟨(R u107 Z2230 107),Z6372,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3147 109),(R Z7211 u74 74),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4780 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1581,Z5475,Z1581,Z1581⟩,⟨(R u113 Z2512 113),(R Z6720 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3521,Z7420,Z3521,Z3521⟩⟩,⟨⟨Z1008,(R (R Z4884 u8 8) u112 112),Z1008,Z1008⟩,⟨Z1837,Z5734,Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z6870,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3866,Z7542,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4260 u87 87),Z7713,(R u1 Z89 1)⟩,⟨Z1165,Z5038,Z1165,Z1165⟩,⟨Z2057,(R Z6072 u70 70),Z2057,Z2057⟩,⟨(R u113 Z2924 113),(R Z7017 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4600,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1400,(R Z5328 u87 87),Z1400,Z1400⟩,⟨(R u43 Z2249 43),Z6450,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 Z3239 128),(R Z7235 u74 74),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4805 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5534 u87 87),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u49 Z2531 49),(R Z6762 u74 74),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3618,Z7446,Z3618,Z3618⟩⟩,⟨⟨Z1031,Z4931,Z1031,Z1031⟩,⟨Z1876,(R Z5764 u96 96),Z1876,Z1876⟩,⟨Z2757,(R (R Z6906 u70 70) u74 74),Z2757,Z2757⟩,⟨(R Z3918 u87 87),Z7573,(R Z3918 u87 87),(R Z3918 u87 87)⟩⟩⟩,⟨⟨⟨Z161,(R Z4374 u87 87),Z7754,Z161⟩,⟨Z1240,(R Z5212 u96 96),Z1240,Z1240⟩,⟨(R Z2096 u112 112),(R Z6182 u74 74),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u43 Z3019 43),Z7068,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u26 Z475 26),Z4690,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1425 26),(R (R Z5377 u96 96) u112 112),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 Z2320 109),Z6514,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3351,(R Z7268 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z941,(R Z4840 u8 8),Z941,Z941⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5576 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2602 113),Z6801,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3713,Z7477,Z3713,Z3713⟩⟩,⟨⟨Z1065,(R Z4956 u96 96),Z1065,Z1065⟩,⟨(R u109 Z1930 109),Z5796,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2795,(R Z6942 u70 70),Z2795,Z2795⟩,⟨(R Z4028 u8 8),Z7610,(R Z4028 u8 8),(R Z4028 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4098,Z7647,(R u65 Z21 65)⟩,⟨(R Z1117 u30 30),(R Z4997 u112 112),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z2006,(R Z5964 u74 74),Z2006,Z2006⟩,⟨Z2844,(R Z6967 u70 70),Z2844,Z2844⟩⟩,⟨⟨Z193,(R Z4514 u96 96),Z7819,Z193⟩,⟨(R u26 Z1309 26),Z5264,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2212 43),Z6312,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7191 u74 74),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4750 u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1518 u77 77),Z5448,(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6658,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3488,Z7406,Z3488,Z3488⟩⟩,⟨⟨Z996,(R Z4868 u8 8),Z996,Z996⟩,⟨Z1780,Z5694,Z1780,Z1780⟩,⟨(R u124 Z2665 124),Z6843,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3810,Z7508,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4216 u96 96),Z7683,(R u1 Z38 1)⟩,⟨Z1153,Z5021,Z1153,Z1153⟩,⟨Z2041,(R (R Z6034 u70 70) u74 74),Z2041,Z2041⟩,⟨(R u128 Z2871 128),(R Z6993 u70 70),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z315,(R Z4556 u96 96),Z315,Z315⟩,⟨Z1383,Z5299,Z1383,Z1383⟩,⟨(R u107 Z2235 107),Z6404,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7219 u74 74),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨Z750,(R Z4787 u8 8),Z750,Z750⟩,⟨Z1585,Z5498,Z1585,Z1585⟩,⟨(R u113 Z2518 113),(R Z6726 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3546,Z7426,Z3546,Z3546⟩⟩,⟨⟨Z1018,(R Z4890 u8 8),Z1018,Z1018⟩,⟨Z1850,Z5742,Z1850,Z1850⟩,⟨(R u113 Z2718 113),Z6875,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3875,Z7553,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4296 u112 112),Z7721,(R u65 Z116 65)⟩,⟨Z1201,Z5046,Z1201,Z1201⟩,⟨Z2066,(R Z6084 u70 70),Z2066,Z2066⟩,⟨Z2942,(R Z7023 u70 70),Z2942,Z2942⟩⟩,⟨⟨Z386,Z4624,Z386,Z386⟩,⟨Z1408,(R Z5336 u87 87),Z1408,Z1408⟩,⟨(R u107 Z2272 107),Z6464,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3263,(R Z7242 u74 74),Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4809 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z5538 u87 87),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2551 113),Z6782,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3633,Z7450,Z3633,Z3633⟩⟩,⟨⟨Z1036,Z4937,Z1036,Z1036⟩,⟨Z1880,(R Z5770 u96 96),Z1880,Z1880⟩,⟨Z2772,(R (R Z6912 u70 70) u74 74),Z2772,Z2772⟩,⟨(R Z3988 u8 8),Z7581,(R Z3988 u8 8),(R Z3988 u8 8)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4384 u87 87) u96 96),Z7760,(R Z167 u8 8)⟩,⟨(R (R Z1249 u87 87) u96 96),(R Z5223 u87 87),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨(R Z2101 u112 112),(R Z6204 u74 74),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7080,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4706 u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u124 Z1448 124),Z5389,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6542,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3372,(R Z7275 u74 74),Z3372,Z3372⟩⟩,⟨⟨Z960,(R Z4845 u8 8),Z960,Z960⟩,⟨Z1743,(R Z5653 u96 96),Z1743,Z1743⟩,⟨(R u113 Z2613 113),Z6810,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3739,Z7483,Z3739,Z3739⟩⟩,⟨⟨(R Z1089 u87 87),Z4960,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1955,Z5803,Z1955,Z1955⟩,⟨Z2804,(R Z6948 u70 70),Z2804,Z2804⟩,⟨(R Z4036 u8 8),Z7618,(R Z4036 u8 8),(R Z4036 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4106,Z7660,(R u65 Z25 65)⟩,⟨(R u94 Z1126 94),Z5004,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2018,Z5982,Z2018,Z2018⟩,⟨Z2852,(R Z6974 u70 70),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z206 1),Z4522,Z7833,(R u1 Z206 1)⟩,⟨(R u26 Z1316 26),(R (R Z5272 u96 96) u112 112),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2222 43),Z6332,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3105,(R Z7196 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u80 Z608 80),(R Z4772 u8 8),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1573,(R Z5464 u96 96),Z1573,Z1573⟩,⟨(R u49 Z2495 49),Z6676,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3496,Z7411,Z3496,Z3496⟩⟩,⟨⟨Z1000,(R Z4872 u8 8),Z1000,Z1000⟩,⟨(R u43 Z1789 43),(R Z5711 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2671 124),Z6856,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3825,Z7519,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4230,Z7691,(R u1 Z42 1)⟩,⟨Z1157,Z5028,Z1157,Z1157⟩,⟨Z2047,(R Z6050 u70 70),Z2047,Z2047⟩,⟨(R u128 Z2881 128),(R Z6997 u70 70),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4568 u96 96),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1389,(R Z5313 u87 87),Z1389,Z1389⟩,⟨(R u107 Z2239 107),Z6422,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 (R Z3183 u30 30) 62),(R Z7225 u74 74),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨(R Z776 u77 77),(R Z4793 u8 8),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1589,(R (R Z5522 u87 87) u96 96),Z1589,Z1589⟩,⟨(R u49 Z2523 49),Z6738,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3589,Z7430,Z3589,Z3589⟩⟩,⟨⟨Z1022,Z4921,Z1022,Z1022⟩,⟨Z1859,(R Z5754 u96 96),Z1859,Z1859⟩,⟨(R u113 Z2726 113),(R (R Z6884 u70 70) u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3879,Z7559,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4330 u96 96),Z7728,(R u65 Z126 65)⟩,⟨Z1208,(R Z5194 u87 87),Z1208,Z1208⟩,⟨Z2079,Z6120,Z2079,Z2079⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z7029 u70 70),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R u80 Z397 80),Z4652,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1412,Z5356,Z1412,Z1412⟩,⟨(R u45 Z2299 45),Z6482,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3319,(R Z7250 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z906,(R (R (R Z4816 u8 8) u87 87) u96 96),Z906,Z906⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R (R Z5546 u87 87) u96 96) u112 112),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2555 113),Z6788,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3654,Z7464,Z3654,Z3654⟩⟩,⟨⟨Z1040,Z4943,Z1040,Z1040⟩,⟨Z1887,(R Z5778 u96 96),Z1887,Z1887⟩,⟨(R Z2781 u126 126),(R Z6933 u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨(R (R Z3996 u8 8) u87 87),Z7589,(R (R Z3996 u8 8) u87 87),(R (R Z3996 u8 8) u87 87)⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4402 u87 87) u112 112),Z7766,Z179⟩,⟨Z1254,(R Z5229 u87 87),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6212 u74 74),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3042 107),Z7118,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4735 u8 8),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1466,Z5397,Z1466,Z1466⟩,⟨(R u45 Z2334 45),Z6558,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3380,(R Z7283 u74 74),Z3380,Z3380⟩⟩,⟨⟨(R Z983 u87 87),(R Z4851 u8 8),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1754,Z5662,Z1754,Z1754⟩,⟨Z2628,Z6814,Z2628,Z2628⟩,⟨Z3760,Z7491,Z3760,Z3760⟩⟩,⟨⟨(R Z1094 u87 87),(R Z4968 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1964,(R Z5823 u112 112),Z1964,Z1964⟩,⟨Z2819,(R Z6953 u70 70),Z2819,Z2819⟩,⟨Z4056,Z7627,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4190,Z7669,(R u65 Z29 65)⟩,⟨Z1134,Z5011,Z1134,Z1134⟩,⟨Z2023,Z5990,Z2023,Z2023⟩,⟨(R Z2861 u64 64),(R Z6980 u70 70),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z4530,Z7844,(R (R Z244 u70 70) u77 77)⟩,⟨(R u26 Z1323 26),Z5281,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2226 107),Z6344,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7200 u74 74),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4776 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1577,(R (R Z5468 u96 96) u112 112),Z1577,Z1577⟩,⟨(R u113 Z2508 113),(R Z6716 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3505,Z7416,Z3505,Z3505⟩⟩,⟨⟨Z1004,(R (R Z4878 u8 8) u112 112),Z1004,Z1004⟩,⟨(R u107 Z1819 107),Z5718,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2681,Z6860,Z2681,Z2681⟩,⟨Z3831,Z7528,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4238,Z7708,(R u65 Z64 65)⟩,⟨Z1161,Z5032,Z1161,Z1161⟩,⟨Z2051,(R Z6058 u70 70),Z2051,Z2051⟩,⟨(R u128 Z2886 128),(R Z7012 u70 70),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z344,(R Z4586 u96 96),Z344,Z344⟩,⟨Z1395,Z5321,Z1395,Z1395⟩,⟨(R u43 Z2243 43),Z6434,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3234 u64 64),(R Z7231 u74 74),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R (R Z4799 u8 8) u87 87),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1610,(R Z5528 u87 87),Z1610,Z1610⟩,⟨(R u49 Z2527 49),(R Z6754 u74 74),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3614,Z7438,Z3614,Z3614⟩⟩,⟨⟨Z1027,(R Z4927 u96 96),Z1027,Z1027⟩,⟨Z1867,(R Z5760 u96 96),Z1867,Z1867⟩,⟨(R u62 Z2748 62),(R (R Z6902 u70 70) u74 74),(R u62 Z2748 62),(R u62 Z2748 62)⟩,⟨Z3884,Z7567,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z139,Z4340,Z7745,Z139⟩,⟨Z1219,Z5202,Z1219,Z1219⟩,⟨Z2087,Z6160,Z2087,Z2087⟩,⟨(R u43 Z3011 43),(R Z7038 u74 74),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4674 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1416 26),Z5372,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u45 Z2310 45),Z6502,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3325,(R Z7254 u74 74),Z3325,Z3325⟩⟩,⟨⟨Z932,(R (R Z4822 u8 8) u87 87),Z932,Z932⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5559 u87 87),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2575,Z6794,Z2575,Z2575⟩,⟨Z3690,Z7472,Z3690,Z3690⟩⟩,⟨⟨Z1045,(R Z4947 u112 112),Z1045,Z1045⟩,⟨(R u45 Z1892 45),Z5790,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2786 u126 126),(R Z6938 u70 70),(R Z2786 u126 126),(R Z2786 u126 126)⟩,⟨(R (R Z4012 u8 8) u96 96),Z7593,(R (R Z4012 u8 8) u96 96),(R (R Z4012 u8 8) u96 96)⟩⟩⟩,⟨⟨⟨Z184,Z4470,Z7800,Z184⟩,⟨Z1292,(R Z5248 u96 96),Z1292,Z1292⟩,⟨Z2176,Z6296,Z2176,Z2176⟩,⟨(R u124 Z3082 124),Z7132,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4740 u8 8),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u94 Z1494 94),(R (R Z5421 u87 87) u96 96),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6616,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3433,(R Z7288 u74 74),Z3433,Z3433⟩⟩,⟨⟨(R Z988 u87 87),(R Z4858 u8 8),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1769,(R (R Z5667 u96 96) u112 112),Z1769,Z1769⟩,⟨Z2651,Z6823,Z2651,Z2651⟩,⟨Z3764,Z7496,Z3764,Z3764⟩⟩,⟨⟨Z1099,(R (R Z4974 u87 87) u112 112),Z1099,Z1099⟩,⟨Z1975,Z5839,Z1975,Z1975⟩,⟨Z2834,(R Z6957 u70 70),Z2834,Z2834⟩,⟨Z4080,Z7636,Z4080,Z4080⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4090,Z7644,(R u1 Z18 1)⟩,⟨Z1108,Z4993,Z1108,Z1108⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z5954 u70 70),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2840,(R Z6964 u70 70),Z2840,Z2840⟩⟩,⟨⟨Z189,(R Z4494 u112 112),Z7810,Z189⟩,⟨(R Z1302 u90 90),Z5260,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R (R Z2203 u74 74) u110 110),Z6306,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7188 u74 74),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4745 u8 8),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1503,(R Z5427 u87 87),Z1503,Z1503⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6636,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3464,Z7401,Z3464,Z3464⟩⟩,⟨⟨Z993,(R (R (R Z4863 u8 8) u96 96) u112 112),Z993,Z993⟩,⟨Z1775,Z5687,Z1775,Z1775⟩,⟨Z2660,Z6835,Z2660,Z2660⟩,⟨Z3794,Z7504,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z35,Z4210,Z7678,Z35⟩,⟨Z1150,(R (R Z5016 u96 96) u112 112),Z1150,Z1150⟩,⟨Z2034,Z6012,Z2034,Z2034⟩,⟨Z2867,(R Z6988 u70 70),Z2867,Z2867⟩⟩,⟨⟨(R Z272 u14 14),Z4538,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1367,(R Z5293 u112 112),Z1367,Z1367⟩,⟨(R u107 Z2232 107),Z6386,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3150 109),(R Z7215 u74 74),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4783 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1582,(R Z5489 u112 112),Z1582,Z1582⟩,⟨(R u113 Z2513 113),(R Z6721 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3524,Z7421,Z3524,Z3524⟩⟩,⟨⟨Z1009,(R Z4885 u8 8),Z1009,Z1009⟩,⟨Z1841,Z5737,Z1841,Z1841⟩,⟨(R u113 Z2712 113),Z6871,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3868,Z7548,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4280,Z7714,(R u1 Z91 1)⟩,⟨Z1166,Z5041,Z1166,Z1166⟩,⟨Z2060,(R Z6074 u70 70),Z2060,Z2060⟩,⟨(R u113 Z2928 113),(R Z7018 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4604 u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1403,(R Z5329 u87 87),Z1403,Z1403⟩,⟨(R u43 Z2251 43),Z6454,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 Z3241 128),(R Z7236 u74 74),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4806 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z5535 u87 87),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u49 Z2532 49),Z6779,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3619,Z7447,Z3619,Z3619⟩⟩,⟨⟨Z1032,(R Z4932 u112 112),Z1032,Z1032⟩,⟨Z1877,(R Z5767 u96 96),Z1877,Z1877⟩,⟨Z2763,(R (R Z6907 u70 70) u74 74),Z2763,Z2763⟩,⟨(R Z3974 u8 8),Z7574,(R Z3974 u8 8),(R Z3974 u8 8)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4376 u87 87),Z7755,(R Z164 u8 8)⟩,⟨Z1243,Z5216,Z1243,Z1243⟩,⟨(R Z2097 u112 112),(R Z6186 u74 74),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R Z3021 u60 60),Z7069,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u26 Z479 26),Z4692,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u26 Z1427 26),(R Z5378 u96 96),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 Z2322 109),Z6518,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3352,(R Z7269 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z957,(R Z4842 u8 8),Z957,Z957⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5577 u87 87) u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2603 113),Z6802,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3715,Z7479,Z3715,Z3715⟩⟩,⟨⟨Z1067,Z4957,Z1067,Z1067⟩,⟨(R u109 Z1931 109),(R Z5797 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2796,(R Z6944 u70 70),Z2796,Z2796⟩,⟨(R (R Z4030 u8 8) u112 112),Z7612,(R (R Z4030 u8 8) u112 112),(R (R Z4030 u8 8) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4100,Z7648,(R u65 Z22 65)⟩,⟨Z1122,Z4998,Z1122,Z1122⟩,⟨Z2012,Z5970,Z2012,Z2012⟩,⟨Z2846,(R Z6969 u70 70),Z2846,Z2846⟩⟩,⟨⟨Z194,(R Z4516 u96 96),Z7823,Z194⟩,⟨(R u26 Z1310 26),Z5267,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2213 43),Z6320,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z7192 u74 74),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4768 u8 8),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u94 (R u78 Z1553 78) 94),(R Z5449 u112 112),(R u94 (R u78 Z1553 78) 94),(R u94 (R u78 Z1553 78) 94)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6666,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3489,Z7407,Z3489,Z3489⟩⟩,⟨⟨Z997,(R Z4869 u8 8),Z997,Z997⟩,⟨Z1781,(R Z5698 u112 112),Z1781,Z1781⟩,⟨Z2666,Z6844,Z2666,Z2666⟩,⟨Z3816,Z7512,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4220,Z7685,(R u1 Z39 1)⟩,⟨Z1154,Z5022,Z1154,Z1154⟩,⟨Z2043,(R Z6042 u70 70),Z2043,Z2043⟩,⟨(R u128 Z2875 128),(R Z6994 u70 70),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z318,(R Z4560 u96 96),Z318,Z318⟩,⟨Z1385,Z5302,Z1385,Z1385⟩,⟨(R u107 Z2236 107),Z6406,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),(R Z7220 u74 74),(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4788 u8 8),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1586,(R Z5499 u112 112),Z1586,Z1586⟩,⟨(R u113 Z2519 113),(R Z6727 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3551,Z7427,Z3551,Z3551⟩⟩,⟨⟨Z1019,(R Z4893 u8 8),Z1019,Z1019⟩,⟨Z1853,(R Z5743 u112 112),Z1853,Z1853⟩,⟨(R u113 Z2719 113),Z6876,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3876,Z7554,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4310,Z7723,(R u65 Z117 65)⟩,⟨Z1203,(R Z5047 u112 112),Z1203,Z1203⟩,⟨(R Z2072 u8 8),(R Z6086 u70 70),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2946,(R Z7025 u70 70),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z387 80),(R Z4632 u112 112),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1409,(R Z5339 u87 87),Z1409,Z1409⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6466,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R Z7244 u74 74),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4812 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1624 u87 87),(R Z5541 u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2552 113),Z6783,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3635,Z7451,Z3635,Z3635⟩⟩,⟨⟨Z1037,Z4940,Z1037,Z1037⟩,⟨Z1884,(R Z5773 u96 96),Z1884,Z1884⟩,⟨Z2773,(R (R Z6913 u70 70) u74 74),Z2773,Z2773⟩,⟨(R Z3989 u8 8),Z7583,(R Z3989 u8 8),(R Z3989 u8 8)⟩⟩⟩,⟨⟨⟨Z172,(R Z4388 u87 87),Z7761,Z172⟩,⟨(R (R Z1251 u87 87) u96 96),(R Z5224 u87 87),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6206 u74 74),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7091,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4708 u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u124 Z1449 124),Z5390,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2330 45),Z6550,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3373,(R Z7276 u74 74),Z3373,Z3373⟩⟩,⟨⟨Z970,(R Z4848 u8 8),Z970,Z970⟩,⟨Z1745,Z5656,Z1745,Z1745⟩,⟨(R u113 Z2614 113),Z6811,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3756,Z7484,Z3756,Z3756⟩⟩,⟨⟨(R Z1090 u87 87),(R Z4961 u112 112),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1956,(R Z5807 u112 112),Z1956,Z1956⟩,⟨Z2807,(R Z6949 u70 70),Z2807,Z2807⟩,⟨(R Z4046 u8 8),Z7619,(R Z4046 u8 8),(R Z4046 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4108,Z7662,(R u65 Z26 65)⟩,⟨Z1128,Z5006,Z1128,Z1128⟩,⟨Z2020,Z5984,Z2020,Z2020⟩,⟨Z2853,(R Z6975 u70 70),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z232 65),Z4524,Z7834,(R u65 Z232 65)⟩,⟨(R u26 Z1317 26),(R Z5276 u96 96),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2223 43),Z6334,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7197 u74 74),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R Z615 u74 74),(R Z4773 u8 8),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨Z1574,(R Z5465 u96 96),Z1574,Z1574⟩,⟨(R u49 Z2505 49),Z6682,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3498,Z7412,Z3498,Z3498⟩⟩,⟨⟨Z1001,(R Z4875 u8 8),Z1001,Z1001⟩,⟨(R u43 Z1801 43),(R (R Z5712 u96 96) u112 112),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u124 Z2672 124),Z6857,(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3826,Z7525,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4232,Z7693,(R u1 Z43 1)⟩,⟨Z1158,Z5029,Z1158,Z1158⟩,⟨Z2048,(R Z6052 u70 70),Z2048,Z2048⟩,⟨(R u128 Z2883 128),(R Z6998 u70 70),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z330,(R (R Z4570 u96 96) u112 112),Z330,Z330⟩,⟨Z1391,Z5316,Z1391,Z1391⟩,⟨(R u107 Z2240 107),Z6426,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),(R Z7227 u74 74),(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R (R Z4794 u8 8) u112 112),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1590,(R Z5525 u87 87),Z1590,Z1590⟩,⟨(R u49 Z2524 49),Z6742,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3591,Z7432,Z3591,Z3591⟩⟩,⟨⟨Z1024,Z4922,Z1024,Z1024⟩,⟨Z1862,(R Z5755 u96 96),Z1862,Z1862⟩,⟨Z2731,(R Z6890 u70 70),Z2731,Z2731⟩,⟨Z3880,Z7561,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4331 u96 96),Z7741,(R u65 Z127 65)⟩,⟨Z1210,Z5196,Z1210,Z1210⟩,⟨Z2081,Z6124,Z2081,Z2081⟩,⟨(R u124 Z2975 124),(R Z7031 u70 70),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z398,(R Z4656 u112 112),Z398,Z398⟩,⟨Z1413,Z5362,Z1413,Z1413⟩,⟨(R u45 Z2300 45),Z6484,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3320,(R Z7251 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z921,(R (R Z4817 u8 8) u87 87),Z921,Z921⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5550 u87 87) u96 96),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2556 113),Z6789,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3672,Z7465,Z3672,Z3672⟩⟩,⟨⟨Z1041,Z4944,Z1041,Z1041⟩,⟨Z1888,(R (R Z5779 u96 96) u112 112),Z1888,Z1888⟩,⟨(R Z2782 u126 126),(R Z6934 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨(R Z4004 u8 8),Z7590,(R Z4004 u8 8),(R Z4004 u8 8)⟩⟩⟩,⟨⟨⟨Z180,(R (R Z4404 u87 87) u112 112),Z7797,Z180⟩,⟨(R u26 Z1255 26),(R (R Z5230 u87 87) u112 112),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6214 u74 74),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3044 107),Z7123,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4736 u8 8),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1489 u30 30),(R Z5403 u112 112),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6560,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3388,(R Z7284 u74 74),Z3388,Z3388⟩⟩,⟨⟨(R Z984 u87 87),(R Z4853 u8 8),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1755,(R Z5664 u96 96),Z1755,Z1755⟩,⟨Z2647,Z6815,Z2647,Z2647⟩,⟨Z3761,Z7493,Z3761,Z3761⟩⟩,⟨⟨Z1095,(R (R Z4969 u87 87) u96 96),Z1095,Z1095⟩,⟨Z1967,Z5824,Z1967,Z1967⟩,⟨Z2821,(R Z6954 u70 70),Z2821,Z2821⟩,⟨(R Z4068 u87 87),Z7628,(R Z4068 u87 87),(R Z4068 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4198 u87 87),Z7673,(R u65 Z30 65)⟩,⟨(R u94 Z1136 94),(R Z5012 u96 96),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2025,Z5992,Z2025,Z2025⟩,⟨(R Z2862 u64 64),(R Z6982 u70 70),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4533 u112 112),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u26 Z1327 26),Z5284,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2227 107),Z6350,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 Z3121 45),(R Z7205 u74 74),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4777 u8 8),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1578,(R Z5469 u96 96),Z1578,Z1578⟩,⟨(R u113 Z2509 113),(R Z6717 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3506,Z7417,Z3506,Z3506⟩⟩,⟨⟨Z1005,(R Z4879 u8 8),Z1005,Z1005⟩,⟨(R u107 Z1827 107),(R Z5720 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2682 49),Z6863,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3854,Z7529,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4240,Z7709,(R u65 Z65 65)⟩,⟨Z1162,Z5035,Z1162,Z1162⟩,⟨Z2052,(R Z6062 u70 70),Z2052,Z2052⟩,⟨Z2889,(R Z7013 u70 70),Z2889,Z2889⟩⟩,⟨⟨(R Z347 u87 87),(R Z4588 u96 96),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1397,(R Z5322 u112 112),Z1397,Z1397⟩,⟨(R u43 Z2244 43),Z6436,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3235 u64 64),(R Z7232 u74 74),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R (R u80 Z828 80) u96 96) u112 112),(R Z4801 u8 8),(R (R (R u80 Z828 80) u96 96) u112 112),(R (R (R u80 Z828 80) u96 96) u112 112)⟩,⟨Z1611,(R Z5531 u87 87),Z1611,Z1611⟩,⟨(R u49 Z2528 49),(R Z6758 u74 74),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3615,Z7440,Z3615,Z3615⟩⟩,⟨⟨Z1028,Z4928,Z1028,Z1028⟩,⟨Z1869,(R Z5761 u96 96),Z1869,Z1869⟩,⟨(R u62 Z2749 62),(R (R Z6903 u70 70) u74 74),(R u62 Z2749 62),(R u62 Z2749 62)⟩,⟨Z3885,Z7568,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z141,(R Z4350 u112 112),Z7746,Z141⟩,⟨Z1223,(R Z5203 u112 112),Z1223,Z1223⟩,⟨Z2088,(R Z6174 u74 74),Z2088,Z2088⟩,⟨(R u43 Z3015 43),(R Z7043 u74 74),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z4675 u112 112),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1418,(R Z5374 u96 96),Z1418,Z1418⟩,⟨(R u45 Z2311 45),Z6504,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3326,(R Z7255 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4825 u8 8) u87 87),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1678,(R Z5560 u87 87),Z1678,Z1678⟩,⟨(R u49 Z2576 49),Z6796,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3691,Z7474,Z3691,Z3691⟩⟩,⟨⟨Z1046,Z4951,Z1046,Z1046⟩,⟨(R u109 Z1918 109),(R Z5791 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2787,(R Z6939 u70 70),Z2787,Z2787⟩,⟨(R Z4016 u8 8),Z7595,(R Z4016 u8 8),(R Z4016 u8 8)⟩⟩⟩,⟨⟨⟨Z185,(R Z4474 u96 96),Z7801,Z185⟩,⟨Z1293,Z5252,Z1293,Z1293⟩,⟨Z2177,Z6298,Z2177,Z2177⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7135,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4741 u8 8) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u94 Z1496 94),(R Z5423 u87 87),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6620,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3434,(R Z7290 u74 74),Z3434,Z3434⟩⟩,⟨⟨Z989,(R (R Z4859 u8 8) u96 96),Z989,Z989⟩,⟨Z1770,(R Z5668 u96 96),Z1770,Z1770⟩,⟨(R Z2652 u60 60),Z6824,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3767,Z7497,Z3767,Z3767⟩⟩,⟨⟨Z1101,(R Z4975 u87 87),Z1101,Z1101⟩,⟨Z1981,(R Z5843 u112 112),Z1981,Z1981⟩,⟨(R Z2835 u87 87),(R Z6959 u70 70),(R Z2835 u87 87),(R Z2835 u87 87)⟩,⟨(R Z4082 u96 96),Z7638,(R Z4082 u96 96),(R Z4082 u96 96)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26817 ok26817)
