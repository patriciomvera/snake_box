import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s38621 : Store4 := (N (N (N (N (N (L 3589 200045 3589 3589) (L 31317118629 34124369948 31317118629 31317118629) (L 31864494733 8740320487450702 31864494733 31864494733) (L 56939 43597862 56939 56939)) (N (L 11278859 26213912606 11278859 11278859) (L 29123111 7895339352758302 29123111 29123111) (L 42567 29980392504 42567 42567) (L 8883537143515316 7330466055086116 8883537143515316 8883537143515316)) (N (L 54878857 14594751899712 54878857 54878857) (L 64584882 8954170400372776 64584882 64584882) (L 66435797 31979527176 66435797 66435797) (L 13449173914926142 8315766725174314 13449173914926142 13449173914926142)) (N (L 15281266963598 17484863044704 15281266963598 15281266963598) (L 102083 8881054487193652 102083 102083) (L 62771943 22854259726 62771943 62771943) (L 198969 25548061746 198969 198969))) (N (N (L 99987 215971 99987 99987) (L 22027 17072526508060 22027 22027) (L 6020685853485730830 8954177916565600 6020685853485730830 6020685853485730830) (L 29153841 46219312 29153841 29153841)) (N (L 10346568197 15415754145832 10346568197 10346568197) (L 17064489 8953894180286494 17064489 17064489) (L 23374409 55412804 23374409 23374409) (L 127609 43020324 127609 127609)) (N (L 11416119813 30089973795 11416119813 11416119813) (L 21594303386650 14041878663212 21594303386650 21594303386650) (L 24202299617360 6203738284902412 24202299617360 24202299617360) (L 206083 27961892906 206083 206083)) (N (L 85667 15414394371100 85667 85667) (L 101959 7473131447949376 101959 101959) (L 31773225 25274951700 31773225 31773225) (L 222127 61921336 222127 222127))) (N (N (L 51712645 217471 51712645 51712645) (L 14642600485 6767240414255134 14642600485 14642600485) (L 21274185 28369299476 21274185 21274185) (L 65923827 96416 65923827 65923827)) (N (L 73231 17340426115107 73231 73231) (L 92725 8738116363905064 92725 92725) (L 63003 16239307053064 63003 63003) (L 33356411 31986867236 33356411 33356411)) (N (L 56967817 17344739735628 56967817 56967817) (L 33325631 8881053413451820 33325631 33325631) (L 118467 6274931663331340 118467 118467) (L 205077 46166064 205077 205077)) (N (L 8033879178167428 13217241782300 8033879178167428 8033879178167428) (L 5912387943877872648 8952249476235328 5912387943877872648 5912387943877872648) (L 65919723 23661142036 65919723 65919723) (L 215373 16386960186476 215373 215373))) (N (N (L 13628773830791 27700010012 13628773830791 13628773830791) (L 25413638797 13215364841502 25413638797 25413638797) (L 109141 15348109172774 109141 109141) (L 34022484723 11429459545124 34022484723 34022484723)) (N (L 46472845 17066632212532 46472845 46472845) (L 24340417173 17477328736296 24340417173 24340417173) (L 8811378329097370 12942114313224 8811378329097370 8811378329097370) (L 26130208839772 15968195104806 26130208839772 26130208839772)) (N (L 9998687764228108 15421668114516 9998687764228108 9998687764228108) (L 42966744112 14592710316084 42966744112 42966744112) (L 30722597 8176262159829004 30722597 30722597) (L 199973 27963465776 199973 199973)) (N (L 14105727527 17341499861020 14105727527 14105727527) (L 14649955853 17484844941384 14649955853 14649955853) (L 16805829165 31714236436 16805829165 16805829165) (L 212315 31995255876 212315 212315)))) (N (N (N (L 71301 213361 71301 71301) (L 23800924809 17069842143260 23800924809 23800924809) (L 31867640461 8881882610581582 31867640461 31867640461) (L 56911 25277579306 56911 56911)) (N (L 44898955 15415081746462 44898955 44898955) (L 11292175 7473264323501086 11292175 11292175) (L 36375 114232 36375 36375) (L 8883537139837108 23665336356 8883537139837108 8883537139837108)) (N (L 14317310777480 17068242825280 14317310777480 14317310777480) (L 8739121705 7893691964352556 8739121705 8739121705) (L 48719 8313701114325004 48719 48719) (L 34291445439 13081978108970 34291445439 34291445439)) (N (L 50676383 17488066179139 50676383 50676383) (L 13578310213 8952247865622580 13578310213 13578310213) (L 64872167 25270185998 64872167 64872167) (L 210235 32795846706 210235 210235))) (N (N (L 5509637 201607 5509637 5509637) (L 31452124834 17488066179100 31452124834 31452124834) (L 32132931215 29966233608 32132931215 32132931215) (L 28627537 25543343160 28627537 28627537)) (N (L 9434640309031940 17339899508776 9434640309031940 9434640309031940) (L 17064493 11842317473832 17064493 17064493) (L 31765065 61974124 31765065 31765065) (L 13237654830239800 15968194580516 13237654830239800 13237654830239800)) (N (L 55913107 33337176136 55913107 55913107) (L 34007775917 17065547173932 34007775917 34007775917) (L 15491736379552 6907425731921932 15491736379552 15491736379552) (L 220075 8601227433662506 220075 220075)) (N (L 13567805957 11842310131740 13567805957 13567805957) (L 27041351 8950875086690368 27041351 27041351) (L 33481412265 11289873106964 33481412265 33481412265) (L 206149 49903678 206149 206149))) (N (N (L 43330181 26213891100 43330181 43330181) (L 23801976485 7893140329486366 23801976485 23801976485) (L 25469517 114336 25469517 25469517) (L 125557 15970877886544 125557 125557)) (N (L 10611334663 17477875334188 10611334663 10611334663) (L 7126927893 7190828614189096 7126927893 7126927893) (L 113355 12941309003784 113355 113355) (L 63091 22860551206 63091 63091)) (N (L 56699016 17482178690124 56699016 56699016) (L 33324575 8952246791880748 33324575 33324575) (L 120483 8315625259687948 120483 120483) (L 212253 15968197726256 212253 212253)) (N (L 10351220159693830 14591636559900 10351220159693830 10351220159693830) (L 20223499 14183613110344 20223499 20223499) (L 62772939 8597238751192084 62772939 62772939) (L 213327 7331843934292030 213327 213327))) (N (N (L 9293627404848132 30089954844 9293627404848132 9293627404848132) (L 31859235493 7894514719031326 31859235493 31859235493) (L 6128983214411523092 55399466 6128983214411523092 6128983214411523092) (L 34021435061 8385310030842916 34021435061 34021435061)) (N (L 54861449 17480966798388 54861449 54861449) (L 32932981413 8880503120762920 32932981413 32932981413) (L 32817757 15961199505416 32817757 32817757) (L 34021432029 27960844326 34021432029 34021432029)) (N (L 19528687036428 17483252431956 19528687036428 19528687036428) (L 25954187937 7473129837336628 25954187937 25954187937) (L 64344805 8319473550413836 64344805 64344805) (L 197927 8390122004863024 197927 197927)) (N (L 7663276581 14182002491420 7663276581 7663276581) (L 14649952781 7473270497516620 14649952781 14649952781) (L 31871310509 12116681580580 31871310509 31871310509) (L 213345 31193092176 213345 213345)))) (N (N (N (L 71303 219505 71303 71303) (L 12117354301576 15420836846620 12117354301576 12117354301576) (L 8318658068976780 8741145926484052 8318658068976780 8318658068976780) (L 17486886587598 15965777612842 17486886587598 17486886587598)) (N (L 44906123 11842310131747 44906123 44906123) (L 29117967 7895889108576286 29117967 29117967) (L 111303 32002373742 111303 111303) (L 66974455 8597240898675748 66974455 66974455)) (N (L 13380115 17343120734272 13380115 13380115) (L 21449081645096 13217243889708 21449081645096 21449081645096) (L 114383 11703822603276 114383 114383) (L 17557083503806 16243074062378 17557083503806 17557083503806)) (N (L 115361 11566088993820 115361 115361) (L 5840189336935760900 14044563017792 5840189336935760900 5840189336935760900) (L 60657319 16243066722318 60657319 60657319) (L 220475 31187849272 220475 220475))) (N (N (L 9705989 215421 9705989 9705989) (L 88621 6766965536346142 88621 88621) (L 8389164252632206 14521858017292 8389164252632206 8389164252632206) (L 25303559753808 32791128120 25303559753808 25303559753808)) (N (L 45423243 13217242578988 45423243 45423243) (L 50684589 7893141671663656 50684589 50684589) (L 65389273 11013942417416 65389273 65389273) (L 33484559065 49367076 33484559065 33484559065)) (N (L 55929493 14183643782220 55929493 55929493) (L 33873296044 8739766168229932 33873296044 33873296044) (L 6381115388755739682 12941578488844 6381115388755739682 6381115388755739682) (L 206089 12255703884848 206089 206089)) (N (L 5263726380768838660 14041341775900 5263726380768838660 5263726380768838660) (L 15833180767366 8880643780942912 15833180767366 15833180767366) (L 31333140648 6204151675507732 31333140648 31333140648) (L 214345 51476548 214345 214345))) (N (N (L 3936775 25786598940 3936775 3936775) (L 25412589221 6767790170073118 25412589221 25412589221) (L 59089615 29973573668 59089615 59089615) (L 16808995413 16386415975528 16808995413 16808995413)) (N (L 41754247 13218316320820 41754247 41754247) (L 15718443557 8738940997632040 15718443557 15718443557) (L 128735 8385168833792008 128735 128735) (L 66451179 8174891259944998 66451179 66451179)) (N (L 14875 15420862808142 14875 14875) (L 34276212383 13218317631540 34276212383 34276212383) (L 117349 15961736376332 117349 117349) (L 220445 49373232 220445 220445)) (N (L 15828072088710 17477865592860 15828072088710 15828072088710) (L 61709003 14596199980104 61709003 61709003) (L 8812479994762410 16787446984724 8812479994762410 8812479994762410) (L 221519 27967135806 221519 221519))) (N (N (L 44372615 33328787484 44372615 44372615) (L 8315629705185420 14039999615006 8315629705185420 8315629705185420) (L 7755433910044820 29979926576 7755433910044820 7755433910044820) (L 33484557013 11704337454116 33484557013 33484557013)) (N (L 42277513 26222825536 42277513 42277513) (L 16792832795812 8951009304419368 16792832795812 16792832795812) (L 24422941 14318919786504 24422941 24422941) (L 17419646130364 12942928535594 17419646130364 17419646130364)) (N (L 10069198377858062 17072546181216 10069198377858062 10069198377858062) (L 25953925296 8950873476077620 25953925296 25953925296) (L 62245573 32785885196 62245573 62245573) (L 216367 32795322416 216367 216367)) (N (L 14107824677 17343110479900 14107824677 14107824677) (L 5984586550283113484 8951426453121100 5984586550283113484 5984586550283113484) (L 34019318445 16239850215460 34019318445 34019318445) (L 220075 31998401616 220075 220075)))) (N (N (N (L 75403 203659 75403 75403) (L 15966585310344 15421642156060 15966585310344 15966585310344) (L 10892383759 8953901428043860 10892383759 10892383759) (L 34154073294 25279152176 34154073294 34154073294)) (N (L 6047406603 13216730873896 6047406603 6047406603) (L 90673 8741138678726686 90673 90673) (L 126663 114364 126663 126663) (L 126707 15964957601828 126707 126707)) (N (L 14455021316243 17480969944128 14455021316243 14455021316243) (L 21586250322970 7894516598079532 21586250322970 21586250322970) (L 12391577405141072 15964430192652 12391577405141072 12391577405141072) (L 199939 8175853869497386 199939 199939)) (N (L 20003 21225290780 20003 20003) (L 14595961226372 17068231528512 14595961226372 14595961226372) (L 27577929 27954552846 27577929 27577929) (L 215361 15968447265848 215361 215361))) (N (N (L 18106885 210303 18106885 18106885) (L 6051088909 8737290388000798 6051088909 6051088909) (L 10892384841 29979908108 10892384841 10892384841) (L 25303558692912 31187877992 25303558692912 25303558692912)) (N (L 53811845 14594746656812 53811845 53811845) (L 10774258872239122 6767791512250408 10774258872239122 10774258872239122) (L 63069 19094576136 63069 63069) (L 17144231350488 8600951750447140 17144231350488 17144231350488)) (N (L 8138247 15420568410179 8138247 8138247) (L 33343 8739903607184428 33343 33343) (L 117443 11701116228620 117443 117443) (L 203021 25279098928 203021 203021)) (N (L 24338844293 17065010286620 24338844293 24338844293) (L 14114132489 8881056097806400 14114132489 14114132489) (L 29153899 6274932737073172 29153899 29153899) (L 206155 54622288 206155 206155))) (N (N (L 52236935 42766364 52236935 52236935) (L 31855040141 7893690085304350 31855040141 31855040141) (L 109267 15972892200996 109267 109267) (L 16807938645 61948012 16807938645 16807938645)) (N (L 27824823943 15417347172387 27824823943 27824823943) (L 10844765189326868 14178781270056 10844765189326868 10844765189326868) (L 108187 8174200038640648 108187 108187) (L 13378667733375068 15965226037286 13378667733375068 13378667733375068)) (N (L 21247108234 17482447125582 21247108234 21247108234) (L 8740696625 7894517671821364 8740696625 8740696625) (L 30726757 14318920835084 30726757 30726757) (L 217375 26352846896 217375 217375)) (N (L 5513169417 14180391872540 5513169417 5513169417) (L 8247326714725514 17345794844744 8247326714725514 8247326714725514) (L 28625453 49358868 28625453 28625453) (L 217429 8317831799152708 217429 217429))) (N (N (L 44372613 34134096924 44372613 44372613) (L 12867111 17063668125726 12867111 12867111) (L 45651 15972895346736 45651 45651) (L 34021427893 22860026916 34021427893 34021427893)) (N (L 54870669 14182024780864 54870669 54870669) (L 50161319 8881877510307880 50161319 50161319) (L 59095765 8175849306094600 59095765 59095765) (L 17418838718652 8315629286219818 17418838718652 17418838718652)) (N (L 25677346447 17347424090208 25677346447 25677346447) (L 99907 8880642170330164 99907 99907) (L 60132005 22048950286 60132005 60132005) (L 205107 13081980206130 205107 205107)) (N (L 14105727497 28476215324 14105727497 14105727497) (L 31863445133 8883531609600076 31863445133 31863445133) (L 17349179185324 22322114598 17349179185324 17349179185324) (L 209251 32810002536 209251 209251))))) (N (N (N (N (L 5637 209261 5637 5637) (L 23800925833 14183613110300 23800925833 23800925833) (L 31867640517 8881057976854606 31867640517 31867640517) (L 56935 12117486886954 56935 56935)) (N (L 19667467 14182426123294 19667467 19667467) (L 16540175 8739764289181726 16540175 16540175) (L 42519 31197024312 42519 42519) (L 8883537143507124 8174890991509540 8883537143507124 8883537143507124)) (N (L 54878881 15418975371328 54878881 54878881) (L 64578726 6767792049121324 64578726 64578726) (L 66435789 12938357251084 66435789 66435789) (L 13449173378055230 23935345706 13449173378055230 13449173378055230)) (N (L 82591 17350645315704 82591 82591) (L 104131 8951423231895604 104131 104131) (L 64869095 12942921195534 64869095 64869095) (L 201017 8600953629495346 201017 201017))) (N (N (L 6836920372497540 217465 6836920372497540 6836920372497540) (L 54827 17347405463580 54827 54827) (L 6020685853350202382 8954181137791096 6020685853350202382 6020685853350202382) (L 29151825 25279676466 29151825 29151825)) (N (L 10346576397 15415736567336 10346576397 10346576397) (L 25129 8954169058195486 25129 25129) (L 31765077 54568528 31765077 31765077) (L 16271069753 13081976536100 16271069753 16271069753)) (N (L 11422415381 30089973827 11422415381 11422415381) (L 11056284946682906 14179318140972 11056284946682906 11056284946682906) (L 15491736383696 6274107029604364 15491736383696 15491736383696) (L 207763 8389846321647658 207763 207763)) (N (L 87715 17063668104220 87715 87715) (L 20746823 7895343916161088 20746823 20746823) (L 27562537 42018836 27562537 27562537) (L 200005 64022584 200005 200005))) (N (N (L 39131781 219519 39131781 39131781) (L 14642600461 11840975296542 14642600461 14642600461) (L 25469519 55388180 25469519 25469519) (L 64349875 49889342 64349875 64349875)) (N (L 8134155 17340436379692 8134155 8134155) (L 7664330277 8878853853308968 7664330277 7664330277) (L 6237280849675981850 5851894024521736 6237280849675981850 6237280849675981850) (L 32831083 32792176676 32831083 32831083)) (N (L 42018952 17482160576547 42018952 42018952) (L 17062723103 8951422158153772 17062723103 17062723103) (L 118435 12113433092108 118435 118435) (L 206101 13081979681840 206101 206101)) (N (L 8034428933981316 23104346140 8034428933981316 8034428933981316) (L 5912387943877871624 8883529998987328 5912387943877871624 5912387943877871624) (L 62248651 12251945788436 62248651 62248651) (L 216397 61962348 216397 216397))) (N (N (L 70153 28476196380 70153 70153) (L 31859237549 7190827272011806 31859237549 31859237549) (L 15725791765 29974097958 15725791765 15725791765) (L 33484564181 12941584780324 33484564181 33484564181)) (N (L 54861453 17068649934900 54861453 54861453) (L 32930883237 7473128226723880 32930883237 32930883237) (L 113245 12942919622664 113245 113245) (L 34023009005 16380511968294 34023009005 34023009005)) (N (L 19528687039508 17070935568468 19528687039508 19528687039508) (L 21998972989488 15417347182644 21998972989488 21998972989488) (L 26511909 8316999649232908 26511909 26511909) (L 202021 8319478382252080 202021 202021)) (N (L 7661178377 17478939338780 7661178377 7661178377) (L 14651005509 17350626701384 14651005509 14651005509) (L 6561611424266754092 32787982356 6561611424266754092 6561611424266754092) (L 218459 32800565316 218459 218459)))) (N (N (N (L 75397 215409 75397 75397) (L 31319216805 17344721098780 31319216805 31319216805) (L 8318658068976836 8952251355283534 8318658068976836 8318658068976836) (L 33349199 13079559568426 33349199 33349199)) (N (L 53287563 15414394390046 53287563 53287563) (L 29120039 7895476791712798 29120039 29120039) (L 60951 28369844286 60951 60951) (L 126583 12254093272100 126583 126583)) (N (L 14317315497100 17068231525952 14317315497100 14317315497100) (L 16257413685 8738116900775980 16257413685 16257413685) (L 65119 19900934156 65119 65119) (L 34291441343 13494294972458 34291441343 34291441343)) (N (L 59064991 17488084270200 59064991 59064991) (L 11427678725 8883528388374580 11427678725 11427678725) (L 62770887 13081970768910 62770887 62770887) (L 212283 25550683192 212283 212283))) (N (N (L 9703941 211325 9703941 9703941) (L 16103487915146 17488603052060 16103487915146 16103487915146) (L 32132402831 28369293320 32132402831 32132402831) (L 28627505 26348652600 28627505 28627505)) (N (L 9434640312965642 17343524698152 9434640312965642 9434640312965642) (L 17064489 7189454224644136 17064489 17064489) (L 59093717 62504558 59093717 59093717) (L 13237654830231608 16243072489508 13237654830231608 13237654830231608)) (N (L 28635900563 33865660488 28635900563 28635900563) (L 34006723245 17340426129452 34006723245 34006723245) (L 15491735330976 8174063136557068 15491735330976 15491735330976) (L 198921 31720003626 198921 198921)) (N (L 5262036981152760836 12392068042780 5262036981152760836 5262036981152760836) (L 60661447 7473268886903872 60661447 60661447) (L 33481411241 12941312149524 33481411241 33481411241) (L 209221 14320007159876 209221 209221))) (N (N (L 51718789 22591328284 51718789 51718789) (L 25413638827 8737565265909790 25413638827 25413638827) (L 25469513 15346766466084 25469513 25469513) (L 16271074901 16245755795536 16271074901 16271074901)) (N (L 20725263 17480964701228 20725263 20725263) (L 15717393957 7261197358891048 15717393957 15717393957) (L 128733 6696318960945160 128733 128733) (L 63083 12116922753062 63083 63083)) (N (L 56705160 14596229081166 56705160 56705160) (L 33324575 8883527314632748 33324575 33324575) (L 124611 23659044876 124611 124611) (L 215325 16243075635248 215325 215325)) (N (L 44387975 15416273426460 44387975 44387975) (L 28089931 14595931543624 28089931 28089931) (L 62772907 23929578516 62772907 62772907) (L 215375 8317006360119358 215375 215375))) (N (N (L 18151616025094 30107549724 18151616025094 18151616025094) (L 31855037069 8738939655454750 31855037069 31855037069) (L 32941386437 58545194 32941386437 32941386437) (L 34022484709 22323153956 34022484709 34022484709)) (N (L 46482063 25788710947 46482063 46482063) (L 32932981397 8950871865464872 32932981397 32932981397) (L 25475613 16373517938696 25475613 25475613) (L 34021431997 31718955046 34021431997 34021431997)) (N (L 81439 17072526508067 81439 81439) (L 25954181793 7895342305548340 25954181793 25954181793) (L 61196997 31175266316 61196997 61196997) (L 212269 8601228238968880 212269 212269)) (N (L 6587435529 14594320924700 6587435529 6587435529) (L 5984586550283113540 7895895282591820 5984586550283113540 5984586550283113540) (L 34019330765 22053679140 34019330765 34019330765) (L 215393 8390126299830352 215393 215393)))) (N (N (N (L 75399 205173 75399 75399) (L 15966585310372 17070110579740 15966585310372 15966585310372) (L 8318657665534092 8881883415887956 8318657665534092 8318657665534092) (L 34154075366 16240655521834 34154075366 34154075366)) (N (L 53302923 11842341328936 53302923 53302923) (L 10633247847371814 8740314044999710 10633247847371814 10633247847371814) (L 126681 32804534388 126681 126681) (L 65400551 23933772836 65400551 65400551)) (N (L 40708755 17343110481472 40708755 40708755) (L 21456599675444 7190829151060012 21456599675444 21456599675444) (L 130783 12116139466764 130783 130783) (L 17556546632894 16380513016874 17556546632894 17556546632894)) (N (L 59081377 11840967949340 59081377 59081377) (L 30791801541 14182002495552 30791801541 30791801541) (L 8671741968485542 16380505676814 8671741968485542 8671741968485542) (L 209815 31993158712 209815 209815))) (N (N (L 18094597 217469 18094597 18094597) (L 6588487205 11566097387550 6588487205 6588487205) (L 8389164252630158 15346491738124 8389164252630158 8389164252630158) (L 25303559753776 81976 25303559753776 25303559753776)) (N (L 53811851 13426112888876 53811851 53811851) (L 50684585 8737566608087080 50684585 50684585) (L 115417 12938087766024 115417 115417) (L 17144231350488 8175853064191012 17144231350488 17144231350488)) (N (L 28635900549 14595952257100 28635900549 28635900549) (L 33872505004 8880503657633836 33872505004 33872505004) (L 118501 22316862476 118501 118501) (L 208137 12943198544944 208137 208137)) (N (L 24338846373 14178781253660 24338846373 24338846373) (L 14114132549 8951012525644864 14114132549 14114132549) (L 17073763371176 12942117458964 17073763371176 17073763371176) (L 216393 15970885226576 216393 216393))) (N (N (L 10228231 25812566044 10228231 10228231) (L 23264578189 12390731114526 23264578189 23264578189) (L 59089613 28369307684 59089613 59089613) (L 16808995381 16798732839016 16808995381 16808995381)) (N (L 54337159 13426114986036 54337159 54337159) (L 15718443541 8879678487035944 15718443541 15718443541) (L 114331 22047377416 114331 114331) (L 66975475 23665860646 66975475 66975475)) (N (L 15899 17070130262094 15899 15899) (L 66944671 7190830224801844 66944671 66944671) (L 28627557 16236615331852 28627557 28627557) (L 210207 8175854674803760 210207 210207)) (N (L 86569 13218315528220 86569 86569) (L 53843595 15420836846664 53843595 53843595) (L 121453 38826004 121453 121453) (L 211285 8600955240108094 211285 211285))) (N (N (L 44372615 33337176092 44372615 44372615) (L 8316454742348940 14177439092766 8316454742348940 8316454742348940) (L 8600134121530516 14526162438192 8600134121530516 8600134121530516) (L 33484556981 12942121653284 33484556981 33484556981)) (N (L 46471817 14044585826368 46471817 46471817) (L 16792832795796 7895890450753576 16792832795796 16792832795796) (L 32815693 15968187240456 32815693 32815693) (L 17419646122172 6697148158074922 17419646122172 17419646122172)) (N (L 10069198377856014 17347405463587 10069198377856014 10069198377856014) (L 25953925280 7473267276291124 25953925280 25953925280) (L 62245541 11703823127566 62245541 62245541) (L 220463 16241715605554 220463 220463)) (N (L 14103628297 17480549957660 14103628297 14103628297) (L 5984586550283110412 8741144852742220 5984586550283110412 5984586550283110412) (L 17349179197644 43073572 17349179197644 17349179197644) (L 221537 8390129521055848 221537 221537)))) (N (N (N (L 83595 211321 83595 83595) (L 15966585309320 17070915889180 15966585309320 15966585309320) (L 6020685853485732934 8954176305952852 6020685853485732934 6020685853485732934) (L 17486886587598 13492681738288 17486886587598 17486886587598)) (N (L 10342373899 13426111840296 10342373899 10342373899) (L 12868137 8881876168130590 12868137 12868137) (L 16934844343494 15972899016766 16934844343494 16934844343494) (L 66973415 16239836557348 66973415 66973415)) (N (L 76309 27431573576 76309 76309) (L 21594306536490 8738941534502956 21594306536490 21594306536490) (L 12391577405141072 16239308101644 12391577405141072 12391577405141072) (L 201987 25545964586 201987 201987)) (N (L 22051 14039999593500 22051 22051) (L 15695472854148 17343110484032 15695472854148 15695472854148) (L 16267922985 31712663566 16267922985 16267922985) (L 217409 49839160 217409 217409))) (N (N (L 37032581 211867 37032581 37032581) (L 14641550885 8878027877404702 14641550885 14641550885) (L 13040393805 16795909023756 13040393805 13040393805) (L 25303290257456 31724748908 25303290257456 25303290257456)) (N (L 53828237 15416291016748 53828237 53828237) (L 47539859 12392073291816 47539859 47539859) (L 47643 11703821554696 47643 47643) (L 33484820696 31181557796 33484820696 33484820696)) (N (L 42281609 15420594372684 42281609 42281609) (L 17071647 8880641096588332 17071647 17071647) (L 117411 12942115361804 117411 117411) (L 206093 14317294481456 206093 206093)) (N (L 30783396517 17339889242140 30783396517 30783396517) (L 5912387943877872708 8951424842508352 5912387943877872708 5912387943877872708) (L 28628555 12114506833940 28628555 28628555) (L 209227 16248984361064 209227 209227))) (N (N (L 43851399 51154972 43851399 43851399) (L 25413638821 8738115021727774 25413638821 25413638821) (L 108227 16246159497252 108227 108227) (L 16807930421 62472302 16807930421 16807930421)) (N (L 14177456166022 15417364758580 14177456166022 14177456166022) (L 25414690469 14591099703336 25414690469 25414690469) (L 128715 8385306272746504 128715 128715) (L 26130210416748 16377544470566 26130210416748 26130210416748)) (N (L 3899402765 15421642156067 3899402765 3899402765) (L 21998972989488 8738942608244788 21998972989488 21998972989488) (L 28625477 15968188289036 28625477 28625477) (L 218399 8177091625394224 218399 218399)) (N (L 14103629349 14592710305820 14103629349 14103629349) (L 105037 17483234322504 105037 105037) (L 32823885 26345506836 32823885 32823885) (L 218453 27968708676 218453 218453))) (N (N (L 86665 34142485532 86665 86665) (L 12867087 17338547081246 12867087 12867087) (L 45639 58548272 45639 45639) (L 34021419701 6274934884556836 34021419701 34021419701)) (N (L 54878861 14182002492992 54878861 54878861) (L 64847539 8952246255009832 64847539 64847539) (L 59095757 25537051656 59095757 59095757) (L 130687 8597104265027626 130687 130687)) (N (L 15277240431758 17484844941347 15277240431758 15277240431758) (L 35395 8951010915032116 35395 35395) (L 8601235784829092 12941579013134 8601235784829092 8601235784829092) (L 207155 16380515114034 207155 207155)) (N (L 14107824649 30089973788 14107824649 14107824649) (L 31864494789 8953900354302028 31864494789 31864494789) (L 8882779749193900 25276530726 8882779749193900 8882779749193900) (L 212325 32005741676 212325 212325))))) (N (N (N (N (L 4650039322884967428 205711 4650039322884967428 4650039322884967428) (L 31319216807 14595931543580 31319216807 31319216807) (L 29715958413 8951426721556558 29715958413 29715958413) (L 33349199 12254925841450 33349199 33349199)) (N (L 37558923 14594742986782 37558923 37558923) (L 29123087 8880501778585630 29123087 29123087) (L 48663 31733897272 48663 48663) (L 8742593090398388 8315628480913444 8742593090398388 8742593090398388)) (N (L 12116140038280 15419385626688 12116140038280 12116140038280) (L 64584870 12392610162732 64584870 64584870) (L 17347430951116 5991532539160588 17347430951116 17347430951116) (L 6885977045520137278 16240641863722 6885977045520137278 6885977045520137278)) (N (L 50676383 17488066179107 50676383 50676383) (L 100933 8741141631516724 100933 100933) (L 61198023 23659569166 61198023 61198023) (L 205113 31185227826 205113 205113))) (N (N (L 68101 219513 68101 68101) (L 31586604683 17484844941340 31586604683 31586604683) (L 32132931275 15346490689544 32132931275 32132931275) (L 29151793 46743602 29151793 29151793)) (N (L 9432439138292740 15419379335208 9432439138292740 9432439138292740) (L 33329 6345029288220712 33329 33329) (L 25473609 58564688 25473609 25473609) (L 16271061561 13494293399588 16271061561 16271061561)) (N (L 9716666117399556 30115938376 9716666117399556 9716666117399556) (L 25953659565 14591636574252 25953659565 25953659565) (L 7931769028452512 11288799365132 7931769028452512 7931769028452512) (L 208131 8600952555753514 208131 208131)) (N (L 91811 17338547059740 91811 91811) (L 27038279 8739768852584512 27038279 27038279) (L 16267907625 6203739358644244 16267907625 16267907625) (L 202053 16380786170942 202053 202053))) (N (N (L 43326085 221567 43326085 43326085) (L 14641547789 7189452882466846 14641547789 14641547789) (L 13040392777 49365087 13040392777 13040392777) (L 65922739 16244145182788 65922739 65922739)) (N (L 10611334667 17340426126892 10611334667 10611334667) (L 7664330261 8949222598010920 7664330261 7664330261) (L 114397 6203737748031496 114397 114397) (L 64123 12942122177574 64123 64123)) (N (L 29033048200 17482170301516 29033048200 29033048200) (L 32287 8741140557774892 32287 32287) (L 124651 12942920671244 124651 124651) (L 208149 13494296545328 208149 208149)) (N (L 8034429470852228 14041878648860 8034429470852228 8034429470852228) (L 104011 8953898743689280 104011 104011) (L 62248619 12943191204884 62248619 62248619) (L 218445 62486638 218445 218445))) (N (N (L 18147312929796 28496930844 18147312929796 18147312929796) (L 31856089741 7261196016713758 31856089741 31856089741) (L 6128983214411523140 58543142 6128983214411523140 6128983214411523140) (L 33484564149 7329778860313636 33484564149 33484564149)) (N (L 42278537 17343527843892 42278537 42278537) (L 32930883221 7895340694935592 32930883221 32930883221) (L 25475669 8174887233413128 25475669 25475669) (L 34023008957 49368102 34023008957 34023008957)) (N (L 19528687039500 17345805088852 19528687039500 19528687039500) (L 42966741040 17341499871284 42966741040 42966741040) (L 6417214692226533412 8177086793555980 6417214692226533412 6417214692226533412) (L 207141 8389847126954032 207141 207141)) (N (L 14107824679 25788710940 14107824679 14107824679) (L 10891856397 17488066179144 10891856397 10891856397) (L 34019333837 11429486808100 34019333837 34019333837) (L 207763 8319482677219408 207763 207763)))) (N (N (N (L 83589 216433 83589 83589) (L 31317117577 17482160576540 31317117577 31317117577) (L 7754883078391948 8883531878035534 7754883078391948 7754883078391948) (L 34288293583 13491876431914 34288293583 34288293583)) (N (L 40705675 15419376713758 40705675 40705675) (L 16537103 8739901728136222 16537103 16537103) (L 111315 28371417156 111315 111315) (L 33354359 12943195399204 33354359 33354359)) (N (L 14317315497096 17068653080640 14317315497096 14317315497096) (L 16255314473 8878854390179884 16255314473 16255314473) (L 48671 11291505739788 48671 48671) (L 17557085609182 14318928699434 17557085609182 17557085609182)) (N (L 30249665183 17488612752508 30249665183 30249665183) (L 5840188786643076100 8953897133076532 5840188786643076100 5840188786643076100) (L 62770855 13494287632398 62770855 62770855) (L 217403 26355992632 217403 217403))) (N (N (L 18092549 212349 18092549 18092549) (L 16103487915146 6063278089326622 16103487915146 16103487915146) (L 8389164252632262 15972884860936 8389164252632262 8389164252632262) (L 28615217 31180509240 28615217 28615217)) (N (L 4830535840238408708 13217241782307 4830535840238408708 4830535840238408708) (L 25950509737 7259822969346088 25950509737 25950509737) (L 65385173 64071284 65385173 65385173) (L 13237654827085880 16380511444004 13237654827085880 13237654827085880)) (N (L 47524485 33874049096 47524485 47524485) (L 25819441324 17477865607212 25819441324 25819441324) (L 52837 8314800625960972 52837 52837) (L 200969 31988440106 200969 200969)) (N (L 5263726381306497570 13216704909340 5263726381306497570 5263726381306497570) (L 54365831 7895481355115584 54365831 54365831) (L 33347194084 8596276678510612 33347194084 33347194084) (L 211273 15969274613828 211273 211273))) (N (N (L 51726981 24201947164 51726981 51726981) (L 23801976461 8878302755313694 23801976461 23801976461) (L 30253883085 14523474927652 30253883085 30253883085) (L 16807945813 54607952 16807945813 16807945813)) (N (L 41754251 13218315528227 41754251 41754251) (L 15717393941 7472303592996904 15717393941 15717393941) (L 113307 6907425195051016 113307 113307) (L 66976507 12942927487014 66976507 66976507)) (N (L 79387 15420836846627 79387 79387) (L 50691743 8953896059334700 50691743 50691743) (L 124579 8315762698642444 124579 124579) (L 217373 16380514589744 217373 217373)) (N (L 60641959 17065547159580 60641959 60641959) (L 5948486421909898250 15420568410184 5948486421909898250 5948486421909898250) (L 65918635 25271758868 65918635 65918635) (L 216399 26356516926 216399 216399))) (N (N (L 18151616025092 30089971228 18151616025092 18151616025092) (L 6626779844921484 8879677144858654 6626779844921484 6626779844921484) (L 32939281045 15348380230704 32939281045 32939281045) (L 34022484693 6204153822991396 34022484693 34022484693)) (N (L 54870671 25812570176 54870671 54870671) (L 32930876053 7473265665678376 32930876053 32930876053) (L 24422989 35680264 24422989 24422989) (L 34021423805 6274935689863210 34021423805 34021423805)) (N (L 10069194215795726 17072537792608 10069194215795726 10069194215795726) (L 25953657505 8739767241971764 25953657505 25953657505) (L 61196965 31712139276 61196965 61196965) (L 216365 31721576496 216365 216365)) (N (L 14105727525 15418957791260 14105727525 14105727525) (L 5984022775292528652 8740320219015244 5984022775292528652 5984022775292528652) (L 34019330733 25276006436 34019330733 34019330733) (L 217441 8601232533936208 217441 217441)))) (N (N (N (L 83591 207221 83591 83591) (L 8174891678910600 17344989535260 8174891678910600 8174891678910600) (L 8318658068973708 8952252160589908 8318658068973708 8318658068973708) (L 32139496654 16790411339818 32139496654 32139496654)) (N (L 7118946179815563 11842316163112 7118946179815563 7118946179815563) (L 10633247847371790 8881051534403614 10633247847371790 10633247847371790) (L 108231 96339 108231 108231) (L 127735 25275953188 127735 127735)) (N (L 47000211 17343530989632 47000211 47000211) (L 21456597837864 7261197895761964 21456597837864 21456597837864) (L 114335 25274947596 114335 114335) (L 8989227831901374 16792829880362 8989227831901374 8989227831901374)) (N (L 59081377 12390725860380 59081377 59081377) (L 28642216581 14594320928832 28642216581 28642216581) (L 119401 16792822540302 119401 119401) (L 211265 32798468152 211265 211265))) (N (N (L 9710085 219517 9710085 9710085) (L 6588487181 7470652983365662 6588487181 6588487181) (L 8389164117101710 14523737072652 8389164117101710 8389164117101710) (L 12955422593949744 25550733374 12955422593949744 12955422593949744)) (N (L 27560057483 23128215596 27560057483 27560057483) (L 25816291496 8878304097490984 25816291496 25816291496) (L 127705 6905775927597064 127705 127705) (L 33484826856 25544391716 33484826856 33484826856)) (N (L 14592727393412 14595960645708 14592727393412 14592727393412) (L 17343127578796 8950872402335788 17343127578796 17343127578796) (L 120549 6204150601765900 120549 120549) (L 198925 8315767530480688 198925 198925)) (N (L 30781297317 14591099686940 30781297317 30781297317) (L 10890807817 7895893671979072 10890807817 10890807817) (L 33347194024 8315214016566292 33347194024 33347194024) (L 218441 16245763135568 218441 218441))) (N (N (L 37556871 25787400220 37556871 37556871) (L 31855040165 7190002638284830 31855040165 31855040165) (L 30119664844 29979920420 30119664844 30119664844) (L 16271067733 60899432 16271067733 16271067733)) (N (L 54345359 14182431890484 54345359 54345359) (L 15717386773 8950047231737896 15717386773 15717386773) (L 108235 6203875186985992 108235 108235) (L 66975467 25276477478 66975467 66975467)) (N (L 41760403 17344999782478 41760403 41760403) (L 34141732510 7261198969503796 34141732510 34141732510) (L 27576901 36728844 27576901 27576901) (L 213279 8386960908909616 213279 213279)) (N (L 6587436581 24178092060 6587436581 6587436581) (L 61710027 15421642156104 61710027 61710027) (L 32823915 13081972341780 32823915 32823915) (L 212309 31993683006 212309 212309))) (N (N (L 70277 33865660444 70277 70277) (L 8316454338906252 14589757526046 8316454338906252 8316454338906252) (L 8599858840176788 15350796159024 8599858840176788 8599858840176788) (L 33484548789 8315216164049956 33484548789 33484548789)) (N (L 54860425 14044996081728 54860425 54860425) (L 16791892478100 8881052876580904 16791892478100 16791892478100) (L 24418845 16380504103944 24418845 24418845) (L 17419644025020 6908254392180778 17419644025020 17419644025020)) (N (L 5155429569463331854 17347415701600 5155429569463331854 5155429569463331854) (L 25953919136 7895479744502836 25953919136 25953919136) (L 64342725 15964430716942 64342725 64342725) (L 197939 16791473516594 197939 197939)) (N (L 7663276553 27400376348 7663276553 7663276553) (L 31863445189 8881882342146124 31863445189 31863445189) (L 17349179197612 11704633152550 17349179197612 17349179197612) (L 197987 31736256616 197987 197987)))) (N (N (N (L 99979 213369 99979 99979) (L 87595 17345794844700 87595 87595) (L 6020121941324106766 8883534293954656 6020121941324106766 6020121941324106766) (L 29153897 15966582919216 29153897 29153897)) (N (L 6047406597 26216534056 6047406597 6047406597) (L 17064493 8952244912832542 17064493 17064493) (L 111193 58555454 111193 111193) (L 130807 16377276035108 130807 130807)) (N (L 11416119827 27700010056 11416119827 11416119827) (L 21594306536474 8879679023906860 21594306536474 21594306536474) (L 24202299619416 42014732 24202299619416 24202299619416) (L 204035 8177090820087850 204035 204035)) (N (L 26147 14177439071260 26147 26147) (L 15696546595972 17480549961792 15696546595972 15696546595972) (L 31773285 11703824700436 31773285 31773285) (L 219457 51415096 219457 219457))) (N (N (L 39129733 213375 39129733 39129733) (L 14641550861 8948396622106654 14641550861 14641550861) (L 21274189 55384076 21274189 21274189) (L 30729779 31993184366 30729779 30729779)) (N (L 27560057477 15419380383788 27560057477 27560057477) (L 63793843 7471478959269928 63793843 63793843) (L 63051 25274945544 63051 63051) (L 33484296408 8601226628356132 33484296408 33484296408)) (N (L 56967829 17069861826636 56967829 56967829) (L 33325631 7895890987624492 33325631 33325631) (L 120551 8315212942824460 120551 120551) (L 208141 15966568214576 208141 208141)) (N (L 6345029317903492 17477328719900 6345029317903492 6345029317903492) (L 5911824443228325896 8741143242129472 5911824443228325896 5911824443228325896) (L 28628523 12942922768404 28628523 28628523) (L 211277 16386423315560 211277 211277))) (N (N (L 52240007 27423184924 52240007 52240007) (L 23801973389 8878852511131678 23801973389 23801973389) (L 124627 16247770109988 124627 124627) (L 6705586425683814452 64045172 6705586425683814452 6705586425683814452)) (N (L 37558921 15417347180084 37558921 37558921) (L 25414690453 15415736569896 25414690453 25414690453) (L 104091 22315813896 104091 104091) (L 26130210416732 43544614 26130210416732 26130210416732)) (N (L 12489861645 15421659725908 12489861645 12489861645) (L 21998972989488 8879680097648692 21998972989488 21998972989488) (L 28625445 16243066198028 28625445 28625445) (L 220447 8317829114798128 220447 220447)) (N (L 7663276583 15417347172380 7663276583 7663276583) (L 10891859469 17072526508104 10891859469 10891859469) (L 32823853 8317825356701716 32823853 32823853) (L 221525 31189946436 221525 221525))) (N (N (L 71179 13216058474526 71179 71179) (L 29123115 17475986559006 29123115 29123115) (L 61017 16247773780018 61017 61017) (L 32943483573 12116654317604 32943483573 32943483573)) (N (L 46482057 14182435036224 46482057 46482057) (L 64841383 8883526777761832 64841383 64841383) (L 66437853 31174217736 66437853 66437853) (L 13449173917031518 23666909226 13449173917031518 13449173917031518)) (N (L 15281267228314 17484854656096 15281267228314 15281267228314) (L 38467 7895892061366324 38467 38467) (L 27577895 22317386766 27577895 27577895) (L 208179 16792831977522 208179 208179)) (N (L 23800925861 33317490716 23800925861 23800925861) (L 28105345677 8954175232211020 28105345677 28105345677) (L 17349177612460 15965240741926 17349177612460 17349177612460) (L 201065 32811051116 201065 201065))))) (N (N (N (N (L 69253 211313 69253 69253) (L 31317118601 15420568410140 31317118601 31317118601) (L 31863442061 8741145121177678 31863442061 31863442061) (L 65135 22858985514 65135 65135)) (N (L 40704651 15414394373662 40704651 40704651) (L 16537127 8950870523287582 16537127 16537127) (L 60999 108088 60999 60999) (L 8883330578753716 8597103459721252 8883330578753716 8883330578753716)) (N (L 14315163293832 17068231524387 14315163293832 14315163293832) (L 33067459750 7471479496140844 33067459750 33067459750) (L 49759 6202638773266444 49759 49759) (L 34291445487 44593194 34291445487 34291445487)) (N (L 59064991 17488075881592 59064991 59064991) (L 11428729413 8881879120920628 11428729413 11428729413) (L 61197991 12943189632014 61197991 61197991) (L 207161 31722100786 207161 207161))) (N (N (L 3412485 199555 3412485 3412485) (L 23130358922 17350626701340 23130358922 23130358922) (L 32132931271 15348101308424 32132931271 32132931271) (L 29139505 49365048 29139505 29139505)) (N (L 9434638161548292 17068646789160 9434638161548292 9434638161548292) (L 12868137 6767241756432424 12868137 12868137) (L 31769177 60931688 31769177 31769177) (L 13237654830239832 14318927126564 13237654830239832 13237654830239832)) (N (L 47524499 33328787528 47524499 47524499) (L 34007775925 15416273440812 34007775925 34007775925) (L 15491736383648 12941310052364 15491736383648 15491736383648) (L 209815 31183130666 209815 209815)) (N (L 7125357093 17475986537500 7125357093 7125357093) (L 19172871 8880506341988416 19172871 19172871) (L 6489412817325690920 6274108103346196 6489412817325690920 6489412817325690920) (L 204101 16793103034430 204101 204101))) (N (N (L 51714693 33337176099 51714693 51714693) (L 10562739784406028 7470927861274654 10562739784406028 10562739784406028) (L 21273161 82003 21273161 21273161) (L 8813030826419378 51462212 8813030826419378 8813030826419378)) (N (L 8134151 17343525746732 8134151 8134151) (L 15718443571 13216707018792 15718443571 15718443571) (L 113363 11288262494216 113363 113363) (L 65147 8174478943081510 65147 65147)) (N (L 56705172 17482160576579 56705172 56705172) (L 65087 8881878047178796 65087 65087) (L 120515 8174887770284044 120515 120515) (L 211229 14318930272304 211229 211229)) (N (L 85543 14179318126620 85543 85543) (L 20748875 8954173621598272 20748875 20748875) (L 65920747 8315763772384276 65920747 65920747) (L 210255 64059508 210255 210255))) (N (N (L 9293627404848132 28505319452 9293627404848132 9293627404848132) (L 25412586125 7472302250819614 25412586125 25412586125) (L 6128138514200037396 29979923498 6128138514200037396 6128138514200037396) (L 34021435093 8174203796737060 34021435093 34021435093)) (N (L 46472841 17478949076020 46472841 46472841) (L 25414683285 8739765631359016 25414683285 25414683285) (L 25475661 23657996296 25475661 25475661) (L 34023004861 8388196517322790 34023004861 34023004861)) (N (L 9998687764228108 17345813477460 9998687764228108 9998687764228108) (L 25954187953 17478939349044 25954187953 25954187953) (L 62247653 27954028556 62247653 62247653) (L 208165 31184703536 208165 208165)) (N (L 14103629321 14044563013660 14103629321 14103629321) (L 14651005453 17488603052104 14651005453 14651005453) (L 34019333805 11704364717092 34019333805 34019333805) (L 211297 8389851421921360 211297 211297)))) (N (N (N (L 99973 218023 99973 99973) (L 31319216777 14596199980060 31319216777 31319216777) (L 8317833031813260 8954175500646478 8317833031813260 8317833031813260) (L 34288291535 14316510158890 34288291535 34288291535)) (N (L 44899979 17480961031198 44899979 44899979) (L 29120015 8951007962242078 29120015 29120015) (L 114393 31193921640 114393 114393) (L 65400563 8315765919867940 65400563 65400563)) (N (L 14317315496072 17343110479907 14317315496072 14317315496072) (L 16257413673 8949223134881836 16257413673 16257413673) (L 115423 11428944694284 115423 115423) (L 17557085600958 15968196153386 17557085600958 17557085600958)) (N (L 98977 17488621141116 98977 98977) (L 5840189336398889988 8954172010985524 5840189336398889988 5840189336398889988) (L 64868007 15968188813326 64868007 64868007) (L 219451 27966611512 219451 219451))) (N (N (L 5511685 213919 5511685 5511685) (L 31451858058 6344753068134430 31451858058 31451858058) (L 7825252091006094 14519710525452 7825252091006094 7825252091006094) (L 27566641 31717382200 27566641 27566641)) (N (L 9434640312965636 13217267744812 9434640312965636 9434640312965636) (L 46488233 7470929203451944 46488233 46488233) (L 111317 64077428 111317 111317) (L 13237654558650424 16792828307492 13237654558650424 13237654558650424)) (N (L 55913093 34142485576 55913093 55913093) (L 33873296052 7895341231806508 33873296052 33873296052) (L 58983 22048425996 58983 58983) (L 201993 32793749546 201993 201993)) (N (L 5263725831013024772 22567473180 5263725831013024772 5263725831013024772) (L 60657287 8739906291539008 60657287 60657287) (L 17073763371176 22050523156 17073763371176 17073763371176) (L 213321 16381591477316 213321 213321))) (N (N (L 69127 26219669532 69127 69127) (L 31856089771 8948671500015646 31856089771 31856089771) (L 54894285 15348108648484 54894285 54894285) (L 15733664309 16248977021032 15733664309 15733664309)) (N (L 54337163 13218341486644 54337163 54337163) (L 7664323093 7894516061208616 7664323093 7664323093) (L 114379 8174062599686152 114379 114379) (L 66451187 7330466323521574 66451187 66451187)) (N (L 8141339 15420836846659 8141339 8141339) (L 66945727 8954170937243692 66945727 66945727) (L 8530729332999330 23927481356 8530729332999330 8530729332999330) (L 218397 16792831453232 218397 218397)) (N (L 60640903 17340426115100 60640903 60640903) (L 54368971 17482160576584 54368971 54368971) (L 61707947 16237689073684 61707947 61707947) (L 218447 8388199738548286 218447 218447))) (N (N (L 70279 30115938332 70279 70279) (L 8316454742348964 8950045889560606 8316454742348964 8316454742348964) (L 8600134121530564 29976719408 8600134121530564 8600134121530564) (L 34022484661 6274522567693348 34022484661 34022484661)) (N (L 54878863 25788712512 54878863 54878863) (L 12943601780884 8880640559717416 12943601780884 12943601780884) (L 32815701 13494286059528 32815701 32815701) (L 17419646130396 12117459623978 17419646130396 17419646130396)) (N (L 10069198377858070 17072526508099 10069198377858070 10069198377858070) (L 13288409751712 8880504731375668 13288409751712 13288409751712) (L 64346853 31980575756 64346853 64346853) (L 210223 31990012976 210223 210223)) (N (L 7661177353 17068231524380 7661177353 7661177353) (L 5984585725245949964 8881057708419148 5984585725245949964 5984585725245949964) (L 31869737645 15964972306468 31869737645 31869737645) (L 218465 31729965136 218465 218465)))) (N (N (N (L 99975 209269 99975 99975) (L 15965644998792 17482429013020 15965644998792 15965644998792) (L 106063 8883532683341908 106063 106063) (L 34154075342 44646442 34154075342 34154075342)) (N (L 72205 13423427475496 72205 72205) (L 10633247847369742 8951420279105566 10633247847369742 10633247847369742) (L 126675 108220 126675 126675) (L 66973427 14315683868708 66973427 66973427)) (N (L 47003283 17480559688768 47003283 47003283) (L 16541227 7472304129867820 16541227 16541227) (L 115297 13490529011724 115297 115297) (L 197891 49370154 197891 197891)) (N (L 18979 13215362726940 18979 18979) (L 15696548432578 15418957795392 15696548432578 15696548432578) (L 31773287 49355790 31773287 31773287) (L 213313 96312 213313 213313))) (N (N (L 18098693 221565 18098693 18098693) (L 14642600491 7892865451577374 14642600491 14642600491) (L 107089 28369295372 107089 107089) (L 25303559741488 27966652496 25303559741488 25303559741488)) (N (L 45423237 26217582636 45423237 45423237) (L 91699 8948672842192936 91699 91699) (L 47691 8172413332232200 47691 47691) (L 33484826840 27960320036 33484826840 33484826840)) (N (L 8138259 15420568410147 8138259 8138259) (L 97855 7895478670761004 97855 97855) (L 124645 6274519346467852 124645 124645) (L 199949 23936918576 199949 199949)) (N (L 30783394469 15415736553500 30783394469 30783394469) (L 14112033289 8740318608402496 14112033289 14112033289) (L 33347193000 22855832596 33347193000 33347193000) (L 221513 16383202090064 221513 221513))) (N (N (L 43848327 26222821404 43848327 43848327) (L 25412589197 7471477617092638 25412589197 25412589197) (L 43603 15349987703844 43603 43603) (L 16271059509 16799269709932 16271059509 16271059509)) (N (L 27824823947 14594748753972 27824823947 27824823947) (L 10844765592773652 14041341792296 10844765592773652 10844765592773652) (L 128723 11425701448712 128723 128723) (L 129661 14315952304166 129661 129661)) (N (L 41760395 17345008171086 41760395 41760395) (L 98881 7472305203609652 98881 98881) (L 27576869 13494287108108 27576869 27576869) (L 215327 25547537456 215327 215327)) (N (L 7661178405 14042952394780 7661178405 7661178405) (L 54367883 17070915889224 54367883 54367883) (L 28628557 16792824113172 28628557 28628557) (L 214357 8177094309748804 214357 214357))) (N (N (L 44372613 33874049052 44372613 44372613) (L 8316454742345868 15414394392606 8316454742345868 8316454742345868) (L 8600133718083732 15971284734000 8600133718083732 8600133718083732) (L 34021427925 8596691142857764 34021427925 34021427925)) (N (L 46482061 14182002491427 46482061 46482061) (L 16792832788628 8741140020903976 16792832788628 16792832788628) (L 32815645 49352712 32815645 32815645) (L 8918858818762940 8174891796815914 8918858818762940 8918858818762940)) (N (L 25677872783 17347405463619 25677872783 25677872783) (L 25953394848 8739904680926260 25953394848 25953394848) (L 64342693 12941310576654 64342693 64342693) (L 202035 46690354 202035 202035)) (N (L 14107828777 27669336092 14107828777 14107828777) (L 27567950477 8952251086848076 27567950477 27567950477) (L 16317982808236 12254388970534 16317982808236 16317982808236) (L 207203 32004693096 207203 207203)))) (N (N (N (L 83603 214393 83603 83603) (L 23083 17483234322460 23083 23083) (L 6020685853485732878 8953903038656608 6020685853485732878 6020685853485732878) (L 29153873 16241460828208 29153873 29153873)) (N (L 10342373893 15415736553507 10342373893 10342373893) (L 25133 8883525435584542 25133 25133) (L 25473621 51422788 25473621 25473621) (L 126695 16789594468388 126695 126695)) (N (L 7121152517 28505319496 7121152517 7121152517) (L 21594306532378 8950047768608812 21594306532378 21594306532378) (L 24202299619408 5992632050796556 24202299619408 24202299619408) (L 205711 8388197054193706 205711 205711)) (N (L 84643 14589757504540 84643 84643) (L 8036632797480068 7262025213843520 8036632797480068 8036632797480068) (L 31773257 21513662484 31773257 31773257) (L 220481 60870712 220481 220481))) (N (N (L 43324037 215423 43324037 43324037) (L 6588484109 6345027946043422 6588484109 6588484109) (L 13040393801 58530830 13040393801 13040393801) (L 64875251 32798490740 64875251 64875251)) (N (L 14041895736452 17068647837740 14041895736452 14041895736452) (L 16654319568018 7893691427481640 16654319568018 16654319568018) (L 38427 15964429144072 38427 38427) (L 128635 31718430756 128635 128635)) (N (L 56961673 17344731347020 56961673 56961673) (L 17071647 8740315924047916 17071647 17071647) (L 124647 22853735436 124647 124647) (L 198933 16241447170096 198933 198933)) (N (L 8034429471640226 12392604915740 8034429471640226 8034429471640226) (L 5912387942937561096 8881880731533376 5912387942937561096 5912387942937561096) (L 62773995 8315626333429780 62773995 62773995) (L 212301 60913768 212301 212301))) (N (N (L 52252295 27431573532 52252295 52252295) (L 31856089765 8949221255833630 31856089765 31856089765) (L 108179 58542116 108179 108179) (L 6705727163172169780 6203878945082404 6705727163172169780 6705727163172169780)) (N (L 42278541 15419382480948 42278541 42278541) (L 32932981427 17339889258536 32932981427 32932981427) (L 128667 6204150064894984 128667 128667) (L 26130210412636 13081977060390 26130210412636 26130210412636)) (N (L 19520230533132 15421642156099 19520230533132 19520230533132) (L 42966744120 8950048842350644 42966744120 42966744120) (L 30722629 49354764 30722629 30722629) (L 198949 8388197859500080 198949 198949)) (N (L 6587436553 17066620905500 6587436553 6587436553) (L 10354461197 17347405463624 10354461197 10354461197) (L 28613165 31177363476 28613165 28613165) (L 210267 31726819396 210267 210267))) (N (N (L 3938827 13426109218846 3938827 3938827) (L 12865039 7473126884546590 12865039 12865039) (L 45591 58549298 45591 45591) (L 8883537143515348 12942926962724 8883537143515348 8883537143515348)) (N (L 54870665 14594341644352 54870665 54870665) (L 49898662 8953895522463784 49898662 49898662) (L 58043085 31711090696 58043085 58043085) (L 13449173917023294 12943196972074 13449173917023294 13449173917023294)) (N (L 15281267228302 17484844941379 15281267228302 15281267228302) (L 101059 8740316997789748 101059 101059) (L 29150791 12942115886094 29150791 29150791) (L 220469 49374258 220469 220469)) (N (L 22726658697 33855410204 22726658697 22726658697) (L 31867642573 7895895551027278 31867642573 31867642573) (L 122479 16240118650918 122479 122479) (lf 207209))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (packedGroup 6 0x8da24d888cfe23a782c5887c2ae06682f5880d35286d954a8738246880945a0c2a2071a686e5880d35227888ae324a21e558893e88088d186dd3523638a163248cde33a956a55789de89b954e881945a887a1b65586207277a20688a88ae3eda22189bccea55788ae337956a2778ce625a82a2363a1ce324912619ea17687b905641a88fa41d8fe23c48fb618e88d215b82360a485de01f838189adffe899c6be898cfde3f88f39879e1e63ea625f3f3a25b41d9071895c24687e62533f39ffd877c686877624f0b1a22a3a761cf873955e3368cea199624b25689f2293624737f907241d8f2a1af62433038e0186bcd2a331895a1a78d763878e262c089be86b623f287a1d188ec54a1b06237417905988cca1a19d82a60b762274188fae23461ff3f49ffd873cc9287da1fe8739562258a21e516831a874a22588bcfb688acfe241a8db9889c28e1758665887d35288789e222b829e870a2232348942554621f2588236886c3260a362171e1a2133eaa20f4178f5d873d35227888ae324893e87388d2091954a337956a3628dba882e03e7ff61cf24fa1ce55b93522788faa4178fd22858a39881c236871c96a87162033ea905e3f4893e28589e228e61ff4d489e222b8c9228a8a1e51695620a7893e87fa1c93ebd0423eb61ff28a945a247a1f6873956e08d828e1b4869264e61e31a1a1e187ec9e287cc8ae87c61f71988cde19661f324f88d28169ffd87bca16360a17637fa1eb416a1e74179079878ca1627888ae324829e877956a337954a09182c63a48e9641790423aa8fae0b788fe23461df2858d82876e176416905e3aa907a875c2de2458dfd873cd22289a1ce55a8cde372865a1a78e1d874c96286561cf4d48c9236b8d8a19886661758ce686e61cb234a1c33eb90423a582c586ecd2225a8d76870956286e945a871c30a0a361c3289832629389962d8a1bf2c08e1986eca1a278a1b724fa1b336e8a3a80fe03e41661af22c8ce22e48a9d86accc23358a9d3adcfe23ad61a719b82dd868cd2a35b619f81082c5866d05e3a4619727e8a4d864c96a0a3618f3f78fe2412618b1afa1873a9a18341d8f2985fcd3a180617b2898d2238761773608db985cc5ea35c807e2b6838185bcea685ad0763a34bfb2878bf9859cd2233a895a35b61630ab82f90d7c0720d7615f044a0992c7cb222c78935856cb96309615734e8e1d843c9362c8a10d854ca8a2a4822e15f614f2a48a7a02b83a1852c08605f61472b38b5d850cad22d7613f2b38bed116c34604484ae116613b2e2811212c845984dcdd62b78bf584ccb1a309612f04889c184acb8a11461170d2a115849caea34061232df84e9847cb0e102a0d1846cb02309611708a85ca828611327c88e5843c0be0e84bc704784552dccb722f14f531bd87d21c848133f28f511fcc7f220489c12decb7a2f1610b1268459841c10205661031bd88c61c7605f03f814940bcad22d84e4f025a05d35ece4e40b4d6b35a892635e60ff2df8be939bd05239b60fb1a78c2583dca8a30960f338b800938cce3200260ef2b98be91cfc6fe203873d83ac6f62af88c61c860e70cf8092173838940ac8061fa89c13bad04e3ba4e4726d882137cce4640a4de3378899637c60e31bf873d837c0be24d60db2c08b61835cb022d750273d3900a4094e3f0888f4e38f8e8209260d302d83a1827c33e827500739390053b4d04e3b460cf0cf809a2bc83853fcca623938ff1215c70202e88562c58761832cb7e30960c73218d0120ac3fa0cfa0c60e08a6629a8829831c00e00483a229e8455830cb8a1154ef338f8ef182fceea4138f0182ec6fe0268af21cd60b71bf809a2bc87393a1c24a391ce463a1482b0e88022115481f20a899220760b31e9882139dcfca39d60af39c8f4b40c8f4982ac33e0268af20e04ec740c8ec5829cb9e0498459828cc8615f609f2bb8c8615f80160e2609b2e584552fec9f22558a492fccbf229a8bf9825d0763a960932b58b59823cae2377608b32185c634260872238b3e7f260835598b46594607f04989c181ec11e2e2845d81dcd1a35694731b1903e4108f312dbcb6e5198b4253c4f674078f652dbcb462cf94712dacb6e2998b6981cca1e22c895624d606f0f083aa667606b28789622936067287889a1e7885d63acb9630a58e763a98e624d60632e68455803e00e0c082ae011605f1bf88da2ba873d2e4cb922e389c1816cfd2815d05e3ea60530ab8129813c2c2812cfae4108e95811c9d60b08a36810ce9280fd05e3f4603b1e387d93e7c7ae21a4e533948f9d80dc3264cb60330988291242c9162428dfd80bc9f227e952980acc8a15f4c332e5845d30bcc3229e8c2d809c96a0a5602328682a636382e2807cdfe806ceb63f89085805c2a218e60130488459803c2aa0c0600b2b48b59801c6161af4bcb2f28bd62a74bcf2f38bda2a760033118c3e7dd5fff283893e2728a39694c10e04589c1666c32e0d7596b66680620159969666da520139999) (packedGroup 6 0x2839352275a20288e632b19b8c8255995622838d1a363955b37f907241d8fce8cc9351554ca0e2748d828ca42178ed956a5549352720896627b86665568216449912e8d8828e516823616ea16a85f956d8eddc824d482a25548a1e0858c82559a196193893a255954a557a39309189e232ba1ad556c2a25548216320956619b869e1a6956e5168d1a875a02241d81963a3955a2288bfa55789e2259a3920a363b341790398ebce9e3f890698eacd8a8e9cca636e63978c38d4d807e01e0b7637b34ea395554d352085956232095662538a0e2758a3a3f38fd241d905e3a4905a0a89552516a1d655b8d3a1a7a3968de48e7320956634e869e8e5956a3628dba328955e22c82a20b182363248a26239a3a32658e1d8e7cb6a71c639b257828d8e5ca268cf61d7363a1d5554c2a20858c82559894e28389d628e8fd2417905a3a48fce41d8fbe3e3912644b8a2a1a6a1e20bfa2fa26c81828e5956a3628dbe36e82c60b28c92328823655788e623b8926182955202da3021ca955622287c226181aa240883a55663970a88c82559894e28389d628e8fd24178e92085869a1b9864e0b1954a08d82460a3895e557639308d82c58e3c8ae32888d18c9cd1a19ea245861c2de44ae1861b14fab2879121085c2162878faa448c9662934e6b86086c138bc6721af42174d495628c9945a0a78c825598a0e553a3323f590423d88fde3f88f3a3f4905e3a48fce41d8ea6275894e448912a8e382c60b2812e01782860a380c62579552557823a19da2320b886c2244827206080fe14c800a0858e2e21b904e1de8e6a1c381518e3cc82559a38b283a3323f4905e3a489d68e0c2368a2632732095664d48a0e8cc8fd24178e923f3907641c89d628aa28a08da3260be82fe85882aa8e06387257a2ad8e0d12644b81a2011a35b03a82858c9cc82559866e1a9956e346a3253eac9c632095664d48faa8d689f227e945a557956a0a78946328a1ae8dfc236259828d8bec99a26282f93eacc8255993525588a0e553a3323f4905e4168e92271a2fa516829e3eaa37b55a82c608d828e257955e8ddcca288a5c5719f86bd3eacc825598a0e8cca2fa516829e3f590423d88fd24178faa25389c644b8a06280955655788ae8dd82360a180c603a95521cc888a1c39c561e18d46232637732095668dcca0e867a3318bec99a26282fa1a9956e0a8a2f98dbe05640e636b03a80de01163671858cae355636328a896686582960a38666096a3058d7c2960a3807a8c1635b28a8c82559899a27189f227e82fa557956a19b86a6328956e8d5cd1a87b61b3283894e274a1b13c5d05e3c5635322b870e232634f34b8d362a7634b25788e58d1cf423cf63434208f9b4078f998cfcd9a387633b33d8a0237963373298d558ccc94e2758a398cbcbb62cf9fe98cacdfe8978a398c9cd8e37f632309888e58c7c9522cf8d598c6ca161a5a241875c6920a9a1d528cc94a2258a318c5cb0e2d8631369480458c3c90e1e0630b2b6837d85ac29e36086920b1a16a875630728a869a8c080aa0bf630328a869a878a1620aa8045320c96a320a1a18bfca0223962fb363a2ed8bdc56e18062033ca8f3a41d8fe23a98fde88082dd8bcc6862858c0e15286c23ca90763a990720b78916381611322ca1118bbc67a285a2ed3aecf423ae62ef3f38fde41d8fe23c490723ce863e380a2eb13e86c18b9dc4e71f85a26f662e327d88a629262df26f8de58b6cbb67fe62d73498d1e2a7618b86282dd8b4d05e4168dbd8b3cf2a3ce90763f88ea63f782de25d8a39860e18241c62cb1659be58b1cd228b0c96a35b62bf28986a20be89be38761fb87e8ea58aec85230a62b736a8da62a762b322e8da632362af22c89fe23962ab22c88e58a9c66e88e62a3227879e206629f2748a0e3ca8fce41586c228f8c5a36f629b2b38be98a5c78a20948df22c88dd8a4cfe23f7613f2dfa13d8a3c9e28a2c2a20b162872b59fbd8a0c9fa379627f3a9907689ecf2a1b062772c0a2732b38b6189bcbfe31c620323f8a39873dcfe1679e71872defe758a1b71619f2d320cc82873a1b586ecad235d61b7553856a1529ea1843ccca3398a9d320e202320830a5164c834d4896a843955e33a8cda3209569843e10e55ba1b60a9a2023248326558893e86b8236091954a3378ce655a8d8a86e61af22ba1c9320e10e55b8dae3488a26449912e1a78e1e2658c8286b8d762b48d0d893cfd2417905a88acd8a36e62038739c81876ca1687661fb41d8fcd875ca1687561e328a869a0be61db28e8fce41da1d73a9907287561b727889ee5578cda55a610f4d48c9225aa1b6552a1da553867a843955e22b89e2091a1e287e945a5588a2a0c3a19655aa17687b906a23e8fe23ed88d1843c67a25a82a23638c9244988b2336956a27ba17687b905634590763c4a01615b8606877945a28aa10d877c9ee87761db4d482a23638a16324a2025578cda55a89ee88a945a1a4a1d9892ca1e892622b27b896a0c2828e)) (q (packedGroup 6 0x86b821687d85567a850733cf8a2686b821641c9ea6187a4a65a25ea786b82a23cf9072289a4a67a962432d0a4497a9c216155968a2d086721b28f2a41d8ea65a2a2427a99491890e2fe88c5ea75a282162d08b6a1a9856a7a950730858a0e275907218786125858556901a1d73f78fe23cea17319c86c141cc9d6283854241c86ca3ce8fe23f78a325945073283a3d28cc4f3f86b82163cf907225a896692850733cfa1ae085a1d641c861289082a2085969245d96121558d8e19e8d2a337a24659e89e21b08f2a3cb90764178f123a4863a8a2856e08da1720a450733cf9072890969141cc21641ca1ad890c322925507319e8d8e28585561ae8f2a41d907289061d786b82168bb861e184a4aa5a6961619e8556891967e27886c23ca8f2e41d905e8758e92525a28a0c3a4c308d828d8bbe1ae0a88f3e8bb644319d95628bfc8fe91262ef0858b6a928a2ee5a6965a1558b4225486ca3ca8f3241d90423a9903e356891688c949e0c39c598bbcb6a363867a8c98c822459562525830e9104f3f86b82168bb896a3cfa3da5a662ef275a1ae28b82168bf861e184a4aa8bba2463cf9686155a4c27ff4f3f2838f3d8bbca0e5878f3f1558d8e19ea2ee1b088fa3cf8dfe3d09089930cfd23f7905e3f88e923cea28a1b0823619da1920c1949d92ccda23678a9d8efc89e20562ff275a1ae28b82168efa4aa92c85561b28f2e3ce905e3f88e923f7a28a7ff82368bf64bf4108f6187de1f635b62ff8bf968592ed05e08d8e928a264b319ea4b192dc65a7c564b3363a2ee23e8c8192bcfe68a28ea33d08ea1928e4a259364ab5a2969a363867a8bb88fa24f8c8259f86128919615929c32286563272858d8e8c964a35a296922d289521878d1a363867a927cd5a40da49b41d8a1641c8dfd925ca1e86564933f78fe23ce8e2d8bbc2a22758a0e363a2ee28e4eef40c8eed923cfce91fd07641ca47b363a48d91ccd2a8e8ccde35b61af8e882a225aa47a348a2c23248cde336960658ba472278a1ae250962191ee3a258fa47a8e8a47e085648f1a3a48b285a24191fe48652089d636383061a3a47e58864872758d8e920c2a21a4a1db876912f23f88fa44b647f285894a2258b4628c8fce3f5907641090723d88dfe2438782031a02591ed632874ca1e0c8a1d191dcd2a35d647308d82468bf962d91bccde35a554b2858d8e3468d5a5529035904cc6220d8ba68a563a38e89636085a41258ca46b28789fa259832229364135208a1a0a889d6253a46658f8a263668b4228e8fde3f8902234e8e1a2ff85469048c71919c94e363869287663a38e8963e918cd9a855645f3f4905e3a482c9916c95e891615728a86a685564573e38f598eecd8e285a3b9914c17201148cf22b88cd8e8e3ee58c963625389d63468d8e285a3a1913c5420856187286a185912ca1a1b18f2a3cc90764108ea640f82de2458d59911e19a3cb64430858556820856a70e643f2d19ecd90ec70e7ee64371d1878190cc95a8bf642f278a1ad90acd762c28935909c24686b64233488d6d907c70e1dd641b09182c5905ca0628096261c3962d904c896588640f16682c5902cef6390c00a3f28e41901ca3a7ff893a59fa24733da245826c346826634b22c8a028d261a72868d16245a1a618064031518c718ffc3f666963fb22b823623463f704b82c18eccd5a302a3b24114fb73f88fb58fccb6a72a4f8f41d8f8d8faca16346a3e9830c34683063ef27e9123287830e44863eb3038c72381a3e7896900d8f8c2368f7c98225c82c58bfc8b28bf63db187a3bd8f5c8ae251824632b89e223463d33f9a3cf8d186c98f2ca0e8cca3c7898a0058efca0e8cc8fde3f88f3a55b63b331c901b40790198c8ca0637762ff336a2fd891c8b2280a321807ca2a0c182f60a5828e066a01d862ca0637a601f093a3693b9cf423b9556f15086c955ac61e559c5421b14ee34078ee1558ca1a862555f22ca321099e3b2416421709983220855557801a3aa516e2363cb53531a4912f285a01d449e36e3554c83285a245099c2163209566449912e5588a0e253945a09986d28ef956e2898d3a8de8e26387956a26589ae35f89d286c8a3a3248ca23f4955e4178e92416935236f82a20b1860a08d8b1a23ba2b61c98bb655563a328e8fce552d07641ca3b9239cd828f042674d4945a3209566558a3be55b869e8de956a274894e2838a3a3f4905e416a3aa5528d8a3a48d3a28982a223982c6246a1b208d8c9232885ee557a0aa8e888ed095c26609580458f0cca686c63bf5588c82559894e28393522758a3a3f3907641c8d1a363a3bb1a38dfd8edcb3e1e0636324c8601553c79e270545b553945a198633f19ca32b3f78fe23cea239556c252011554f32095665588a0e4d489d68cc8fd24178e92416a28a08d945a55aa3aa88a8ca25528c9255788b225785ee82a88e9516d54e34e8a26516a33d553cc8255995625538a0e55b8d1a363867a556545b8ca956e1a9945a0a9866e558954e) (packedGroup 6 0x933c9da1c3a4ce233659720d8c62394ce52408620f1dda20e1f56593346a58f3608dfd962e3de36e600f304a00d961c0c61de658315d823195fcaea1cd657b1e7885995dc7462104d133048841341cd1229b8d0595cc962295656f1e3883995ac9ca328a56728da05a23465633668e21957ce423ef655b3ad9086955cc0e381655334e8e1d953cad61cd654b0e58609951c11205f653394c8d4d950c9f22558a4594fcb3e1e1653b3f08e7d94dc09a2bc838994cc90e1dd652f3668e1994ac78e20d6527170840218165233e38835947cd721c28b2a1dd651b1f5897a36f65170258735944e466054650f1e7885d942cba6208650727d8a45940cc0a20d64eb360a319919ce3639c64273b28e76057641334a8d718ccce3239662cf27c8a4d880c2368ab61f33248db185acbfe219612b01e8082238610b02c893583cc19e011606f1c988dd811c23623a603702488e980cc87a2eda0231f588363e38f79803ca129045353257a4e941dc9e2909505f27ba169414ca0e8b3504f283a20138fc58e38f504328aa00d40fca0e81150330a9a465407c9ca87c500b1a4a0210d7cac60d7500327ba1753fdca0e8cc4fef0d0a1293fac34684a4fe30d1a1093d4cab63d443bf0efa06d3f2c95e80c4f430c3a0350b8ca1a0b84a432838a4115cc33a15c471b1bd87191c7c6f61c747231bd87210d6c32e0d6483b2848839234c8ae23448cb22b88c928fca0e28f4dff2858dfd0baca1a0ba42db28682d90b9ca1a0b94e032858e0137eca1637e4e0b2858e09211ca122114843284884120dca1220d483f284883d0d8c32e0d843570cb83553c8cf423c84eff3d08efd261cfe22614e9f3f88e9d3dacfe23da4e3740c8e35397d0323974e334148e313d1d0523d14ec34148ec13f1d0524004f874078f853b6d01e3b64f7f410903d2b2d05e2b24f734178f713ddd05e3df4ed74178ed53c9d0763dd4f1341d8f113b7d0763b74e4b3c98e493d5cf263d5479b3f28799398cfca3984f0b4028f093a0d00a3a04a634138a613f0d04e83c4acb3fd8ac9298cfea2984fbf3fb8a61261cfc62614f773ef89853dccfc2261479b3dc8799392cf761e6400b392800938ece3a0024e3738d80090e4cd1a36382a64d443330cc839128cca0e28c42df28682dd28dca0e28d64ff1148a8a113a4fb00c857d381ca163814d372898d358b8ca1e8b8647725aa475858ca2a8586197289a19583ac06e83a4bc70d18bc5834c342834615f0d1a15d81ec34681e608b2bba089828c34a828609f171a09d8decb1a63a60630d1a0613e7ca223e7602b0d2a02930cc34630c438b0cf83890e1c33e0e1472f1bf872d1cec6fe1ce4c8f22e8c8d804c346804423322f82310dfc33e0df43830cf83810dec33e0de444f0d1844d294ca1e2944a4f2878a4d292ca1e2924a472878a450e8c3420e848ef22c88ed238c8b223848eb22c88e91ecc7061ec47331bf87311cdc6fe1cd485f288885d295ca1e29547631c08761117c34611744530d18451115c34611548632888861216ca222164867288886521aca2221a4e2b2898e29386ca263864e232898e2115fc34a15f42ff28a82fd0bdca2a0bd42fb28a82f9387ca263874e272898e2585ecd9a85e62b31a7a37934bcd2e8ac613b0d1a139847c34284760a70d1a0a520ac49220a430328a830193dcbf22ed9cb193cc78e1f564ef1e7882186fc6a68be4d3734da1bd92acc9235c5d2b0318d722ca878528eca3a58c4f6316985aa74a4a3b588894a283a4aa8a1895a22c8ea658e89ee28e8fd64108f6293b960633a826235aa2ae23a8b2a589870a0a4888a031878593be4aa8a1895a22c8ea6160866a64c8d2a91d8d6e24d8b0a3388b6193ac28e0a582528da621f28aa21d889ccb688964e73f4905b417905a937c9ee88a4e9327b8a0e3a48a398a1e4aa25aa2853a4cfd24178e92936c9ee8a2628758ba4da0c8a285929ccb6929628758b82163a9a4aa936a2865888b469374f8b3f88f898a1d63a3248a1e5888a4e9348d6a27d8d265898bf22d88bb61c3a285889c8ae27ba225938cfb641a64df287962258b963a4598a4e27d96262fc8bb61c39c9e72b9c8a2b4872d883e20e3df64db58c96222508ea658e89ee0858b4692888963f48fd641790423a4905a3d886620a88d8a0b18dbe36e823609188c62ed8c925818776589874617b962a82a889e7d564d72b68b61889cdba091a225934cc9235b64cf8848775932cbb67e164c706681a201164ab58d8ea608596222d28b6a1989f7d929c9ee90964a32838a39901cca28c2cd8a86c62ff1a395518bbc30e0a362473468d8227b8ca6355903a86bd05e4168db941cd03a3534fdf098a3993cfc87e90d4ea73cfa1ae0859072249893a25a89662da8fde5a2861e2d085561b28f2a3cc90764108ea640f8d5a245a23271683065244fdf3668a260858a0e275855628e8fde3f88f3a40886c21b2866e1878e2a594a0822ffa1f72258c717a9c33e8c250733cf9072348856a))) (q (q (packedGroup 6 0x223a2159dfe36e234677b7e3a7777bf8596758674b9d28a359dccae613583899dbc1aa0bd676b1c388cd9d9e4e285d5f972f0870e7e567638638a359d7c012115675b15684ed9d5c76e72367530a889ee0b26697275a6959cbc9d69cb8ff59d3c2a20b2674b9268fcd9d1ce9e3c7605b816a3d587fe19a87f6743278a4ae7ff45af2348fba3bf85ad9cfe65a210673b3469ffe9cdcfce896a3b99ccc9e27ffa72f3f4a19a9a5672b258a1a1968c94296867279239ffd2dccb7231c672391e949d9c7cd8288960ef2e2a0ed9c6c38e10c67171c189c195dcf8e95d67132728a359c3cd1a402670b32da2299c1cd2a908869e35d8e1e3898ce69c0cb028ad66ff3878e269088d7636a8da62c08ad22a766fb0a9868a0b866f70a98692363a1d99bcc08a0e266ef3468d553efcfbe20487199bae25a93a66e72ed93899b8c3d67a066df3d58ecd7acdeb22319b819b0cc1e3068a9d9afe2aa2378dde097a2cf2b887358a1c246933466b3868e1e2ff866e9b08841062c18a259a6be8b3866958ec2ae06b82f558bcb3e254878e1d18c0a20da61a3e556272ed8bf271d56230a782dd581c76224d466b9af818a259962e293a49627d963a589a2869b7960619a8cb67e38e4e7d8870e58866df8a1818a9af896629389f6589a49658e962e0968bf258887322eda6db1c39fbd8a1e6be8a166d74158db19b4e36e35366cf3628f259b2cf9641fa5f9986e4be98666c72458d4d9b0cfa23ae82e19afc32206266bb23187859adca7e34066b32ba872d9aac63a3c8cf2241b5637418a4dd58cc7a620954839a59383810a4a1457e2929284a3b257a6a5062d6320629382275895e4579636253a4a23f58f7e92f8a3a324948258888962cf8d4e243a61b9868781520e6aa4e09632275915e58d894e9288fd28668236520661b0318295520c3069a5948128ec18a2578a3a28088de1c2a6aa4e09632275915e58d894e9288fd692f8fd2866823658888962cf8786031a69652083060a5515f062a6aa4e08a3a3a9825e280895e33688de457a61a90451678879351457c18a2578a3a2808cda237915e459872635b8d1e3498bca962e4b23774a3b062963258e89d29aa8236098825e4e0960619a8a3a9ac96365888a323f4a19a88da6b6324a5899addf2e35a9f8e2d585a20e29d619acc9d22538ca69288fd29abe19a88da5899aac18a257938228ea6a703d82919a8c9fe8ab88e2324870a94c669f25e87e19a6cf7e92fa5319a5c29e0b1669341aa68f8a48a3d9a2c78e3c9668702387319a0c9ba208667f1d1a52999ec9ca24f888a1c3a59999dc1a601165a796988d199cc73a2b888218a1d382934a285717cd467174b772dd8f2599bcd2235d666b06f885d2ebc1863f0418b58c962e272962206282364e0a4ae28c418b58c962e5888bae58d89ca28c8fd692f8f7e2cf818a225893e0a180c61e187822438d4e2319b45942e1fa28d64d303d8285905cd9a8e5cd22386563f03da66158ae396458c236456c0c60a1503f08da4d92ebd632588818a58b89ca28c8fd2815893e25a8d2a864823693488d11d2c0f60a5418b58c962258b93828a183a61d282362eb963699a893e22589ca28d8fd281588ce905870e589870a0c194820a7818a40f962a04ba2a12ebd62e588963224f88962728a363f4a0561d282362348c9209e93822eb83065204baf908a48658f474b4e0a28603da66e4e0a28658c962258b83a6225893e2728a363f5a4be3f4a0563dd9162456a66258d874a589a50a1e4c9220a4474b2cf870e1e188ce2328776014823a32a8c961d3874a0328e563f08a6204d87922eb87e1942cb3e0c19482225893e2728a363f6901a1ed8a06062962a227879e216885e2ff81be9428c61062cb3e0a7889624f89ca28d8fd692f8fce3e3916245687461dd87823448716028818a0328e563968fc239b823a054903d99bd3828a180f699b4e4b392800999be66299ad63258e962e9019635999cb562a7626f89b88698e5e4be3dfa395998c96a0a44d131d18d11997caf2838665b3e68fd9995c87694a66532df8bed993c9568b3664b1c28c92237664727da069990c6a60be663f2c08c29885c70e276a216233663b023873598de4e236c663392f878198bcd3a1a9860198ac9b6209662704b8825988cd3a1a98e29987cf863a6661b2d58735985cd82981cd1a98166133e68eb1983e4b227063fb324a3f9982c91635566073028df9980c9fa29151278f58cae44965ff34c857a32365fb20da5f725e8df997cc98237f505b416907997bcd8297acd1a37e65e72b4a00a978ca7e33f65df3e38841976c11e82665d72318d4d974cd8e973cd1a37f65cb3058e0596ec70e96e55533469551971c0821cc63973288b3e8e5410b042817d970c96229165bf2488a4596ec9ca3289ffe96de05a23265b3275a4a20a78fce82582d996be25e92865ab233a5a78158fd292865a31c388ce1f58f863ec65672728cae959659f210a342380659b233a0563f48a35) (packedGroup 6 0xb84ebb3ae908a97269e71ce8815638d8e2a7998cd1cfc08e2b8873da7dc00e00481b5a7cd78a305975da77c44e1148012a7769ef14e8215a69c6ae2898a2a1aaa9a5a7ac3461158a8e01169e711998a9a78c01a05f68bb022a8b9a77ca6a0e069db044844da75cadaa74c08a0e069cf637848664269cb0088455a71d14a450a369628cada628658339b8151628c41a614c07e0e0584b6129852628590717c85e1631ceca39880c9614d8520f99905630ce623b258b329e8bed625ca2628aa98d616c24e960584b61283f60f798b1612d85a0f89849613d8f262598c263783ae0f7984d625d8f20e9989e62883ba0fa9896a6f9849630c3a60ea83d20f598c6a6f9851613c3a663c98c2a6f984da70c0ae0e869bf02ba9bb2c383a1578ca222898c1257869b71a39479a6ccec6a5b69af2529729a6ac9d29bd69a719c9939578cc0e57869a39f08149a67e4864d6699b7ff8fce82581960b861db19d8d8e274a1d9a65c6aa180648327b8d8a920699302880c9a63c6721a2868e537698b101a98702ba9832c683a10ccc0a60cc587f635851e61f697f2898a2a1aa697b2888a2630b69772f48a9d30dca222898b9630d42c30a789d60b068f733aa8f59c4c93e9c44c372c68c35a5ccb1a834696f018835563cd8f264198de0f698a1759c96a35d59f31679d5d63cd9f263c83e262759f30f483ee62c599766583e20f799f1665dd660fd999582bc0661c6a0ae053696b0159999a59c0be02d885da58cb8a1278bc58aecb7e2c6a2b9a57c06266668db2c686fe0d1a09a92c80120488126a3689c1a56cf56399695729582021bb6953259a94f0c8a2e1a52cc1638069471d1887e20e6943304888620f621b259a219331cad22c08b968028cc62a7693f167858a73d5ee77b9859e1629d1d7b9dd361649ee55e4c89222188965e4693b2df8be5a4ddb466f9859e71969332568a0233688dda4bc70e2239fb106bc1ae814660f281a60da4acad60208739a3dc96a098a2aea3d88e9a49cace2b78d65a48c94a21f8a35046c2260468045a47c50a1489d9da0ec94aa0e691b2528a41a45c8f62448a3687e82dda44c69a0c482fda42c886302a90a37e88fa2438a36a43e65a20d690b42090863e6a29220da90723d8a35a40c95e03a825e0a26267275a26692868ff25288969d268fb6a29cfe1229e959fbe7ee11468f734a8d720a4a8f3020a54da3bcb8a2b984aa2fb68eb2d08b3e56e68e7129808a05f68e32cf90b5674c45e136599f6749d3273383c666759d367483ae0f799b1674d9d20ec9db1a37d01a3f668db2808a0683868d72b88aea37859ab2d0935d662d98a0f683c20fc9985662d98a0f983b666a5eeba359ea1662deea66268d7758847e6af68d37879d521199e91a33dd526ad847e7a4597f65f9bfa0ec9bdd820c2162d0a081a2ae8aa75868cb75384726ac689ba32a89a69d8476693689b11ea899a32daba755847278868c76ac9e1a11e9f69a30c03a007817da2fd2e22cf9249a2ecae60e068b7a2d88962249235a2dd24a22092a1a2cc30a0be68af2268a45a2adabe11c9e2da29c32692568a32bb837da27dd4e6ac847e7a3689b1229ce5a25c08a0de689379b9e82163858a1619ee26e0a7a2744608f2808cee82388dd867c2a241d5d7b0cf834673c5d0f867a4a173bdcee75e846e743688f7449a5e1219d7da22c62e70b68871619be5a20de0e1619cf1a1fe0a62e5a0122705de714f9de59d8e762356687b2e584517bac3ce72f5d2315986e9745c4120de5b876e19d1679a84667475d1711b847673d5cdf00c82696e1de0277684827375b4f6e19d1674885a66d35d17168859e6e45b877ba9b8616a9d157c2deee7c48d467c26877251a391a1cc1aa30a686f2b9837da1ac08609a686727a81460b342d39f099990afc2be25d82d1a18c94e928685f10f9e2da16c83e25b8a35a15c9ce28d68531a8a4c5a13c9ce2248a35a12c09223b6847024809a23868432a08a8e30a683f29a8c29a0ec9d228d65fb302874697e683725e8835a0ccd9a270682f1eb8045a0aca7a2d66827021808e23864c7a04a4c60bf40ef03b80e20116773022a771a08cd8e9d2681f0478c31a06c75a069885da05ca8a34268130aa82f9a03ccb640765a7272a5a59b7e6de1c6680b0aa8231a01ca06a00cbe237a4fff0338e623ff67ff0aa89c19fec8769fdc78e20f67f3137a7ef13b811211751272519125940c88e1e3874694067df27da7dd9fac8a229467e73049809293e7e629389268af67e726686a20be67e33df8d599f7c8a629467db2ed8d8a36f67d72a28bed9f4cca68c267cf26190699f2c9de328a22f88b88d19f1c44e9ea67c33b18e719efcfae418a2299eecbc236f67b73298ca25be67ab9eaa7ba9ed9de19eec46611f9a759edc4726a267ab73fa7aa73967b3119848278867af11d9e959eac46a69367a729f8d099e8c0929e7caee0e2679b2cfa3e99e5c9729286793381a78f8978a359e2cb0a2c189359e1c9ca2346783)) (q (packedGroup 6 0xafc6c2739b8e59992cf96afe4d5f3dfa4be357a64a1dd63a78e99039b08cd3a38666d71e3a6d5b07c70a324aa6db06c8a22fe6c172b38b59ae5c366157ab95b04c78e94867bb279a7b9b03cca236e40e30388045b02c6969646b2b36289e6aca6c071578211b00ccee8aa6bff2cf888e31c6bfb21e8196abd40e30e580e2069c1a61d680c1afdc87a06582ea984aaf5afccdea3798cce2f36bef1e38f8e3c9abeb240a529af9c6761a49781af8c6765da6bdf08788520826bdb11784e1af5c08aad166b7299a6b59aae6aa88a6bd326a8869adeca66ade6bcf29c8a822d66bcb3289705a94ca821c08a8e1c1aa51af1e9c20a569d3104a9d1af0c60a17f8d3215f6bbf15686edaeecb4272a665f026a65d90ecb3e90e6bb72d2a49f3468d8e1a4a49daecc0920e1433b2ef8c750cdc3360ce8645aebc092ad46a0f10f8bbea836bab0d985edae9c22a15f6ba329d8a922fb6b9f049845d9f5ca6e9f56b9b82989c1578d5e26556b97038839610847e70cf834613647df1f7896e1f96b931ea89c1ae3c4361088b0e8026b8b2d095b5ae1c3669d66b83251a38d98dcd8a98d4b872b88b862f96b7f2b98385adeca7a2f96b772e2845dadcc9261806b3b2498606ab3ab39adbcf1218e6a73360aa71adac69e9546b5f29a8a8a33f69d32bb84baa746b43ad7ab416e3c5866e345f717d8935ad9cd3a38966d7362a6ce9b56a73a9ca591ad8c91e2706b5f29b8a8a2f966cf286a6cdad6c94625497a9ad5c876a156b532b9838999dc19e99d6b4f2e984e5ad2cbc236d6b472bb8385ad0cade33f6b3f3668de9acec3960116b3725389ce32ba5b5ac6eb1a4156b2b9ee843eaca6b331a3a7499eecd8a9ee6b2f2498609acacf2218f6b271a4a5d1ac8cd829d246433c4843e19065b7222870e96d8a35ac7caee3406b1b896a591ac5cb4a1e1681729aa815ac4c33e1776b0f10f863dac2ccaa325a55da08c692a086b070318236885428b84a8289099c2663546b03152867230486ba31c901a3cd6aff2cfa6198e9e2368e96afb304aaf63948c6dabdcc129fd6af3279a7daa7bd45a1b060771a1a18623fa075910c2a69105fdb155a9ed6eedfda6ee88c67ec669f36f89729a7618734686861b1a1863ca89829266aef329aaeb2ed8db5ab9c2a619da82dab8eae23298ca25ab6ae35ae8cae5dc6adf0d98421ab6c45629a8389ab5c70222d89357b5c9ce28c5e53058816e0115df725782520a25cef73b9df612084667945df77b5847677d6ad3249828d0dfe86e0df8aee3776acf0d283421816acb24b88ba15f8605472d1ca0a56ac72488289838cad6838652322b89da3dc63b343290ce01159ab2cf99a9035cc0a0358c7223da52240340db9fd8e5231c40d7346a3b1000c0d600080d9354cd5223e8d5d885c88e2cfa215ab0d036aafe25aaa966cf0a9a6cd98dc94698d4f831e38bb62cf8f819a6cbb62cf888e1e387469654f8325489e6328870e9a68f821f56abb2288a4a248885e26e82f5aadc9da9da6ab3279a7d99e0c9429e065bb252a5b9959c94e9596217250a215933c9429336a172e2aa1567cc5a667c67af119a7ad1e6c6fa1e661df0a7a1ddaa0ca26aa06a7f193aa7d18dcaea18d68af27da8ad06bc7ae06b68e7044a8e5745c07e7456aaf047844d0d7c962908432f0cb835d3fbc49e3fb6aab1278fe93d4c0663d4659b24f89ca96666ff255a6fda29c966a294a4f0c68a4d9e8c5da9e865c327ea5c1aa9cd8e19ea5cdaa8c946aa36733091a731a93c63a3c78f163ad907aa93682f89f82e1219c866218875aa0b6a9f28c88963f6901a31d6a9b0c9a64daa5c87e1d18835aa4e0962868d8a88c82a62418f25808c78e80860331e389e680c6a8f92989828896a8b0c18296887a369aa1c78ea516a8322d870225a8d2224d690b363a909a9fccde37851cb249860546bea7e46b8ca24726a7f32b8ca64b36a7b03d8b6188bccb688b6a7793888d19f2c93e9f26a7341ea23636c6a6f25589f22376a5b1c18a8e1c08a82228aa59a9acca27fc6a67158864a1bb6a633489d65a97c6fe2a58a7225788e223782623406637328a6357f2dfca7ad8c427f36a5b3098859a95db4e6e885866d66a533098869672c4120e059b326f8de9662c89614fa3e90efd98a67283be73383d666c68cba329e19a93c2a6a92c692a91cdfea90c9160b76a3f194aa3b15886eda8dc586a8cea2e78284827776a2f119847679f6a2b28988b61c0aa2734e8935a88ea2221d888a48e6a23498887e48d5a736a19aa611b9a71672d98a6729d060ec9da1917c9ca917a71191cc96a91c6a1f105a9d5a86c96a22d870234a8935a85c49e2fb6a131a7a17d7bdccde8b15d5b7bd9f261619d59a83c53e77c6a0b47a870e4806a074a4925e1c392d13f8c1123f86a0306787ae21769ffa4e8be62e08e1998dc9de98d88d19bfc9f22384637236873918cc6362608631999cb529994dc32588d229bf4db736d897237069fb259a19595ac94e95a65cb28fa1fa) (packedGroup 6 0x295896621b88a2884973d1f8e636b47a6362549636259874ab0d8d4a566ab8a1f8aae25abaaeeb1147e32238bb647f920225989e60a5828e03180ea037824e362804636f906a1f88f6a5d587822288742a80663758dad5e2598bb698d828db57ec363529729abbd03a88daaed891c61a8916d5b1d188721de6c8f1aa8609b0de64e58d65bb1e3ac3558dec8e352a5ba5da9746352972e2518ca2b4f89ee1c388ca3eb96359efc2360a165bbb238d4a96ea4065d065bb352a7be96e6c8f3f7ac8db55c2369a56d53220ad4f1d1ac9b065ac99992cd5e9926d4b2b88be9b51c36615784edb50c9ee2f0a69e8eb8dbdb4fcd4a4f6650f227a50da22e88a71267bf253acc66238fd2866829e2868d8a9efa75196ed3d696e93c9b4ec55e0626d373508b6a2cf9ca9b4cca7a2fa57a322588865e84f230a98d8a3c86d2f41f8f7e3536cf3186acf1b4ae592879acf53c8c68a10f8bba18f8f2236f4a932a48be9b49cba669c847a1219ddd02ec0ba24d6d2341aa29228c6d1f328a531b46c6c291182c9b45c0560d86cff50e93fe1c3941599ce79697355db99c8819352dc6618786760a995da352ac922598fde0a3829608d854a03d95ea4ddacb727882c691186c1b10c0f20968285af8c8a62fe669f27a81460b255db35295dab2482a619d9c6618795f23f7982651189e293482360b1a53b866acfd576c6ae0b595da90bc6761aa9c85576d5da3fd8fe68d1867688e6267390863e18c9c633bd9c5336485716cfc89ea8055dbb248d3aab38fde2538d4a719861e0a986765768236096824e43b943a4dd89ca7ff8fce3f493fe825a0569da82e25058182065942a03880f6227816608355db3529c66187a4d24dd545b19da265352cd4a37d868672186ae0b586a94adc2a6a934d4bb2d8d4ab248fde4ad982a7198946328861e57d944a0a7a42e4afc23693452b7b24acb6352945a57692b6187a69eb4552b727b829e3f785821ab9b3e7139c5219b95621af826e09c8f2a3cb8f32825a19a3df82e20b2a60a03f805e328824a4af92b694e5c533f7a17e71485be718abe1516ec923f7acb6352ac4208d94322778ca25166c43b2d8d4ab10861e934936db45cfde93495e5b10ec923f7acb635294322778ca2b106d13ac396793a1c2223a16d0f16fa995718cca271847271c988edb2ce236b2c8f71b42c78aaa56ccb88a906e8d1a239b2dc94eb28eca2b316c9f19dacddae0c79e22788219efcfce3f4a236b2d4d4b2598d4a32889de88a906a3eda4c2ae0545b9efab81352cd4ab248fde259a9521d2940a4da89e61879459576c23656decca8668f2e3a38f12825829eb274d4b0a789663528946328a4c290b4e978d186c1352c966b248fde0a5828e08dacca3a58ea292f906e295a4de21b80c62598d421d288a20808b6aae29c3a716855635295b690d95d9b41c61e7154e873a18ef5b30c9de8dd6c9b304acc1b07cbba36d4db31f5ac1e36c67db152aaf19a7cca20a78676362a4de415906e8258f128d1ac9989fe27e0b74f873a68ea23e1906e9a7667f21ca67d516dc56516a7d9b40c67e065854aa0b6cff3cba239b3ec94eb316ccb0a7acc9b3dc9deae06bcb341abca72e6cf32d28d51884c9de1d189520a3829608d80c6ae0a2121e06cef2208c7151cd4723546ceb277a229b39cb422cf95adb36c9d2b36acc5b38c2369cb6cdf413a239b36cfce413a0963c4ac99b35ec960b86cd3362a9ee36e6263898acc5b33d5762578749b32c9ee0b16cc7274a4a1a43c97a1d1887ea436cc331c8e52210660b23fa609b2fc84e24d6ca33f38fe68258f128d1aca1b2ecfce3f4a19a88d82cab2dc9e63c9acb31f08dbd9f8c9169f86127238a1268aa6caf3cb867e1b06cab19f82e1946c9e69466ca719fa3c9357cb3e2548f7e357890e8c76ca30a9ac9f19d8d8ab26c2e21b0ac9713d863db24c6aeb23c65e7206c8b19f82dd94cc88e94c655f04da55d41dc94632b829e41d6c8719da00595bc87695b558718786165616c83254ac7f2cfa49db11c61ab116c7b1e385560356b8b2cfab89b1dd6be18695a9b1cd6a2186958db1bcb422cf958db17c70eb174d571a18d5598dc23698d6533276870e2cfa531b17c94627688c9861c9120b74d57346a18623f8d559edec5e9ed970db1ad82a9169711b19e12a0a464431558b42187a4417ebdfaeb18cae21cb6533254a531b17c5829ed8cae6096c5b25489da1c388ca3518775b0fc6160a98676b0f88fe5586c3f19d82a6185a006558ac3e3cc649f34682a61a48d8e927a5ce41e907e3c58f7e353858e18e6c570658669b14c6168c96c4f223a41d44ad12a0b86c4b2ef9fbd94cc8ca3eca0563d9903a94c6c472d08d51355d4723556c4319da22a51686bd1eccb9e1ec6c3f3dfa609abcc676abc6c3b10e863db0dc7468836c33245a2311f8c7461e3888e415906a4198f8e3e28f6a406883a1f8a43631d818204b80c614c8209b0bca6630a6113255a111af2cca6af26c2b08da6fdafce4b2)))) (q (q (q (packedGroup 6 0x356b37257a45a5ac96a6a7e8bfa5af96a221b88a258b96a9456ed8628bad728e78b72456ab365d093ce816e05a7ff6b372dc8a2e8e7ad72b61915a253871622289ceacd8a363f48fd68668f7e4f5829eb539776346ad8b2cfad6db53c29e25389ce2228a363f6901a3f58f7e3f4a19a3f3a0963668d3a2cfad6e24582de0b6866eb538e29356cb4a1868d59456c94e5a996ae22289ce99e870e28d82363f5a4d292f915a55c6d8728bad72257874ab4d6d8392193c9b5ccb725cba39e2dcad7203dac727196d73b5c8b72253828608dad819dfc94e2728cae9dfac45b60d3ce520c9d65206d73b5ca39e0a18236273894e2248a363f4a19a9a588920a182362dcad8295993a5b60cb724f56d7b1869c65b5cc95e0a5639f8e78b72b5c97461c5a45a5da870eb4dac421cc9c8db5ce39eb5c80f6b4d6d738e787169168b72b5ead720a16d7f2498295456cb4a4568785b5ec9d6254a4a23f4a19ab558285b5cc2364f3a67a4f5639f2dc972e5c88716b5ca45a5ca9ffe3f4a19a350ad7a5638b428e76d7bb55a4d18e7c8925ca9ffe3f6901a563833a06286568e76d7730293d1b5ccb724f26d4f2ffad4db5bcd5a35385a60b16d4f1418c71b44cbe205d8656b516c870659759aeec656aea48ef82e88eda80c53eb53676b1e7a8198a3c896224972170ccf1618f55772279c910cec54e0ce4b739da8b7255d8b3e70cac862548716a7e829e1d2a4d225782369cb867e15295621b086163cb96fa866a28d9dadc32b218b720a7874a9348926259895e08da72e9daabb9320cc828b286bd9dac6860b586aa180856e363aa4d472d1ca108a42f08a809209a5c3370ca42d8bcc67e89f5c331c58b72b21a4d208da72ea7ea4d208da45a0a7868a70c853215786c23ca8f2e3c4a19a8f782c6278ad1170cc54a7105b3f0a7a2f1431c0c61e04baf34dac168028ddd2dcec8655d87162dc90c62eb86166cf944a34686868c79036896a5552ebec866cf95761c5ac862dc90c60b593ba9169432719ac42934824e1d289222eb823651290d64378b3e254aaa641e9082815901aaad940e3f194223028c7214c9c316cfc9661d250c7a7e8b3e43193ba185874a257943219f854a32b9471431e9fa916a4d2b10824e50c82362cf90d643789521d289222eb854ab5394220388fc6067940e3e789da9da8bfe3ec901aaff4fc76cf80e12ebd0d6437886e2209422a8080e12dcc71655dac862549c6a3f6901a3f9a3463f5a4be3df8fce82588962cfa4d208d83a636b874a25782a619da232b5982e2244891609c826e1e08776353805a1bd8abe0328e563968fc62eba67a272854a2dcaa9d2ebd0c62eb6d6b0258635b59c5521b06d631229c3db57cf3a8a4a919b22c896b226d3f41386c171ac8962905c33b4f9c321aa9c69b4fc74a249a4d216ea99599cd03699c9049b33caf21ce6abfaaf8fcdb22cfcea46642f0b5a42db21ed3655d61f72cfa1f595fc8e295fa2a9b1ec88ab166c371d1a91a3f38f8e995556355886bd9f8cb4a72a515f4578f39558d5629f88f31861ca0605d8be2ae055b3825ac8956bcbca37b557755d89661d295761c589fa2598a4a228886ea7ea952b0d829e56b861ea54a9fa27e8966292886e228ac360a795ae27e8966b1e8a4956bd5c256c95ae34686863028e0642090863e68eb6861a529b1ec9660a582021509e81b0dd4024d799aa4fa93ee187ac79aeed71241d9829a66c94e3ca8f3a99ce25a8a4a671183c34a0d0860d8b2cf2e866a3dd89bd04e1af61fb87e8ff581dc5562d0a0755b0cf3a25d915d55de26e8b2861618796c655da4d2b3382365b089ca7ff8fd2866a28a4ea62cb89b82a619da2ca4fd96c641da00655897aa3cc88fe245895e3df874aa3a8d598b2c6760a9894e51693aab0fac863248cae3ca904e4fc8f12271897225788de18e874a833a2c989bc7169169c66187a26e19d93f65ea95ba278a4d294ec23694ea28989bc6760a98716916a26e275acdd89bc94e18790b642c93f24d7a99a2729ffe934ac421d2854a3f48fda08d824e248a05640688d20388d46a8087ae067886e89b699b4fca99a4fb6b07a378c71844cc9284465271558b4251c5c331ac9c313a5ce963f94f079b08e291f8e09688c47171f88d4ab0d97721c5a952259974e5cd8296ac1828d1c5cd4a1f8ac365dc89465df89ca4f89ffe3f4a0568f596ba5cdad362cf9c6672a83a6934874a18882362498f0623488ce9498ec232a87160d89be595ac20a08d812e0b0638f2658e1d58acc2e72d47e31f8a952352a56ab578ca258a972e25189de937906a3eda38e08da4d2b4d656bb5789462778d4a7ff8fd2815a38e08da4d2aee562b1f8a952b5789462778d4ab4f93ca2258a3295a962a3f561af36289de86b6d5f1f88d4aa54ac365da93d6253acc63f4a19a5caad3640fa4d1b0dc95e352874aaeeed36abbcd422daabba56366371d187761c2a00d884c6960b856373f4a19a9a547e33529636b0d87e25d097222cf8966) (packedGroup 6 0x2749c91338cce2256a06dabdc87aabd6abb0c5aab99e1c93e9e16ab7253ab592e1c7ea2e169c7250aab52e7cb9eae7661b254a6199a8c9529a8562f21e962d9afca029af68db03da9c530dcc36a364cc70d18cc5a24c582a2469570caa9558a1c9428a16c9bb528819893c9d2893acc5b1cc95ab1c6c8f171ac773218d0db1cccda8686a4b0a9a25a8258d8ea926bb72c6a159adfe92a020873a2ba8d71926e49a3ca6a433f3a797825a25a3808e06260aa41414c6863ca8f3a414a25a8a4a7962426b372d1aa9dac4c4e6adf84d9693c4866936aff3498d75abbccb6b076a032b680920e247279e787260e2685b1c186fe20967173608dbd9b4cc9285d66cb3068c1e86a66731d5885d565c19656546232258621992c9d2272982d98dc95a8ab65fb1a5a949966c94e99c5f3b7ce876e7cf653f1c3a53d933c9d28ea56e722196e5900c7a604a63f72f5a6c18fac8b69c553834e090858f4cb3e318639f73c9d7e11e9a5d8dbca722a58d098cdc9d285d60f30d2ab11803c89e7c1c79e2185df736289d2b319d7380f8dbd3d3c6168f44e833a08f4d724cd8a70ecbba36f56372ee9f85553c6168cd53838a48a41405ca225534fb31ca88e13c2cf463fe4b7310f853e77e471732bac5d18dcd3a1a78e250baceb28258f9a3f3a859086ccae8f5a36e35440d740580d5064c34e75d40d74e08b72035a9520868f0a5ac82ea5da8cae0648b3e2548716281a4d208d93da0a789e28f58eae3e98fb23eea0562438f8e4068ea240e8d528fd9636025873a09a86362b58af208a9d721619f0558dd6368a8975958dc88280353832dc80d6a54821a3c296b20ba976a32b959e4e0ac450bac95e1d28d4208682860978b723c280d6a54959e0648b6a481920a77d8b3e5ac96360ba975a227879e083a81a83c42eb2dc80d6a548f0a0648b3e567874622082e958dc176062837a0d3854e15a9d054e0d03a815a3d64f64fc7275963628d4f0b3c2821a06489521c580d62818b72350874a9348922257823670e8fc604b8b3e2259382227879e95e9c922088b02b0553832258b3e27589529288fda4068fd692f8fce3e38fc604b8a064e0a05a96696aa1c287468035c3b4e993d6225a565086c21a405c0f63c2ed36064421b1c58192035a9522dc8f0a2cf821a21b889e5d69c3ab44901570ec1921d180d6a548b722cf959e0bac546b26421ba548286096a45a281821a08795da14c879eb549759086e9524828286096824eb5faace0a58922247891a0b58176059818a0119c3a0ba80c2086839615a5c3b28182d636682b2270879e5d69c33220aa013c2cf0a0a1823606489525205aeb2cfaa9d4e0c95228197562cfa635456dc3241e4fc727593820b04f0b0a1825a0938236b5f82962488716035a45a0648952281a9522dc8d424f693d62728b3e2258a323f38fd23f68f8e815901a233870a3f18f0a22793d21d1a00e22793d2a5493da2258176405ea020624fc742baaceb448fc6062aa024f44f0b4f688962da9fd13abe6d223442ebb5f80b6b2341932dc82ea5ca80d6a54972e0648ead188c8865c941932dc82ea5ca80d6a54972e1c58a0635093ca188823608e824293482865638b6a03a8b42064828e2488f09064d1de47587b622781d208081ea5c99aea70e9a3203f8192153a5113c2dc9222197261e795da06e885d188d72e7ff8fd2815a19a16089ca25387b623388d20b08abe019871a3d38f0aabb9c660e986213abd6a281693c90bac95e1d28b72abb40d72dc871645682ea25480d65d189fa259a9fa292975221b88a2346973e1d18c0aabfa6c9035c2ea0358b721c58eae27e8966a7e8a4a1d2886e22890162cf962e5d582960a380c608da781405d77656a97660a38b4a1d182369334eaf0ba80d64568b728e796b25da833b32ba5310bac0d62dc8716286ad7227e8966a7e8a4a5ce97225ca88a25c993ca0a789da1d2958e2d0874a5638c0a21b82ea403a4010bacd8eafb40d71c58b72456ab362578a021d280d60ba9746564a9fa2fe861a5d4886e2288d1a357973e3e5907e97e42eb1c5895e035874a2dc915aacd82ea0ce8bfa21b88a23ab90363e390162cf962e5658696763c5468fa5017afe97653abc7162dc915aacd895e1d280d60ba833a2fe88a221b89523ab8d1a356962e5654eaf25780d61c58a020ba8b72456ab361d2833a2fe886e228a45ab1da64a5d9433b25483392e8c75624d433b5679782186abb50bac716280895e0358952a40874a2dc915aacda45a22c8d422898d9aa7e8d3aa8a920656793da24d8b3e186829e1d08b6a2238d5e3e59016afe833a5d6818a1d687560ba90463d987821dd80c61c29df623780463338cee1eb8bce2a7a6c21128ba10bac88e567861a2578d5e405833a0628eae481895222cacf23568c9224588de8aaa0ce1cd82522b8804679487ae27081221388532aff868a0e882ea148851e76340d7257874a1c58b72916ad72a7e8bfa5ce972221b88a25c9878e563ac722d08546)) (q (packedGroup 6 0x18c6f4b19b86b9bd1c8feb316f432b58d65b65c85230b69b71a2a9b5176caee176638f348a38e81a5fc30d2834217f5e3f2aaad95774de1e77085126c75dcf78f85127735a036809fee1db9fc16ccddd21489b3165ac05a65a6f3f2b38be5bcedf8a78baf371459dc982fc58e82f6f332778ca28d56c7734a896a91d8d6e2b4ac75bcbc546304852dbcac24e8646f279ea84da0626f23aa09231bc7e67a08da191bc6c672b596a7725089dea9dac1dbc4ef1abc448bb22e857d88bc23688b47d71f58c3a1dd6f17bc694b5bc4ef1652e51af46baf11bc6ef1a54f8cb65496f1b3298cae54a4f078ad8f05bc5cca252b6a27289aa25736c47a7366d33299ad31ab8eae25e1976e32d96b502cc0b21d86d172b0ad15bc4d2c64718cb64c16f0f25983221d26f0ba6686c1bc1cb9aa1e8e19bc0e78a1ce895a2da67b32b887f622aa64e1cb60039eca0027d98c3a7da67b37db9f7a3149f819ebc1ee07082f5755dd569eca7ae7785d5773f9d5611b9ce5bbfc95a2808b05bbec1aaa446ef7328a4de938acf5bbcdf2e75883ae7726eef0ab82f57cacd1ab4bab256e6df8e3519f7d3d8db9a3d89f29bbac4167a96ee71a78d3a85fa02a3876ee37598ad28b147e30a7a4a690688fe1f88e8d906c9e29066edf0c38a5582fc62a82f83613c2cf0a2d36edb12d9d15bb5caba122a95d37ecf8e896a52a2438df9bb4cd2a1805c3b27b9c39bb3c89228f6ecb864a02601e8269bb1ca662c38d0e35c6ec391ea1eaaac6ebf1939c81b7dcf12bab68571a8830aa2cadf60bf603f80fa8558bfc94e346a2fdb7cedf20bf6a4f36382a61a4aa4dbaec96a34a8a1e9ca8326886ae1e759a026845898e2b4a78a181840e2d86b6badaaeb7265ae1dbacc2a2ac36d93b6486edbabcd8aac36eab362a015ba9df361b39e81922cd8292255532539551457d15e1b045eb937823615b8c9217a6c978258f12b25ab9d81dc61e81d6ea3152a799ba2c4e617384e1b68c30e259ae8ab686e9f91eae9b422ae978d1ae81ba4c0be0e86e8f258a66dba2c11a0be6e87324835dba0c54a85c66ab1979f2d55bc61255b65f3362a6a9853e026864896a3488d9a908a39691d8cc2335a1162c08a9e181840e853483f20f8fcd96bc94e96baaa5414cf2a414904e89688fa97c4b073798d6a35b8b0692c4fbf3efae7fa928fcd89ec6869e5a279b9ee2923fd6e77246829184ae12a95f6e733398ace35a417b05a817a0116e6f21da856b6b8fcdb9acd223896e672c3a0d1b98db4271f85a67136e5f2b58739b96c7c61da8719295c9662955efb1188bed409c8c6840902632e5d5f118844d746ca7a2d85b8b6e29b56757859a7465b8b7be9b8a1659bad7bec5aa1649ef9b95c222092436331e857101acac216a806a0d86e07016ae060336e532ab8361b93c3ae0d86e4b7209c861b39c41b91ce22b90c9be0c06e3f2b58b65b8ec3223ea6e370258819b8cc2368866e2f0a5aa8ab8ac1d2b89c2aa0bd6e2329f857d940cbb627b8d82940a2d23e46e1f0c98fa9a22c30606882f53a0c2a689f4df3a229c852dec4762de4cbf08888c631e824a37c8cbd1c8c24a3a087216e5db9616785927bb5b976e985866e56e1b7589bb21649efdb85d9ee1db9f61b84cc4a3159ff5adec2260ac6147adea145b83c9ca27389d65026e0b0cf83421086e07630832db80c9ea27b97e99d8c94e9d84fc72538fc5972c29e9724eeb0c7aa3d297ced23ba83322978571b7fcaaa1db8002a56e95a1c6618f2538b3e28ca18e3536dfb41aa2929c462bf0c28d228af6df78af89260466df325a811b0a5828e02a807a0466def01fadeb2b68385b79e4d203da0e61086de322f88b209a6ddfb779ece3119ec1b77cc4e3129fd1b76c6ea15983a1a3fcd1a363868ea3f6bb32a5801e15f826aab486010a2c95e0978289176c5daaec6dd7028add301380cda3ec11e1175a4fa3e9a4d1e0c8fe2448781557c95e5576abfaafadcd8bdcfce3c4a2f618e649b36086860a7a27e1b089169266dcf2538a4120fcf8e896883d844ce8e415a4da937823684464e79399ffdb72c0220e86dc716d84a2b67857e00caad9b70c4a21136dbf0f6a95db6ec0fe0546db773e9d320f09cc16d4db521669d3da3eedb6a3e847e6ae6db712284826a25a4f7559a4ea3e6db32c796058a0cd9a8a04b9b2e68451b6bca12273a689b6ace6aaa95bc76f19f461679d85b69c8b222e8d0d97dc6ae035483f210883e243a5f5aaecd3a1178b9a38662eb380a2ea18f634306aaaba0c5897f26682f50b9c2e60b88912245897e26088468d08e09b68c30e0bf6d9f005801212884562a2857db66c04e2a987d2b65c76e1c66d9325aa0268648d2a91da1a2845841ea6f8605b63c29e89f601f80782aaaa26d872ed9c75b5cc9428896d4f23ea1edb52cb8a2f16d370c7874902bc2961b780ae10183a1b2ac9d69286b9f0a9aca944bcd2aab34fbf0a98d8e44b8a41327cabe3278fbd0baceb20ba8f9a23d8841ad6c9d228f606f) (packedGroup 6 0x6ffc9f6b875bfb228af716facb7eb0ba6516f3e8469e75b3b837adb16b9c32695caa62b8789968e58d36348aee2aa6a8a62288b6230a85669348a8a1bb85d63435a330a7a69685b82dd688c8be9ff597705cae5d658c60656cc40ea6f502784586053fedbfa0f89bc93d4c5d2a284e8b3a29e7676b83aa74b4e8b3a29d020ee9cc93a2c3ae0f49d9d38fca7e34f857e1804d7b0c486e932febf621e891219a4cbb0169e3d31ec69e1824b672568d752d3ddb20f69d952becd22b9aa7023874ab302587312a9c03a01082b28fa4aa32b48cfe29f8b65297e86ea288de11c9c32a9fa40d3a28a84a0de406f2b5a639014c43e6589bce01b99761c98c7a0e983fa6fa80d2706809a1188af20e280521cea0ba1c7c9fe5574053160809a2bc873a230ad6a1719b3a7028052088ae562978e7d034c7266589bce31e841670883fa6fa8afa01b8aa60e98ba670499761db805a1c29c0e1188ab20349c2a0a18d460248aa22d39a223fe8f461c74ab317385d26ce9c2a2aca10131ed9626f3846231e80920de85ce7044c7b01b82852acc5d270a88c616d9c0a38f9c0d1c9c06e6589bce2e9846270f95b20229c121c9837a17382851c9c4626589bce7019c121c9a0e62b68c56708471f016876e1c79e3e23087b609a803285247270e984626589bce2e99c3e56c808a704a26670a8ab201b99766ce805232f9c1a82eacce20288c21c9858216d9c0a703822231e824a39f8e8a2978d7a6fa8cba100afcd32fc0520e984626589bce2e99c3e56c808a704a26670a88c632f8f563999c0e38f8002702876e16d9c222b6a6f132fc05211899626f38ba670f95b20229c128999c2a2aca10283a876e2f09c222b6838a16085b632f9c0901bd9626f38ba611898a27088aa63d49c3e70195b2704806e0ff9bea13f81ba6b9406f118807e8999c2a70f95b26289c2282a837a706858216d85ce7029b3a7038c7a01b8d46409876607a9c1d3d4d9626f384622e99d166728aee2bc9c2a70681e6bf59a2216d85ce3d45983102a315658c47670b40d3118a8a22bba79e9bc83a6012809a01f996270f9982bba83fa68cafd27279bfe2be80a60348e563b4833168cc47a7069c226fa876eb669a2f0299a1f3d58e6603459630e9846256c9a3668b9962bba83fa2ad9a32687876e02980d23968f462ef8719bf5efd668a6fdb2319c8d3d4db3a7029c0e231806638f8f51660d98211e9975672c07e6725c5f020a2cd3ffdc2e11c9be53c2dc1211c9bd92a8c4629e8a0e61738aa22b98462bba804e0249c5e0de83a60fe8f0a11e9c9ebf49bfe2be80a63ff8b4d3c2dc267089c1a6faad9a1db8afa3c26fd3727876e7225caf25788dd717c4620249cae717afd62b983821059c4e71c8d4671f5c5f8398ada2b99c5d72bc46211eafd270aa0e62b69c223519c0d717dcae7179c9dbf5dc76bf4c47a7046fcf3519c21befda3a911dc4211a9c2d80ac5b680a6267174a79d70fdc3e121847a7015c3f709846a70f55b36899a3611b9a214a3e446ba0528b03da0254a1d41a4a2950e0a792864a395b25f889e241dafbe5fb8ff63f38fd23f9a0963c4a19a8d1a72e0b2823a090afce59a81320a7867688c86c209c846a8996fcf4a2950e4a1928e118ab9e88c80fe09ca51156cd5b2befc6ae4a2950eb29c32203555b34a2950e56c97fa91696e2b2997ed4a2d41abef97ee3fd8fd286689d64a4928abf396e2bf2a3da5756fcf0c1afbe5fb8ff63f4a05656c97fa4a4928a8f2a3d619b97e29318a020a26fcb0c1a21eb10a4d208d824e0b180460a6a889befd5b28fb97f956cd41a56c96e21858ca6bef55b356cafca5fb8fde90197e1bf2d5b22598fde0a397e208daef5bf1c29e275ad3dbf0ce760546493924acf9befe4de41ba34638b55b30c895b20c1950d56cefbe56c97edbefcdae23fafbebf0945a5fb6fc336b83223526fbf352832218795d618596e224597fa27b97ee03d8fca5e797e2328a18d56cc29e3fd95b23f36fbb1a1a795242d07a3aa8d8e242a2318bdc2a28bd6fb71d1a59dbe7ef9ea71684b026a849bece64226fa621bebcd2a25a902f91d902e35b6fab34e8609be9c56603d8209967cc1696769473638e0120fc83e9c4674b253887e9d2a9463e38f9a3f3908228d8972973674b2538d1a25e896e9d26fa33b98fa1b57ed5e1b1626389886c197fcd9e97f67379cda861969cca29696f9f3e98f8e99f6f9b33aa635be5c2a23c96f93095a2a9be3ca022706f8b0c1ac91962c32299363af8eb9001953dffe091a4ad291c96627e8a46336a93290c825e8b08d6a349a54e2b587f69626f870b1af833a3a19a8968fd237faf7f23ea4a1bdeccde8b06f7725aa01dbdcc3222956f6f03c8291bdaccea5576f6701f8285bd8cd8e8eeaf5f1a3af5b41e8f16bac6f572b4a78a2d86e2b0c1a21eb8aa369bd4c43e7046f4f0a78ff63f3a0960b88186588827209b89123f5a4be3f4a05686689d6413a72e1af86c20b28242b1e853a9445c5318f9c52))) (q (q (packedGroup 6 0xa4c92c1430c6a685e491f48e92a20c8a36e4ac891e47ea006441868648e92a22598a1ea8692a6430961a46a8fde0a3929608dad2a92592ad586c91e47ea36e4aca006441868648e92a21bf9076586ac2a4a56007430923a4a88a1e259aad634a92a680192968db92b224791fa0c3aaa641ea19a278a3820a360078db92b248e92a22878966ab58d2a4a9891e47e830eaa9908a8d1867a3f7a00646a636f48e92a2516c966a8a523b48e92a624791fa498e9a6a86523b24791fa43088b61c08ff62538fce3f48fd6825a25a815a4beaa992b2289aa26257929648ea4064ab8d9a91891062a9a2325168a06244ac7a49862e325788e188bc94e969620727caa5d74fcd9a2a95b93346a735340c64aae1491f6e492a234091aa74f92ae916a2b24a592b2247a73a4a95d3f6e492a234091aa24792a61bfa4068c292963248e2b2578e296e4cd0246a891e4a98326a29a21a4308fde4ab8236bbd9295340db924a58d02aa692a1340ca962478a721609d3e3408a024a986fe25788e28e290c185bc2a2275a37174fc6fe74f8a0272b5d3f24792a61bfaa6e4a8a7d24ab5b9324792a625180422a5858215f9b924ab89de362a22e430891e4a982469f2a21a4a85ba36d3aa56162859274f5b932478582230a36e4a98cae007804229c90c209a82466e49ba26eb8586194838a6d6491fa86891e8688c9285b929634aa2e24a8893e88191aa86790c18b8ca1e258aad5894c41ab7b6207881910689492ae8b892a28f6ca1ea8662e3a6aaa824ac62538819106430a16e4a589e2337a2b29ca92b29bd92a1881c3122a0802e34a869ab768609840cd2a840616faa692a21bfa9324ab895a22d870234aa102441a9aaa8992b1840ca2aab560df26b89a224d4f3f2528f3d66cc99a66c603330497653d4c4b63d45fdb28088dd7ccc1469175e77125856978fc092173837976cc5a2b455daf2588d65767c7461c3a031765caeeb235d2f12885b6ab65d1712499c9743c0920e05d03274adfa9c2483b1d1870e1e3ad5a9158839732e292ad6505b9648ca24165ca3363a5ce897a861723ecc623ea58d6e7dee66e75c3f15986dd70aca064055c1f4e89576707818a4e58c0e91e90824218f9a8a4a912bbe81824e38886a50884225ba905707c68255d8aa24e5854a91e9086422a2928d19c1e4df86ba18586124e6928a0855c1f91693922729c1b28c938520fc886302883d665c54a39a569f4208f9a99f56973368de55a3c322a7e4baf3668bad5a0c32229556772cfab01599c7462208c0aa0da5e9596c3ae79e4cd3334a5fd595cd8e4ad56532cf9ca1590ea4a3a3a289586cd1a1858c8155de46a2a8539f303939d526cc0e526556f193a205526c6824e7cd8e39a518f1a0aea1461c0120e251831859f2d38ac26223a4aa355b968e5908e2a52696562528aa25a0a39a4e782365204aa34608c9255b968e595964223091863f4a0569e18236864a4d25a58aa29f88215461d56e7ff968d460d56e5a396562528e2a52696420a991825a0a39a4e782362759d0d460d56e5a3965625296424609666222870e99eaf1e9c482365a58fd60a1a4d292f80c6ac58215460d182062956e5a396562528e2a52696424e7acaa9218fd65a7a4be1a7a2c685f96968168b3e225961a46180c603da4362da957659d51875a596562cf91820628e2a52696420a185ba17086ee15982162da868a6659f3138ad656590918206296525a786a20bf81aa59d956e5a3939e275918e461a852a409682060a8b226fa2be5a5887e1d1a9223f38fd23e3a056210a3d62ff961a38a825aab45653460818abbe956e5a3939e275868e3639676a5290868a4a922595564bbeea251590c31e460818955bc322295a9525909665460d1824e74e531d188721528c12aff8e5294a51831ab866246391864609696596968e2598322a548a56b299666526888eb8b9c6d460d64a706968e58689d64609c1e5268fd23f98306866a3468a2956e08d9651707d64a5a3a4a22529655706d18e461af76526964a460968d703c262be6565b5a5965a0c19182526565b3fd8fd286689d68a282368f696539348215460d39e0a9867627591824139fda1b05183460968225796521d28e8e86683068258fd2526918b92888fe88c5183462918e46091867ff8fd23f9a19a8d1965225a96965958672801961a4e7af4ebf29499594c0f60a482368a2939d592c322258a2e25998a56590e64e5a096271c38ab2723560b21e8bb6360a7163028dfa415516f9f3aab145ad056aac4a5745a965a295818a703965245baf0e7f6516f19eada945ad16aa54964145ae9fa5958a5619887b65894a57a2996564e19c0e594916a45b8a565218a4e596960a415a25a964964719bada1582c9ee937a3aaaac8c92328960a590964a27d955d295d386a29965627b9c0e594a64e2958faa59289f622b8ca25908bb6228a6d65915c0f88f965681a89f693d96416b9c9666b9a42139ace6a3805c0b1a9ab652accab29718285) (packedGroup 6 0x92f8fd288da19a0a882c645a9c929378f3e19291ad45ad25a4b387462cf87762319ca5455e40649a4c23247835a44789d6253888628d8fce896914e8ac925e447891e275894e2218a362cf8746409abce3f38fda4068f8e2a38a823088a8e00e845e3048c7221084f6791514f363a605447d11e0d69026247914ea29a20643392ce0a889eea2992ce0c9ae1e27d988e45b9269453c35aa29914e27889de43b514f0d6a8a622b891e284914e43b82a2516931e4aca60641e8f721e39619453c8c22a5902629c835aa298cfe328832672e511f2478c12437911e4bc89ee36282a2409891e284914e4b0a38249d887aafb9169453d11e4bc90262a58a722308ca233fabcea2f9ff144ecca24b0511f0d6891e1bfa2b24c0911e363a6064b0907e257a45a2808f7e23791be324ac46b4d9149447d0de2a3835a409891e2a08c224c08d8e302a60641ea0568f591be193abcea2f9f79442e1ea36f510388da19a27582a2362a752b9b8dbe1f4993d423c31e1ba4f830c7869a1ba4f3f2a8a40645c4ebf1a8a8b132ccb3e2d09139326d2d2328931d2eac9de2518d8a298cca241c48b727ba4da1f5cea241ba2290d6d026447835a1f58a0222d92e2494894a1bf895e43988e2275823692b9c6922dc91e3e0835a1f58a021bf895e91688de32488b625388862988baa2cf9136aaf925d2eacd52353861634691364744a6340d904a896a292aa98ff644d90f522dc7d6409911eaf3a8be44d8ebd1f5d11e1f58f82298891e22d8c12409a8b622aabce2ea8b3ea109fcd2eae8b622a924a48f92369c48fce3e3891e2a38a8230a8672afe9f9e1a9910122de8b622a891e1bf8a8e2a08c227f89fb6302aa051f5cf824478a62409abce2478a8e2a087d648f8b3e22d8c2232c92d122dcf82447835a2988a061f592c25e888b628a923e2cf86fe0078706010803a00b8d9a8faa3b20a68ff62758fd286682ca3cfa62522dd2c244286763ef92d22899d3d1f5cf82447891e22d87d649248b74478f820d68a62aad891e2ea8c9a272887e28d8fce22da25aaa98a061bf87062cf8f3e209881643d81f28db4f3f2e9854aaa748b73e0911e0d68a622478c9a21faab628d8fce896aaa6281870622d804200e90f60aca9a6a0c4c9b44790dd2eac35a3e0911e409abce2eaa8be3268ebf2a38a8224793023088cb33029fed326e9a62818d9a9428aa52eaca622cce33e3fd4a63409891e4b892c61f5c8868cfa7111bcc8869c48fd692f8fd23dd89ca25287461e3870e1f5ac350d6d11e409abce24786f247e8f3e4b8908e494a64a4c192c6221a83a3629d023f491c6866a23688a8dbe7248cb23268baa45f91562d18b3230e914e29883663af835aa109d81455c6fe7ee88c693690e53cfca9629c911e40991fa33fabce3cfa8be4bcaa6a4b04f3f2a58a72447891e4098f8247e8cfeaf386fe221965249692ce2cfa7127ee9ff23f588c646ba4be6ef8f3e7df80c61bf85ce7ce861e45584361578661594c91e3e0911e47e8886aad89d28cf8a354a9cca286b8fd147ed02624791fa4b892524c18886a0e8d8a2748fd288daab236f9c9249e8ba645f89fe05da85947ed02647ea3820a89026af3891e22aa8b66519fd2a2f8b3e496923636292a547ed026af391fa27f90dea38aa2222a9fd147ed026a97511f516911d45bcd8a284878e45b511f3e09026247911e4c5ae9a47e511f2a38a823089026af3891e9d5911e3028322b299652440511fb29911d9d5ca8e2a08c22409abce24786fe9d5925e2cf9fba0c5a7de993aa059d5cc0a0c59cb59cedd7e6b68472795673719eaf319cac3169f7670387aa7158bdc6728bd65ff0c18fdd971c30693465b778b9ea211b9f85969c672ac3638327faa5d44dc8b61c0895ea894f8340991364828f822475137409891e44d88868e0921a48ca52b346a45f363894eacc5137409a45e2479136942c3068dbca8e2a08c2abec513748691362d08886289894e22d87022908fd6478a4be1d18776a89895e480aa0a901922a366a36d93dc1969be645f942891e4098f82482888693da45e48a650b24790262a380f61bf8a8248c8c22302abce68091e193dd21a25380f62748a363f4a2368eaa06e469818a1578366af38435917ea2a249a84294b4f83486a95247a89660c8af72993a49621b91e24808f8248a64579bfa7a2a9b638b1a9ae4541ccdba88d90718e0c9d642b63731a9ae42855636f2818aa56e8c8c67d85b5324fa5b56d3dba26d3858e1659b514a5e50a58852632d88d71409e3da24792624a5831e2a0a00625a8d2a864abc6409a1a1801c96ab4d529322192924c792b243d82a2b6baab223ca03d4a5d20a1bfa00648aa93248089ca4a590fe9bdaf21801d20a478894a21f90ae80189d228d8fd2866903e86460070c190fe920af21586e9524a052b33638d8a4c752af0c1928947ec67a47e52a721dadae3f3ab594a8c3060a3529728aaa1948ee75672a51fb363a94946ac6fe4b4a9324c751071bf92f2)) (q (packedGroup 3 0x4b84c9b4c189ee4b18d8a24f88868898a364718fd2866a236724a4de45f864a1bf9ba29364c230d69026247801e2a5804200e8a7200b911e2538c222218c9a43b89d228d8fce896914e43d91368ec8cfe328abcea38831e7294c9b2218c9a3f3adcd326e25a453a2b243d4c23247911e275894e2218a363f3a25a4538fd288d90263088cb24c79292937a3823264cb3409835a3cf831eaf3910232c9c71440c5661a786dd3cfcc22447891e0d690263cf9136275894e2218a363f486fe45a9102455516b4a092ce1bc92593cfc31e8e0abce2a58a7233f89d6253888628d8fd6) (packedGroup 2 0x247c19688448f31bf870622989f6206435b4098c2232692e20d688f28ac931624790e6275a47a421a292a489251326c8f2a29835923cd026308930643989ee0a8891e326a2068e092e249eaab245b906a23ca292a134c9b4098c22247930643982a227b92c622b916e49e835a3269bfe)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,35452375049),(2,7316170302288301060),(20,22859012653),(26,20081801185813),(27,31326309005),(43,4150924769961791136),(44,30924181129),(46,8670640303840903),(52,7755223312453797),(53,25811808799),(54,1985248518921805838),(56,3735817895021188228),(59,6837403558417545),(66,14041896262276),(70,7613177734968975),(94,3699789372880132742),(98,25814925356),(100,8174058291354153),(105,27826655367),(107,14247790450827),(133,23129511976),(134,4264467271543325),(140,23931201683),(149,3843905110712587398),(153,26198391443512),(162,29583818885),(175,38125447180),(176,9999031630833676),(180,9471473955654148),(182,19657937923086),(183,19662099985430),(184,19662099985422),(185,5156593958729039374),(186,10105486972067342),(189,21516596366),(190,25543392922),(191,25543392910),(192,25543128206),(203,20075359784997),(204,20217226874377),(205,21594306528794),(206,8326485414453),(213,10277415978813956),(214,105667),(215,34290919649),(216,21043877013010),(222,12392635386500),(223,4566454058410397861),(224,15691170269828),(225,15692244011652),(226,15692245060228),(228,17077386774),(232,30914203270),(239,8174891275718697),(275,45176458),(276,61429931),(277,31452124810),(278,31456581261),(279,61429386),(348,21043474359826),(351,32527967890),(363,1071571583011455788052),(374,32927468181),(378,6851851091736017429),(381,7825802248421043),(387,64584867),(392,14182007480896),(396,42160645162),(397,66968769),(400,28397531585050),(410,1206513730503194565161998),(444,6677218499145),(453,11971012995617333),(454,11406618723912196),(455,32805067445),(456,923853091921181549572),(457,30256766657),(459,30657321157),(460,28507736708),(461,30655220356),(462,30657317508),(463,31865277069),(466,56709792),(472,30924181126),(480,11547631627283976),(484,52242568),(486,14256965449455114),(492,14183645927050),(501,38284879964),(503,11688643994617868),(504,4403896404688413),(505,12942929381004),(508,4511953607518925965),(516,207685),(519,16245767637132),(522,23801450149),(525,11759150178276422),(526,813190783305485917192),(527,8740414987790),(528,11759150178274318),(529,11759150042745870),(533,62754447),(534,16383207118022),(535,14321487285390),(536,16383207117966),(537,2198916836179791387780),(538,16383071587470),(557,16807639572),(558,28367218322),(562,11970670340647492),(563,11969020535539732),(564,11970670340647444),(567,16797136956100),(568,15147331848340),(569,8744182530613),(570,16796599290004),(571,8600133716494996),(572,30252828300),(578,28604365044767),(583,19670836723226),(607,29704142478),(609,7732475925962986522),(652,47270115401),(653,24202299093072),(654,55923348),(655,47270115408),(656,47270113360),(657,8918787543106722),(658,15491466895520),(659,34284602015),(660,30256767136),(661,15485009694764),(663,8914589604466853),(664,1155123526656907587669),(676,17349177596067),(680,33868019756),(681,17209723291294),(684,28507736736),(690,7516093001304934436),(702,4602448570858699938),(705,1197059743353617554962594),(711,15904052192423),(716,16265806365),(723,4185544318647553061),(729,33484820693),(730,65131176),(731,17065020281374),(732,46224429),(733,3811454250301361529882),(734,6561611423455139365),(737,33885099717),(740,8425243860378778),(742,65886379),(743,104107),(744,8671259586045135),(746,8606205923413),(747,17557488784092),(753,31452124815),(754,4566173758384342178),(755,4566173758381447842),(764,33885100204),(766,30254932128),(779,66707150),(780,62740106),(781,2337826603062436910759),(798,34290107046),(800,2291984841712876052),(803,17212950832818),(807,145095759336887301696730186756),(814,22279223282185),(815,1206513730467871680377870),(817,8636626445370539),(820,66447029),(824,17141943347917),(832,8316799010820748),(833,17350658468020),(836,22963063394830),(843,34289608370),(845,34291176167),(850,17338814726687),(852,25854794059832),(853,2292093899925119007),(854,6777679269316553257),(855,3887010409665827738168),(858,65399016),(862,25953919135),(876,471221006171961607495065049674),(877,51035564140),(880,8989156282301602),(888,34021169340),(892,25548117152),(894,7444423398232464973),(895,26267917806654),(896,26267917802558),(897,26267916753982),(898,13449173917031486),(902,34291182830),(903,34291182782),(904,34291178686),(905,34290130110),(906,32805062837),(907,83919416),(908,7081983121665035268),(909,7154040715702963204),(910,7172055114212445188),(911,31054194834),(912,7298155903778819076),(913,8847524773337740),(914,256661320673644413977103364),(915,32936921749),(916,8325680108097),(919,203529),(920,207625),(922,4476813812464688),(923,201485),(925,207629),(928,4475100085782),(929,10807381660019204),(930,7330466345558057),(932,8602976795156),(933,47395929136),(935,219933),(936,221981),(937,8914863407519773),(939,1118157804029905775124),(941,219935),(942,19739566448190),(943,34276195994),(944,201509),(945,203557),(948,199463),(949,213805),(950,217901),(951,211759),(952,217903),(953,221999),(954,66421421),(955,203571),(956,204595),(959,222005),(961,1206476770245366554131618),(962,6626366317419021),(964,211771),(965,213819),(968,16801356319),(969,7444245549811274778),(976,15483508112412),(977,201541),(978,203589),(979,24274232699440),(980,16861685436581),(981,208709),(984,8597928101834805),(985,217929),(986,219977),(988,7516303143849202714),(989,213837),(991,215929),(992,50684063),(993,5138509055785998860),(994,219981),(995,211791),(998,217935),(999,16383070510219),(1002,59095200),(1003,215893),(1004,7755433908709509),(1005,219989),(1007,8740413668383),(1008,7009925527627107332),(1009,4263985557551636),(1010,55929480),(1015,55929504),(1016,31453435533),(1018,62216363),(1019,31856088743),(1020,7335878509758284834),(1021,47276409373),(1022,4185192351450550822),(1023,11704364718605),(1024,26130479638557),(1025,208749),(1026,17076600334),(1029,8811239547181722),(1030,217969),(1031,15594727956),(1034,4511953607518947994),(1035,17144227672232),(1036,8743639365663),(1039,38156958237),(1040,3501489495469526148),(1043,11300861594058266),(1044,5787097014953344031),(1046,4477021452532765),(1047,8744158902804),(1052,1155123526658521348184),(1053,8326479101469),(1059,50691248),(1072,34291970719),(1073,5913550128744010310),(1089,8776328017920084),(1090,26336368842844),(1096,59095199),(1097,4265429344217629),(1098,1173121188927124494),(1099,127651),(1101,66955971),(1102,4042697770113755744),(1110,26335950427162),(1111,3419218112707632),(1112,41953801),(1113,14663329333407),(1115,4404379729566234),(1120,25264685621),(1121,15692245060235),(1122,12404565788885535),(1123,8743634899521),(1130,8953967865821268),(1138,1958603667630320593544),(1166,15969267257865),(1176,4494257382877147304),(1185,8950866227009601),(1186,65360544),(1187,145985),(1189,896327513968417192470),(1192,56704660),(1193,47411688021),(1195,65360543),(1197,8743764386847),(1199,44384277),(1236,14663329333386),(1248,51430862928),(1255,17062722608),(1308,2183830762375639088),(1312,6677608544788),(1318,33325616),(1362,8743641198648),(1363,6777820216993808949),(1364,8744182530622),(1365,4406373932891189),(1366,3843903803294813316),(1367,32806906549),(1368,1117904614604259999258),(1369,21998972989481),(1370,22006489971753),(1371,17411979165855),(1373,30244141100),(1377,4545973172912292409),(1381,3717733045866872335),(1387,612899311216088756995586210),(1388,61165193),(1389,8598666885652),(1398,3970641080187689092),(1400,32002363432),(1409,4439649723683019910),(1410,8744174919245),(1416,19662099986966),(1417,7473127153244745),(1418,34145386606),(1419,3896748321216961097),(1420,8318657663932555),(1421,31724730925),(1422,27825094283),(1423,65360532),(1424,8739729717780),(1425,15487963053631),(1426,4475987439157791),(1429,17061930015),(1430,4185540056966254117),(1433,13463399520575049),(1437,4262817203257912),(1440,30244114476),(1443,66976481),(1445,8918859485653692),(1447,26334344288841),(1456,43109363739),(1465,3826312847207473716),(1508,27702379089),(1512,14596203391057),(1554,15972892217385),(1555,29976774697),(1556,15691170269833),(1558,47527059),(1567,29975190639),(1573,58556479),(1576,31317904009),(1580,16317580155052),(1584,150281),(1585,20140177755140),(1592,7859057904404525),(1593,4439155490512996400),(1594,32138435755),(1596,15972895377449),(1601,8598137490198180),(1624,33078731913),(1626,6907425749733893),(1629,16040146078349),(1631,4185192351471292457),(1632,31332590247),(1634,2292093079590829101),(1637,8743776977470),(1638,10280714513697284),(1639,8174203805159465),(1642,22580351516),(1644,34019047579),(1650,15691842407049),(1652,4221996031062120586),(1660,8597928077978133),(1664,8389849818127433),(1671,11439874102266884),(1672,8811378326978195),(1675,11439874110132740),(1676,3417148868537364),(1683,8316454739974189),(1684,8811378329066123),(1692,4257602198841612812),(1721,34290909889),(1722,4264743769510448),(1740,14315968585296),(1742,8670640303873191),(1743,17062706717),(1747,16791486146613),(1748,4088065321900617),(1761,4257672983957496877),(1762,8597929985124405),(1763,2179927578348851841556),(1764,17077420636),(1765,23929580069),(1766,16798740181561),(1767,4257672156356309045),(1774,2254761506879107541584),(1777,16789602887733),(1779,4421283068725254309),(1786,16455818647724),(1790,115407),(1791,59087553),(1794,66968735),(1795,33476156085),(1798,12396731768526876),(1799,4581719949897127964),(1802,8918854247750298),(1804,7157447940639),(1806,26130210380317),(1807,13288409748128),(1812,5667291817434428434),(1813,42966741023),(1815,31863179913),(1816,27779191039506),(1818,47270113353),(1827,13464636472214078),(1828,51035551789),(1832,8743639365694),(1835,32806906564),(1842,57612223056),(1846,1626381703966952278029),(1847,14592727389828),(1851,4403828865614538797),(1856,8602976034869),(1859,15691170269845),(1861,15691842144905),(1862,31602362536),(1864,25953915552),(1866,794233480274074833625584196),(1867,6662170105681028),(1877,8316454741559341),(1878,8386823752571957),(1879,44897325),(1881,65400040),(1884,24274784540764),(1886,42751012),(1891,4476744291613737),(1893,17350247147173),(1895,4405617082800713),(1899,17144231350497),(1900,10281884489632265),(1907,4294756899271254031),(1908,8175716446837864),(1913,6697148158073386),(1917,16805577304),(1935,13011110677141),(1940,6837678436326022),(1949,13219553171112),(1961,16035842445477),(1964,6908251452254768),(1973,47270107721),(1977,8315765919869461),(1978,12942927009837),(1981,34291970741),(1982,16317982808109),(1985,16383207119502),(1986,16798737560114),(1994,4476745908531231),(1996,1750392834952018458),(2021,1116289698016074628627501),(2027,2190125986596723400772),(2032,97443),(2034,4295746327951757392),(2038,17418833472196),(2047,92324437),(2048,16386971771068),(2049,65372841),(2050,33350341350),(2051,31998188174),(2052,31452124827),(2053,21594306536477),(2054,196383),(2055,14869492745375),(2056,1016519721563463126084),(2057,65355912),(2058,17274002819730),(2059,7931691963295774),(2060,8951012525661760),(2061,8599858836490885),(2062,5984022775561750540),(2063,26195162865741),(2064,181021),(2065,16796599289877),(2066,174877),(2067,12004196973291532),(2068,7118946850904203),(2069,213845),(2070,8328098114077),(2071,9432439138818564),(2072,33733826186),(2073,15489719176334),(2074,33479309472),(2075,51035554349),(2076,33076652742),(2077,8743630950943),(2078,62215823),(2079,4511425704489727115),(2080,17065559773740),(2081,4259575132482214473),(2082,17075369240229),(2083,17419642187989),(2084,33347194053),(2085,211743),(2086,32123213450),(2087,32930355365),(2088,32930621074),(2089,53303467),(2090,26486067365),(2091,1804118820297644554),(2092,8318658068945035),(2093,55675557),(2094,53578405),(2095,4230172493238290),(2096,31854777994),(2097,8883537139820723),(2098,34154076902),(2099,26488164517),(2100,30914203279),(2101,17074569463976),(2102,32139233448),(2103,33753247942),(2104,16040145816196),(2105,15693453019797),(2106,22280833894933),(2107,17349162915493),(2108,25280464532),(2109,34155126502),(2110,16455422280383),(2111,17349448419500),(2112,33476937375),(2113,4830535842255608324),(2114,8670640303837831),(2115,4494221511301360290),(2116,28342679304733),(2117,64317077),(2118,34154075369),(2119,31319215759),(2120,4313722513733011596),(2121,2328765853883132373140),(2122,7755433908447369),(2123,4511425704497862283),(2124,34154075303),(2125,8636489138272940),(2126,62215821),(2127,16455825725612),(2128,17075374771368),(2129,8883536067401896),(2130,14041897835146),(2131,8989434381419680),(2132,31588443803),(2133,66974879),(2134,34154073259),(2135,32123213453),(2136,25543392907),(2137,34290903733),(2138,14321486208111),(2139,16265787924),(2140,83919408),(2141,26130479638620),(2142,34291970750),(2143,66944178),(2144,196417),(2145,34011454125),(2146,17419644017340),(2147,4265433515735113),(2148,65355924),(2149,17557482746016),(2150,213789),(2151,7983292770845),(2152,65399000),(2153,19677692313114),(2154,4566420599288202402),(2156,8606340933729),(2157,25246852645),(2158,17144231611096),(2159,34283536543),(2160,23445697213460),(2161,33470889620),(2162,25279678517),(2163,6626778606231573),(2164,66450145),(2165,92570160),(2166,4477018226048538),(2167,4477020776185373),(2168,25946046106),(2169,196437),(2170,196477),(2171,4477021058021438),(2172,13386914474809436),(2173,12956178774790704),(2174,38552257053),(2175,74760789),(2176,16796599294485),(2177,17350653225667),(2178,99926613),(2179,261619953289292855430646852),(2181,4263160532183048),(2182,59081364),(2183,42024587),(2184,29493011166228),(2185,4406442120735261),(2186,51035564124),(2187,8606200408596),(2188,38403325462),(2189,213885),(2190,83919422),(2191,34022474400),(2192,572219174287659220876826),(2193,2292234984097075741),(2194,33479305888),(2195,16807674456),(2196,31320001161),(2197,7984500730397),(2198,211839),(2199,196449),(2200,4404724128578608),(2201,16861684124292),(2202,6677214821432),(2203,1750638092754107930),(2204,31870799016),(2205,32140284584),(2206,8742154559519),(2207,2291251243922454),(2208,17557487731388),(2209,960764735757185739293),(2210,38141966868),(2211,14044568527424),(2212,220001),(2213,8318657663932491),(2214,17349179200172),(2215,14504567635214910),(2216,15146121791628),(2217,83983937),(2218,16797136956052),(2219,16796599294612),(2220,66976449),(2221,8989294401258658),(2222,16455819415183),(2223,34290893471),(2224,65400052),(2225,66974452),(2226,43116149268),(2227,31863179908),(2228,28672831051868),(2229,8777913827689634),(2230,16799260534861),(2231,17418834507931),(2232,29583837332),(2233,16792828330037),(2234,3529103782238159666202),(2235,30255693460),(2236,4473216578582),(2237,12437013872017949),(2238,29712007327),(2239,17078481505),(2240,3501595048724466820),(2241,3501595048724468356),(2242,16808994913),(2243,5912916810046411272),(2244,605513308098220364005706884),(2245,31332585639),(2246,51304526879),(2247,25854794568248),(2248,17419646130381),(2249,17077404216),(2250,92570174),(2251,8319471540542025),(2252,4776140112451341316),(2253,26130479638625),(2254,17419637979317),(2255,180801),(2256,59088543),(2257,222017),(2258,34021157524),(2259,8989020060222626),(2260,6128983214411520585),(2261,4477021460674622),(2262,42018949),(2263,7613181896245407),(2264,52264114),(2265,6777679269319705141),(2266,13353360102537),(2268,66928270),(2269,26130210142293),(2270,32132126375),(2271,59064341),(2272,17350650075843),(2273,32805067412),(2274,34287992462),(2275,17556945861792),(2276,4263367759116826),(2277,34291184366),(2278,55918740),(2279,8315216172440100),(2280,17419512426677),(2281,13273114618411061),(2282,26130210142261),(2283,19602129348637),(2284,3824198903642761244),(2285,5912986078203382792),(2286,100204150),(2287,8318657934759108),(2288,8606340923957),(2289,24274232704053),(2290,4263983552424477),(2291,58133344304),(2292,12956178777677897),(2293,23380884744733),(2294,65389251),(2295,38150093332),(2296,38156957213),(2297,196465),(2299,66437791),(2300,33330118760),(2301,1206541334166902364538018),(2302,11979542804607061),(2303,5779596979229220),(2304,7224499296082059),(2305,16808985173),(2306,5532744849849584644),(2307,5120212077546060314),(2308,33484296408),(2309,34291970798),(2310,19527753808410),(2311,3027142627610009571910),(2312,34290919640),(2313,10314249615186436),(2314,8777844703998162),(2315,14592735267477),(2316,34022468244),(2317,5912387943879447048),(2318,8176259604716105),(2319,15966560084009),(2320,16257405471),(2321,12117486885389),(2322,572367162677381124079130),(2323,11842315641388),(2324,3699788614817092742),(2325,15490522110117),(2326,66431669),(2327,4476746175133776),(2328,66976415),(2329,4848197706489269252),(2330,129761),(2331,34022478005),(2332,66450101),(2333,127720),(2334,195711),(2335,211583),(2336,8744176205341),(2337,17071095325),(2338,51304528446),(2339,180863),(2340,8606200398392),(2341,34016178336),(2342,4477013926624797),(2343,4476744293706271),(2344,47270115416),(2345,4404105247472154),(2346,17144228196469),(2348,8918925657080994),(2349,6768480345947192),(2350,56007899165),(2351,215881),(2352,56705045),(2353,6838846671109764),(2354,31724730957),(2355,26130210144821),(2356,44384404),(2357,31333109925),(2358,38150617620),(2359,51035564061),(2360,195413),(2361,8605529319965),(2362,51304528415),(2363,8318658069502604),(2364,5984586550283639364),(2365,75013663),(2366,32527967883),(2367,24206203051),(2368,4477015813296669),(2369,30255718605),(2371,27836910734),(2372,359509389083567217708036),(2373,30655220373),(2374,6857161249587763780),(2375,794233480274078956794188358),(2376,7516303142908367898),(2377,4265289222484009),(2378,8743639365712),(2379,34291969262),(2380,8330648263241),(2381,26488166565),(2382,10251567135773),(2383,3027448872384670765576),(2384,59091664),(2385,14041903602308),(2386,33067455111),(2387,6678159583773),(2388,66974910),(2389,51304524862),(2390,38553840702),(2391,72387552950988565661170930027524),(2392,34291965118),(2393,4263986241497620),(2394,1342778282169475084336669),(2395,11758256690334734),(2396,33479303328),(2397,14538715573293582),(2398,16383207119558),(2399,7755433908447364),(2400,13832686820135940),(2401,5913549028156804164),(2402,115413),(2403,26267918593086),(2404,26267918594622),(2405,1985390905812358214),(2406,25924320150078),(2407,2292126612278770702),(2408,997784500822728020500),(2409,21594307320346),(2410,3419218117953556),(2411,8743639365697),(2412,3418935574932494),(2413,16243075666989),(2414,510976471268150377484868),(2415,30256767175),(2416,34022474448),(2417,44383892),(2418,1750639123539704334),(2419,26267917808190),(2420,51304526398),(2421,3470171786991608564245),(2422,32123213455),(2423,14538715573292046),(2424,8883537140631764),(2425,17350658478804),(2426,26267917808238),(2427,26267918594670),(2428,4406030334714906),(2429,21506589215),(2430,26267917786655),(2431,55929503),(2432,34016178384),(2434,25854794035223),(2435,612804715951486085588665498),(2436,171807),(2437,26267918594639),(2438,3886936375422479274566),(2439,170781),(2440,34291178655),(2442,8847524772546700),(2443,66938015),(2444,7587727005259697160),(2445,17143954774676),(2446,30655220365),(2447,32139498190),(2448,34267545242),(2449,33479301792),(2451,59091616),(2452,16455824414892),(2453,11759152459979334),(2454,181071),(2455,28507736741),(2456,65349768),(2457,4494115958587740834),(2458,7332601490129549),(2459,34290913496),(2460,15902170780814),(2461,7296518382493316),(2462,6677217972756),(2463,22967089928777),(2464,8318658068952716),(2465,28507736717),(2466,3811453721503374023194),(2467,57604880464),(2468,51162429520),(2469,19529358653972),(2470,4406376352488009),(2471,19526677969434),(2472,910663148649232209188790345),(2473,56709780),(2474,33873291320),(2475,14680488689023508),(2476,32939022533),(2477,17350658477748),(2478,1550017217509077280893448),(2479,8918858813516492),(2480,4602202692574348450),(2481,13237654558650391),(2482,2356526289997921092770),(2483,14539747976844319),(2484,26146317859420),(2485,1155014981079350942239),(2486,8316995348240969),(2487,10315903189158404),(2488,12102154865161),(2489,7189448461932572),(2490,55465277983),(2491,13238067549745208),(2492,15692245060237),(2493,17071126559),(2494,74989070),(2495,30254925972),(2496,26336638064732),(2497,4602447398063925922),(2498,26130202536501),(2499,17077386766),(2500,47270111824),(2501,26130479634524),(2502,15966585294887),(2503,4477017023343133),(2504,13457908011915294),(2505,33342037),(2506,59087519),(2507,8328083946004),(2508,6677211659805),(2509,8744182524481),(2510,8315216172472365),(2511,12427653247962126),(2512,13041416724),(2513,161565),(2514,2292092596138572814),(2515,38141966860),(2516,38150617612),(2518,4258201574576572556),(2519,31452124805),(2520,2183901135422660664),(2521,23450420045916),(2522,27971656327),(2523,27825094298),(2524,31856872077),(2525,12943195433525),(2526,16792832002101),(2527,4263986234413588),(2528,3665026206672904),(2529,23380216818196),(2530,16042700681426),(2531,26332602871888),(2532,1173497824663765557310),(2533,28398218411039),(2534,4476741068553264),(2535,16860476164740),(2536,32928516757),(2537,8742591614003380),(2538,6626779440683053),(2539,23798297741),(2540,16314621594272),(2541,4547524316457396832),(2542,51035544109),(2543,42012693),(2544,150285),(2545,3392911211068724269),(2548,16808985141),(2549,32677140652),(2550,16797434399),(2551,59087520),(2553,8951426721570388),(2555,8319617449678500),(2556,8319617449679524),(2557,11759150178277902),(2558,11759152459979278),(2560,8918855589394605),(2561,17419635882157),(2562,23932512403),(2563,8602976021012),(2564,25543392915),(2565,17075375286452),(2566,27971654791),(2567,62740111),(2568,2291987044771078175),(2569,15147331820165),(2570,33347719908),(2571,2291251243922446),(2574,24206058496073),(2575,32138447566),(2577,15147331832453),(2579,47270113357),(2581,17549555483807),(2583,49370157),(2585,9997659120350228),(2586,14592727393421),(2587,16310720352421),(2588,16455422262927),(2589,8326479100442),(2590,62740651),(2591,4512023977606600875),(2592,11704336672298),(2593,11291483990579),(2594,41759879),(2595,8315628489300516),(2596,12255734295088),(2597,12392635386509),(2598,8316453934667821),(2599,3753621668601307181),(2600,16860476166309),(2601,66437825),(2602,12942121703469),(2603,30255718093),(2606,16309645560461),(2607,17072546173536),(2608,27431622797),(2609,4258729339747606573),(2610,3753621256284446765),(2611,4185967232828887085),(2612,4185967233640484909),(2613,34017217212),(2614,7891350949511208),(2615,189281),(2616,26204230172),(2617,27425327757),(2618,15415743140448),(2619,31863166629),(2620,31326309001),(2621,65383093),(2622,61429391),(2623,8743639365705),(2624,55918725),(2626,8740416822858),(2627,12428550632414793),(2628,50675342),(2629,1750639124755791386),(2630,47270109257),(2631,7330466331664399),(2633,17144229513944),(2634,31328406153),(2635,4258729881167501897),(2636,34022468292),(2637,22053726261),(2638,17349448419532),(2639,3212766661833941013),(2640,22965345096718),(2641,51304520766),(2642,26267917786686),(2643,59093197),(2644,115405),(2645,15490923985033),(2646,9330740770671108),(2647,10280714513697293),(2648,31856088719),(2649,14321487269511),(2650,10280714513697289),(2651,10277415978813965),(2652,32122162831),(2653,2236333553466789681826),(2654,122591),(2655,58556607),(2656,32122162822),(2657,32122162825),(2658,32124522121),(2659,34141715519),(2660,18147314504196),(2661,17487815074974),(2662,22076029452862),(2663,3464684228740927519),(2664,10312048440513540),(2666,17078469151),(2667,7472294064859200),(2668,13971775048141325),(2669,17477337120296),(2670,31316856454),(2671,31316856457),(2672,30914203273),(2673,23376050819604),(2674,31452124807),(2675,8318859893299725),(2676,16860071664265),(2677,16034767653517),(2678,45176461),(2679,23130362021),(2680,14041901505162),(2681,2180830838716248724612),(2682,6063482661833860),(2683,51154025520),(2684,4584397127699979840),(2685,27690344069),(2686,34291958432),(2687,8989365270595788),(2688,16035842443925),(2691,16241463433773),(2692,66945714),(2693,16317171196587),(2694,65387715),(2695,16035439790733),(2697,34282251462),(2698,66957507),(2699,8315613968881189),(2700,8315629272586789),(2701,4257602187163359781),(2702,25953393312),(2703,34007767712),(2704,24275049806879),(2705,6891571704803900954),(2706,108330527),(2707,33317919),(2708,34145666702),(2710,34150391491),(2711,17350651914947),(2712,66974440),(2713,25951558304),(2715,32808217284),(2716,2292234987869616190),(2717,4406029398071828),(2718,31333140617),(2719,17419509793461),(2720,66974403),(2721,11758256690336270),(2722,14869487763090),(2723,8601768061469),(2724,14539747974742559),(2725,11759152459977801),(2726,59091649),(2727,3807072054448688),(2728,8606197246493),(2729,51304526401),(2730,62218923),(2731,45176463),(2732,99678797),(2733,30120407641),(2734,34287998602),(2735,8743639359553),(2736,50633437761),(2737,26751346824),(2738,28367211666),(2739,126115),(2740,64831636),(2743,6380489240038536),(2744,4548368743013608000),(2745,8736751118),(2746,51035564109),(2747,26130200685101),(2748,8600286421023),(2749,44849469966),(2750,3805420367142926),(2751,33481150168),(2753,24272766541872),(2754,150074134908485516811999644676),(2755,21594306533914),(2756,1737242739021222844548),(2758,26199199117886),(2759,8883537143490725),(2760,1173624206928308641854),(2761,51304526367),(2762,8600285633050),(2763,56982694),(2765,3806590342029353),(2766,3915962499530822788),(2767,17557485631676),(2768,8883537142196428),(2769,16860475116164),(2770,26130208823853),(2771,6626779844909165),(2772,16310720350852),(2773,24202298039885),(2774,47277458000),(2775,17350658479828),(2776,8811240487490714),(2777,66968766),(2778,66962113),(2779,28397534733338),(2780,56982706),(2781,62215818),(2782,21247109770),(2783,8777842688101001),(2784,16247378778764),(2786,14591109419604),(2787,8742584216537224),(2788,4511883240118263450),(2789,24338846343),(2790,4511425704489997978),(2791,38403325454),(2792,31863167139),(2793,32527967893),(2794,8597930390147732),(2795,16310720350869),(2796,7472512729432210),(2797,34154043047),(2798,8918438029644436),(2799,13288137380512),(2800,25548639378),(2802,1201809851444485535890041),(2804,16383609769102),(2805,16860475116173),(2806,4259643309197170826),(2807,8423313525250184),(2808,30254930592),(2809,8952249468354079),(2810,11759150581194317),(2811,1951464593711159725300250),(2812,1196884210772582195092130),(2814,44849469983),(2815,12956178769547824),(2816,8917412483279508),(2817,7330260584044680),(2818,26267918594591),(2819,13378667734677589),(2820,7516303142908893722),(2821,33348244198),(2822,30254931616),(2823,51035564077),(2824,66974958),(2825,137993),(2828,38417498655),(2830,21600898939930),(2831,8330643008031),(2832,24337793157),(2833,25854794033705),(2834,16244123404333),(2835,5912387944550011462),(2836,17077404213),(2837,2356472129889051885082),(2838,1608632052942166926068793),(2839,11971017158466121),(2840,31865280709),(2841,15147331823749),(2842,4584574277646329908),(2843,13216719884864),(2844,66450133),(2845,17350784018611),(2847,4476742142290463),(2848,8743633054239),(2849,4042486453815492111),(2850,108053065),(2852,33870135361),(2853,7444243552911244826),(2854,1192226515980019472881804),(2855,6678154329626),(2856,8602976813599),(2857,30249382431),(2858,47270113309),(2859,55851638815),(2860,1970381945931531252151309),(2861,1533515124549366804),(2862,1668150491027873958476314),(2863,4439966383031821007),(2864,51035566677),(2865,47277458008),(2866,8605527999038),(2868,4406030335507504),(2869,5666592254505270810),(2870,1155122680165150768666),(2871,3419215024897562),(2872,10255467822621),(2873,14041353605708),(2874,51035564117),(2875,12955422050521648),(2876,13237654550506025),(2877,23381431069204),(2878,47277470305),(2879,8881057708411420),(2880,10620255770),(2881,22006489960991),(2882,11765545120865865),(2883,4584329439033518750),(2884,17413589785257),(2886,1659615914115740684),(2887,8606197258825),(2888,51162429513),(2889,6204150617763885),(2890,4477021452532756),(2891,13483945434861656),(2892,33885114028),(2893,56722089),(2894,13217940406316),(2895,1750638092752010778),(2896,4406440633842202),(2897,8316455413437068),(2898,31854777999),(2899,4477020783292990),(2900,7157447942175),(2901,19536355278365),(2903,1750216430449094704),(2904,4257601499295926797),(2905,42966744109),(2906,64326293),(2907,910454486588717110880647706),(2908,4406441714936349),(2909,7261191864614940),(2910,21506583081),(2911,64831624),(2912,6764139852627999),(2913,16243071449677),(2914,910454486588294621524408858),(2915,2291251243923990),(2916,33470904480),(2917,34154062479),(2919,6662239900486277),(2920,15487970395295),(2921,17350251357876),(2925,4185544333147001380),(2926,9434640309557764),(2927,5263905602373962253),(2928,25412061834),(2929,16655527532197),(2930,30914203275),(2931,47276409424),(2932,9293627405898246),(2933,9293627406424585),(2935,31193129071),(2936,28367202948),(2937,4113944824244423840),(2938,16035841395332),(2940,4492424075532123803),(2941,28397937383962),(2943,3699591021072900),(2944,8881882334804509),(2945,1299467443392221702),(2946,23666706056),(2947,28507685469),(2948,32005739057),(2949,13494286078537),(2950,12943195449397),(2951,59095233),(2952,31051572882),(2953,21516592782),(2954,14388451425929),(2956,59081237),(2957,3970500136124356741),(2958,115420),(2959,17073763355304),(2962,25945996336),(2963,5263726725977360900),(2964,10281059184822788),(2966,5840507096467247620),(2967,31328406148),(2968,16792827275317),(2969,31316856463),(2970,34290916542),(2972,33482459829),(2973,55388296),(2974,57611174429),(2975,92601887),(2976,163905),(2977,34290909813),(2978,4257778537478040204),(2979,34290913505),(2980,30922330279),(2981,221761),(2983,65089),(2985,13288242442288),(2986,21594709189661),(2987,21594709187098),(2988,21594306533917),(2989,65913537),(2990,65389249),(2991,34007771808),(2992,33356365),(2993,1192337413392882056915111),(2994,17139651133586),(2995,47270115405),(2996,65371314),(2997,20080727443981),(2998,13012186778249),(2999,59089055),(3000,34290920677),(3001,34276206738),(3003,21516590219),(3004,25276532777),(3005,8606197234196),(3006,54362783),(3007,2338007311236588992674),(3008,2153215047963650642052),(3009,34290096299),(3010,4476743348157488),(3011,115369),(3012,2328764795595381860894),(3013,2328764795595381598750),(3014,83919405),(3017,3465391293261224000),(3018,33467744403),(3019,10631117541755918),(3020,8744182524478),(3021,25276505643),(3022,31993189542),(3023,17349179200204),(3024,8777846450663621),(3025,47277457943),(3026,22015885209648),(3028,25277579309),(3029,8636212652909736),(3030,26335950428701),(3031,26336637245981),(3032,17076607517),(3033,22187944069),(3034,33477995189),(3035,29035407493),(3036,115408),(3037,17137235477663),(3038,34022485173),(3039,47275885148),(3040,10036289818900542),(3041,1173569424513326920724),(3042,33870134849),(3043,4566454200288515226),(3044,1154290462286006700283014),(3045,7444245549811274781),(3046,17139791915668),(3047,3876132708717076),(3048,171823),(3049,13285583821964),(3050,66944166),(3051,65391784),(3052,34287992991),(3053,2292126612279557134),(3055,12117486934061),(3056,14254899285201924),(3057,3417359192702493),(3061,8316453933619245),(3062,13490522991125)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s38621,get4 s38621 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s38621 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (packedGroup 6 0xa88e0e2659786253a3925dc912a3ea5baf3838e1659d836a3698d9a265aeb6561912a3ea97720918d06197aae26eb5677366836a5ae831e59d96ff1b986ea158866559dcd9a0da869e5ae46b30c786ed0dacd9a1ab865e0da86b24f082a22d9970e2758dbab2794b9585c88259d4e87a7b8dbd36ec30672046b39aa9b060da86ae19c8dba4ef932a1ac8f3a8a4acfab2993b91accd9a1ab865e1ac4dbb19c9b060da8d9a1ab865e3a194b636e8eaa3f4a23223facc65c28b670c88b6536ec9ee866a28a08d8d7e0a88f1618fa75288d8a1a3698d9a2658faa5bf88ae3dc843a04b89b635f899636f8dba2e9847a1f096165b684ea6dee0b62094e8727b86720da8d7e6dea19a3c5a236baaa37636ea28a9d48223088805e3a183616dec67236686ae1978f2e1acc6be1ac86c16c9c522772436b6c183696c5cd22258a1ba0d7503f1629bb10dac36a36686ae197903e2308cb66c9503f78486720da8d9a1ab865e36989967cb861240f94364dc8d3a3eaaba618186b287283fa7a8503f7cb8d9a35f89ee6c58dba41a8e9e40f9b273419f8d40fcda6366899640f8fa96c5c5a61639b0f936a746baa5b07289912ea86a7096bdcb161d855df19d933d3d8cd728948f61561cda634e912a26b8a2625a860a0a48b1e03da9c144aeba61804fab257a125384c30e0be4dab024ade92d9c9963ea436b2d98e160da4b6736686721ab865e7cb86b244a8da636a9e862d98e0e182a17e0feaba6751859e6ea4b677a19f4a6c59dbe0fe9d4616785866eaaba67bc436b36686ae1979f2e1ac912a3698daa3849586a3e836a0759c7a70485166fd83fa17c95dd0dade9a778851676685f2799858e16285867a79b7a73fa7a2ac7836a1008b65561cd9a1978da636a95867a69b0614785227789d9a0d1aaba11485f20e6803a7998a9e161836a73f55df6f685867115587366865e5779b265619e2677183fa17c9d59577cd9a1978da636a95de77f9af61459afeaae8452124a4fa6c35dff0fe85f26c3daee1619b0d577c51e148958676283fa17c9ce61619dfd561cdaa15784511accdaa1ac95867e284fa142a6de78b55873859f5144ae6aa9d58d9a1ab865e35f912a51d82a219c86121509f163859f2679c867271386b60758f2a9f39b1144ac29e1528676366912a1849586a0b89ae25aaa2636681965778756beb512b19d8d7e7c5912a1ad8e163ca9f269f3cf12147863d771c5121479dc5561c61256195f99f2ec9a2fc678f3c48f299d5cd9a784944e36690ea43ba70b3698daa26b8a2625aa476999a78abeb66ab36686721a986ae1979f51784c61636686ae9aa5b1714885166c5a8fa78466df117811e6cb48bb22f88b99afc676b34492f24b8601992cad61cb66272c683a20088c31981c92e18165ef1098b4e08565cb0ffa9c1968c98e24681f607b8a49585d616328960d94fcb7e30a652724681e607b8295948c0a2033558335195817a5c406a6f4087021ade12b7cdd62b75e0b26a88b226395da1cc5ceb246ab61631c3b2015859e631ae4d682c46211b9a768399a096a2de966a2847a7785a73b499a7211a9e0969eed2679f5a5b696847e121846a73a5a5b68f9a5a1199a7968fc46e1209a3d62dc47e12198b54a1d2865d44adf2b7ada5942ca6629a8c258d4c9428d464af08da9c56d5c29ea0b52874a197f567cec221aa4f633d899f26d585a26eb648b5cd870e5dc6123309a15a84863eb1d992918dbca422749d71884c72e9acaf4186be6c290560ef274894e9e3a5ed7f3e25e97b5fbb328ac5d6b1c70e6b150531a190517edc05ab7f5ba32239ba13efc6763ef529301c92917cec04ea645eb30c7afa5791cd3abc15db32adae592decd22bb84abb2ae8b7976bc47eb6f5b532739b51768c8beab25d6f12aa0ed74fc3de76c5d2f7339d2d74ccd2276b5d072dfa29965ac0c665a5ccf16dad9d730c9d6b804d4b36b8d4972fea520d65c73a96835971ac4baa8747b3135a8b9049c1261ec4ce327f8ce16e8c94694f4eaf2518ead6b3c61e9495a4b284abed686c87aabe40db21e80d9651c95e9af4d5b2548d5964fc962a55588f276a5a1599c9de9c2565b2529c69594cc72a37a711586cd262c39d652d9cb6634352972759295516c2a6274ad3d4b4e90293152b319386521b3961e14f9c414a4cac69b7832d4a0caba666525f497a7c2bb5525f01887ce054525b16f822e82852538548b91492dd320f39cc148fc4821219a193ecc9fe3ec52377ac9ee147edd361219a492d3cb4e47eadb60ee83ca7414b4f48d8b4e0f483e276852377309cbe0fb9ccd47ec3aa0ed9659474d9da0ec9d41471cabaa5a51af6b39fde1229d6d45fdcb67268c3e72c517353694ce32894d545aebe227da9e5455c9d6972514f1a0a48944ec96a0c28295447d35209a51033a3a419409c95eb4d4f9744e92f13cfc92694b4cb32d0854e31c47db3e5907e59942b799f8f923dd89ea1e38a121c3af9e94882b61f64c9b0a782e1308c9f60c5a069) (packedGroup 6 0x38269470cd7a0c7864e4ac91c27215d7f09189e2813a3d574dc68e779853e303a87a7aa5cfb7f0aefa709c35a9315be37779cf96f4ebc2182822aab45bcf3c78f163ad907aa915a5b737ab7968dc37a78f9a8d1f7c88e1c387dd689c052709523fa769a2648f9be211f9a35689dbd2b589a25470c68a1a394bd35ec31e470869a35e58db69698d935ed13a0bf81ce35e51c31a691c16e5c2a273851cf113aaae04882f5470e2b20c7864e0be82fe0a69bce6e591ce4709ce33469cdb363843e1a3915a8ee5bcf06a83596e7c94e28d5b970c782fa0a6a8a68ac864e10f9b965c4970a363868e456a5cd6e5c43e0c7a162194844e0be89ba0bfa812193a4c64b481aa6a3a86a025908e0779e265e49e416e3c82622a5b7f2579b77280a5366f39fd969ec4867765a131699aa9683da0e11a847a6df5a0f683846e6845187114844e29a918569cda7269e5aa76f388dd6a4c46611b9d7d69ac46611f9a7d690e862744590b2dfa119636da92636848a73658db690847669a58bba8c9ce211b9d35619d8ba636986563ec4827b99b8e6e74fc76e58fc66d758df1209a9a1619aa5636d8da12098fa1619909636d8de16198d962ee9ce6dd98ba121989d6ddc58612298f96dcc96a324a1a16d2cb1e9e28b4d164db4a6dc9b761649e616dcc59e1619b716d2dcfaa4f9b49a18ddfa11c9a95a16dedaa14c48a6a55cdf0049cdd852c1128525bc76979d1211a9cf1496c8ba4965ba76f19ba616885a66d75ba76e985aa75064fb93e8455779c43e1a39de5a12caee9bc684384b844da0de892783846611b846a7509f429dc9aa97a9c4027a9683301f8379a00c96a86867ff29a8451777ea2e777525b49689c19fac78e6235c9f14ca88e120847e6b65c8b7279c8a1d99c95978ca6697867e372c86da7b662e72b68b5d716cb0ea70a2e56f7c69ebea4ffb6f78ffa6fc5bdf9f89c5a0eb9bdd9f8c3b60f29bd53cfcf3e92567cf08d905d9d5c9f6294635b34590098b9e0262da61cb34e860a83defb2a5c82fd751c2620a15c7f2c7a9c1713cb3e56f5b336cc9fe1711db42711a2e68459ef1711dd466d0dc4e7118586163858a71f9bda1769b417d3c9be266a8017c5ca7e83d5ef37139bda1679b41751dd46b98a0a2005a1c9751c092ae98a6e0e15bab7c59d467bc85a21679f4e8459ba97bcdf1675185867bc5acb0a8a5f16b0e8120bfabc238fa0d16a8cd2220c8e1d6a3c31e8d65a5727f895a237596f65b9aa20f783ea6959a8e82d82066b0876a6b2674799881e2864670b0c2adf20be66df8cf9ffd9a4c9d2aac88929a463e70c7aa6558cc9fe58c63bf0c780f6159ade61088ada10c5df326e899a05c889e06a881a020820d742c79e8ef4d8703b82852ddcd862dd8dbd6e8e3e631851634589ba16a4da5a7429df211c9a91723c6c23ca8f3a896a29272366af6ce8605761c5861639d85804e012ae6525f122925d9aacbd62096633280ac0189bc2a619da26d8f0ccae407556718495658e4c9ee9ab63770c3a191872c5c6ad161bb2ad80661c661272ab83e666658b329998b1839ccc2323603f28188217d2c95a1ce5f270149a3670984726f8501727f90157c0c95a24d5e9f27fa4ed799cada1058b61789ca062065e132b984d28395dff2c68b61778ef460b7462f18ba88175aeea675a85867c05dbf7a89d5b6cb9cff13f9dc916bc24616b5c7b05d8821704c68a6c35bf70a8a875099c2669374fc7750858a7494fab0c79bf5369c89280faab12d9dc92b7d905520cc36a0c788320da8d9a5bf48331a783691f5cb6a7df436b6c18d7e366836a20c8fc62d99c1236989963ea895eae987d5704eae270496b68c296b1704dc12867893e2519779704d76a8f0976d1f5c9963668da60da88323f1865e2d9aa2a34e82a227b89ae2898faa08d82c68668fd271e9cfe48487d63249c1223747d720c8fc636689ee0a889963698faa08d87d60b15cff27b82a22658d9a3698faa08d82c68668fd271e8ea241ba3a9704dc122c7a77a2bca2b571ed6b6b3e96b1704cfaa44aeba61814fc744a8fc66fdc69e59ddbf618d558775c8a3544ac31e3f1c36a4e9899620c8fc64f7a7d2b8e93d93f1c36a42b90a69c24e0f86ea1a120ccd9a20c836a4f8869e20c8d9a0da93e218d836a36688324f89bf636688320da831e4f84907243a6323f5483320c8e0e702483336688320da8e0e18d8b665df48330da8d9a20c94da1a7967620c8e0e366ae6a54f894e0a88da62658d3a180aba63eaa39254a48333838da6366899620c869eb9a8d3a180856eae98faa366912ab2a8fce3c48d7e70448330a789d62838e0e59d836a3698d9a26d8d7e265922248a958619ba70a5e1894e8e497723ea82369a58fc668c8e8e21b89068258f26326883206088625d85587366836a59d8da6265a7325dc95865e1ace23ea5c131a2a015383ce16383831e6fdefaabb9a17e1ba822a6ebe98a0a1512b253893e60b4e0f59d836a3669bae5df8e165618d9a3698e16)) (q (packedGroup 6 0xa2c856e0a889d60c7a436810a36e3fd8fd286682c608d9f462daab8a72a636f60b97ae3628bba25288968db6043523967e2a8a0423fd6437431831e1a7a17e8aca8b215b8d3a31e82a227585621b7864a20c8e222c6a4363fd8fd286682c608d9f4691ce9c20a16437275952660b97ae28ca0433f38f126ebc68abaa570716e9bad431cafa81090c60c2869a90da91207786e9431e47260c8ff63f5a4be3df8fd288da19a25389d60c797b62cf889643197069a69836a999c925a1669b0c7aebd431c2a28a2ad6e08d890e431828591cc9d69219b9254964370c7869a8789cfa8be89ba6a38172b8d610382d84e1810e1a225a831e810a1c644e807a44ba101810c31e967896a2758d2ab4da026864ab7e031823690da48660d97b6936a04228c6103840a69990dc2a2275952a53a946a2528a322d188963f48fd6866a23692f82ce36fa43604b8ba6544889e20761a325aa4728688cc2a2068b325a912ea8a94ada20cd2a91d896a0c7ad368649c5a44a5a2710f9a25a18efc23bd539f152939da15cff69e7c68a9d7cfce3f4a68f3c4a19a986e236088659f3638d8a60d655b91e952d715c6721a39775410dc563cea29259693f103cc6a634ea54a0c0904226c80f20968792a8942fb0c182fa26f8e1d917c19634454af1a7896a9c19aa13d3d52652b854a3d3645315286821b08f2a3cea25a8a4af7e9555c8f60c9c8e60b631b18586c93d3cf4e3fd62f78f28c0e60c62bf59fa3ca5835c8f1a09c8d891e68e3ce604f2b68aee35c5ccb0a796222459ae7b5b8b3e5ca57e37baa13aa1757df21a83595f6c8969e657d7866a2360b28dbe04bab4d5f4dcca41a574326fa155571cfd2b2a54ff19f854abf1540b9569621499c1669144e6b4e4a1865074afb2be92665d0a75e0c194fd2bed2665d08afa5f8867a39a97d6363940ab8382a2be082c696b823686497d949ac25a6a3526757194fe2be97e249997da3468e6a5f5ae0ebbe9792917526757194fe49a92665e5c69a9c256478c6a25e28c55c739a97d62be97e292194092bed5c653fa75e5d096465f6aa6249a92662de869e2be564757194fe59197de39a97d6b3e8fce3f4a2368668f12502868a088564757194fe9d7a2b25d055c7571a4625f755c739a97d6591974257197da5028ff63f4a2368668fce3c496d319c8221591d26a499a855571d5c68af9741571d40a1a9a17a5f78d8a39a97d6348a2f6596979539ad5c639a94fd571d6465d095c6ada97e1571d40a6b997da59197420c989669e797de0a5a21a1d295c65e58952891ace65b4a61a5f488a2292823603a89ee0a78d8249a9266093a36a99d8692974907a8668f160b3863e04b843a8135ae759197420c9a79e5f7a5726b9886e22897e25e5a59e5f4679f8fba8a653fa75e5d0627b303854a89e675f59197d619f854abf194098e3c6aeb2956470c889669d78e6a53fa38e59197e18e3ce6a53f8d4a5f6a38e0d7a06a19b8c92271acc939ad26a499a49a5d0a3ee5f7a1be39a97e19d7e4965f7649b0c389660a5a30601ea21986fc30e86f9121088c2a2baa89ee937a4da9d4a40e0885647152a49a5024e6b30396465f58e6a2598316150874a5714e6b36096465f5926a4998e69591cd8249a926619e8e02554908a5f6a3464abaf761af95c618496d139ad64639a661b22087db1d1a61a1f65c4f71395f99b8cbba2ef95d16addf76754848a6ad59af0ed99ad9a6c69a931659f1d18d821a581969674dfb91f905536ccc0a36089e62ed878e37e8f7a4158db18efcc129a65f1367b9d620f99f7d7bbdabe7e1847a78b5e63a06879e8465d87587a869747de627535cf77619eee74985a27c45a476919cf61219d1d7d1c31e934503f40f9efd761dd8675085967d16353ad4a79e378611b003802205f604f264899a04a604b7a89a7769d9e2d801c5127355ee77b99dfa6c285127695ee76cb9eab13d9e2d673d9ce7509d120fa99a5673deaa67683d26735eab0f7a6e1798de1a1199e8d788c7021c1885a0d65de74d081965085ddf044a13a8188de9776e75e0e0453719385364df5d37276a351705cfea2e68de96f8ca023678cce379403700da9e16aec68a1a395396a2ca12b045a7711a9abd62eda8a62e9a7611a9ab969dde2262ec48611b9a75587c032005817d470c8b2be34f1b584961e4dfa48651f4ee373c9a927444e0b006803e09a4d7b091a3d6812a86517dd8ba6f8452b705864e35e91c214da8a6363865277694b21a4843ebac853e74d8c0e3c68f163b8907a149852a382a5ea0e38196345970a768a3be5ba860625aafae288875617d5ddb14d82a24708d8e35e831e19389d69219c42153945e93486ea08d866ebe15c17470868e1b3831e721427f09fade224d5bcf1138452008803229e8a8a0e8857e17f45374708d8e35e864e4ca82a61a4853610e9bce18f45374708d7a193932a1a482a6363831e10f863e3c5907a7059c0614d9356801ab264ef5c170c786ce70551c38ac91c14acc026) (packedGroup 6 0x1a48d8e0c79822ac9907a4208f16406aeb259e97aa9e6aab62cfa3d2763a49e2e995e65bea4d2ae58d020939e51455c7821908afa27a8d8e455952a2ed8dfa36f51570c786422be9686bae96862599156223910a60b8b3e5e8874a57a510b36389ea44257af9ba90555a1e48636389ea609910b93a8bb6442515727a8d8e5ec97ae2ed8dbe87aab251e0e59e1e0a2b254b4783967a8a61908afaa2d982a1a2a1a2224831e27a983228f91562538fd23f581824a597b6866a4be2cf878287680c65a18286158a569a2de2b2967c31e0a886422be967654b9836967a69260a97b6223868a2edaab241590663c48f8e406863eafe980a228a57260ca3d22cf84fa31d57072538da559dc31e31ecd3a1a78c7a85fab6659d86ea5c186e59f9ed22aac679b224888e5ea66d3303a7e5990d07a4208f723e6abe9692d0563049a4995dcd22926e926a7f643718d869e1ba8bfe14c8566ae28c658bde47a50f61db0a8a69d840e65e7d84b071938a06337aa7e2f58b0577ccb0235d5bffa769abd658eb26a92907a3a390563c58221190dbfe1ed8ebe658864259e864a77c8d2a0c7a192809aeca08aa0ef18195b291d5df31ed8ebe50c9962190967a194982627b864a5be98228ea90568969df291e982977cc64a3ea46431ed8ebe19096e66085ce3175a801190c7b63af94320a89ce21ed8ebe50c82a21905ce37389829658dbfe6585d671a69fc29265c577a886d67d4596365887b63af967a50c96e67159821723c2a227b8b65715c2a26e5982a190cd3a1a7a2b2180982615b8d8a70e86424155b43363af5e91e59630c7aa395e8c68e76356e70c79041577d43eac99435561df2e6ec903e16994af8289f8d431c9d23629585410c96a8098d2a8649d6635ba1166584ebf2be872252b93d65b9933e57782a63af9436253a442431936a50e904218593b6b449392462ed66b278f2a25c8f12ac34ebf52b93d65b995de4cf8ebe433854a516943aa2e91895b9c2fa3af54af3af90ca433a2b250e89d252b831e50d93f2225a83a3f4a236724a4ce4e4aa664ed4ebf3af943e5b993d619ea47a422a3465e894364fc889646357a359f92ae4ed95664da56e73af943e363a912bbe8182507868e221afb64fc4ebf50f933e0a986923af93d6876aa4a3ef943a3ca8886b598e693afd3f22258ebe4fc8692868943697490823e6a79a917853e39a50c74cf82a65778d8ab364f4fb258fcd3afe9aa50e47232be8ebe1c882fa4318f4e0c19c82197967eba0854a3ceae7a723567f28a912ea86af75431d0c61a98d3a18389d60c1a21e0bfa81206a835a8da97a228f8fd2866a7be8a2560f2f88d9a98886a628181760c1a21e99082fe30c89ba84050c73d389d64318306887844e5839c2e10f967d583c306887844e28a896a44baa1abdd92ae864aa8a196960e08a9b41431c9d60c1a18630ba4367209cb619586728bd96e53d3c9d647f920283b8f4e0629c561a9918a366976e988894e2ff8306431a4c699082fe28d9df20608fce5caa5765d55c575dd8d8e715af5a91e60ef0bea0ed9a3c96a35c829256c86095d0d74299060ef5dc89d65dd90c6303a47a83b907a5dba23634aa6d28b04f4f3d386a685e976e3fd8fce3e38d9a9888bfe1a9830686190c60bf975606088421d19729840e03e20981de8404f4f5dda48e2758f4d59fd68696b967d0bec6a634e82f999bcf2a9a38f2d8afc8fa8ee560f196af5258356e75b9a247891ae81732cc9286350c722597291c8cebe1c890c6732952a19c89d69d78a3253a5ccb3af872253f90c75dc94ce1a289d69d78f4f28c97291c8cafa3af90c628982a22758a063668aa63d3918a1c8ac9ea2d472373285820a889d6533818a5db8ff63f4a19a0b282c604e972a2cf88961a28ff63f5a4be3df8fce825894e2759622a45891609b87763538abe1c85ccb0a889d6732a8b619d904eb59a2bd732d6ae732976d462ca0625a912e7bda41699ba4221968b023308bcaacf4f4f2be8ebe4318a263668a062a98be2a41a8ba3d386564628b32549518b0a889d619d918a41382ca1b0812e14c84ee139a0b62e788253d3d4fe3d368bb44ba8b9a41d0c62898d9a2818aa647f94cea2e976e3fd8fce825a6fa065a1865d55ccb3fd8fd63df8fd28668fce825894e53389d61a29cc9a2ecbe2281896a905a42299b8b02335a1aa05daa7a1e88826b5a8291a2dd5265238ff6a20cfe68d1af198dbc99626d8819462ce8e866a0963f49189810e81e08450c7431a0428db952e523a69b15494998dbc6760a889d6921904eb599685431c9d681082a2431a36e96bac9e54b50c7275a04234aa436431a2c2324a22a415906a825a29292888fe252a23253a643705d8be28618d2a25a89d65e88a3e3f4a19a8a28236864829207fab7e207636f60ca4865496043533a4865dd50c760da48654a4ebf431a0421a8c30a1a88ebe34ea17e31eafb283d839a8db4d8708d8d858dbc30a0bf9cfaa1cac428546043431869e85fa2b2))) (q (q (packedGroup 6 0xb282c608e8242041638b19d829e0cd89e2891ecde60e4107362829e28689e222b8f1688d8f72baa863e88a8dbe041836211ea861875c33654c953e24fa33eb314ebf36286760a7833627897e624fa4a289ba4e651685423af8fcd868c9e222b953254f9506283893e9288d8a0a8acb9865c656a015dff3628e8517ae19a3c585e9763cbdea5d5c271c394f16d5c9269a95b0733c8bd68c85ae71958db96a3c93e4574eef096af6d19ac1961d1888219a4e8319c89e21529c8eabc8e822cc8eee6d55a4b220a45d65bc54a0a7ad3d60cc1aa709582f3cbae81601cd3a1a98609581c2468a2402700996050cdc9b20cd52eb29f980535dc66e3324ce76c1a395332cc92b3249b3348896a35d9b160c8ae3a2658d36a9ea02502fca2602f860917ae23617a40bf02fa6228e289ae0c0cb1e83440bf1a98b1aa5c83a20c080be26caa25110c236031a6610cde6de0cd436b26c82f50cdc4421ab83366a8866e0da896a278a476a008d36335aa7a94e8291110c3361ab865e0daa39634888c21529ea291da802b1d8ad2181840a77f433725a8d22bde82fa35b8cca339833654d92ea4bc82a2b4098129b09b063864337348af7a152833611046fb080881d0cdc29e28689e222b8ffa08e824219fad026d586c2061818e3ca8f2e88d8b763c4829e27888ae362aaf29b383361be8e493fec29e0b1a19ab2b4eef5448186063826e090a511110c5822788ffa54da1720a886722d98d8ab348f2a3cbad1a3a18f12866aeaa18fa28a110823a090815239c8eee0d84ffb25a92ae0c1aa828078a762a183420cf91422d88ff9608c246a03580b875a4a1601ca8a30a58032f8a3215ecc1aa80357a306aa50d5e5cb4631c55df9e3aea955ed28e8a2554b24fa33e928549b3a3a19a3a88f123cb906ebaa86be1b0949a88a551319d829e0b188b66c38e8e866a0963cba2321af86c209b949b155a0bd51cebde06d4cbf0658cbd4b0c54a2248c7131bc89231b4e871528bb63a14ebf82fab6d384d1222668e1106cd63a06c804517aeeaa17aa4d91e0c6421e08e535db8e521528ebe4b0949a60c546b1e3887a27a8c0e28582a291e8d8e99052c30c38966865982e36289ee0a8a9528d08afa5e598013afd76e5498ebe89e98313afc54a259a9520c88afa865aaf260b4e531e0982227586425db8ebe241c89289147831e095de190aca62598322bc389069258e528d0ab8a2da8c2e9b49fed241c966bc38906a8a8d3a185861eab3957a8079469241c54a241a3ce41b49070c8a9faa548afaaac890654a4e5354ba9522be89ea54aaf7258288a25444b330a78676b4647831e095de2cc95220c192c22be97aa9e68e5246397fe60a81aa1a982fd4b0c67215292c2579861e1ae8f2a896a47a0be98294b0c30619c854a4ae92c2190874a24e97aa2cf96165be8616552947260aa7b61a9960e92d56170c1874a248a4d203da21eb10824e931ab3a01185f206880c11e0d5de19080d62cc829e4b092ba19dae829108782152a27ab40a27ea0b8f2a3cb8f32579982660a97fe23f89160608f128668f7e03d97a22be89ea876967a58596fab6297a95e8c89e1e7a186217967a1e4a3e2bac55df19095de5ec97765e889fa259a9520c88afa292972a228962e5d557a319097b25dd976a5e88ebd5ecd5de5a395de190976a3af97b23af894ea138fce3e38d9a19083061a9a6220bf8bfe06081aa9fe97555ecd4ce035894ea138fce3e3abfa5d5a0960a78fda4068fd692f8f7e3f4a19a22489d6366a1da9be868a0628182a45929624597b25668b42151ad6e3538c7631c96ae3248ba62ff865637b89925ca8b6a218877607f81f21f4996d5ecd20247f80f65859ae65ab56171578656ab78cd20d9839a2f384de13ba7f22e781f23068861577d5de1909616533977236282a227ba9528d08afa5d5979721e9a4aaac5617190aca6577c6425dc976a5c18ebd433e19a3c5a619432eab2ba5906d241e34260196165ec47831a2a66eba046431e090ce43289064cf97961e094361908afa577943aa29a2b250c943e5e8c9ce224a529577c7821908afa27989064cf90ce75994329f993f1241d5de8688905577c782241a8a650c86422be889227394362538a363f3a25a8ac95dd241c31e1e097a225a86422be943a279aeba809a8b2b4d94324fca79a031943e4da894a7b5a8222d189055edc5661bb57a31e0943a1e0831e36294361908afa2ed89e636f9056419a25a406a43657756ff34c860157ac31e57a56872d09d8d57ac96aa9fa3a2a99a46e62cae72a9ead7d53acbbe2a85157a86a7091e0d156a2994ea1e086422be95ea2248df61a6aefa9b48c2e22a868e7e755eba298d8e0c2868e91e907a3c5aeb2a8f967953ac6422be9156a2987828ac982a8689832253a84e3f38f8ea44aefa5ed8182aa19809455c782340c30a1a69cfa6a3825a5bf4783455a8a61e08df61908afa340952295690868a49ed653a4d0345587821908afa868a8a69218c0e4b092ba) (packedGroup 6 0xdad5363af95390afce0a06ca3760a78d2225688b2a89836a19dad02ba0854a6048f2a3cba82e1d58f12866818240b80f658f82368a282be8f79cc204baeb2227ac062a8436b38281b268ca3761ab865e348895a0da95b608da19258f829215280ea07e8f62ad1a1cd0dac9ee1ab865e0a799d219d8d8aba08b6608d8f2e584a1920a481fa0da637754d89ee362854a19c957ab348e8608d8c9298d95018b4cc12b3b6073318a596404897a8b45a33a3d81b15eac236571e69668ca19a23f95c5544c23658f41b30418e0a06c89d61c8996e9a4952906cc1063828d2a548982627b951225a823658f8292864a74657997aa07f81caadf85562d1aaf29afad522be8c925ff881e35ca2767c140b30c389f20a2a37622c896228a8d2a8f6912e864a02681c825206c9b3a02cae221816377098a37592dcc9222d858a97c645f2568ceabe46047324a2ad21dc876811a7f9608d8226514e0b3828a2a917567f1c2877d382d67e382569f305969ea52645f0c1a21e44baa1a4d460479968a3d08cc25208c4f772248a3e3f4a19a3dda236811641f1449e2d8fec5127726047aba8c922eda04636f62df217835980de53680d6047946a3de1c2a0456a2c54a31bcbb631b59d355e970d665c346a1756672568cda90855ff2f499d155ec9ee55e5313278999520ec2a23639a8918ac94221c88390cde25a963410718a89660c881060a3823671b410718a81060cd931255089660a789e21aba9520c892860a3823666597c94c4c1060cd862a278931209189660c3a28a3a8906e599a4966114a13284a6894c4c336041971a4c3931618a8966807462bba7810618a8336278983e95397194c2c99a8b745df17785e13c3c65615a462bba78336041983e0a8893e0cd81064c4930a16089e27ff8fce3f48fe6825a19a8d182ca0b1824208e95fe550ab9e88ca26e19d80fe09c915e3908f0e18a55ff04183364c3931658595fe150a1718f8cc926d4638b222a41d5f5d642182563b82f86394e7c56e8ba4e0b0c1896a0a3829638280ea09a80420aa4e831229a290dac2a23c5ac3a5f541b328a963a06c836a01147bb360ad7118ac54218a4107041a1d24e78336ba7854a27887ba24f98091eec7ba5c442ab28a896a0c1aa8a3a082aa9db539f9b781060cd89e28e2a3e26ae939d8f8ccde1ab953a15286aa19f86c234a8f2e92ea68d8e2c336ba792fa4c0af758bad6421816053096a0518a8c0de0a56053195837217b40ef082a052b8980ed870ca068a8436b0daa109177e3fa177588b226a579590c9362c7ae914adee9e61041070cd89e22308106a5483224adaf0e864a0266228236031a1c2590a101622c322287a3423a052b7041832227892b636082a219ea19208da2ea8a252b70cd81068e28322a5489e2bc3a192809823603195126224e8325a8d2a59fa192bb288be08aa6ad041c3360418e8225aa38a19ea802324a3e234a8d8e19e86ae4ada43715ba9958f8c9e254d893e457901e15582369a994758f3cc0e5924e833af81070cd896a27881066109ffe8e28fd23f99546866a34619da28a1b08236155a6a658041078e281051f8db7293941070cd89e28f387e219d9512090823a526a74e04192fe4bd8e81041c93e7ff8da60418fd18f3e6de54e638b0c1967eb245a8ba529a8a41e62eb3a3a19a3c4a25a3cba2e98b2c9e232dad4e9c761d72d88b4d870d7fa580954a5f36103542947655294f571bc54a1a08e9e8b286c1665e1c2a71588b543947a55294f960be76623456ef0e684255b6cace6604ffb586a9c13afcc0e1a08d826654e9f303868266543370cd87bb09189e255e43373af83360a88ffa27888ae1aba9520c896daa7e97161978d8aaac916e622905641a96ee3c98e9e228a74e1ee9c6d3fed82e3fe9dff091a7413fed82e0cd8ffa3af89e252d996f19f996d60bc3363fe8ebe5c295324a3c29e4a3a419608ca06600865a3794ffb9188ff95a3c8328554ffb3af83365a38ffa0a7982e866a41a53f97095a3cebebe24ffb52d9532608953d3afcebe5a38ff96bdc9662898322b8e9bfa0a5898e26580de24d9af63864ffb84083363afa1be25989e20c8854a0a382363fe953e541867277f6103a548ebd552cb469e04cbf387866e32f4ebf3af954a8408676278a1d624fa247152915d875cebe552a10219d829e0cd89e24b792d65f9982e866ae82152a28a9d38f32a0ba27e08e824204da4be06388fe2448fc25ee8e561c3888e868c776032c77a2d180c9840c33683d89e2230950654c893e92882a23f4a19a8a2a69e08d949619594f26d4870e324a10217b554b3af8d9a2898a0683d8aa60cd8cd234eaace278954a0a7867660ba19a9d3812eb378a06152ad02a0b980e060889e93ba3f67c1554b83d8336278954a54c60f734eaace1a998060c182fe83d81aa0d696153afc2fa8758336278a1a20a78676891928e286829e36289e222b82ca0b1823a60bacb23af61d70be87b6875829e16089e219d982e8e2a19a)) (q (packedGroup 6 0xd681aa72f498702f86ae2618ea608586621879f2d261c0be18aaab60c1a21e53f861e4529142a3695e6aa98286278af3241e823609695f281588d20118656324930aa2242f303dac420119176157ae0903bc62a1a080be346830603b96121859126aa9967a422895e8d1874a55a821503bc306887862a1a08a1628a80be53f861618791b646f96c655f93520a88d8eaa9895203d855e1d2a4d25be907a421891a08d91ca22b89e2bcca19a3c5a0560e689860b3970e18f863a233a9c61e2812e10e856e1c296d603b95deadc82f298354ff8c980bd465c24e15da8092d9cb665bc82fa2d9846218a92fa4c091960c19c8258586ae196519718a86ae02f853a118856a57d861e7a051938b384ed2d9d5562d994fe3f4a19a275a28a08d830697196192d9d55653f8fe68d18fd286680be27581b22d991928a282360c1a4d23f79c827198782195861e9019601464d192465a172585a44d2d9d4fe3f4a19a275a28a08d830693486722d9580b324a385544c0be275894e6024b6702f89d625395122d9915d555d556918983516bc9e202f894618585ad60dc62a5a498366b9971160dc0be1859835555d55683d996d608c012608596f18a80be4be930219c98424b2956a58595f5555d68e18a80be19c971261089ee55558370c19c65111cd96111863d60bc9ee8ea580f8aba0b95ffcd8270e45af32b85ad5c0c1462ef848d5bce88253f56d32d287754b2c0be3ca8f2e3c4a19a88dacc25b452ab27889ea2be527f2138c29495c61e890462b91a980e6cf862920ec946328982d18ad83660380beb8eaf7218a886e46394f518ac99a60386820c8a95225997fe962a3420bd835a060883a0a5a01e031925649f92aa18a92c920ed7025bc883a5b7583702f980e96281b29cd8781603c0be8e3896660d980e5ffa9520c8996e86faf0e0a3829608d80c6840596f25995464c6931e807971d041c9462cfa5d60414babb308b2a4158baa825ac3160dc0be60389660c8a4c2bbd58231e995d9604cd061979f8d603e58a06c878151ec74a51e57ff96280be06c9bf61e0497f25f91215f9c54a7b352d30c192d1516c676516560b27996095f7d12e85352df4b7af15219de22219561b1a9a1c9577ca069aa55b71219a3d383cd2a383525f03f925d12bc4ae85245371948535562c056849557b1f4a1b9347cd1e839552f0169db154acaae76b55138f280bd4f5c6424f5436b257836953fcff602f41b335081b1327c042aec46f71bd8c9d526ca7ebb15317299af014c3ccdabbf4f872798f8545ac8a645a42b721c82b5242c69224252df350af114b6cb4271352d76cb84fe7a841072cf89521df40bf04181b21e0a58a02f52bb4998211332c956a534ba31d880220ac485713da3590aeca2234f8ba102fc0be0ae88563328f77275a451332c9d606c996e550485706c983e89e95310aec1b202f81061e082ba275885625786ae0c186821d2854a71086c24579c8215a8f2a3ce88fa131a25a8a49cb23818c3e28f485706c930e4c581061e0860f0c191650aec0be4ae423f1c087065f740f3366ac22257a08e916a6c2333982102fc10606c878225788b2a8aaa2602f80f20ae823e275996e06c89d619c854a457894a53c423f28081b20a887424b792d64b6970a54c8676ba0854ab408f2a3cb8f32a0ba27e6038f12866a4be060818e06188fe09b87565ee860e08d823e98ca2aa2388e32333870a396a6c22a787aa218886e868460f0b1a3de27aab0e5f9a1865a242bb06c80f220c81061e080be0a88d3a2578e1e19b82ba275860e08dac9e27581b23dd953e332a2ad183c1b2571957a54f42bb06c953260e95b608d949903cc1b2041878202f82a234e8a2625788b291682623f782929a981fa078854a5908b6a6e09a961829ece0ae866e2db86c2413949902fdc0a5a38d3a1a9860e22c895ea89aa2a02f885603c549b06c983a27b8d8a1528e86b34a0465f94f7706c953e3dd95054aec1b2ba7983d453ce3ea7051070e5860535dc9ee6b241b306ca58a35d4dc30c8ac1935dc1b2874810638281b235d8d2a19f8dc26bd86ae60d8ebf90d9655370c10606c8e0a35d867e15289ee041ad8e1b0826e3ca8f2e5268f129864d7754a89ee3af8a1ea86912e3708d760d74ebf3af952d241c0f610c41b306c8e0a041ac7244187222758905441d5220a7910660a9b3e54851074ae8dae441a416b40a8029b297fd3eccc928804b6715095890afe0ce23a41b338281b20af94fe2d986ae4538d2a2568fb240b514f91d8d2a25688b2586a78a2c0860a26899f13ece80232480f60a482363ec9c6e5514fb38e48fd241e965a45394f93ddc9d63dd4b672758b6619c854a457894a53d4b673488a2625688b22d9854a590860a181866e15b95de1b04b6725680f60a48236a008c92845a39285f8f2e8a9436b0978fb10afce0a0af836a2d99b3e6104b670af8e0a0daa8023248d2a06ca1de0a7895a22c867eb40854a60586c22888f2e90aa392544902d) (packedGroup 6 0x27882468a2a8023a38c92896a2be8674c03a29802a8fb94a253794d634682a2363868e8ee907a41f8f163df863a04694c11f6cb3e1f647bb0918cae2cf8ead046c9528c78b3e1638d4d02cc02a02c818a2a889ee1ee9692524830a1a68c828789ac2a04a2fa0bfa16204696891eec0b22a8802a0628326aa68a56300947e52787ba5234c0300a8c020624c9f2d290712d9ccb632b984502cc0b22d98c9e52c953654e9aba27b8d821ad953225a8d2a361a02691e907a3c5a236805a17615b8c9218195b235c4d8734a8d86bb49f3615b9b0e1698d75361c2a227b86d28b0a4b67cb4c9f0c2869a6b0855a1ba4c831a69fc228a9155046dfc2350811a1908c9e3618839046c95ea9781192d9c02a5df96b248194d248297821a3a2ca1ad976a5de895a0c1a1921b2c252aa240b31b280b28868c02bae823652e8c8252d40b300a94a25ae96be1a3830e02c96b616ba64eab846cb2d9a21a08d8c02bae8e321b2953e3468d8e1a38dfe41ea0568f5a02eb8746cb1a3a2ca1b24e335519542320eef61b24c030c9869a759a3da8818c9d2d9c966287802a1978b6653694de1aa868e64586b6535aed234a856e1829baa35d9642100a4a92d9c02a0c38b3202c8b665e18d8e1a3a5ce41ea0568f5a64e5dc4b6702c8b322d98c0102cca1ea86912e02c82a9300c30e00a868e8b2a64e5db4b670c386b619ba2fa4484b3300a978e3628afe5e280b25dda22625097392bfc02a5e3830e60b906a3eda3d699397751d3cc2e7e246cbaa686411adcca616b462b2ed974916bc9ee8d543570c99c8106ccc92328955e1e041373909c6103cc79e227a81a4ae40ef03d843500ac54a00a40bf08d8a3900ad51203b9b3e18a802a446911202f80ee34681b204d835654d85ae52c82a273680f252445af04d80ee18a802a1a080be3468616449952225780be346a6a608d8c810d5c13603b862a00a868202f8d1a27baf3287b952232994b2086c0f63f2413718a802a03b868202f946eaa9a18255a4107155925503cc55e04140ef03b8136086854a03c410703daade0e6836610d8cd21958bce9fc8a6a2d640f316b83a606c80f21e0829e19facb608d86ca3348d3a03d86b61e4aace0a7acb64a389e203d8d9a289802a1b0a82e89fad1a3cb8f320638186244891604ba19a3dfa4be0418a062a98601041c24208e83a618a80be0419242491979a3908fc29a78eca395964e0d58002195836666441072518b3e041ac4e7ce927249ba3311b2c29e18a867eb2d824208e928e27880be46e91b25b1ae822cca82e89f8f3203f818e24489163dfa4be38c81063969f391adc0be18a829e4a386b619f89e225181b21b2855e1958366ab79e86ae399051b2c29e18a80beb4086c2a0ba27eb46929e4a697a659b8f2a063818609b813a2cf843e3c48e3a3a986323bc83611aded025ba40f31528d3aab39136257a6a619f823628986ae1b08f2a3cb8f12866a3de03c867e22ca01615ba6ad16bc29e18a80be06c854a16b878225189e24a386b619f86ca187913e451ae822cca82e89f8f2e3cc80fe0638912245826e8668f7e92f82c60908fc22d995b91b2c62a15280be06c86ae2daa8ea3c346b7152957e19f925516bc62a02fa45a16ba44255f45af18a854a0a780be185867e1b08f2a3cca0963df82de23f8916495a31e56e421b03b813608683a618a92fe4bd829e02f867e152a27e1b0a82e244891609b82723cb8f32061a19a3dfa4be16b982a278ad1a0b182423f08b665f045af230ac6a185a31e5f0421b18a95f602f861e18a829e19f85421ad8f2a82582de23fa44a2d297c104dc0ee00a862a54e862a00a821a16b94b219c82a2916952227880be2518cd215280f64469112445910e85cad1a3cb8f323cd812e866a4be40682c608d823a090879253b8b3e8b495161809502b138136affa5322bf874e300ab09180ca06227a4ee8fda57916bc62a00a854a02f8d3a18586ca54885ae8f5856e3ee86028d1af491b2c0be185862a00a821a1528d3a28988b2257a6a608d86ca3ca8f2e3c4a19a8f786728a2a016bac89ea15b949254086068619b39086c62a00a80be06c86ae51b861e150821a2d08b6a3c3df223c39e79086cd3a28982193ddc88e357421b18a802a02f946e18794b22d0821a548895e28086726b38c928aa82365598f2e8668f2a3c482a222ca3de4e786390bcd0ce3aa40ef03b854a0bc4ea73ca8f328258f7e9b182dd261d67e38a42f318a80be0bc867e261a44257c80f63f29826278862a4bb92e60a780bea0b86c289fad1a06381863cb8f32244891609ba19a3dfa4be0b1805e3f097be2d9ce567ce81050bcc02a18a953619c82f103bc0ee152862a02f86ae1978986460970d261c67e0bcd2ca1b040ef00a862a54d80ee150946e02f862a00a94b2329aaa2548895e9a9823622d40ef02f862a00a94b254d92ca8c6402b2d98f762d9802a6e580bd00acb6637d862a03b91961a083063f78a16261830688791960bc802a5854a17)))) (q (q (q (packedGroup 6 0x34889623e1a2127e19f622edacfd3f2cbf23af9f853eed3364d2933e4cc8bb6b479f864d18f8734889629264d874cb93ce4f88d864f94f37279a7153ccc40a7724f0f1aa9f513bfd2861a4867a5314ebf3af95762ef94153afcbba9b94ebb36194493abdf2e758aef20f7a98a67b48ef23b94ea5fa4ea72ed974523bcbba2ed965d173c5d217388ed116e0a62058822023873a29a8459298cd1a3608a6127ac02a27a89ee5d34ea35e180d653642cf278acf63ee8fae3a890620b38982b034d87361aab13a0c9668bb419371d8e826f640af02b9b420644e4f3c5907a91e4e33118852a199437ba0c837a0248285383c95e758a8a280d837936cd84e5904d7b7159c81356c95e1904c032578b6794d9aa52ccc6963ae891d2bfe4e27ee4a471619a811adc962a5345b308aa86909fcbba2ef974d064c0ae09f85b206486b641046530599351064d71200a97820a782d602b983e1ad819219089e20918d7a32ba3d65fb8fba8158ea240e82ceb11812e57d9eb203da4d21599cde08791ca227839606d419302b9712194802a5e084622579b76257ad3660f97c22cf95f62da81911b7c0f6159821d194d83e5c4802a5e080ae61086de19486411b7d71260f9842329802a5e080ae257ac1e4188f7e5f0acf2b4d95f51adc02a0c7978116cc29e11885b2a2983261ada24a99186421b7971e5b88bc25b38ab22fca6d91b7c32695c886e8928642991a8a60919bfa1b797fa5f3981e2efa7e91b7c2461b78146a198bc23e146df32daa765e746b7a298c02a29aa9a190829e0918b661ad8d7aa1998463a8906ead246b71ada9525fe46b7a5497f6194e3d6938aaed16cca4687485b2291802a5af829e5e389ee36c977609182ce3a8906eabb45b300a8146a54975109fc0ae118802a09f97125af94bea29866616c993e44e45b300a96bea298c0109fc0ae00a827e54e978232080ae09f802a5e0953a0a8830a4c092fa118983e1ad8642278824632ba3d61a686523ee82fea048e3eadc97c23bf8ea2aab856e15fa0a216c82ce29b84722cf8b5a79246b702b827e00a978254e92fa4c0895e194c30a8d7427f09faeba09f8652190a8a6341a8a62d984621999f8d194ea9a09fc02a537830e09fa23e2cc427f00a94de8fb802a2bf978902bc0ae5b986b502bc6b609f80ae1949692584968a346ab2641e907e8158f7e8f58642257ad365938d5a08546531ad827e02b86521908e0e5c286de60f4e0f41d97121a4905aac9970e41e907e420a05692f8f9a0c796c669296ea86196d61eed162a7146531ad827e02b895e0a787ba5c491be46d970a3638692ac9907a3c5863e10e8e0e194831e158ad36a409352058ab11383d7121a4970aac9907a3c5a23686688c2088970d1eece321ee8e4e60e86923834e8faf08e3e0e84e4f1ee8d1a257831eb4da39a08daa4a41790365ef8d5a57c47bb1ee8e33194895e0c7ad3671147bb60f9842329984222d82360c7a3991adc27e02b87ba1ad46df0a786dd1eec02a5e082d634aabe63af46b702b827e00a977a5e08d1a06286b65acabe640296561ee89ea5d1a186b214e0f417aa4a595905616690011adc02a5ac977e1ad977a5e08dffa008c924008d87a9290551adc02a1ad978109fe46a09f47bbac9907e3df907a866829e0e4a40e8a2858a98246dfa92910109fc0ae09f86de1ee80aeaa686420c98966886829608d80c64178dfe361a9525b7a2165b24dff25983260a580c68868236a54af0e5fc97c655295f9361e3d63e9a25aac946df02b827e0a786de5c7832627b8c02892a64619096e222b9bfa45b96f5300d71a0c9971eaa6abc91b7c0ae09f86de1eec9620c9aa9a34a8296b1da0ed1b7c0ae09f80ae0a7aa9a19082462d9a87622d984509fc02a09f96ba5af86de1ee96aea548322bc396a6864a02655c96a208d8c011b7c02ab2996b509fc02a09f8d861b78db25dc8246a548322bc3974e80995a65cd8c0303195491b7c29e1eea95236089ee1b78afa2ed832236f8c028644db30c8a249361c27e361802ab299785361c02a1eeaae26044c0341a8236888427f09f8a4700aaca65e2427f00a8d2a287a9520c8af0e5d4a19280995aa03a827e5ce87422238b468a1a24a5dd47bba92a1111b7ccb68eba4191adc6961ad46cb13d9b2d0aaddca13f84f21409b2e78b828ba079f89046c68e5a740b321e8db102bc0b229180ae046828a32094910a2c96a194992e64c8c8244494b24468d2ab1ca802383a42a548a4b2091a8066ec95023939f621c394ed046c0ae02c8a4600a9206534920a0aa920a481896a1b2a43102bc0b22918c0202b953a54c8d1a52c9aba363a3ba41e907e3c58f7e805811a53b40af0c280ae19089e20a29692584968a5938d1a1ee428b1a686521b7855a6b040af0c2895e280828a1a68296a049fc28c18e3eaf0917a19480ad300c0b2291802a5ac802a5e08d8e5de8d1a1a3a3ba41e907e3c58f7e805811a5cb4a4700a8c02a29a3ee52890fe53790fa29194ce) (packedGroup 6 0xb054c3764ba5da30d9d591b2c4fa1b29e2d1f1c6fe7a881c675887e613686ca7e28b027638c8686d9efd1b2c50a81e9b2d071dea275883d601587b6200880e7dc9f622b1876a4a4871a118a85e3d58e6694895dd052d9ee7a89d620f5805601a87b67e184824a08eca39d814a0579abd052dea27e192ba7a89f8667b8c427e2814a0719b2e13da15e78b43eb5849e2d052c06a1ed9ea27e19d6212080560f592823109f8a3b288121fe9f6232e9f7e2c08e621379162a649b2d01ac14a4a380690cbdf7e2ab9566a57414b1b29abe0fa9f720cb9f7e052806a82e92727d887664fa43eb01a814a01f83ea2b99ea2472a6520e087c67e251cb01a814a0fa9ea212a91c949bc3821f1c3fe44f432f0cb814b7a8806a0529f721b29abe7ba87c67d8a8f246ccc5e7df47c775880621f2815e39c8ec64e746cb7a8806a06e9b2e0faa13a7aa414b758806a0fa81ea6af80627ba9ea27179f6201bd39e3b28e768179b2e0729c8101ac3ea67b806a01b87c66af814a1b24853997a33a94d47c72b984be994a8e61ec9e2e07083fa7719b2d01bc06a0fa806e1f19f7d01bd9ee0529f7201b9abe01a83ea45b9d624bd810a7d88ae254847c72b39982a859dca78b85167e2a13e157a27501bc06e052d24201a410b015a9a2562406b67b806a0429abe05286cb7dca0ba7d887ca1da93e90cbc3ea52d9ea1052d9ee7a8810a6af804e0fa806a2b9a0ba0cb9f7eb8594ea39c814a99483573129f89052c46212a814a0409e2d0cbdea20fa835628ba8ee22a9e2e13e9f8a89d885210091b1042dea201aa8e678b83ea135808a04286c901ac06a7dc83560cb88960d5406f7dc99ee01b83560cbc8924fa406b67b9ea275880560fa87c66af9eea01a9f7e49b952901ac3ea1f19eea6af99ee7a89d620f580562b3926e0cb9f628b3a51600580691f1d9ee7a89d620f592ca0719f626cb80a21f19f7eb8595fa118ae051f1dea257984b27aa43eb7e187c66af83ea7dc87ce0d588964fa554b77283ca7cb43eb49083e94c2c3f67cb43eb7e19ea20fa92bb3169f7146dc4fe6cb43eb0fa930a67b43eb21b87c67a892ba1f19abe7e183ea46d52bb6af804e7e19ea21219d620f5aed649bceca39da05e6cb92570769c811f1df8649581f607081e67dc9b2e67b926ea3984ba71a9e2e7df87721449dca0fea0aa7d887c64fa526f7589532118847678b81128268c3e7e2525749b9ea2495a8e64ae9e2d495d9ee7a89f8675880560f584824718eca3989256552561313c9dc9582e8dea1355fb75899ee0289ea20f59f62b85ae06a178c4a8579f89579cace2fba6522e2907e7e255dfb529b2d559c3e27cb55573149f71552df7201ba5224a7553354c9f6298e8ad63149f7d54dc1c26cb553375899ee1da87c65239291549c4f613c9b2e77283fea5c55237588472a859e2d472de2e47284fe13e9dca4bf9f89544d4b278b55032b984be67254ff3b28e7681791c953ac3f23978c4a033a5227e280a66cba2ba77254b752ca8ee78b54b313c9dca13d8b0e100a0d26cb54af4529b2d523c3de7cb547f1d987194e7dd620cb83d27cb530b07f9c814bfc3fea6152fb2c0841a93542d36af804e7a89d627ba83d62b182d205743eb7dc804e0d58a2e12187d20578e723978c427e288aa2149b2e7cb83ea7ce406b6ec9d62a5b806a16094aeb8652f71d987ca2aacaaa82b52ef0f19f2d45bc10203f916e78b52e74909f714b2cae298e406f1dc876a7df806e7d852bb13d929f6cb929b06f9c814a3c1fa720527f1429f8949cc7ce1f29f867179f6149bc1e2720525707c9c81491c51e7e252430819c81472c1d26cb51bb1449b2d46de0ba7d851b38fe9b2d465c4121059119460e1eab03516fa589b2d458c85263a51571528546567514b0759c81451d7465da870e5cb435736e835544fc502772513bb5d93e5449ddca1489f89361c672361511bb859f7d445c9faacf51137e28f0f3038f0d443cc0e3049815440c4fa78b50cf10f8189422c31e720507f1479e2d41dd3364cc870e4cf503b0a9a2f13eed50670995253e1c51e6cb4f0f304942d3aec4726af4cbfa629dc926ccb8a2e7a12e117435726c835632f86aa7d48676361c68e4f94cbf4cbae9e4d343570d58d9a32f896627ea60237a992eb08aa262c5903932fc356361940e4d082a643590de3488d9a32fa8025088cc2335a1ad361c9b24d093da510a4424db854a7a8855e4e59e46a1749b326c831eb6449b326c8d860d5a8a651294420a98d1a3ba9cda4e54d878ac835526cc356a2993410d5c35626c93420c9aa9a4cd934ab64933e36193450d5c9b259d89b20d594463ae940d361cbb63289f86ad09f8d26cc9b23619342b8e89f23ee4d8726c932e4d3867a3c349b326c9446503a7da4f649b3b8e89f20c880d636189b25058f8651349b3b8e89f22719bfa0c880d6361992a26c8f8641bd4260a9916d26cc32203589b2504503b2df927d402d3de32893d5400d60a5094d8736186763c34f87)) (q (packedGroup 6 0xaac06e03f814a01a88028ae9abe6cb96da13240ff052806e0aa9f7e03f849a3cc4cbf9079b2d126c0fe0aa930a7df43b778b851a7d440ff0ed806a01b814a7e182aa7df8e5e03f99eea629dca080881e2bc9d1678b851212640ff7e182aa7df955603f9dca01b814a0ed8cbe6cb851278b8492a1e4cbf077806d03fc06a01b814a7e182aa7df8e5e6af83b61ed83faa5c9b2e03f87724b943b70aa9f7e052806e7588e767c483b632f4e7701a806e0529f860aa9f7e3979abe018848a1edaed63b28e760ea815a78b80fa30c4e5f397930a3ccd9eea629549397c32e78b8e5e67b83f3a629dca14483f1397cf3275884ba1ed8e5e027c0c62c683fa0e8a0aa0279f62b858cba0169a1d3ccc32e78b84763cc99eea628e5f3979dc93ccc7b65628eca2048cba7d88c521fe9f710aac14a01b8b0279982aa01b8eae05242ab01b814a2c082aa7999d613b4c4922e59dd90aac06a01b814a0aa9dca3979abe7e187b61228062909aed5397c32e2aade2e45291b90cbcb963f842ab0528b0201b992e64c840a2d8a50a34e964225a8b69052c06e7e2814a0aa9dca1489b2ea58af390aac32e7df806e05282aa54084be01a87b60fe87b282a84d76af9f62b85916e2aa42ab0529f8a01b806a75882aa0cb9f7e1359b2ea589e2e11c9abe2008c373119f71135c4d644940732ab87b6200880e7dc9f6201c947d135df8a75882aa01b84d678b84726af851e54d44d70528fee01b44cb7df806a1ed99ee7c480fe1dcae161fd9f710cbc14a01b832ebce806e052832e7729f8aa5881c50cbdf8a8479b2e3fb907d0aadd62052806a1ed832e7df8aae1329e2e0aa9dca0ed84d66af83aa9f0a95d135c7b6200880e1359f710aac14a29699ee0aa806e10195660854a5b01a87b65628eca39d88120ea8cba29644cb758832e0aa84ca0524a5b7d8880e6af44cb7589f7e2ab806a1eda13a8309abe03e80620568e723b19566666432f0cb9e2ebce806e0cc9f890cbc06e0529f8aa589b2e0cb9e966c9432f0529d620aa806ea589b2e7e299ee0cb83b23fb9dc90cbc2161488f310aac14a7e2806e01a87b611884ca1279abe78b83aa39c8ec6147af3a6cba11e0cb414b05284627e29f8601b8a5a0aa9e2e11e9abe71a83d50aac06e20a82a9296df860529d6211d9e2e12284626ff414b7e1814a0f69f7d126c1ce6cb43db30e9f890eac062841414b7e2806e0528ada10583aa67b9d1678ba9bebcd43ab01b9f8a0ea841620a849277292ee085414b01b9f8a7e1814a67b9e9677281ce071414b7589f8a0529abe12683da772449b01b852252b43db758805601ba11e6cba05e39c8ec6523aed5052df8a01b814a0eade2ebce83338478f85052c06e126814a0aaddca14887c5052c06e126840a523821501bdea201b8c360cc814a0aa8ae601f84aa9768a590aad52678b406f0cc97e27589ea20aa9f7e0f6806e7dc833201a87b60ea4c3701b9f8a7dc8c4e7a843ab0ea9abe20384d78fa9f61071c5226cb406f01b814a7a884d60714a5b0e09b2e0ff9cfd135c33201b8ae6052807e7a884fa78b84aa49b406f0cc806a2009eea6af87f67d88066052806e7a843f306e9b2d0ccdf860cc86ca7a841c77e292fe07143330fc8332052841a2b6807e01a992e64c84d620793162d844d77a8814a0cc841a2b6a31607143f37a8833205298a21299e2e106a9be58443ab018a42654a43337a883324ae9f850aadea20fc82a90ccdf867a89d620cc9abe0ea9dca0fc86c90eac0627a8848205283aa53f92810fcd5b2052433307a8149071ddca07491b5052dea201a87b667b814a07184d61188e5e7dc83326af9a762e28a5a7df83f21dc80fe2f19b2d03fc04e03fadd6b09814d296d9ee01a9ea205281c613584623979f720cc9a7630d9dca1c6c5027e2a5da46d43331ed880e1ec9f620e9876a0cc9fb67df433301683a61009dca02980ce3958e5a3b48f461c68a5a0cc4e5f118806a1ed87f62009f626af9a760168e5e7e2a5da6cb80fe0538e723d28cba7df927273f4e5f3129f7e44f8c372c38402b72a0c1135c1c605299ee7a8806a1ed91ca7dc84d66af804e0578e723978c367df83f21dc800130dc14a7a88c365445273100a27530dc1c60529ea267b91ca135927212aa5da30d52737a89f8a44084aab528211135d9ee4729f7201a880e1359f621da9385472c06a1ed87f62009f626af805a0578e723d28cba7df927277285027e291ca54452732c3840289c41c705299ee7a8806a1ed9f860719abe01384860578e72397929278b92724ae529352c86c949ccc427e291ca7df83f2a079f3a6cb51cb2c0916230ddb2e73f8b022b684022d847c7aab9b2d0f5cc3a7df41c77e1814a7a881c60f586cb3159f7d0f5dea27e18c427e2a9d61009dca85782d313c9e2d071c17601a414b67b9ea201a87b675880560f5814a0719abe7ba82d27d8815e1bf8ae239c8ec654aa96aa5b9f7e2b09f8e1f186ca7e28b7e7418b0230d9e2e13c9dca0d0a1aa) (packedGroup 6 0x84780b67589f1207085626af847208543b7013828aaaa9e2e6cb92460d581ba0138b7e989874e0ed4357159828b06e828a7df9ea2013835615686e10a2cc8e7e2828a7a8804e81e91010a2df8a0a29b2d323c04e1b8869e6424813013add20339abe01587b275841bb2048c8e013a96206e9e2d323c8127729ea201384f281e9e2d2abc462976a85d204ddca76f9b2e06dc04eaaaa41d02dc3fa8348a7a2b984be2fa83fa12fa86e8348ae60e080121eca0aa02d98b2075a1c255b81b5156cb7e1d343ab0ea85591f1cb7e84c474f2c6a0f91c6dafe11c9aed0fac3ea659450f8b5a1aa14343db0f690d51b2d77a00a9441126ca263858499156df66678876e7d5450f92c8c8e2f343eb670847266443db00a92050f5c7021c1a2dd0eec0822d89e0a4c542d30ee83c27c841c73c29a29013c04e7e182d2071882a7a883d610086c90f5c04e0b4a62601381c60b49f8a0f59b2e8348a7aa3e43d720a828b1429ea1071c2d2071828a2e5a7ed0a2c3d60a281c67a89f8a0f6a75a1429b2e06fabbd0f6c1c60b49ea27e2850a1f143d77589f860719ea212082d2003802a06284ee0448c32071800e00a9d627e19ea2120818a13b9f8a142929d0a2c1c60b4804e9899f867a88c427e241c775882d201381c60a28b1a0f5855a791a1590f5df860b4828a0cb9abe122850d0a2c04e1029f7e0f69f85071c04e0b4a6267e19f8a0a283d601382d28c5856207143331229abd0a2df8a01382d2003802a7e1828a30e8c0e7df95aaa6e8022aae42d37e1804e0b483327a88c567df84020fa43330b49f8601383fa0fa874e7df42d378b800e00a9f8675884760b49ea21378c5a310818a7dc9f8a1b884ca6cb869eb6542d30b485660cc450f003802ab4e42d378b9f8675884760cc850e0b4428b758828a013433378b9f867588476003802a013818a13a83327e2a98a05d81f654c9f71143c50e3ab9f89143de2e7e1804e0cccc3a0cc9f7d0facada8c542d315882150a2df2e0f783e27dfa9be67b41c72998a6aa7283a1013ddca0139ea20a2804e0fa9ea106eddca14c850e35e404f06e856601341bb003802a7729f862049ea206e9abe121818a0a284e506ec8127a89dca06e81c62049ea2772804e10a82d21298719204c1c67df9f861d3cc524b944cb7aa9ea1071c00e00a9dca7e181c67a884ca6af848606284e61409f8a2c08c5a1d344cb0719ea277284fe4a742d30b49ea1071c00e00a9f86013841675881c66af848ab4e449b270812230c4493366a805013c04e124849a7df428b13f85020a29b2d126df863159ea1124c04e7729ea27e1849a67b849231092fa7e2449312699ee7e19ea2132849208581ba13b449b7a88812140849a7e248137e19ea213284920859d6213791c63b288121409f8a2c0a0da2b59f6254b874f7dc916246d41bb06e91b5132c46212184826afa9d675844930ee9f2d027c07ead1404f071800e7e19dca6af8e460278cbe758804e158821682a84ca11e814678b8aae2ee95d2580881e303889e1d3404f7e18cbe758800e00a959e39784621249e2e04085126cb81ce07799ee7dc804e32e87ce9608e59397c18a1328bba5694cbf003802a1228062bb582163b28562398959e32e99ee07382026cb925e7dc4cbb02980ce22592e5027ce460719abe7729f8632e8cbe39799ee02782025559f7d32fdabe7e1856232f8215397c04e003802a56795a23978e763968e6e3d1957a7d8a0aa118849278b810214481526cb88920779f7132ece46003802a0719abe7729f86758848abb582163b28e6215895a23978cba39dc0a6b744e5f2cf87d5391ddca4bb8cbb4a399ed027cada0278cb932fc47aa779e2d32edd16bce4aaf3488562bc14aab25f8de9297c95a82d4a5b2658e4525fc99698a44d7266a681132cde23378a5d071c4ca0cb9dca7e281c207144cb0708cbe772449b2b6a0d90fce50a83643ab0ea9f5a1dc99dd0eac7661da99e5057c15e7dd414f0539f690aadb22681848a6bb415f7548476787415722c9f01053de1a11d9d4d052cb9698f40ff0a08935027cada835407328a893501bd88a248a8ad001c156001815d01ac30e25f405b649991a2319881003c06e05280fe01c950212f8ae667b82aa7df805a0e983ce0e09dca003a981016c06e05280fe01c84be0aa9f7e54099ee01a87b60169abe45b804e0279dca02983aa1fd9f721dc814eb0980cd0eac06a1ed806e05280fe01c95020aa9f7e01684d50aacb02799405b54099ee1ed880e71a87b27d89f7e0fe91960168cba68b9dc901cc14a01b8eae75880fe052806e01a87b601c99ee0aa9e2e0fc9abe01884720ea8e723b1999a2ab9f7e107a2750aac0feaaa806d01cc06e03180727728aaa03f814a01b806a64b99320d1849ea58a13a830a0a66cb9abe00e81221328ace2c0a60e74140737588056031814a03f806e01a8b1a94f879e0aaa9660e8840a7df9f2e3fb9e2e29684726af80722048ecab949d3e16785867e39bb28459efd))) (q (q (packedGroup 6 0xc8a64e20e8642276a9521928ebe2fc804e3fb93feb3f89462238b3e1c9a5ba50a4727223872622889961f79fb234da09120ec322993874e173883a03594364fe8bb6223a37e32e483b4f8a5f651347df2cf888e7eba0851d3c04e0c8874e27e8a52228a4962468d9a1958a1e3cfa87e36b9576a549bea689474f0c8a64e173804e1f78d2281aa5722658e1a2ff88a21d3933e4d2933276793391f7c32299385ce01397424cf934a4d1ad1e4cc474f5d0804d173c322013a952173a06aba3a5722658b2a1d3933622893ea50182a63d2474f81a89968e58bfe88f941695c886e9938afa29393ce1528c72404a236ba1ace9173c322013a9faa548322504941601397424cd8d4a4f3a64e2be8ca2192a64ea549cbaad7a1363af9cb1156cd8abe5450798787dd132c6061038ff9013c04e0d5ee3a2638962287a476a00af0ebd5431b89e93490a2d94265487d261e404f28b804e0d58eae0138a2e02b84caa54804e0d5aa9a4aa86420ca828a192831a1419626190450771caa9a190832a5f2924e259af7280785050c6c8ae61197c655d9bfa1c382a236381460c69819132e9520a297f60d5804e28b80ae1929b42598435791a804e00a828aa54974a5e2978600a9bfa5d7a5025cc431b21c8a123dea0390a2e46a28b804e02ba9520a2831a1928356aa68e461904357aa686420ca95765f397fa1c38ab22fcac490c6c28a013802aa5492865e3831a5ddad1e5ce431b28b804e02b802aa54a54299389f217381fe08199ce0d595a90a2ca2e01380aea54828a192832aaa686424aa89460c68d823288a62b0385ae419866e3b686ea14c8566b39a0822ee814610f848d0c6c04e0a28a2e02b864a6e595750a2c04ea54831a0a283b70c8a64e1e04357ae385590a2cd8200a88c20c88dbe0a2431b013802a0c6a58a5dc431b013802a488922aa5488c20c8af720a2ae2a132404fa54804e91a94125138cbe514404f0d5a8a60d5aa9a0c68356013a952190874e19088ca3e194150c6c356a54831a99386420ed874f5069456b4794010edc04e0d5831a99386428d0a95220e8f863ee435791aa952013835642ea58a06e874e0edaca64d343b70c880d60ed4357013a3ee197404fa5483563a0864a3fb94124e6aa9a2798bc24fe94361c3804e4d18afe0a9ab2a4e6404f8d0942621c8746013a0213a0c356a549452504a46a3cc8cbf6fe90010d5e95201a8e82193864a32faa9a1ab93d6232941a4e8835650048cb1ab93d6328894606ea176415906a8968fb6232ac0a41d4cbf0ca8966bdc9bfa32f4e83962910201aa952b298e81440c06a91a90bbb298ec501aeede01a81d2132507f6d1afda72e4fef193944d20eee1e271ae3220e4fbb2be94165018d8206e91829854f8b09da129355c61635543b700a93324ca89520ed4f874ff833a4f04f4b34886693d1e80234aad0d3cdcd2a1814f33513802a5e14f0b50a802a5d84ec7536802a4d24ec3692a6129be4eaf19380ad06ec9de06e4ea3363863d36fc05641a8fb636facf53a0ce5a397ad1e4cd4c8f32394c539bd1e600a90b9397d4ce00a933d396d4c200a9331391ee32bbd4e170a99cd9141c9e221b88a23858bba5ff905641a8f8aa9285065414e1729596729409661374c9528ed4cbf21b8cbd36fc2363a04cbf51394564ff87da50a4cbb279a9c66238fae25e906236f4c8f53094d6b4794cd30dd00e31941b335081b12bfd4521a49345046cd8e0464aaf29aa829212cc0e80c48133639159047c11ea7a474fb29932d156ea6e10d84222c3a091146d7ae9c5450f00a90ca4cd45075468fba93c45032ed8f35132c30e06d428b0358ea253094ce5318d820a243b73608d1a8e9954d0d5cafe9ee428b2bf805506ec9e62be41b72598295015c9deb03404f5148c16509400f06e914a00381ba02d856a67b80567dc81b67df877206e9b2e028800e013846212f9d627c4958a630881106dc1ba00380b615a804e2b39b2e1279e2e8c5a3f9003c00e45281b9003c1ba06d9dca1029f7e0039f8a30d805749081b9003c1ba06d9dca1029f7e0fe9d6267b80567cb9b2e02883a601387c60a29e2e0039f721dc80ce3968ec2b94851a1619f5217c9efd0a2c49e791400f06e800e07d9abe02d802a11cad3906ddb2e06d81bb06e9ea20a28356772a9727e283b63129f7d0edc28a06e8356b999dc90d5c28a7a883567df8c5e4959f710d5c1ba7a8804e140a2767e2428b06e9ea26cb9dbe0a29f7e3129f8a9899ea90a2c1ba0138ace8c59dbd06edea20a29f7246c81ba0138356100a07a02d800e00a929abc9435701381ba7a880b6003802a77285027e28aae06284f278b84aa108428b49581bb7a89b2e49f9dbe06e9b2e01384caaed9e4612a843506edb2e7a8927e6cb80b601392d6772840206e84ca84e821106edf2e75883422c0804e2df8ace7a8800e00a992e132abb68de9e4621285067d485f21269efe1ff8586a4e8b5a374850e17891a502dc28a06e804e0d5aaaa78b83b6) (packedGroup 6 0x48aaf750d7c0aa002835e0cd877a515984621c95451dec3360d780aa1928aa26d08fee4d28d1a385471f9bd93490d7c0aa1928aa2002830a0d7931a4c7926a93191ce1b38b710d7c0aa192830a2a8843e1a391ce1a69e350cdc71e1b4a80216faed102ac0aa0d7a80232485be8cda24ebb4905623e866e0cd471f738a191198e48e28c436392094d502ac35e3608e9e0d780aa0d845bb1a6926a73e40ab1928d82274a6f602a85ba253832a86c883a3698bba52245bb5258a62190844b0c78fdd02ac64a1a6830a7f082fe3f7aaae1908df216e85be0a1907e02a86fe020a3010d8c35e36089d2002a6f60d894d6253955286c8da62768efd0d8e2fe97fa7265db435f002835e00a8362a3da6de50f4363362802a1ab94522538da64a1a1b23248ca21c7943d0d7c00a0d7a8f625a836219089eaa3d864219287e24e8436334a800a4f9977635b8c92939435f36289d20028362198844a2538da60d7966a20ea309112d69a0c78fde27a86410d8c64a4f9978a2538da65d4a30a90181b227f977502fc2363a4400b112800a0138afe02f40f325d8972969400b1de800a11280be00a804e160934203c936e155a8f650c89de0a98676362903aa0bacd21b08e86b40826e0618f2a3c4aa9218e84461e68ef60d840f300a804e4d082a619d896a43790d63628d22a3d963e50c85d616e824e277854a3a1ad0235c8606a0b940e508840a103818203c477b002844a02f802a01390d6437af75002c44a02f802a00285430139441143e0da8e5444b02f802a1128542002850e4d282a6a3d8779143c98619c89d21ab850e703854a6a38e5d261c9d289b945a0a98676362a29e155a0963c4a23218e88fe09ba0be89345eb19fa245112c5423488b36112454302f86ae00285423cc45d33d39ffd150c9d200a93fa8cf8a3102fd67602f444b25a92a102fc04e02f800a5dea0f634e866211291562cd804e567896a34e8a26998a19203781fa5cb8b46150a9ba63b9641150cd3a18185be8b0444b01393daa3d976a53482a625a920a34eaace3bb963e08d85d616e824e35c8d2e44186065cb8b529999e52011840a112ae8a76393125d140bf83d80be536800a5e18d3a150aa621a285d208d8ba9174d5a6998a19203781fa07f9736a6e889618185b63a2454383d80be536800a5e1963e08d868a2ea40bf02fa0f6a98854234e8b3699880dea6e860a181866e15b85b617a454334e8b3658f40bf1988d3a83d800a28994d64f780be568868a15195c608d89865db854217484b682d923502fd4d64f783661a2854257180be5db4c7b24fa9ad17acd8a17a82a618e8f1e8a48eb677845eb4cb94c217a88963f4a8392ead3e25718ec52cdc5d68b04a632728bba75c9ffd27ae20a81b499722c895a59049472218c1259445cf0a985cd1aec95a9479a55150dffe17a8fd1002cd3a2658d42251802a0028a2601394464db861e15086721ae8f2e88dacc22619431265c9ea251802a002804e4e5800a251802a013944600a836683d855e03d934208684362ea9431251c00a59d804e27a818a251977d261c9963f7494701393da0a88d8a27b8d42289a0f6534868a0358d3a261959e265976a32889460158d76415856e825a1a6327972d265c8b22578262590a2ea0a485be16d81fa38a9b4ab8f8b4d261c04e534868a4f682a236289ee0d9855e03d821a17a84365da8eaa2ca8ca225182de2459071002c00a261802a19c894e59da0f63b182a64ff89964dd821a1de49971878a611ded43a092c9cab27400b59d858227a89864f8a0f63b1868a0a889d64879226253a4a25718fce3f48fd68258f12866a4be9be82de11182ca061818e244826e0178e363f0800a5cd8e723958e7eb6e824a6d4870e2228c9632a877a1dd8ff22cd9f39261e0f626589d2b3e8fd288da22ab308d8a3f9a3463f5a4be3f38f12825802a2538e2e19c861e351915e261933e0a9acd5261c26208689864d749973509676289a0f6265932e36282a61a2a1b2b3e900a3f388b225782623c4863a15b8d3a28ea2e9265ecfa901a75e19b8d3a2658e1d261cd3a28988b2257aa260a4a2ea1d080c616f89852bfc02a5114a632d29561293c56a77e4a134f68d4a4d049eb118967619849db324871e45c483b3248ca220e49972658d7e06ca1b121cc31e21ca4d2232d2da8fc487308d82629a5a1fe190483b1c78641173c68abab43b7b3ea4069e7435f2ee832b75cacf901ac69e7f0a705013c06a0ca8c7a013406b91a865e91a806a173804ea548322b8e9bfabdca64e265886e0edae8e8e5835e6c5a0da175a4d10edc9ea00a974a3cc862a5d797321e0878e1d1870e2509d9e623a20e2ff82362d18e1a6d595a101aeca635085ce0ed8d42173802a013a952230806a0c8a9fa3238ec51f7c462198474f67ca5611c9ca669e945cf1c985ce3ea804d1c9e46a19785cf0138322a7e83560c8a64e1d385cea54883a19286423af87266fe89da22b906e27688ae328ad1e9b593ed1c9c5ce)) (q (packedGroup 5 0x195818a25182a2916813204ea48627581367bd87827ff8fce3f48fd6825a19a92fa1da0b1974a8a397221a28afd04dd75204d977504ed4c639781372249f3104cc582002864e195818a0d7a45a1ed87227ff8fce8258f120a889d63f4a19a0b2813a04c82c608e845a04d8a0625189ea2898d9a2a9812e3f6901a3f5a4be3348d3aab386021888a4e2bf866e85f8e2216d8bfea1ea1f656da3d12bfcb3e24f89d62bf4a4f93d9725180ca06ae086021d58bc904dd20e485843e1a2a6fabac86320638135116c9d6002a45a1ed87220d78946193865606294d610f845927ac00a0d78946193865606289ea921978a035973a2258a4d2bfd622a458916298c776231a18d293c6aa1a2853e7e882067ab49eb6d094dd251c00a193a45a31e83060a889d69288fd286682ca0b18236934800a1938306195818a15a91ce911445b062853e5308b3e2259aea2518ba62ef94ca531889e1e78a06116a4ee205997678e49df14f8c1287d49db002864e19591ce062843e276868e6d093ca4f7853e5f649db285800a1938656062922e585853e29349771e7889eae0a81a49940ab0c79c0602aaaaea769eb2a77477b1a1877925cd0de00a920921cd34e00a94dd174c67651682a636285d120ee88e727a8529f8464b118831a3fa85d7727a85aa23431b6909a6a6f140ab1189c063fa923d015da7e1229cf1002c05601380aa002831a4ad977d0c6c04e02a8056511864a2a8800a6d09841015c00a01380aa015831a362800a01380aa015864a5a4944a70e90563c485ce54e84cb0c785b90c6d78200a9449015c0aa015831a175883a21c804e1328692510af329109432086936d21cc04e4f684cb1a4802a132977a230996120ec0560c6800a3d145d70138337534802a4d0431b01580aa0cd864a013831a4d093965108bbaac9907a88d850236d883a503431b192804e6d094925a28692ac985ae41e883a88d850259740570c680aa0d7a47a1a3907a88da5fe360804e132802a50c805651044cb4f6976a41697790d7e80291d8d2a17585be132a6610c6c0aa192830a3f786420c689de360804e37e9c92b0396890c6c0aa87182360c28fde19089de192804e91e907a866a236724a4da4e540ab00280aa0d7831a1e647e31b0877b3ca9052825a25a25d8972a91431b1de835e02a87e200a83191f8cec692193e11dec00a0d780aa1de879b5e3802a515477b02a835e1de8d8e3a793e11dec02a275877a5e1a8fe5cd477b00a9222) (packedGroup 4 0x3b5a5a610f8186364848e18c8572050a40904cc00a04d804e03c864e4f686564e5a69a512843e1549ef651083524d082a6b4094224fd8b3e04c4353013800a19380f204d93da19593969a6a0f651242df281a0a63fa82dd0b1c1468768bbe1414137013800a19380f200a81367bd977a5cb8b3e195818a10f853e0b197462818352534835e04c97590d7c1963b041330028cd27bd804e19380f20f68972195879e2278602a06a9da499813209380f6934879299a43530c191ce2eb9c210b7c452113a9da048882629a801247087390b1e1da5c08eda3a64137013800a19380f200a86560629b425e0413315a8b6a77b40f30b18136002a45a04ca23a04c802a00286563ca8f3a3c4a2927ff94364e4894e03ca4a104dc00a7bda45a04c82c600a854a04d86c10b1c67204c413b1a187e104dcf2a3cea25a8a49ffe8bd4133002813291693d6272893e193865616081367bd93de9288fce3f4a0963b78f1204e932e34e82a642890aa06290ce1a2853e9be844618c863e0b78186063856e364826e18185720e38ef63be85263908c063fc93ca2ec8caa2ce87120d48ac904ee0f604dc00a193813291693d627290a642b93e69bd932ebdd83062764133002864e))))) (packedGroup 2 0x45b03c9a35114c5be496444768295b50e3cd2652643532738875050c582711413702998c504cdc8203cc136002804e03c813250386564e590da434864e4f685821548bbe0d493420a9867689faae6b59826e09c8f2a3cb8f12))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(1,18427031861261),(2,66157237),(3,58816648),(9,4439649723683019923),(10,33309),(13,27425588877),(19,115389),(21,5992632068364842),(22,8599512955299925),(26,8989155074343605),(27,32002907853),(28,16934037458079),(33,28367202957),(39,16860475116169),(42,6802701539105322),(43,34138538013),(44,7931138046991949),(45,30115461256),(47,10256004722717),(50,794303012460825039231519748),(54,3877438378762254),(59,31184736932),(60,96949),(63,8670639495398025),(65,2182842919489388058),(66,1893062502249665545),(70,17066400329),(71,6063482663144580),(73,27702433451),(76,92832),(77,3522359463258633),(78,8740409729055),(80,25277055029),(82,32139222187),(83,4258729339753898029),(85,17144225573574),(87,4259573764684042285),(100,8316453128312877),(108,7753016893827613),(109,59064456),(110,28507699805),(113,6626366317467693),(134,55929513),(136,6856538859569708061),(140,28635116691),(143,62490254),(146,6677214805530),(153,4406377164337181),(159,8880506338050093),(162,16246167902285),(170,4258023999280273934),(173,2201632750865519133),(174,31061025999),(175,4403127722136652436),(177,5851509447197),(179,4406372983908364),(180,15968164401703),(183,8918855857821867),(188,19739289091101),(190,130719),(192,7825802240544399),(198,12117487982637),(202,4406446555972188),(203,32124524173),(204,12938080705061),(205,15418974060574),(212,7572182309390),(213,127713),(215,20746783),(216,1172920625934733949567005),(218,55941765),(222,12392635386528),(227,4548405236285401255),(234,8177094331797577),(237,8606200380957),(238,2153160792698064541833),(245,54625934),(246,30115186272),(250,3392699551858055688),(252,34154074792),(272,65284617),(273,2105996205458604697612),(274,55935669),(276,4512235083837045427),(278,13288271335589),(292,17557477488813),(294,4602095831370792619),(299,14044185307789),(306,50686623),(309,16245767616140),(320,51036093005),(323,8989228233246888),(326,8744179120159),(330,17411981207597),(333,17411981207580),(336,17067828887580),(342,7444351102927541277),(356,6274934910249520),(363,4477021460659229),(364,14592735259277),(366,25951551647),(371,42177157663),(372,8602976027167),(373,16241461893165),(375,3139339580075857195093),(378,6678160376351),(381,8315629300903981),(387,28639315103),(394,4474761653205916224),(395,11704339294771),(400,55673428),(402,23665383469),(404,7508384828440717),(408,17071126601),(410,4602484628553743898),(424,66945695),(428,50690224),(429,65389261),(430,794233480273973953433735750),(434,17072545394784),(439,14319599566988),(445,283390154954858011123008516),(446,8317625658841225),(454,3392699552102620173),(455,4545196299221514268),(456,14581570246685),(457,17075374237876),(467,8989434527187102),(478,22076023144991),(480,33341614109),(486,17488620354684),(492,31853726349),(494,6136446978647956041),(497,34154076839),(501,33335365736),(502,3896748321217224265),(503,33873295917),(516,26336621515802),(524,66975412),(526,4258201643697379373),(530,17482446331456),(532,4566452961184667813),(533,16990769272351),(537,4294759441364491396),(540,17480558378014),(558,55404723),(562,8883526787201145),(571,8881882354735712),(577,31184736934),(578,55867900447),(587,55409842),(604,30115987552),(605,4259152862594548882),(607,17280317884556),(609,8606066180639),(613,8777843493654695),(620,8812409392309419),(631,12956177025241645),(644,2069499741143310843932),(645,66684575),(657,1644935686434047674892),(662,17280318675596),(663,33477200549),(664,208044774980699023643964894120981),(682,4565961480562899084),(683,65132265),(686,12815647305127461),(695,16868136811188),(702,28507678796),(703,208249042307568566530433692742677),(705,2338006324491072137890),(716,8743231962650),(723,15966584522793),(729,7755433902168229),(733,3816102528066761303066),(734,66974437),(744,8106588543465106),(768,15146920532133),(776,33479301791),(781,28327216730160),(795,12956453652699696),(800,65372831),(806,19662099986958),(812,12956178770319913),(818,59091661),(824,33480354509),(825,66974446),(832,66159263),(839,17419647444658),(853,2292093899924332575),(854,56984148),(861,8605520127005),(862,25953336368),(865,34141666844),(873,16802689101),(874,16035841395349),(876,2272848031979681957929),(878,96415),(880,59091663),(884,11548799858412552),(895,17128228142621),(898,127647),(899,7507214720913444),(900,59079839),(908,13288273373229),(913,7929763387976221),(915,161407),(916,8740318608402461),(918,25811259422),(919,14594340333598),(922,4565116008569264156),(923,27430831692),(925,9293627412716041),(931,13080903885958),(936,21594977621018),(937,4042416088975458368),(942,12938063926821),(943,8881951074212380),(945,17343119423518),(948,8424756771377317),(952,8315629300898340),(962,17345007384654),(963,34145361436),(966,4583550913389029420),(972,17350644529272),(973,65365158),(984,1178142606881612077535797),(989,3887010409665826951736),(994,7755433908454025),(997,4547524318470662752),(1002,66945716),(1004,14872049150485),(1007,8740413669919),(1009,23933823029),(1010,8881951078438940),(1029,8810758510844570),(1033,55935657),(1039,12943191208501),(1040,127648),(1058,99004),(1073,8604455579728),(1074,32807489),(1089,33064309383),(1090,8744170962461),(1091,17484865920608),(1092,17486745008156),(1093,17557485634236),(1094,15969274630217),(1095,1792582477764964717700),(1098,16937519238293),(1102,8951012521705500),(1105,4042698397575055936),(1107,6697422795121801),(1109,15418976682033),(1114,4259435574523936900),(1119,32005791904),(1121,24204367525),(1122,3417359191916058),(1124,1885123358804585552004),(1131,8317827512573997),(1136,8918855859934362),(1137,10281332988987913),(1140,11288262496807),(1150,4257177913516120612),(1170,4185192337487710217),(1172,4313724856513947827),(1175,3840668213714445),(1177,7226149638314630),(1178,50686597),(1189,1750498386051349014),(1196,28501420679),(1200,12955422055242305),(1202,31863179917),(1204,14663336674463),(1207,4548368741397228062),(1210,63823566),(1219,4566419428229085346),(1269,28476211228),(1282,4476532483176982),(1302,8602970775583),(1306,17066400285),(1308,1130271790757069665669254),(1310,4583268062135341086),(1344,31856085641),(1355,22279761463817),(1376,2290644775900488689704),(1377,12943459689525),(1393,6674118883860),(1402,17419501404853),(1407,2189638751208869009546),(1409,19528701733405),(1410,49551814733),(1411,8989429418252959),(1415,27425580685),(1420,8318176627595403),(1422,1483950492858225820447762),(1424,8670640303853735),(1425,4476812074717727),(1430,92324425),(1433,34291970773),(1437,130753),(1441,8743634893865),(1443,66939039),(1460,3027448872040132020265),(1462,31870771879),(1465,127681),(1467,15973969121956),(1471,63798450),(1473,16808985165),(1509,12955418827710505),(1512,27836910751),(1514,10252237422109),(1516,31998188191),(1517,25953391264),(1524,51169772112),(1525,8670640303865000),(1527,17557489026208),(1528,16311795140653),(1529,31184703553),(1536,17419646114477),(1537,66931871),(1538,28642191477),(1539,8599858836753044),(1544,7755158359709835),(1548,6696184768700036),(1561,2180739286500249725485),(1571,1948551218563944980),(1580,31870261420),(1581,8318033647131149),(1582,8316454741547053),(1590,8315629300946989),(1591,2179927293093228071436),(1598,2179928144047046416933),(1602,34154076905),(1615,17141399386249),(1617,17419646118604),(1626,13491065852421),(1637,49366573),(1643,2995182450250107400),(1651,23665381417),(1660,17211863432862),(1667,4257600687010240020),(1668,9636444121612),(1670,7432326897678),(1673,31720030253),(1681,2179928567370700315172),(1682,44849467935),(1685,17143954774724),(1686,14592729757333),(1692,8315629294612525),(1694,1644936745538219693069),(1698,12956453652699713),(1700,16239821085227),(1704,34290891956),(1709,4259573763872444461),(1712,13080903893151),(1713,2180251556050810212876),(1729,17419642182325),(1731,8598269213204),(1740,16383196339280),(1744,33315357),(1746,4169151857932978217),(1748,7984500742729),(1756,127605),(1758,4259153206194031244),(1759,17414663264421),(1763,2180758780915783141516),(1767,24205521631312),(1768,26334351904848),(1769,32792193077),(1770,13081976536117),(1771,21594706034205),(1779,13080904947368),(1780,13080906779808),(1783,66945702),(1784,34020895420),(1796,8596653619732),(1797,17415604885675),(1814,31316856480),(1818,31319214733),(1820,66699971),(1822,8318658068976813),(1823,7825802240544393),(1826,4259575142562191433),(1827,16793491997),(1831,16239844942381),(1842,8628502081615945),(1843,13012050987653),(1847,28501420683),(1850,17209454072986),(1853,32795871285),(1858,16247378778820),(1863,3753621669412905005),(1867,13012050987658),(1868,17556950864097),(1869,23380213668425),(1873,28635906184),(1882,1783540200930192943664),(1883,33885083301),(1887,4263157299426316),(1889,7473129860442765),(1891,4367838968524921506),(1896,55404710),(1911,8916789701465741),(1913,7895476791687183),(1916,17144230039256),(1919,13041429021),(1924,31859231381),(1928,62496963),(1929,8915967357323404),(1944,14321479391879),(1945,31333114533),(1959,8318177033165452),(1961,16035842444965),(1964,25948396684),(1977,12942928596110),(1979,16243074078765),(1980,12941315352629),(1989,66709231),(1993,8315216177731629),(2001,50680468),(2002,17141808335492),(2003,17413591620251),(2029,7225763713033),(2035,24275053769326),(2049,11429456136207),(2052,4511848055746156715),(2063,8917891906114700),(2064,8423382247610504),(2066,12942928582701),(2067,17144227410085),(2068,17418824276613),(2076,1154906895514270211654),(2109,66939551),(2118,27425577607),(2120,4584082117095671948),(2149,17419635878573),(2155,2356526289790286267554),(2159,66962079),(2160,17413864523916),(2165,4151345811237193769),(2166,38138042909),(2203,6678154342431),(2216,56705159),(2233,17073763340453),(2234,8670640303858856),(2260,8914589604465284),(2267,17276559788172),(2274,3027142944476187890246),(2275,30230741535),(2287,8606195685961),(2288,8328098114068),(2291,8740414980639),(2296,16849313241673),(2297,50686637),(2327,2300590312476094567558),(2332,15828072087700),(2338,4547100722075044416),(2347,23384642853449),(2366,8530722609256619),(2370,66707173),(2377,55403149),(2383,32140283086),(2397,8989365673242828),(2408,30254391949),(2418,30913940105),(2424,17350658477780),(2427,8174892081563692),(2433,55403686),(2450,31328409797),(2468,32817741),(2487,25471553),(2488,8880503116814888),(2517,30253619872),(2519,24274774555677),(2535,24274774539805),(2546,2328567414023474731148),(2547,10256280469021),(2559,60119211),(2560,127732),(2573,1663419733860616792621),(2576,4511425704497862827),(2578,16860476164749),(2581,4406374608944669),(2604,66974401)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (packedGroup 6 0x2d4aafd3a4d95a65088c66214e8bac6a4cd178c5ee08a85e13a1c11e57c4e830eb99a539fdd767cf83de67e4e5f01386e5390eaf6be8af2d38dc9da1b94e332769c81387d2b20a141bb4de93764d881ba3288bb6a9c4e173468ca2b4ba59101cc9ae92c8b1601c4df34f1a6f64ca4cfb01280ad32ac85e21887568564c8f0258c8d2ecd41a2ed9455240dfce3fd48cb57b804a4dc47c357b81324dc45bf34a8ca90cac5c260388e9047c0be3388132012832a54f811e52e895eb4d8b6a51d8b6e1869f3d047c04a04c80be0ca8ce254f894e047950aa138fce89685be37c432b04c8ce202f832a257ad360c788c90cac0be338813222ca486611895e35f40bf2ec8d8a02f811e0128a0e33e894e9f4832ab3e8e9252a8fce3f48fd608da19a92fa7521f487c21f3855a2409f4652996d25174cfb02f8ce2047804a9a495052ecc11e04c8bb2253a30a3a48c9208d884238a4bb336282a202f8ce2047804a541ad428f9949502fce163388132230a85692081323ea831e5f280be8e645bf098895e0a488b228991361a79bde2ec8b1e97285ee33e85bd338c1323388e1d31ecc7a1404e1f387831e864823638bc68a5714e1f387804a551804a047950a27588929238a3d387ce1e047a4869a4831e5e780be8644e1f047804a2758e1e2528a323698fce91f950d387c04a53e804abb094e116fca2616f869e34eaa266f782928428b223c187612c1c69e6a8411f0478b06253813225785ce92188b2385831eb4d8d7e580ad7a5c74e170c78fde04c4b0704c811e01289d638594f625789fe2c18b3e2258fd63578f7e92fa6a209894ba186ad3651d4e1704c895e047894e173411f047813236cc95e22c8d7f2899bde34ead365904ce38598fa9173e24e3ec8e91047c13204785ce61197ca2528e92893823660245cf047a48601289d635f411f275804a04c811e1738e1627faf6a338831e04c8db28e6866e5ea4e1727f954605d831e53e894a28c88964318fd23f58ba688da4beae0a22a5478c921d19a561ae870a961ad7d173e4861734db30c7895a34aad36bb4a39a08aa11638f9261173c11e04c804a27585cd194c70a19445cf19885cd194cd2a74a8295173c5620da89febda8ce225688b234aad3651983866138db26d2a1d5047c132197895a0128a2e0479c0e3c6831eb4d8141047c1323858e1e1979c0e17389fe300836a25688c246a931a5c7831e8a886520509ef20719eb2094811d173e06e4158f121734e1f01289d6551949e81b906a8a48a3253e4e17921804a2759b425218a32897a721298cb3e2984dfb845a80137ce47a5514d3728195ad2c1ca3253d4aff060883d234c96a2c146df248824e0a341332bfa2b2275864224f8afe04c86de77f9ffe3f4a0563f388d23f5a4be8668f12341831e24faa1215b9bae5c596ca2cf88969a582367d182862da80c69ae9ca5234c8328b18b7aa988c9234d88d2a9e831e9ef46df04c8afe37ca2b20a8864201292de37e953e52e831e091a77e75fa56651d812e21b86dd37ec93e01289d6aa3a4de41aa29228c94a537ce8b22bf4d932259f712c1cb0657a4aff5b9864204c8d927ffa4863f38fd23f59dfe825a19a92f971a5b388960a8868a2bfa695364c04a3648df252f8246959889653e4df3364804a275a8fe529a3d6879a479364c04a2758d7e55041330c7813135fc66253c49df25a831e8a8ad36bb28d2a864838f08a86060e383a1233ca822a38c26788484382e85ed1e5e0b6b5a85e11bdc656003404b28b8d1e01288421bd830635089d600a87961d2a4d2248895e08d8782233a28e95996a299e96a5233c94e5e8862228da5663f696a25aa901a94a89de5af960e06246f7350802a195800e03d86f5210c79603d80f228b800d1e5c02a347804a350ac6e0c1a3f11d4c9ba21846f72daac6e7df404b35f8d923668df2347802a486920e484830627586a683da6220bfa4c64b496b62ff818206a804a5db975e24f82462218a363f38fd23e3a056a5088429fda78623387961d187521bd4df335f90c23644dbf28c88962d1ab0536ed12e4844d93347802a382978a275a47a421a29228c973135fcd1e1958db935bc30a0bf926a60c4d4ba219c4934bcc3a7af44cb0c2869a0bfa1e2132a152a1c4d1f0c2869a1329d226b04cbfa179dde7ba4cbb22c901532ac9961824c9f03cad45323e0ba4644c7b22497d102fc94a02f4bb315e96fd2ebdb9a7cb4b733248b712eacc9208d8b7315b85e52cecc9208d85ed156c9ee156432b27483292cdc95e3e24adf250ac4d2b2c04e7df44471218445293c0f249449eb03c8e31276c0f202b494703caba921dc0f270f47e3013993d1c4c64239746679169b7d179c0f217945ef03c85ed178c0f2178465f03c8665196c0f2196465703c865d193c80e4b2463f3678d1d18cc0f22b7408703c8085180c0f2bb645df013a28116fc0f283c45b703c993115cc462a0d45271609585141c5823d8400b00286ed123c0f2177402722f8025) (packedGroup 6 0x114edde7b79fee3179fe100cc95e9168a0222c80322c78b1a0e68b0e3b698f25784127644995e62f994e168958100cc12634f8a7e916860a181aba68e686d2a5f812634f8a7e9168606ae9a34a3758dca15f80322578a0223888b229e81429e2845295f87ee13e854e9a98ed9153ca7aaf644fb28088b2199a0120c6a5ed049cd3e29f8a7a050895e91688b2049866613e860664ca78a24da5ee1d7a4fa2a18a822578a0222ca7aa755864e72b88e237182528c444fb64c8b1d049c12628084fa2688de913ec12629ea7f222c895e2c7a78a9168a022418ed9132c4ca7ad9ec630f9ec9132c4ca3148c467b444cb34b9eb90e4dfca3138c5a7f942173128c5e7f5412725788b29168a022f881263b6a8ee0e682169e28905085d8f663584f263241270498be234f8a862a081422578a0222c821624da57e1d78252794421712c98f6635a97a13e9955049cbe213681262f88a028d28c8e72b41270508a02371993225788b20ae812634f8a862a08936270a57e1d78122556414328085c9034c612185937102ac14210f80d2038856614f80a9050c0e234781424c985c68ac93a2034a6f62728a09050c0d24098131034cd1e0c785c603482168ac9042050937a4dc935ea6d99aa66241431718b6a085a2b2050945215893f9050c5c6085a2b2050934e4cc868e1324143171821666a80d28ac80e20509402153843e70c889650b839250689ce2ef9ae90e4ca22227839278e41430a9821666a894e034868e9279f2aac98c9241e90824218f16406a292363894e171854ea1381424ea93ea916843e5a18c0e28186462218c6615b93ee2e985e61e59d09050cc0e87d40d303882164c985c68ac93a20348a2e9bd89ca4e4a45a3c6831e05043932e682dd085c13225785c691680e22808c02034a2b228b839219b82163c68cbe14c86d6b92421704c8a0222c80e228b81421b58cbe36c82150e4c0d21b8853204c895e171a45a0388a0230088b28ac8a2e35e8db2a6d40d3171a2b203480f2038831e0de90420e445378e6895e094a2a23a3439314d831e03885fe08593a24c9939a1a48392186a59aa93a60a1659bd517fc5360c79c666f9834e161937aa9393210f4dc866f9834ea6d40d303880f204c85c628080d2b1c831e8aca39a257823617f866e1b395c62da8b6e7cf9ece75d83d20859b4251e45ff0c7813225782968e6825203c914e17f45c717180e2197831e5ed45c7146811e0388aa2340934a1c7869ea2c944e2da99aa171868a10f9e311c7c51a04794561c7944e3468c2a19089ca24f934aa0888964ff471f30a8642272851a0478c821c74c2b146811e11280e22a893c24dd834e1978e0d2bfc6964c94a4f0149c8921dc5a272e45cb2578c29146c00a14681320388cb64df8a4e03886a24c9869e1908dae0c7a8b2a849bde21d8b6a4e685ca8208ca21a29fa5293c00a038851a04c86424e88a4ebbea9122bf938d293c00a2934cb7002851a04c80e21909d02277c8964e145cb97885ca91c400b36b80e2197831e146813227796e600285662da8df235649df36b80e219786422778d067e38ca232d93bd387c47a77e4db302d993271faef1146c51a36b8d01171e87a2e68e210cac5c60ca4d5b4dc854e3564bb34eaa1f64ef451b36c851a293c0e22ec8a4e4c9451b257851a36b80e22ec831eb4d8b6a19786ee14c8d5a37cd9aa7df4d5b27493724fe8bbaacd4b076f99cb21229a39146cc8236ba8f62c1811e1464c2b097ac652eccdae047451b27480e214693264d38bba9c5906a8a48a324cc451b2748a4e2ee8bb2324ac1e146906a8a48a325004bb32938bba2568d2a2748d722ca851a14faa9e5004a4f27480e24e8a4ea421a292706451b2748519282cd5ab4d45ff6f485fd1bac4f276e46532538d1a4ea8c0e225a791038ceea0384563225a47a30390824068f29132c8965a140e313280e242280f2013856227693b9158c4ca15880e2422804e5b989da4d0944a4fdac8251044cb42280f204784ca4f085624d280e2515831e4ff894ab1f904251344cb42280e2047856203c89d21328df1158c5623e044cb0c7904204784ca362831e27485621ba866e3a2934659193f9132c31e27480e204790f643c9402252889628c8bb274090c63f48fd605d86422e9a23692f895e4d4a22a8ea9632324865251440e342280f220c8a26013869ea849bde7f08e2222e8b1a35f84ca2578f3a05b81760588a0a2a98a4e2c6831e03c8c2a3879f4608a80e1387cb1aa60a9c23874f3b42280f2a8488ba35f895e20c869e3889bde2c684ca34e831e03c85623ce9f4603da54a7ac9cde51c4f3b2c6a972a7082093cbc8924d84f2b15197952eccbb2506889243146bb32486b93c7ea4ab224f0757f84ed15dc8be15da2e93bfc8968f44efb3499df13bdca02afc4eef26b89a29e2a4b13b7d3c601297113b6c95e833a846ad19cad3b5e81611745fb17e96413b0c69e3974b3b74d8b3a99e4eaf76e99ba0f79cd53a7cc527a44e9b)) (q (packedGroup 6 0x1c18702ae7818221a8bfe42d854a87d469f19ba5510f5ca722a0835a18d8b5a1778c928ac81be00780421c0803a00b90e68ec90ae42da8e294c90be23ca06607097e506fe2b200a8d9a0d683d647a8a061a788f222681bd1a7c35a28889720128aa50f5c02a480863648686fe2a08a722d6a43a47841bf29481f206f83d51a6c0e220e806918dc35a288aa1916ed23200a90f5155c6da7c944eb038865d115ca8e00e84560c244e762e84b313980690c9dbf26fb85866f2431312ca5450c2c4eaa2680690a8cd9a5a5418b1de86861af411f346a36502cc1960638186392406b0c985ba02c802a06282a2047917601a89da02b830a2a8831252489ee15596910c2e46e0c2a92a02d431302c82a200a8c82062430b1bfa8d64c3411f0a880b200a818a047806a04ca932338406b02c802a06282a20c9917a0c280f202d869e18d806a1b8a98aacb430b1a880b1047c0b200a818a047813202b832602c802a062811e04c96921d289e20c4830a52485570a8896a02c8d2a8e88aa2a92905e4158236a938b7288a431302c802a062811e04c8e31047c3260a8895aa4c811e0c496921a68cea23a88de08d8aa20c980b2155905e524455726680b200aa1e206243130a8a93215580b1047c2a202ca93200a818a04780b200a818a0c482a2a4c8aa225683265a494921a68cea9f388e90c9c04e0c942a302c82a216e80ae02c82a21a8c02a3ea81891a6c0ae02c45bb02c802a02a8189155c02a04781890c9c0b200a879272042a302c802a06282a20c987921a685ba52543270a880b200a818a0c980b20a8957600a818a3b085561a6d5761e5802a3918189155d69aa92905ea93905615542a302c802a062831e1a880b200a818a02a82a245d917a5a28fde1d288ae278869a5248a1a1ad866e1a79692363ab26a92a70e416819641e8f5a3e98aa259b8f7249a878a59387ba5978a0622795da217a81a1b792651adc0b203c802a1b981891a6c69a0bf46a302c802a06280aa1a894921a6917635b46a3060968a1a2802a062a6fa9c38eaa5a4a19a3c5a2368ac8aa219ee4dabaa85572eaa4dd092c692204a5d102cc0b209293a2155818a3478afd155c24a4e8867a02c424b09293261a280b1092c0b219c86a206240b309280b202a939502cc6b6155824aaa68a5688fa64695c874a4e28bf23af88a21c39fbe4e3a6b299280b274c93a11adc5564e686b64e595762958796b47a7de4e246b702a8249155c31e092c24a4e5957636b804e15588a63f240b355d80b230286b5155c24a4e585560139f711addd9e1d24557092939615593260c5a34229588824e34557155aca64e645571ad938a2239681092c9de24193a206285564df88422a889a64e68e0a00993261d282a609249a78f1adcd210c18a8caab59155e0f64c988424e69ef62a8ab5a3f38fd28258f1288d939a7bd8aa2274a2320a98d8a516a22a09b855658ea26d210edce3f4a2362698aa2274acc288a874a3248841269e0f64c9adce3f3a09688c8912ae781823f6901a3f9a3463f5a4be3f4a056916874a15286c6065938e4e1ac5a87d938a2ffa00d241c18a2418fbe4c949072418d1a282490726989062538a0b3829399269cdf60c19c1d241c9d2ac842e797ea01a0b94843098895e38aa2ae210479796287491e4c326062474b190818a00a9391085c53208583911c7db126c78d466ca46d334eaacd009cd3aab38025191d74600a940d184c02a50145ff1a294d1171d6b2186959d009d13600c8d9a8ac8a0222c895ea898d3a289a15694b85c62e48c1a0098ba1171c95e8238a9e6f88cce1969802651454f481853701290a513ed19e00a9099050d6a25af96aa1f696b5049d13200a909500cc03234f895e91688b2049855e0e680f61d2866618181d610ba4fe9e28b0261f9955049c95e22c82ba34f8a7e9168126050a2b2a29831e02aa39a44a8c2e2c7910e6484143257803213e85c60508a0295f812634f853637aa0de1538a59171c1ee079828514dcbe215a44fb91688b2257825229faba614d412700c84fa049453734fa2eaa5f8e3d13ee45a0c786ce14d4127b1c8b6a9168a0200c8d3e050895e22c81262c68b1624d85c6165a34a37584f9171c95e165a57d049e45a2808eda34f895e22c8126171a34a37285fe24d8a2a67c989662b99360f8990117fc5c600c879207ea399172c1661e9a03d171e45a09485c60498d3e9168a023b68a862a08032050895e22c89362c9839e01189a6267984a07981ce79d8129049cd3e050895e28088b2049a57e17295e224d45cb91685c72c8859734f8a7e44a412734f81263758a862a08032050895e22c84fa24d875e165825223680464999631165c8b22578d3e00c812637584fa24d854e45f81fa1e44563518802a4c8454f0808206ab144fb267989208181ee80f4127b1ca45a2808eda00c8d3e2998142257a34a72b825294581262a18a8228088b224d875e011926613e84c619644fb1e98dde80f89be077812a1258659) (packedGroup 6 0xd3c0e201a84ea14a834e0e9845a3b846df563959a0ce95911b6c58202b46d782683091b4d4c600a9335188c6225cb88825d646bf13a86551a6c69a64446b77449e821619e6d1a8d91262f858663f469b62f85a265746377449e821689ee116edc6621d9be5164c96a35c457f6b59d7611c9e4d15ccb1a94f45573ab91d20f18e8100bc6ce038802e01a45373ae9d610ccdd620cc9f8512bc0e20648069111c4ae14d858a1119b6114dda7a69b44af683846e11e858a6a0434b69c84ae162834912bde6a6a6846a780434b6839b69010c0420d0c0e201a852a1974043010834a0d080f2038865e587857e8288c8a3778a027619ba5010c34201043db03884ae01a434b0d080e201a834a0f684af15598d90f6c3420d280f203883da1b38fc6761825284685663a343db038806a6e1aa363b8434b0d280e203c83da1599bcd0f6d08e0d2c34a038834201a86ce1978dda372857216483daa7680e201a9a4614d9b5d0f6c0e201a86ce15ca0a612b98660f6a841164c0e2829989a627a84115cc57212b859216e848a2919a8516ede6a1619e7d164c47e637457363e859114dc58a47e43db62698b6618434b0388342197834a2808b9a377434b6d380e203c9cde11343430388bf20c7806a14a8dd60d29cf60388bf20c7834a375806a9f5852a03c83410d2c0f2784af66ad44343ae99ba50c9c052725401b15c83da36e85720f6801a14d83da15c90fa16e9222006919e429a05a3fd91fe3f4a19a0d08c921b483250d0ed568d243270f6857243e801a48b8d1a4298ff63f58f7e3f3a096467a05a47f894e0cf83420d2a6ee353861a2ca9fc244c866e28e842e326a79609d85220c945bb15c83da467801a1b488e648b44fb70b9be611c9a390f6c57213e83da00a912e43843db1b4802ab1490f1006c3da15c801a13e403f7d38069006c322993804e0cf803e006834a09a85ba6e243db15c83d918bc3460cf87e69ea8069137c4de755806916eca9a29d8d0e88f8d0915cc5ba18d80e201a852a0d1833e0d29cf6375857214c86ce75a862e7499e0611d9f0d18bc3460cf862d15cc63616e80e201a852a0cf834a73d8dd60d18572a249b861619a9275e463713a85bb038999601a44570078b7e2c4a4b22a78c7e379443f299a83d10cde82783846e7d043d702a81410d6e116ae98c8a37b42cf66d9db60f79cd108fd6b200a93b9050c1424ee814200a96b28ac80ad050c9faa29a1d22598322a7ea952292886e228814200a93c64ef93aa4ec962e4eb41c707196ba00a93c1071c31e02a81c65c396ca88680c6a54aa9a1f882365b786428859715071c0aa06d970d06fc53e10fa536461abae7a99dea66faa0e7ed9ded02fc432a80842100bc6d6071401f00b801e02fa8a60f5402f00780aa00b80be007a2b2a29930234680e2bd88069007c01e02f86fe06f823e00a90fe01289729bf830ea7e826233e423f06f802e0d6870242b90925e8a34242f897242d9ed63f38fda896901aaa986b643d41bf06f913600741bf06f90ae15281be42b85ba00780be280802e1bfa45a72b909e3248d5506fc02a00b85ba346801e02f8a021bf9c72478897272b89d673240bf06f80be00b86362a38a8229c8be62d6823e478922a8cb91e908fc02a29c81be2a38be643b90be2ed802e18d8a8229c8b5aa389fe906fc6368e0801d02fc0be02a80e201a8a8e29c8bf6a3081be4bc90de49d8bc20519ad906fc01e1bf804e915845502fc0e2007835a1bf8a8e29c89fe2fa9d09010c0e201a869a1b68b0500bc63600b930643986e201080be4b840431b8aa9a007402f18d802e4b8a8a61b8402f02a86e1007c01e6fe8359007c1be08f801e48a8636486920232886be47a8a9629c8cfe2a38be68b6401f1a88706253802a1af801e2ff802e42f854a00ed60a31b402f00a82cd007c02a06f90ee1a886de1c1802a007804200e802e8ec894e788886e4a98a351c1c6be1a8863606f92c64c1927a24f8da51b8c636439802a48646df06f89ca27492cd1afc7b61af86de1a8823e06f863600a872248a8ca248646df06f8636007804200e802e43b90e6328a3b11afc63608f81be2a58a7233f86567e346a325c823f08f83d702a90dd0b3c1be43b423f038806a06f81324bc86364b88f961908a9629c8cfe007804208f80f209a91be0e2a3d60918fae6d682ce418848a36d423f06f813218d92e23e58a9629c8cfe7e341bf18d86a208f802a06f92e204c921906fc23e00a86a20f581be1af897243f9232b9f8ff51afc23e1a881be038806a04c88ce18d835a2a38a8229c889e49d8beea308b5aa2f8bbe0519ad108fc6a20f581be007804200e802e43da3b242490de02a863643990ae035964a2ff9e22076823d1a8c1be71c43d728581bf007804200e802e06fa2b20f5a3b243786a27ff8fda40686b742b90de0d6870270286b65e890bd1adc6364398bfea3892c11a8c3d606f90de8ac804200b801e00ea3b27ff8fda4068fce825909242b8636439835a))) (q (q (packedGroup 6 0x33e9111291ca062a080f229144cb132942222093f5132c89622193ed0e4c3924f693e64f489caa4243934f5804a5da4217132821631583910abc1660aba4012e5c02a012977d2e4c0e21954b7b28a9a220cf804612b809a20641930cf81920caa8092dcda9e685859a6b846b303d8211118c4621ac434f118834d1b5c4621b54b6f118a0fd010c462010406b71e80692d9c4629f1460f18380692c9cf0601a4b231188b6505ec17a01a40e303880692c6cc9e01a4aff118ad312acc46261444931248069214c462214466711886652a9c4623af494725180692a8e19601a451b14680692a7e05201a4a9b60080692a5e80601a4a93118a3512a3c462761403711880352a1c4627984a831189c1529dd60e01a4a7311898b1295c462a124a471189185285e18601a4a0baee806927ac4628a649df8488069269c4629f24977118a0c125ceade01a495b1189e3d241c462b5248f3118a26523bc46267248e7118a535237c4629bc48d31188b99233eb9601a489b118ab5121dc4623fa4843118aba10c7c31e01a483b11898a1205c4628264813118a8911f9c462aab47e3118a7a11f0c4622f14797118a15d1e4c46282a478f118a0a51e2c462827477b118a06102fc0be01a474b2f48069134c4d201a44bf12f80690dcc37201a438b1188389131c4c601a44b712d8069133c4ce01a44a7129806912ec4ba01a44c3130806912ac4aa01a44a31288069127c49e01a4497125806905ac16a01a43670d980690e0c4620e0456b11885691c1c4622fc417f118817d13bc4ee01a44e313880691c0cbde01a46ff2f680690ddc37601a44db13680691bec4622fa465f118865d196c462196455f1578069058c16201a416f05b80691bbcbe201a46e70f5886505dc17601a46e3bbb804511dc47635c46cf2c3a2e51ace7a22bb98520a1434f82aa86ea25834d092c2a609246432e580b5007c01e3bb460f0078ef517dc01e4594073007807105ec01e05e45f30078d3516bc01e25d4567007860d146c01e763450f007a45d12bc01e4994477007a2d5113c01e86b444b007911d0f5c01e99d43d3007af750dec01e5f7431f0079e510b7c01e99942970078cc5095c01e9b041c7007a4b106fc01e84341bb007a36906dc01e86a41930078255051c01e8d34133007a2b504ac01e80740eb0078bc902fc01e2f340b70078a9d011c01e01140579cea39e11d805502ad3ae01294a900bd9e231199e5002c02e0c7800a15980e201a89ea1bb402f16096e600280f61599f4603880be00b806a42380aa2579cde0e685f211380b603881be01a40b710dab8eb059cee17d858e6e140abb4d800b002a8a600b80b602a936e03a831e1f0a8ea8fc40eb007802ea29914223483d61b68d9aa988b7a14340b7002a45a0f580b68ac80aa1b640b7002a8a600b80aa4db400b00b80e201a80eaaa680b6002937502dc31e02d967638d802e03aaa9a1468e8503ac0b659d831e03a8e5e00b812a04c40eb00b80e201a937603a800b002936d03ac01e59d802e4de9376425864202d831e038806aa54ada24d78bf22ac93624c886967e540b759d80e202d8bf2a5480e904ac0e26d0806903ac02e038806a02a80e902dc0e219b967600b806a02a80b603ad36e6d095f502dc0e2197967600b831e259a952aa681b6baea2a219080ea06e80b604a915104cd37a04c95f502dc0b61ac412b04aad86573412b32885ae575ad1e57040b704a81f6079af7202d412b00781c61908192159802e0c780e20a58236093804604a80b6a548ab205193620b78ebe4d7886e228988e1e39365051e952159802e038806a0de95d256f8bbe0519ac50dec0e258d806904ac0e208081ce0de87a60df84d604aa7fe1ce437b159802e0c780e201aa6e271d42df4dd93624d78bb6a4b4297190856600b831e0388286ab482020b7a0b60e098a20df8aee164837a1f0829604c86ce66a9f650a5c29623b9bb90dec31e0a18202bdc41bb06e93710b7c31e12b429756e888e57241c71128193159831e06481e694982860b781c625783d1071c31e07982860b7823603885660de802e19085b20a5896a34187c29de81c688b957d1b3c1323cb41930c780e201a85660de81910f4c02e35f80aa02b936d010ca762a4402f038802e010831e25a82860e9ad7e14aa04e74340431b3926a00b83d20e9831e038852a0e08ada7df831e1b3802e75181b601046cf00b83a60c780e20de85290b7c0e2a54aa9a76140430b781322d18b425ee402f01081e60f483a60c780e201a802e064afd6038a9dd00bc042540831e0f486e607980e23fa802d0f4c31e03883a603c837a0f4852b0e9855671684eb39f84ea0f883e667644eb8ff9d410f4c01e038831e01083a603c837a00686ce01a80ea93184ea14aa2b20f4445b20981f6205437f07986f90d3c97e0df42df0e999aa2d193f9010c31e1bb83a60c780e201a845a42384ea14a804237590422da8b4e17c9cf5010c3a6038845a01084ea0d38b9a61382dd) (packedGroup 6 0x12c80f2038896a1578d2a9a9813222c8086b789cde0248dfa138a99630caab904cc0e225aa6a691dad6a34a84b204c854116ac5aa3138c5a7fd45ab7f785533109fe104ccd2a25a80f2006865637e8cc23368ddaa6591066968131150c04e24d898a2678a220d0994a07c9b8d14ecfc602a451b75d9bbe16a9ff1134e9a266644cb4c8813a4d644b312c86bd131c88e5cb44b313484c60388dd637386ee65180aa3759ba603c9cf6ae98a7e34ca2c208a863609a807a673ac1610d854a1b795a1056c066038a0ea2318f5639e815a00a87225da44771459cd5115ca22b2f444f04e93d90e4c04e51b813a567434f188802a1324343013862204e804e0d3834222094ed0d3c89622194e50d0c04e545975a04ec2a60d086ae196865604e802600aac9eb4089ca39aae0d04ec6ae195865a0d082a619d802a04e854a1b0a82e4138196273942e285941904ec6ae0b586aa0d082a619d813a242aa4e3c5856e8d88ea224bab7264e885624d42df0a9867646240d300a80d104cca262d5a78a0b78132ae487610d0c3420a986760b5802a1ab804e0d3944a1aa8d8ebb4856e39386390d3c3421ab865603c88320138d2a0a9802a006a8023358cc2113942219a93f50d0c0aa0d0804e00a86aeb0f8cae195834e00994310d3c34200a80aa013ac52512434300a85410b2cdae195423f094804504fc02a4fe40ab03c804e02a834208f40ab0d0834e02a80f211596be20c86560b5874e02a80f21a293a60e496b62ff813e87e8c9904fc0aa03c868a4e989d6195865a0e496b60a9894e46691a2065818e06196aa28596a6224a84e4a58fce3f48fda09b8f12866901a0b2813e38e8ef271484f6aff96a1115c0aa03c84750e4c0aa0d080f20e484565af847792193a5115c39202a834203c868a348845690593a6571896a08d8efa58f902d115c342195434f0d3804a02a80f24e943930d3804a02a80f20d093a5062c8b227f8cba270ad0a4ec40ab02a80f200a93be38280aa03c802a4ef86ae0d3865a19582a606293c620cac9e27289ce4ed93ae3368a99062c02a3ef88964ea40ab00a80f202a818a92493c1062c0aa03c804e06283928c98edd0e4c0f220ca156062c0aa00a80f20d3818a4f1867689a80264ed436f5a393c502ac61e00a80f24d5836e0b586ae006804e0c1a5c6196865617d93aa08d86724eda67a27280aa29d86523b7436f187802a03c935619c836e4f1af0a14e802a03c834ebc28532728aabe9c389ce21b81824eb81761ac436f1ab865603c834e253802a00993b627285e90d3c34203c94a200a93290abc54a4f441af06aa37101cc07201289da06b834e22781aa1e797a2a06875632a8c260ab8b7e2e38b7a26689fe0bda0b6207817607ba5b50d3cc2e06bc00a9ca807200a804a5e081ae2769f8906bcbfe30297b25d6407301c8bfe5ec8f0d064cae62db4073064a72a002807251293e615289d206b889e06a9f065e88b165008c262258dbe2df9ec27f7937a2ee855d06bc54a30b942e7b788867f8820672d4073064a72a00280720cf83920db93da06b93d20d3894a4f241af9ca93da22781aa7c181ae4f2817622587de7dc434f2748d82221834e28d436f064800a01c833e0db8392360829a1958d86380907a3c5a5a605d81ae7e24393266836f0c182f606a96290d3cfce8968d8638041939ca800a01c8b9651194564f8819227f943a30386827ff8fce896a945064e72a01c800a2e594560cf8c0e0d3817605987de0db9f8a30ba50a227879e5e8a81a74285ae2378922064436f2b98b6e7e2434f9ca80720028b965158c0e0cf81ae0d387de7e2434f51593e2303854a7b784b67e241af30ba50a7c597a2ae087562db851901ce72a0db8a4606b834e12d8a1601c802a1528c2e3c39edd0dbc00a196836e2a4807e003436f01c855203c9ea2291836e03c9502003436f03c8a0637a8de266ca5b69eb8a8106bc0f206b434f1bb81762a584b225f855e833407300280724f68cfa01c800a4f689da281833e0d38de63788d9e3688ae61bb800e20e8ab22e68bae5de434f01c800a5e0834e05d8a822a8434f6d093d901cc00a01293e63638072281800a0db88e60d3839205c865a2a44393012a1c22ea92ae4f7436f0028a4601280720db8a9a28581761bb8a062ea93de336839282da2950dbca1605d86ee0cf8d9e368897e2bca0ce1578baa13993de37282de297847501cc00a01293e603c8d8e01c81af1bb81762a58a823784073002804a2e893de2918a060cf87b20db8baa22781aa7c1879e5e8a81a248893211581ae01c44575e889221e7889ea0680f20cf816611584ae064c19282d4bab25393e644e93d297a888642090863e6a29228d896eaa593c9115ca060cf889e06a9f061e797a2a069d0a115892201cc0722de47b328187924d68baa87087b27424bab4f9913a4f4a5ea22190824068cb12e8c33e0f44b9b0b78d692a0c9b62818dc633d9b79291ca461bb817628584a23788c2e2a5897e82d8cf6)) (q (packedGroup 6 0x291cb6a2bd498b013878a9508206228a7b11a8c34a7a845c307e829104cc00a382813116cc2465664133a00865a04c45971658c5a3a745977d98c567a3453b170a42d113d47604e95a50f8c04e1138335024c0921ec428b66783e20a244c700a804e534a16e53544230918781103c892131440b396813a4f2425f02a853a16ca1161a88422103827a09788b29e2a141097c0e214e85b2102840e09d84222b48c9203c8d0a0e4825e673440f02a853a10385b1108c53a16c84221578276ae3442302a840f8458541102c59610284c210380f6108440f10285b216584c2103ab8d165c0f2006853a15992b2a6e853a16ca1162b480f23428c7e181440b10280aa14e86be16ca11612580f21a88dca37684b200685962629cde3b5498b22c898a08f459703c853a00685664ac440b16c84b213885962c3840a85049db98b8cf9165c53a16c859680240d302a804e034844516cc53a1af80aa73d80f212caba63228dde28085b27378a8a11784e2097ca7e29b855e2d7423f097823d14ec0aa6e9853a2b480f28318c863428dda00ca2e228eae3d0ecc3b267549c30228ada0e248cb4f788ca5db498b694898a13846cf10086cd26bc5f64f8495b17d8f31232c02a02a804e1b7895a53546b33949435166ccfa11188cab149379121c29207ea1910d2dc9e1ac8532121846a7e19e5602a834a7fe89ae0249cce16649af1219f8603c85320d29ffa02a846a795838a29badc67c3858e7d046b372785321ac9abe03c80aa0d29ae226b838a29badc66a7858e6aa49af02a80927338b71266d74a00a9411262c12281f40b733b8cce00c80b5256e7325de45ab16a9eda7b78c3e7b0492f567802a4db48ef25a8e9922eca961bb897d136c4da26c84ed211c33e0d184dd20ac8021c1482709f802a2a947573c288821d542e71a582e51f9dba2381475f33480bd051c14638640c31d780c10f3c3ce6f246331e4881d111c446567424b56895aa0929461166df0e1669bc112edd8279684726b7428b0f283f6661411f0139115044cf9a211408743a802a488405bab0811d014c05a07b805a12e80866548112014405b22ca0b6021805a26a898e2098afa22ca0b60a24087021992d11ec41615a408702a9e1218c990e62185a6656405b64b805a021863222ca0b63a440870169e1264b405b22c88be021847a22ca0b61f9898e01689ae0218dea76547e702180f222e467729584b911ec0921708269021d952021a6060fe882a634992e02a84b62568f5211e892d021c676021992d19dc99a262411312e808a0cf882a0448fe21f98a6a23b8675266c602b9d498b22ca0b6016a9d2b9d493700a941524bd85e61d859a61a422f514804a60f422708b8226179474f3148c467e0471b22f822640a46bb170aba519dc92a22f874d174c71a681453714d9e0d0a6c04e27e82990dbc9fa73aa6010a8c1424e9429b2348de9062e4069d7414300a818a0a681424f0429b00a818a4ee836e4ca893600a8dae06293ba23d80aa258a94e4eba576932418b00a836e4ca818a4ef894e0a6aca24f0429b23d802a062892e2ff80264ed9ffe3f6901a1528bb1062c02a2628fe68d1818a4ed829a4eb836e23d802a4ca80aa19dad6612485d24f0429b00a818a4ed89ca23d892e0db898a3f38f8e2ff932a006889219d82a69a4a9164f0a65625a81b64ec418b00a88f624b898a3f6901a2ff80aa0a893c20629a8a4eb418b00a88f602a82a24f08a2624b836e2628fd692f8fd288d8fce3e38d222ff88324ca93aa225818a0a6894a274867688aa9161ae498b59693a924de38e4ef492f23d8832b08490b0318dd106de4169088efa30681b519acc2e7ea436f00a836e24280aa19a490b1a988f5241c9cebb348f700aae9e4f148f321f9382a5248df252a389165c0f216548c79fb84dd215cb525bb43db0f6830920ec8823444643002aca5069c34619040df03781a50a8ca020a847b363684e1112c01a112478fb18a65e9a184ed1e2e04a13642e70658c160b944ef69384ed1d8d72600a93ed04fc13e5cc47574ff802a5cd474f03080451c8c0ae4f246c31aa9ead19ac6827d4465f930ad29111c04a4d6434b197844623c801203c8a5602a87e2375878ab708349111c6c22e9866a03c8a5602a87e22bb878a11146df4f7804a5de46c323c801274b866a03c8a561f880aa1b784861b046df20480a91b0da9e1629a151acda7e11b9ad91abda3a72c8486710466b19a8dd6197466b23c801275780f22959a71190cb02190465734a896a5f546531e3882118ec90608443bb2b583b918dcd9a2a64623377a3222808a8d17dcdae2e4449b8258fce3ac8f9aad588f695b435306583510e4c0aa132839200aa256566413325a813203c80e202786563308cda3768dca188a47634a896a03c849a17d8291126c4b203c80e216b80de2e7a9ba1829da21aa849a67c462391d8d2a03ca19217deba64aca9ba181409f176809e0a445af07e81e2138413304c9289150cd4a7194133) (packedGroup 6 0xa5b503bc00237840e30009c81034c00267b40ab0008331024c0027bb406b00086a1015c7a2116404f0a2999e01399ae663404f0f99249000c13201a853200080f20e484b2015801a02a83061598286024822a15080020e4804e03c801a159830612c806a14c80560a18092b89968e038406b00080f25a3806a0e484b2015801a02a804e0c1856603b8286034809208aae261ad80e306a84ce01c88aa08740d300083060e480e201584b6157852a03440ef0e4805603b99da7839e8213084b66aa825e75081020429f3d024c0ee03ca86a024826901ac00203c805b5a38cf9000c132000806a0e486be01680e204880aa4cb86168c9802621c405b03c806a0e480e202a800204883e225387124cb805a21c8832185869e89a406b0e480e200083e202a813a26b806a4f59ffe3f38fd2825a0569be81964f48a160af840901ac392038813a000812226b83e200993e640caa4a2738fce4f3adce2858341000c39203880aa03c804e00a806a00080ae534829ea1d976a00986bd000c06a000802a0e480e202a80f217d8ff63f4a0568f582765338ec628084c608d824909dc06a02a8ff63f4a0568f580021e086be253948208d80f2280824b28e8ed901ac39200a80e20138069000c02a0e480e2013800201ac8ca535977a256a4860099789000c0020e4825d000c06a00a839212c80e201580ee02a804e7d099da7839d4213a815a471892e3b28ece3fda05a17d8e624018fd6566844e0008aba2578a023dd406b00a8392038805602a80f2013825e13a815a01a95a208d8539056c55e10d41234d1813a4f7407f0819a25018edce04f4057015807e09d8392018807602a80f2058844a08a854101fc06201580aa078a935018c05603b80f213386029dc843201584ce03ca7721808a56018a25203b80aa169812201f8c5611b9e4d01fc0f2015a77218084ce295800a02a9b8201f8811048c0aa01584ce03ca7721808a5601885a6163800a6f09f0e01fc7de08aa02a188405701580ee03c9a7e056860201f9a9613c9a660ffab466b88122092415b0159aaa02a9a5e1679a16048c27668e406303b9e5e7fe846e7b84057018812204b80ee015831a11c81fa6f940570188056048812e03b84b213881ce6cd851e7fda98a1449dd5018c056048812e03b9e5612c831a07e84f9015c12204b80ee2e987b207382020159cf26c09e424978c3e796a98a76483ae783405704880ee04b8ba61ec805608085ae01887ce7264063040812203b812e2e987b207383da0188e7a401815a0b28ab9056daf21478512760a98a735406304880ee04b8ba601585ae05480626f9412311a810203c83f6833807ead1812e1808122894804e125827610e834a0a084a20e188ea31587d27b8815a6e044a302a9ff21699bbd10ec12e180807e048849609d80f20fdab4612c80aa7fe843a6f0449718080f2894812e01f812212c9c4272c8c5672a446b03b80f201f83f6ad19e5e180812e02a9c2e09d9b6e10ec5a60d243f718080ee0ff83f677e9d9213f9b020729c2d0fdc6020ff83f676985126c281ca710412303c889a04843f713c83fe13d9afa0729c010e1c0aa7f185a66ed434b03b80f27a09e0e11a84b2138807e0d2838629984f2a709db90d2c3fe1ba424b02a9a12685412303b834a7b68e1e6a540ef09280ee04881320e484a2125825e2d3a9860fd424b03b81220e484a212599cd03bc1320e484a209780ed048c12204c8392038843a134824a00a84c9134c392038804e04c812202a80f2166412315584d230c802204880eea60412316880f21af84d230c8b9e3668a2604891c2155968e03b8585168c39215584a21258b4d161c1320e480e202a8562132813a0a795a2a1d959903bc392128849603b455704c8392128825d134c6be366ac210fdc39212c8496027c09e7fb9fea3109ecd0f7c062134439300286590afd3ce4f787164f5409fb849eda30e8c567b7406b0f781320f783f60af895e0278fc601a88e237686bd01ac95e0a4a39a0068aea235a0c637580b617081e207f8b3617587a201a42bf0f783f625780aa0e482be6e943f702a802a23283f618685b10e4c02a0f780aa01382360e49cf61a683f622c853a56885ba09d85fa155453b00a861a171894e111948251843f702a804e00a88ca18685c68f095990e4c3de02a802a8338daa1af9fda14e88ca2769f0a186858e0e443df00a9f2e16185a20f785da7e385a66ec8daa7df8bae56883f667b827672045db02785da257a08a40f43df00a85867cb85a2758859e0f79bb1168d5725ad8b421f5458700a85a228b85860039c8207f8d925a8458725a9f2ea00809e75885861679efe37e9bb1168d92e64c80ae0d58d2224ba80225a809e590aef10f7dd6264b99327cb802a0f780ae34e8a767e385a255c96b2bbc89665904a777cb992e64c8d3a845a2ea7bf896616185c65c243df00a804a720827667b83de568a72e518447b11e84bd0a6ca7621d829929dc04ea174a6f2e286f9)))) (q (q (q (packedGroup 6 0xba780b300291da02c8a2e050836a10c97320f4872110cc00a10c9736050973a0da868e02c832225991da19785665ca443391a80b10dac00a02c8e5a0da9736874864204f436b00281425ce93ca39680b2a54910a5c8414300280b20d5813e0508642396415b0d981590c3cc2e0f6414386f80b3002843239682be4f280b204f8ff63f3aa4a5ce830e34e8fd2866a0969be819605080265caa05a5a88cd20da43b729a8cf21bf83762a787ce1cc855e291436b0028d9a476a52e0959b0633c972203ba1da1bf430f002843239682be4f280b204f83b65cd40b300280b25ce800a0af8432b608e5902cc00a28982be4f289d610c8e5a25a80b25ca88b2a3d966620c97361a28f229d795c628f82360a18a3a98d848627f836a05dab4613640b300289d62839ffe3f38fd2866a23602c96065a840b3002a09622b829e47791d67bd9736936aab29be855a2dd823a09080b10afc00a0af972d018e33e00a93f60d3800a38280610b7c00a0b78e5a00a93f6274830e96b94010c3c02a0c393f225788b228a8d3a6ce98050c3cca200aa30a4fd42df002802a0b78e5a4fca1be0c3896600a9402197866e38442df00289f24488e59050c00a1d8412700281421588aa6049802a0b7937a24baa4a3f3965a4d74143049802a1508e0a4dc800a049802a0b7937a2a9892e6e4ac522728141150c00a049802a0b7937a1a08aa624b93765548e0a4dc41434daa45a05044933488c1a30781be8b042df16f812628982de1a9867215086550b7c00a1588aa616f8126152802a24b82de516937659984924daae0e24f85e916fc12600a9372002812619c8aa624b894e152802a8989376009936a111c9ca45741270028ad22a9892e4d689d6111946204985be5688ff63f38fd23f5a096815a4be1a2a6fa58881825658912245818a5698d9a009959a8f59572334958eb1ba18e2378c9256485f22278409062c18a3fd45bf0028aa611194621a2800a2a9844624b85be5669ffe3f4a2368668fce3c4a09624f896a2b4935a518829e0498c9a56581b6569a4a619e957116fc00a25a8ad234e8a264d68aa611194620a7892e27588b2a3d802616fa2ea55c95a619b856e6c3a5f2141c23632485060a44ad30028aa6111946224ba99e56a4aa72b4800a00a8356568ac6e2a94ad30d593722da99aa2b24abb13e84ce1da86192aac00a2e593e110cc00a10c465b19680d21da81392a6e9f6084456b002856923dc00a4f3804a19146c707b80e11b0c40a8329f0517fc00a19c85fd093c24e0a44287002a28e22488960a1434f002834d1aac00a1aa46872a886c281d8686554a99a00a93762a686c618588f6916a3ce4da4a9b1a18a9a2a9cb6a11a4aa303d800d2a6cc5e312aa42b7340d700280d51b0c94e00a867e1b0855e2a646c300282d615286c12a6d37ab4196c204143470cf83460e1434b0d284492a5ca6a74640c31c980c208f444b0cc844a0b243ab21d89dd000c0020ea4a930008aa9165c00216545d300085d1211c00221144db00084d914dc00214d4a8f000a8c522ec00222e42ab00082a91d3c0021d3478f000878d0fac0020fa415f000815d053c002053403f000803d2a2c0028624a8300091191b5c0021b5435b000835900bc00200b462f000862d29dc0022d9471f000871d183c0021834a570008b2517cc00217c42d300082d1124c00212448530008851277c00281245270008525276c0026ad49af0009ba9256c00227744e700084e5141c00214148eb0009d1d235c00266c48cb0009dd1231c0029dd489b000a00113bc00213b4813000a8cd1f7c002a3447d7000a8c91f3c002231478b00087891f2c00269847b30009cc51e8c00262a478300098711c5c00261b46eb000991d1afc00277046b70008de51a8c0026ab469f0009b191a6c0027c6465b0009f61188c002785461b0009e89180c0027d545fb000991917dc00237b45db0008de9175c0027d745c70009f6d170c0027a645bb00099e916cc0027de45af00098a5168c002739459f0009d490c2c0020c2459b0009991137c002137458f0009b65161c00263345570009855150c002645453b0009f6514ac0027a4451f0009f21144c00276644fb0009e8d13cc0026ac44eb0009a29138c00276a44d30009f1d133c00267144cb0009b1d131c0026bb44c30009e1912dc00276244b30009e1d128c00278a449700099c1120c00279c446f0009abd11ac0027df445b0009f8d113c0026cb444b120828110ec0027cb443721d838503ac00207180ea86244335cb804a4f2440b1e7a6710fdc0021e28802137438704c83850f8c002a2a43db0009f890e4c2a2050804a5ac438700086ee05d8309003c002003434b00097e10d0c0027b943330009ea10c6c00277242cb0009d610afc02a4fd428b1da87caa56add50a1c02a4fa42830009f8509dc002a27425f0008a024709cea16d8b22638424b000992d04ec0027dc4133000a85d048c00258d410b0009979040d4d25cb835e5d640f3) (packedGroup 6 0x4dc64e2b8a0b61ce872e00480961fd88061fa8976045c06200d87d60e183ea1dc89a62db857e2ab84ba5b68536045813612d84721f24137145858e04d8ac21288d62a53800d045c476168410f1e0858611c87a1022c5221af403718e8172022808e2038ae21cf803605f831204381161c18a72071825d022c08a003433f5e4864621e82db17a802a508408b05c808a0cf81022b3835e29b82da018435f022817218e835e29ca13a0e1435f0cfa5c205cac16040433f022817218e81f2200882a88f8a7201880cab058b3e84e87dd022ca1e05c863a0cf808a2b9835e07c880220aa23e29c9efa05f80621ba81c62ab8556694435f040835e2c0806227c8ab90d7c10205c835e258ac150d7c172a53a6021c142db2ae835e23a84c21da846616741730a0863a20984e21658b0224d8172059865a2b5ae5e202a09213e89c20b644fb0a085961388b022ee88461438cea2a18a121d5853e13e465b209865a0184a13071a32124dc63a0d2c34aa3980f1209c63a07c8282003a7deb8e89fa20944c3188876a130463b18e806909fc93609f46eb27e800d18ec9de2848639155c55617e876e1ba4a1300388a6a3b8649283c8a600349f304e8c4e0f649e3281877a17d499b48e8109133c4ce2668529154c4ca1db869d147c1d603845130958869138c4e23168c3e17044e315484f9120c0d61b442d30b486bd0fbc3ee0f285110f0c51e12083c2138499b1db8619260c4fa14a876618646e3b8986e125ecbfa82d492f2cf806117cc5f200a9339189d42e00a8625044c11223641030008061002c00a040491f002a98d0e4c00a0e4440f002840d11ec00a11e482700288251d5c00a1d5408700280850a8c00a0a8479b00287991b4c00a1b4433700283350abc00a0ab464700286451bdc00a1bd48730028871243c00a28448f30028f09236c00a3b148cf002a489212c00a212487f0028e6d215c00a3a9479700291551d8c00a451427f002827d1ccc00a47d472300291ed1bfc00a47c46df00290f91b2c00a48146b300297511a3c00a5cf4683002974519ec00a4f4465f002975518ac00a5aa4627002976517cc00a53245eb0029759178c00a5da45bf002977d166c00a5dc4567002974d158c00a4f6455b00293cd153c00a4f844d300293e5126c00a5ae449700296b110ac00a4cb43e700294d10f3c00a52843bf00297810d8e5be217435f133859a11984950badf9a1da9fa10b9c3be10a8125094d97e0f983cd05ec25227f823e05ea0b10b6c796137424b02a824a40a42b72368d0d090c8b282d422f002854d088c00a4f9804a5e041bf06fa411065c9de01a9d6e192411b26489b617640cb032811a6fe8565032c0ca152800e0cc81fa038411b0d78119044c2e62608111046cc12032802a4d1811a15880ca01882fa21f894a08b868223ca90e290411b032802a4d1aede032802a4d188a601882fa156811a51440cb00293de0328566088819653586de22982fa156946a5e241970328566304800a032856606593de088886e09085620189a4a3e3900ebc38f2a04942430a789d60ba82da23f89129cf8a35088c00a03285664f782225e2a9f2bdc86de535829e044c1960b9891e2cc897a3ac890e0444223002822203285664f78d9a09089fa9808a52249831601894d61d1829e220ac55090c00a03285661b794d6065856208893de2218c1209080261ac424324f9ffe96c8fce244a5dd088c00a3cc80ca15993de088978aa7c8d82090a9520c8855a2fe86b20ad8061090c00a4f785621b78361088c00a3cc80ca15993de09085621b794d6065868a9be8eaa825a19a3c5a2363f39ffe0884423065849a9be424300280ca159a952bc3a1be156862a04994d6151819668640cb03288a21788139032c00a15885e216f94d64f785ea24f80629c48fd286684221a2929609b8fce825a6fa06381860a789e2a458fd692f920e48585f20908fc23958f0218984d2156870e0328add134c89e13445f300293de15885be38b94d5108c9e223084228a245eb018800a1ac85e216f94d64f78dc215889d62528a3617a80269e78f3117ac00a370856225285e24f789d628d8fce16f94d6a929789178c5e221baf71178c062225856116fc00a8d086dd0d7c35e0184567002942600a975d158c00a1b2455b0028999150cb4e04944db90f8125111c00e03881fe04e44332a8812615183310f4cba62ed8b1a05d88f50dae3e203b431f0dc84ed0afc202003414307f800d04fce9659640b31518125018c00a018813e0c780b200a93fe05094020d582be152945a0be8e590c7c00a018813e02c802a050940215283560af96664fc893e272a17a19b915d0b7c96a06d406300280b200a82de4ff8062396867e152814250086420af894e00984464fc42df002806239680b2152864251682bd018c2de8fb80b20c781aa018431f02c82de8fb802a42c8306b89a21e06e800d0b7c2d605080b200a94024ff81ae0b740bf0d988ce21585e20c780be13b4143)) (q (packedGroup 6 0x4038f8e99f8061057c2ce05799a20f19d39057c3ae0ec414fa54835e053a1be19086d1053cc1220b830d04fc02a0be822104ded1e94c808632485dd04ac96604a411b046886904cc3060bd41173248ca202181130008635043c00228540771658281000c07600080f3078802d01fc6a2167847e1864003044800201a807e00080f101fc11601f8166043407f000834901dc07e000807604f844901fda2601dc13601d816625d80762f5802e01f838501dc13600b80760c4813104dc00204d86ad04fc11623485f61f8a4d211841370008876bef411300083a901fc0f62ac40737fa99fe1db9fbd000c11201c800201f81362a3407f044807201f4113044950200b411301c80020f881f604e4073234811621d85d9000c002018886e223888204b8056970802e8d080ca07e8481015c6121a3400321b8072172814e000881601581121d389d9015c86e01c85ca00089e2045813e20780563f84003053886e01c80620e1815e104800207b8a4e04f80ed000c38601881160008a5a04f85f5057c3861e4837e040414f21b8072172814e0e1841671a8631053c116043c77a17640732f5834621b811601c81c604381ee0708a52102834d043c07221ba36e10d9502043407305c807226e811221b9e2610d813f82d8cf6239407305c834621b80722889c2a9da879e22f805212b813e789407305c886e0d38a1e970a5060db815e95089261e98072053a52e822857218140730d3886e970807105cc1161ad415f96887f101cc06222086260328b3e2e9886e14c8116608814e01c85f2303aa4a30d414f25d838504fcdc6092411704589fa281812f01882862238645045c13a045820200b4117045813e04b806904fc13a045812e281802e04f9502a3b89dd04fc202192413707b8325045c46e00b81ea04e4113079802d041ca2e2258106003820204e410728b8431034c92a24c892208686aa5f540a719b8189021c0a600a80861e680d216f8aaa2368f1e01840d303488f28d088da2288062021879a029802a1a4a952159888e37088ce1aa8c0e7e49f9e942872d034c0861e680a600a80d251a8565034c0861e68c0a0348c2204440d302180a600a80d216f80ca1e68c0e19088da0c5a34258a40d3021879a03280a601289d640c88d9021c0a600a80d216f89d6021849a018894a9288fd692f8106032a05a16688b2257aa261d086f62258909041c0a600a80d22aa88da1a280a600a80d22aa88da16f89d6018894a9288fce825829e0b88086225896a34e8fda4068fd2866849a289a28a9cc8236166a19228e84860a4812626581fea478f29021c0a600a80d216f89d6018894a9288fce8258aaa2368896021a4f623c889e04e4087029802a15980d2021821a029802a16f806222581262d1a8f63f7895e0988b6a0a481fe7f4408734e80a600a80d216f806222589d6252a4a23f5a4be3f4a0562aa88da0a7808616688ce1bc9b5299e88f232482362ce85e615e82c60d9837604982562d18776a45866e38940d30be8356032864223640a703880a60c188d9029c54e19f80a603282a60c894462538106033caa204940a71538356511854a19f813e01840a30f083ee0b48529024c2ea67d408f25a825a0a4408b1098541010c9ca96a4037154997100bc02e1b1803500bc042028809213180ce168a00600b808e02281022b3998200d408f01080ce02380a600d409302480cf21d8089024c036024808e03480a201085d211c802e1888ac665a80360a287d6029c2063ff40a30228036a58808e01081d63ff408f00d8116034802e1a884f21da8061022c0d200b804265a80360a0808e022810246b952e1da8f56399813602982aa028809203340a7847856a1f283a602980cd04dc28254b8f56399876a12281360aaa11e15a87b20e98e7504dcab60248289022c0420228035045c20613a408f1a8848a1674043010808e0184043010847a00d40930e98569010c062010808f00b810200d82062664043024804200d8ada1058ed20c683da148851e113404300d83fa15a402f00b8036010808e07d81ee0038bfa25e81162b5a0e21fb9169045c282226832e0538c52057404300b80aa00b82822ee8bbe010827e043c00e332a0b5022c2062c140430a6800d00bc08a2b880427be802e21d8136193810e025a4320188aae0328b3e15f410f010a2cd022c02e2b880422108a720718851010c02e21d8136199838500bc87604d864e2b880361c18afe2e180422db86fa1fd872a2e08062045ad6a00b817e0229e6604387d61c68172262834d05cc3d6218408b00d802e05c83fa003808a171877216c408baf881d6022835f0d580c9097cf0e00a8849022cb3e022871d00bc02e00d411704d87061ca87f62b88b6e21d864e00d811600bc3ea16e8382105802d045c1361c180621ca88061fd8ae21be8b6e2e18afe21d864e00d817e0979e66045425f00d81720e283fabe6800eaf880ca0758b3e16c86be14884c905fc0621e48a9605cc7d61dc857d) (packedGroup 6 0x29c00205d80a504bc19a1b8412b2ba8739045c0c60944113000819503ac34603a410f2818a91041c00228240df0008a6d035c00222e40d3000819102bc0022db40a7012a03d028c00227a408f00086f900fc00200f407b0128a89019c0021c140530008afd012c0021bb402b1ac802a506404722087d9010ca76295400b0148042012802a01683e6257800a02180622528da6173814d002c05222c802a010804a01183ce00285f2288802624786aa0198d2a336865635a89ae1008609019c02a010804a01680520f9802621c89d66e480c9014c042012871200a804201280460f38246016a7420f94047012802a010805a0f980661c49ffe3f4a2360118086901a4de6dc80c9011c05a010804a019871200a83e67ff8fd2815807a34e893e275800a17c8a220009ef60118052023810e0538b3a018408f010802a012807a00285f27bd80ca334800201987121b7805a1aea08a0a3829204481ca07f81060534053032848e18183661b381268ba85462d0805263b4047010804a019871200a805a0f9800a17c8062011985a0898c926d480a1011c062246807a3668002016804201280661c4802a0f99ffe3f4a05600285f201180120dc82b22ce9c2a0534047018891a010802a012807a00285f23668cd2000805a01987120f986de011875e02982b270a814e6d4808e324899217d40a7010802a012807a00285f2334800201987121b7805a0f987ae02380a3043814d023c0622489ffe3f4a0562ce83760f58511011c922010804a00285f230780460678f9d011c04a00a80421b7800a17c80460e780dd01ec05a010804a019871200a83e67ff8fce896a47a21c4067012800a01085f2288802a01683e6257a8f69168fde09880ca021829207281fe0198872034a16a24040679168086a3d80ca016804a086895e22c800a01085f2288802a0f98d3a02997d5010c05a00a804228880661b280ae0ef8d3a01e88b2257808e3f7826208685760a48126590a2ea06e81fa07281fe0ca87ae0d080a2218829617b408f016802a0198496016802a01980ae0ef807a0188026021804a02380ca32985fe22d8d7608d858a28e82662d28125023c05a00a806602b83be01e8026021895e22c8d3a0108a22023856e3cda2ea58f823622d8c92231840235a408f0168066012802a02b83be01e85fe00980862578d3a35d8506704407b00a805a01985e202b83be34e86ca010808e03580ca25a81b6864a0264a2a2a208d80c601e81260188b469e086822278116bca83d61248865045e19225a838ebb2408f00a805a01985e20a7808e0328116a1d8495041ca1633480620eda5320958c921d48105045c05a050808e032805a019892e00a85e20458086328846a9798459045c066016802a010800228583b604b87621cb8601023c02a0168066178811602b83be34e86ca010896a06d8086aa3849604aaa260ae875a04c849204f81ca067808e093804504fc6ca2189f061ea885606faf3e0a0413322781da11582061e387621a785d6142861904ac92a26a849221681da04c4117016802a0198116016806601285fe016806600a80ae0ef804204a80ca230893a1b281b602188fe0bc962104ac9520184117178894201840af1a580ae23f88fa50240af37d806602b811604a8dfe021412b0458cde35a8b2a000802a0168066a3d85e20108a161a0806204b8762a928f5a3e98786110a9c5045c69637d8066010805a00a80ca3468c0ea92a55640d900e4218eb624b962223f8d4e32480ae04580860008a1603b86822e9840e1f9411724b802a38581b217889fe1a0885605c41070008a9e61686e5019c10601840332578032823860d017d12e0b740430178fce8258041017c00a01682da275834e28f4043002802a01080861c887323f4a19a88da6fa06381861a2a7529369c8e9d7aab2017815208ea465010c00a01682da010a4861894043016800a0b6802a009865e7ff8fce8258fd21a2962209c829e866812a7bd80ca09b89162448fda4068fd692f893e22b89d61c88732286813e0b0804240780662af8116325833e1a387be1f48f26365a55e2cb8c06318413f24f80620d38a6104ac02a906862902fc25e19a405b0d5805abc38b69016c356032892e11a404b016800a00a80be1bf812a012413324aabd102fe342012c2fa00a822204f800208b800a01282da285868233e8cd20188c0e91e840e420901a04c8f2a0328126337817e02f413306a802a0128002285868204c8ba605cc062103a3d104cc8d604c413f002804a0b6813e0e481ae1b6413f012817204f87960cc413f00a808627b813e6d0a47a0f4a70105cc17205fc55e6d0813d05cc12601882fa04f8b46303846a0fc83d9047c25e58a400b00288860478445002cc1220b830e0be811e00a882e002414f00a88f61b4411f04780860d580ca05381678ef8061047c356032814ebc3812605c811e2e98c1221e85462d0816631a4173bc381260d580ca053882e097887a1518b4231c8167))) (q (q (packedGroup 6 0xb400f03c881e2b58b6a2d8801a16d83ba0d5800d00fc01e03c803e010841e05f8ace2b5881d010c03e00780f2010881e7a78ad61ce817e02680aa157404300f801e2b3807e05f403f00f810203c803e00781ce7c1a98a207806203d856a049849e2d188c900fc03e1e780a6021801e14c806203c804207e81ce0209f062178bfe2488932013855e049806a135a4ee7a782f6271812a36f810e35c80c901ac0620078042013855e0498b460739f06a62849e232404f00780f615a4043010804e2b8806a007879ea06806e02b855e049a982042406f03c820e288801e95e892224a806e01fc02e157406f0498302042404f03c8042083819e7a7806e1ce8096026804eab1a579013c0f21e7a81a00786d6013406f03c820e0078a6629a8af20c287c215781268348109010ca2200780f2075806e29684d60108af20929f061e7a81a007804f1578126a60804d010c0f201b9e9e00781d61029f061e7a81a1ce801202686d6010406f00781d61029f061e7a81a2b880ae03f804315781ad00fc79e00789f69d581d60d8401f03c80d2007804227d8a5207d8ae200f8c2e02b87c664286c203f81ca0b9406b00b80fd00fc01e03c804227d81f62b8807e941a54201b845200fa92a2a6404300780d203c806201a85aa06c814606f9f0606780fe010406b034801e03c806a06e80fe1f1990a022401f03480f2018881e007874a02880be30b990a309840a26081aa02c891e03d809102fc0d202f80a2070891e06d40bf02880d203c89f601f881a247879e02f40a303c81e28db881e028878a0798a1e27d89b1079c0a200780d21aa80d203c81c230b895a06a8409070c0d2018814606a9f05051c25e7b781c27f840a303c881e007870203481e664286aa07b841a02c8b627b78b0a95e825d007c0f2207801e018407f0c5a755007c9de2e28192028801e01f40d301880f2044a9520348146114a04203d80b2136414703c81ba034870205180f681e8211051cb6a8368ce5034c0f206e87021d2862e1e280fe8db814607980d200341f7139865206e41ef08482ee08741eb0979edd057e31605741c72c0a53d069c43e4ba8b02069a53e071881d03cc17603c80e1079c33211a8c5e04e41e326389aa20641bb06e881d071c0fe0c241c3220889615285e9034cb021068b6101ac06a034864901fc27601f876620441bf03789dd06ec0fe13b4007001a9b239c41b77ea9eae3139fa106ccae22b58215063cc12039411703f80e207c820613b818e004ab761e2410b045810906bc1260e8804d063cae2063419b13b84de02781ea8de82e505ec46a315833104be25200340ff04b80fe003412fa54a0b903fc0fe03da0cd03fc0fe82e4023008812d03fc06205e8af2026873a5578c920d98262703a45a06b819a03185b6090870a04980860328b4a06c80fe04980ca2d2a3f103fcb4a25480c603f87421dfa4be3d98fd6411acfa354861e06241b32548d16ab48d4e0c19036411904a8258f668a4877eb3e8912062a2320cd41af2bc809a0d98126018873a2d19c0e2da8ac9066e95200341870f2843905ecaf202689fe1ce400b00283dd05ac00a779414300282ad043c00a24340ef002a3b103ac00a3d040070028005039c00a19e40d7002941d030c00a50c40b700293d5023c00a134407b002944901dc00a10a401f2b8808d006c01600780ba1578016006a6b60078b5201d401b00680c2207401b00780160068b0202e855e16a401b007801a239807a157821501ec00a0a88016021801a02d8b12359807902dc086297807b0328ca604e9ff23149ff900fc9561ce401b002801600780ba0a8839a6e9803e025801a08a826a05e80e610b401f00280c2207a0ce0a8812601e80b6007851a2d18061007c016030881e833830a29f8a7a2998d0e27f801e20840b7030881e29f8a6600582b6030881e02580b62999f4a01e8d26359407b02d80c22078a6601e80967d2873ab7889fe208899e9e2407b0028b0a02d8d260a880c2207a0ce29f8a66005807a208899e6e98156343407b29f8a6600589fe01e40b700580b5030c01605d80bb048808502dc00a02182a29ad80ca329845901ecd0e6e9403f29f8a663f182b673d401f1e9845d005c186000801e01e8016129803d005c016050800205dad6a0354017005800a3f182a101ec0f6283401f01280ee0e1801eaf5803f83380d5007c3862bb801e00680b60e1801618f8aee23b80e9007c95e01280ee002804a281819a22c838600580020068aee333ab4633682a200f816a1fe8676238823e039804a006807a03a89a20078b1e030809e2c480b900fc04a00f810e08cad6a14940b71c981c601e401701280020058176043401701e81428288016368801a2ba80b61ce419ba11a8260c2416f05b831d065c99226d85f5064cae603784a9063c7f61cd418b0028561061c0a626d807905fcb622c28b0295e41732da8b5a014855d054c00a156414f00282a1050c04a03b413f169869904cc1f28098b59) (packedGroup 6 0x68c763d78f6e2e9a0568d1800a01f812600980f60a480c208d8069006cb3e007803631d8ba6002801300a80022cf802634e80c201c804a02681261d0855e639400b00a80020118a3200280823f4804200ea056049814e157a45a093836605b897202784ee0e5816203b400b004801a00240871a1800900ac02a02140ab1088011029c8de00440a33908011027cb3a004409b2b78011025d15e002409374d8011023c6f2004408b4638009020ed5e002407f55a800901dc33a0044073910800901be532004406ba718011019db5200440570368011014eaf6004404f99e8011012c70e00440472738011010c61e002403f223801100ec616002403719f8009003c02a0218002280895e916814e00c80caa4c8cda90c80fe73d8096003835900cc012002888e1858d5d00bc062004888e04e402b00290ca004401f1528009005c906004400b004802e062802a01d800a039818e0d4400b004802e0628892273800a005808e00c801e00489ce90580862ed928a018812602cab3500ccbfe00d8032004802e0628892002884e72640370048016023802e0628892273800a007c0ca0079b9e0218fd23f5a05692f802602d87ba018403300280160238d3a289815602d80320de808500cc01200b818a24f800a00e928a02c402b004802e062800a005808e1a9afb20bf802a2ff81829fe81aa039402f0028016023802ea7e808500bc0120d580ca00b8166039402f002ac1a0048016023835603280b604d8061002c0620c8818a00c80ca25a800a021802e2529df5002c016023800a9084033004802e0c8818a2418fda4068fce82589ce0c180760189aea3bf850a9be402f00483220628062005808e2e98bb602180260da80b500ac012062889227380160238f923e3a2363f3a7126e780b60329666aac8085005c062004801606289ce198401700a8dae27e801500ac012021802e007832200a402f00480862798bb6363802e00c80eaa92905687ca80100cc01200ba64e02d803241a8fb6018a4ae86440330048502021402f062801231e808500ac012032a64e02dad1e0184017259832201a8062292804622880e5002c0123248cda00240070019c99004c02e013830601980560128002010808619ca46200aa47a421a29200482f626f8032015805228c8061004c306012801206081a206a8036005883e08f803d01ac08688f80c9013c04e0158067010808627e83222948966018a23ea7e88a2032802a0118035013c066013a6de00f404f010808628b802600a8fbe01a8061010c02e0088066038832201589d2261807e89b40230c180e1004c012008401f0328dae01c8bb67d0801e01081262d09f3d007c072007806e157804e7a04073032807201fc61e0334073062806f5c180c901ac88e2258055000c0020078085001c00622a402b0018029019c0061b440570018645014c006b83404b001887d010c006851403f0018af900dc006015402f0018151007c0060198121006c94e031806203d9ed622281263f5861e2d2a4be8c3a761005e192018a74a032400f001a2cd002db5202d4007005800e227811e007800e227801a00b80360fd819a21d802e003801e005801a22780360fd819a1fd88021ff83a628987b6add80fa00289b220c85820b2800613a400b16b85fa002871500bc01e01881262d18469006c01e00388a6227806221b802e02c81262d1801a045852a0808a8100bc00e00b8037080807d00bc02e007817a0a0402f005800e200819200b820a0ff834100bc00e07487f6005801e2668061005c01e00388a6018886e07f820600f811600b80362d181260d9801602180422e9804a013894a431404b003806200781fe081803e04584cd010c4ce315807100dc02e00f800e045820607681fe007889e01884ce132803613d84b100dc4aa027a37a13f86bd00bc00e229806200781fe076820600f81160fd889e0b9a37a07c84ee012802e2e9886e01080361429a0100fc00e07c8206044402f1338c4a680400b2b18009007c00e227802e2e98b2a229886e018804a02181c6007803e010804ea0e8fda4068c623048141013c54a06240430218c76408a292a0e82da30485c100fc1c62b38ba62ca886e14c820215784be31d8126408a292a0e82da304815d00bc00e22982be003801e045817625f889e13b84e6052802e0d980b200f8b6900bc00e0078176229802d00fe39607a402f04b84ed007cb2a003889e01888a621b801b000808614f8bba31d900e4088f8e8a4a83a0b68746304883625ba071003c06200f800e225888200b82d9003c01e003804a021801a2b3847a2ca8ba600f853201880f231d900e4088f8e8a4a83a010855e069849e2d88b0e00b82da3049dce20e402f006800e007835600b404303787d500bcace05c401b00f8062010800e00f801e018801a157805200ba53e07384066cc401b0498b4614e400f018801e00f800e00681262d1853a010c896220a9520b6401b157800202e400f007800e157841e)) (q (packedGroup 4 0x4580121c48a02916895ea4c814e00c80c9004c00200a802e045965a3f5a4be011804a0198c9200481261518b4636fab360298bfe2e98742065886a0778619004d2be013400f00080620cd965a3f5800e1c4804a0138066023823632485f200b81160768012049894604f814d004c02a5968fd692f80461518b4636fab360298bfe2e98742046400b002805a00d82d60068016004812603d801d005c02a02a80163f3aa4a0098625007c002157803600782d6010401b000803600782d600e812603d855e006804305a82da0148c120158fa22ca8ee69c6852d006c036007801900ec03600782d6004801b01180aa035893e0254013007816a0b680a23048186015400b000805a00b806221b811600280360078012011894a025401300a8012032a932007807a030aa4a3038fa6403809231c8d2a3248b2a16440130008d42021808a01e400b00b8062002896a0328072049800215780f625a80ca257811621b801e00d801203080460209aea00e8ba60538366056897213b87ce0e68a6a04c4013000802a157896a032804a01b807670d8c92053827a041400b00a800a01780c9002c00200b811621b8062007800a408a2923daa91a004400b00a80360078b3e) (packedGroup 1 0xa0168022018803e0038006000802a00380620cd965a3f5802e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

set_option maxRecDepth 524288 in
private def s13211 : Store4 := (N (N (N (N (L 3589 60140229 34021423805 14592710311988) (L 46472845 64334533 214357 12942926962724) (L 14107828777 28625477 42778688 14107828777) (L 25129 29151825 17345794844700 25129)) (N (L 18106885 5948486421909898250 201993 33855422528) (L 28501419140 63069 219505 49373232) (L 31451858058 62770855 34142485600 31451858058) (L 49638067 16271067733 17341499861022 49638067)) (N (L 35443970564 8317833031813260 220447 17488066179168) (L 18979 32817757 213375 18979) (L 23264578189 62772907 12392604915740 23264578189) (L 34006723245 66974455 33317503006 34006723245)) (N (L 9434638161548292 107089 209815 62504558) (L 10351220159693830 12391577405141072 33874049052 10351220159693830) (L 29123115 17349179185324 27400372252 29123115) (L 130239 65399016 12392616454188 130239))) (N (N (L 71301 118471 13449173917023294 17341499883572) (L 54878863 45591 212315 12942927487014) (L 31317118629 26511909 33865660480 31317118629) (L 46488233 28627505 34124382236 46488233)) (N (L 100997 54367883 203021 17488603052096) (L 8141339 6237280849675981850 214393 31993158712) (L 6051088909 31773225 24172837916 6051088909) (L 50161319 33484564149 25198622 50161319)) (N (L 37558923 10892383759 208165 29973573668) (L 85667 32815693 24201947164 85667) (L 31856089765 28613165 14591636559900 31856089765) (L 33872505004 126707 11842315376680 33872505004)) (N (L 45423243 25469517 219457 12942115361804) (L 86569 52837 51150878 86569) (L 29123087 33349199 33317486620 29123087) (L 42966744120 65147 14179318136876 42966744120))) (N (N (L 99979 61186759 34291445439 14596199980096) (L 79507 60951 215393 12943196972074) (L 15966585310372 62245573 27700019278 15966585310372) (L 63793843 25303558692912 22573764638 63793843)) (N (L 10228231 14649952781 212253 17070110589006) (L 19528687039500 114379 201607 54622288) (L 14642600485 61196969 25181212 14642600485) (L 16257413685 34022484693 14595931543582 16257413685)) (N (L 40705675 6020685853485732878 216367 15972895346736) (L 5263725831013024772 66435797 28505319452 5263725831013024772) (L 31855037069 31871310509 17477865592860 31855037069) (L 33325631 13237654830239832 14178781265960 33325631)) (N (L 53828237 107213 202053 12941579013134) (L 7661178377 124647 26216529960 7661178377) (L 29120015 34288291535 14595931543580 29120015) (L 35395 66451187 17340426125356 35395))) (N (N (L 9703941 60924102 17557085600958 17070915889216) (L 109203 25473621 221537 25279098928) (L 23130358922 60132005 28505325652 23130358922) (L 15718443571 8813030826419378 23110637598 15718443571)) (N (L 18147312929796 31867640517 210207 17345794850900) (L 10069198377858070 128715 219517 64059508) (L 23801976485 62773995 11842310131740 23801976485) (L 21586250322970 8883537143515316 28479367198 21586250322970)) (N (L 72205 8389164252632262 198969 58555454) (L 8034429471640226 65119 51167260 8034429471640226) (L 8316454338906252 34019318445 24184383516 8316454338906252) (L 32287 13237654558650424 8880640559717416 32287)) (N (L 20725263 124627 210255 25270185998) (L 14105727525 120483 27431573568 14105727525) (L 90673 17486886587598 27674057756 90673) (L 104131 129661 8951422158153772 104131)))) (N (N (N (L 5639 8036632797480068 17419646130396 24184389684) (L 54861453 16797136168132 218453 16380511444004) (L 14105727497 28625445 51167296 14105727497) (L 33329 29151793 17483234322460 33329)) (N (L 43326085 54368971 206089 34124382272) (L 8138259 47643 203659 16380515114034) (L 88621 64868007 17488084270200 88621) (L 32932981427 16271059509 27400372254 32932981427)) (N (L 71179 8318658068976780 199973 17488603052128) (L 20003 25475613 215423 20003) (L 31855040165 65918635 23102248988 31855040165) (L 49637548 65400551 33855422494 49637548)) (N (L 9434640309031940 13040393805 211265 96264) (L 44387975 24202299619416 34134096924 44387975) (L 12865039 8882779749193900 27669331996 12865039) (L 8740696625 128635 8738116900775980 8740696625))) (N (N (L 71303 102023 13449173914926142 14595931543616) (L 54878861 42519 207763 16380511968294) (L 31319216807 62247653 33874049088 31319216807) (L 46487720 28615217 17350626701340 46487720)) (N (L 51726981 105037 206093 14183617829964) (L 14875 114397 215971 96312) (L 14641550885 65393383 16792604 14641550885) (L 64584882 34021435093 33317486622 64584882)) (N (L 40704651 14919441935 197927 15972892200996) (L 87715 24418845 42762268 87715) (L 25413638797 6561611424266754092 23110637596 25413638797) (L 97855 130807 11842323765288 97855)) (N (L 53811851 54894285 220481 12942920671244) (L 5513169417 118501 42778654 5513169417) (L 11292175 65135 33855406108 11292175) (L 42966744112 63091 14591636570156 42966744112))) (N (N (L 99987 61186757 34291441343 27674057792) (L 91795 126675 217441 16380513016874) (L 31184736932 62245541 17070130262094 31184736932) (L 16654319568018 25303290257456 17339889242142 16654319568018)) (N (L 43851399 31864494789 215325 17344989544526) (L 38141966874 128735 211325 60913768) (L 14642600461 65393321 33317469212 14642600461) (L 16255314473 34022484661 27405621278 16255314473)) (N (L 44899979 6020685853485730830 197939 31197024312) (L 5263726380768838660 66435789 25183772 5263726380768838660) (L 6626779844921484 34019330765 24175994908 6626779844921484) (L 17071647 13237654830239800 22573776936 17071647)) (N (L 14041895736452 43603 206149 12942115886094) (L 14103629321 118467 23128211500 14103629321) (L 29117967 17486886587598 27405621276 29117967) (L 38467 66451179 17477865603116 38467))) (N (N (L 18092549 60924100 206083 17345794844736) (L 92805 31765077 203117 46166064) (L 31452124834 62771943 33337176160 31452124834) (L 15717393957 125557 17340426115102 15717393957)) (N (L 18147312929796 31863442061 213279 17483234328660) (L 10069198377858062 8811378329097370 221565 10069198377858062) (L 25413638827 62248619 14591099686940 25413638827) (L 21594306536490 126583 17070915889182 21594306536490)) (N (L 10346568197 7825252091006094 210235 58558532) (L 8033879178167428 48671 33328787484 8033879178167428) (L 8316454742345868 17349179197644 17066620905500 8316454742345868) (L 65087 65400052 8951009304419368 65087)) (N (L 54337163 108179 216399 16380505676814) (L 7661177353 8530729332999330 27700010048 7661177353) (L 17064493 29153897 17482429013020 17064493) (L 100933 26130210416732 17065547186220 100933)))) (N (N (N (L 4650039322884967428 101959 17419646122172 17066620911668) (L 90767 45651 221525 49367076) (L 14107824649 30722629 33328787520 14107824649) (L 17064493 29139505 33317503004 17064493)) (N (L 51714693 61709003 208137 17350626701376) (L 8138247 38427 211321 49374258) (L 6588487205 60657319 22559079452 6588487205) (L 64318131 16807930421 27669331998 64318131)) (N (L 3938827 8318657665534092 202021 58529804) (L 26147 32815701 219519 26147) (L 31855040141 61707947 14041878648860 31855040141) (L 66157236 127735 34124382238 66157236)) (N (L 4830535840238408708 21274189 213313 54566920) (L 60641959 24202299619408 34142485532 60641959) (L 29123111 17349177612460 28476211228 29123111) (L 21998972989488 33356411 8949223134881836 21998972989488))) (N (N (L 75399 54365831 13449173378055230 27405621312) (L 107185 48663 211297 49368102) (L 31319216805 61196997 34142485568 31319216805) (L 91699 27566641 17488603052060 91699)) (N (L 69127 10891856397 208141 14595934693452) (L 15899 113355 219513 49903678) (L 14641550861 61197993 27400354844 14641550861) (L 64578726 34021435061 33855406110 64578726)) (N (L 44898955 6020685853485732934 212269 58545194) (L 91811 32815645 51150876 91811) (L 31859237549 34019333837 17065547159580 31859237549) (L 33343 126695 8737566608087080 33343)) (N (L 45423237 54894285 222127 49354764) (L 7663276583 120549 51167262 7663276583) (L 29120039 56911 34124365852 29120039) (L 21998972989488 63083 23110647852 21998972989488))) (N (N (L 6836920372497540 54627524 34290392767 17344989535296) (L 47003283 126663 218465 49370154) (L 23083 64342725 17482447125582 23083) (L 92725 30729779 23102248990 92725)) (N (L 52252295 28105345677 218397 17482429022286) (L 19528687039500 108235 212349 61962348) (L 14641547789 17073763371176 33855388700 14641547789) (L 16257413673 33484556981 14596199980062 16257413673)) (N (L 44906123 32132931215 207155 108220) (L 24338846373 49759 42778652 24338846373) (L 8316454742348964 34019330733 14042952394780 8316454742348964) (L 33325631 13237654830231608 17477328732200 33325631)) (N (L 73231 109267 209221 12942921195534) (L 7663276581 124651 26217578540 7663276581) (L 10633247847371814 34154075366 17482160576540 10633247847371814) (L 101059 66975475 14591639726124 101059))) (N (N (L 9705989 104011 198921 17483234322496) (L 109189 31769177 216433 16380514589744) (L 16103487915146 64869095 33874049120 16103487915146) (L 15718443557 16808995413 24175994910 15718443557)) (N (L 18147312929796 8318658068976836 217375 8953901428043860) (L 10069198377856014 25475669 210303 10069198377856014) (L 23801976461 65920747 22573764636 23801976461) (L 21594306536474 33354359 17345794844702 21594306536474)) (N (L 10346576397 8389164252632206 212283 61980268) (L 8034428933981316 114383 33337176092 8034428933981316) (L 12867111 17349179197612 17341499861020 12867111) (L 33324575 33484826856 17477328748584 33324575)) (N (L 54337159 11969020535546948 221519 49355790) (L 14107824677 27576901 28496930880 14107824677) (L 25133 29153873 28479367196 25133) (L 11406618723124228 26130210412636 17340426141740 11406618723124228)))) (N (N (N (L 69253 106183 17419644025020 17341499867188) (L 107151 61017 210267 12942122177574) (L 23800925861 30722597 33337176128 23800925861) (L 17064489 28627537 33855422492 17064489)) (N (L 84613 53843595 199949 17488066179136) (L 79387 63003 213369 25550683192) (L 6588487181 119401 23096998940 6588487181) (L 64322229 34022484723 28476211230 64322229)) (N (L 11278859 8318658068973708 207141 15348108648484) (L 84643 24422941 221567 84643) (L 23801973389 32823885 14179318126620 23801973389) (L 66157228 66973427 17488066179102 66157228)) (N (L 9434640312965636 25469519 215361 12941310052364) (L 15828072088710 24202299617360 42762270 15828072088710) (L 16540175 122479 25198620 16540175) (L 21998972989488 64123 14041878659116 21998972989488))) (N (N (L 75403 61181637 34291445487 17482160576576) (L 27963497612 36375 213345 12942928535594) (L 23666707620 61196965 27431583820 23666707620) (L 10774258872239122 25303559753808 22565376030 10774258872239122)) (N (L 3936775 14651005453 211229 14596203128910) (L 40707210 128733 199555 51476548) (L 6588484109 65393381 28476193820 6588484109) (L 8739121705 34022484709 34124365854 8739121705)) (N (L 53287563 6020121941324106766 210223 29976719408) (L 5262036981152760836 58043085 27700010012 5262036981152760836) (L 31856089741 34019333805 17340426115100 31856089741) (L 17071647 127609 14041341788200 17071647)) (N (L 53811845 107215 200005 12941310576654) (L 6587436553 120551 22591340584 6587436553) (L 16537103 34288293583 14183613110300 16537103) (L 42966741040 66976507 17065547169836 42966741040))) (N (N (L 3412485 60918980 17557085609182 28479367232) (L 92819 33075864774 220075 12943198544944) (L 54827 64342693 28496937044 54827) (L 7664330277 64349875 14591636559902 7664330277)) (N (L 26618698887 31864494733 220445 17070915895380) (L 10069194215795726 128723 213919 62486638) (L 10562739784406028 28628523 34124348444 10562739784406028) (L 21456597837864 34021427925 17070110579742 21456597837864)) (N (L 53302923 32132402831 220469 114364) (L 30781297317 48719 25200156 30781297317) (L 8316454742348940 31869737645 14592710305820 8316454742348940) (L 17062723103 13237654827085880 14178785991720 17062723103)) (N (L 8134155 108227 206155 12943189632014) (L 6587435529 120515 24201953332 6587435529) (L 10633247847371790 32139496654 14596199980060 10633247847371790) (L 102083 66975467 8740315924047916 102083))) (N (N (L 18094597 20748875 200969 33317503040) (L 109237 47691 218023 16792831453232) (L 16103487915146 61197991 34134096992 16103487915146) (L 21181182798386 16808995381 24184383518 21181182798386)) (N (L 35443970566 7754883078391948 218399 8954176305952852) (L 5155429569463331854 25475661 211867 5155429569463331854) (L 31856089771 62772939 17065010286620 31856089771) (L 21594306532378 65400563 17483234322462 21594306532378)) (N (L 9432439138292740 8389164252630158 219451 62446675) (L 85543 130783 33865660444 85543) (L 12867087 16317982808236 17478939338780 12867087) (L 33324575 65400040 12392608065580 33324575)) (N (L 73357 11970670340647506 212309 12942121653284) (L 14103628297 27576869 28505319488 14103628297) (L 17064489 29153841 17070915889180 17064489) (L 55941829 34021431997 17477865619500 55941829)))))
set_option maxRecDepth 524288 in
private def p13211 : Prog := (q (q (q (packedGroup 6 0x1718bd525ac91e25b896a24dc59a38b45c72f685322f8859a16a8bf617148e324d88e12fdc91e218c96e2188bef1668e45241c90625c47c31cd87c125ecbde0c08be21668bda14e897a2f58bca247896e25a8ea22f14bcb16a85c52f1c13e2ef497b1ce894f1f38d8d235c94e1e848730638e710c0c8d621c87820c583021da8e060c38d4121cc3021da897a21c836a2fd48730c0815625e876a0c38bf6194839a0f788c625f88722fd8b322f28e0925ec76a25e836a0d78bc60c38bee24ac92a24b88d22f0c39a0f5497b1618ed5235c8d60c0876a25e835e1da8bfe2f0830e0e8813e2fa858e3b483d525ec8d62ff876a0c083a21f485b20c383ce231897e25e8e193abc39e37b8bcb14483d9235c5860c0876a3b6835e2f2813e2358bf22f9ceae02748d716a88d52f2c5aa2f288d70c387d20e88be60f5850e2358812236898d1f9c7e61f885f53b6c5860c0876a3b5c30e0f78ed33aa88c9381ce061ed486f236886d3a6c5b21f48e9939ac7ae252897e16c897a2044be7055858616a87d239a85c5250c7d23b543032f68be60c0878205585861ed87361d889422f54be72f98ed22f64ed70ed85b23864ed32ca8ecf16187d205583ba240c902262c5121438989250c53221947231e287bd0c0cbde1da8bda2ca85b6055858614e8b9a2f985be1f78652171891a24a897e24b8872250879620c882e0e586ce05d80ea0c088361c84b9b14e87d20ee8901141c91e25b886205a44fb1f485b22e640df0378029139c4e613e4403141893e10086bd0f6c5b60f688c6233897e2558872254817214887ad3b2cdf2232483713484ce2f38d8a2f4400b22a800a24588352fbc09e04f8bed1b2c1961b244ff13984fd241c92e24148f325f88f1229c1962294ec715385420594e5713985361d1858e13f493f13a8e5524ec93e24e4ec316988053afc36a3aec2fe0f648a324f88a137bc5b637b4eb738388c9262c5b22624e1f16c8e1d3acc73e3634b9b0ed881114ac52a0d54b970e68a7324a892e2348e151dac76a2e68b9616a8a721618e763abc91e3aac96e2188e453a9c58e1d188653a8c7ce1cf87f5262c98a05c4e9f139873a13f4e9b1de83a23874deb37a83d93a5cde60f54e931ce8e2d3a3c3a60f44e8b16a8d9239d4e8723f894d3a0c3621d187a939fc77a3804d8f16a853a1608d8d22ec96e22e4e7b23688d523dc93e23d4e7714e85861714e7318781b11dac76a37d4e3b23188d225f892e21c892a38e817139bc3ae16c86d60c183d6231897e21c897a05c85222064e6b0e885b239a4883236888139ac91a24a897e24b88b625e88d20df88160b083d51dfc7861df85f537bcdee05c4e6723188d225f892e21c892a05c85461714de73798979398c7821ed4e5f1fb87ea17d4e5b13c87ea1cc4e570ff8505394c58216a88c624689660f585ca1c587f91aec6161ae4e4f13a8505392c92e24a428b19c8289391c1560594e4321c897e38fc8c60f54e3b14485c538dcd4a3428b930cb8d551dace062e483160c18d411d4c7521da85f5219c4e62194e33247896e25a8e2f1f387f5240c5b2171891a25f887225e890137fc59a37f4e2b02783d224a892e2344e272468e2325f897937fc3ae37f4e1f204897a25f88c60f44e1b1b58815385c3060f54e131038431383c96e25a4e0b16d839e0568171365c4e63654e070e387660e14d9714c84fe365809d380c5b21f28dde204896a25b898137fc5b21f28dde25a896e21d8982240c1721488811219c4fe24089562198165363c7f61718d8e25a4dfb1d3875e17d487f24b887d37dc78a1ed4d93364816537cc96e218495b24a892e2564def0f48deb21c8de725f88c5378c7960d54ddf1f287f5192c87225f885d068c042068464702686c917cc64a191852d17ac6821ba412b17a85f204a8325376c61619a428b18586bd08fc676026828a08f4dd719086e9374c67608d434b0668349373c63e085895d36ac6361ba434b049834a36a4dcb1e286661ee4dc70298239239c916239463b18e85f5370c27a08f4dbf105802936ec08e032462b02280bd014c05218a484f258884d24dc94624d44070fa8405257c0660734897257889522cc18e015863206e448f083818e22c81b617585da12348b3003801207385de08e48a719d8239156c8a625788b1123c1ce0058239120c48e1568481215c9162154db72148db325188e136bc18e015863206d488b25188891a2c68a02b823d36ac72e0c946cb1a082391b0c6c217686c9369c97e21c4da31888805367c0a619d8241366c3da254895623344bf16e84bd107c41e14b467f1a086ed18ac3ea140862a101467b19f867a15d4d9724788ff25b88fd058c58605885c2364c862363c96e247451b148851a2044d8b16e840e11184d612d44bf10384bd361c6820904d8316d815a1f48176262c81221f892e2624d7f05583791aac3620f446a71a686a617d469f1a786aa17d4d7b14a842d027c5aa14c857a1714097025809e15d4d7706081a1) (packedGroup 6 0x3c34d7b18d8dd908cc09a35e41a30298231060c182068481309f8811173c27e17348bf1f483a2374487f0de88be22e887e2608f053c6ce4205d4f1713a852d3c4cda616d87ce382815a14585513c3c4ee0fb878214b4f0b13889213c1c15a3c0c3ba3bfc5b23bec52205c4ef716f84ee0fb8ef31e5852d248c3ea0fb8429141c57a1418921351c21a3b94d0713b83ee1afc78a14b44b709f86bd114c76639843fb3518d520cb8d050ddc09a0fe40f703d845212d43730dd854e0dc4eef0bd8769328c5be0f08ca1333c0463334eeb02682313b9c61e01181b53b8c8462234edf17786bd3b6c5be28683ba2744ca718f81cd2edc5ba16f86da2ed4ca30e68cb12edc6d62ed4c9f21580bd325c0f205d49030e787d21608901324c3c20d540730178071323c642073418701881851a8c6a217d46f316e85be1a086f1248c53224846f319086f1080c642257419f00e819d07ac1ea3298c9e07c8c9107ac1ea32881fa32341eb07a82023254ed700f83e236d80c1335c03235d406701a806612d47e719d827e37140af00e8d75004c6420fa81961b287e600480aa02b8cd615d4ea723088491adc6721ad4e6716887623934dcb1698e65028c1220288029368c67618982861af4d7b0a0804603941b30a181b1335c5a21698405334cd42342825e3364ccf18981b51dbc5a21db8da239348670558865332c68208d4be714d8ea506cc62606c49eb27a8d752f8c53a2f24bdf08a8d2914fc4a214f85c12f6c57e1704bd715f84d21704bd30298d852f3c4e210d4bbf10680fa12d483720d83e12e6c43e1284b2b1a387ce1fe4a871cf894d27ac88a214424b27a824a2a18d1d092c24a0978cd12a1c25233549eb3408cfe0938ccd279c5422f24423108852d0cdcd723528336342423b00482391c7c5861c7493b161893a23648af21a88bd13fc58e2f9433f13f890a22b833d258c58e027893b2478df21c749270fc8575248c57a17048ff1de890d23ec15a0ec8175224c15a0ee87d22404663196866217d488319c85f5199c6661ef483723088911d0c6e21b785f5129c82e20c86ce0e5874212947c305481711e3c7ce154474323e888205d472736981750e4ce4a2f240b32a18bda16180b22f7853a2f2891e37c85861c78b290c0c40e12c40b302c8a860e483021d88dc90e4c0b22f68be204f8a862ef83921d087262f74743160853a1cf8bca2478df23838b991c9c66637287be1408d791c7c152059469b25c85c739285c9139c43e154449b1e087bd11fc7de1e0882d10bcdfa1ee432318c840505bc8f62494163131849902ccbd62a185c62f68ed61f08bde14c857a2f2891e23f8e562ef892223a89e627a8b2a02c84c213388361348bd203a80fe2f3840e25e844605b85a612c864e196848614887a21a686a61cd86ea0c8878d02ccb2a05487c22f7853215e8bca24788fe249893a24688f207484fe13981621d083f602c803e3328bce11887261378bd211f842e19386da1c7447f23c80f211f472710a896211f872603a82f20474ccb11584e20f88cca230884a02047c315e85322f2891e23f87c13b5cbda15e85322f88bca24788fe3b58e9e2f74ed72f6857a14c87c319987c213f4e7719c86bd05ec83220b83961b3817a1288e7323d8879399c7e615d47ab14887a911ec6a611284791ccc7920c88731396c54e16c4e3b02986c9386c7d2374c77a16c449f10384b511fc40a103849d113c44e11f449f1278bd1024c092039416f1618bca054891a369816d370ce262f24d971998979360c7ca16c4b9b3b187f5127c43e127497f1b5881925bc79620c49631938435255c7de20b449b10f8499254c88e21580cd100c4ea10048671638865251c5aa399492f16a8e39058c5aa05849170568b99244c57a365490f0ee8d81068c61206848ef1668ddd236c5aa39d48130648dd1173c19637443fb0658dc105dc5b605d431f16a85cd062c18a0c743e30f883f9127c5ae12745cb16a85c916cc5b2204417f16d817d05bc5b605b417b16d8179205c5b220544a716b84a5126c5ae12644a316b84a1069c182069419f060819d22bc8da22b486b24b8869210c94621048df25888dd221c96222148eb2558951110c96e110489b25b8899154c97e15448b725f88b5227c97e22748c323088e9070c91607048472458845154c90e15444432448551070c8ee110418706181c105cc5b605c45c316a85c1007c01e0c9493f167893d206c5b22064dc70658dc5257c19225746470658645367c1963674e07190867d361c19636141bb06381b91ccc4f21cc41b306381b106dc18e06d42330658231073c19207344b716e84b5090c1960904237065823508ec19608e44bb16e84b912cc5ba12c482f16f882d0c9c19a0c9483316f88311e3c78e396423f065823d373c192373468b0658689123c2721234bff104852d25ec40e13784310e4c30225e85c60e48bd92f1c5ba103852d0e4c4ea2f1832a0e48cae1e2872214b84221038d621338bd1171c302)) (q (packedGroup 6 0x13b83ee1108506133874a3a789c9110c82e26c815624884e2287843e1658ef60c783a220b85ae17b85e61b98a421f488be1b4898232f84410e8c31e13983a228d493716685b32fb886e25d8e2d0e8c9ba1618e462178df2388891e3bd8a462f287d20e8850e16c48d72e588d91f0c39e325462f0e68b990c7c4e6283882e281853a13389d20c7891a36980f223e45b71fd8e0e23544e720b899e28183ea1398a1639989fe15e89d22248935139c4e63c289f1139ca06160843e2668156139862e274891a36985b614587c23b68d05139c7ce281850a13184e624686f127dc3ea28e8e6628c482f288882e28989f6267cca2341482f27d899e13b83ee236891a38888be1d28a29141c1561618e8902ec0ba141433b0ce882d1d6c7d23748e262f8464b0c186491ccc75a1cc4bfb1f48f312cdc6d60ea87d21924a9f0d88d55195c0b22fe8a9e16186562178df2369891e2cd88172f2851238246573918a9d192ce9620544cb054871e192817105fc17e132851e129454b00d8f05057c78219587bd009c022009815e1524f7b018807b230884a01e4f7721180753b2ceca38f487705485863d5451b26088761f4851a38246671e286651ccc7e21cc4f731438bc93cfc3b626088ba3d84f3b0e583cd3c1c5fa0f84ef335b8d2a0b68d190dbc3320db4a1b162873a39f424b09282a602c49373c18a19241c39a3d6432713c83251d2c5be3bc44071018c4a30c874a302482f1838f3d1afcf3a0f546871a18cca20b466b1af86691e3c73a24d89061e348730868871156c58e059436f0db855a1674f6f181826a02b4f6b1e2835521fc7d205683ba21f4f630558b9935fc7ce35f43930e483d5263c9422638e7a38f4e5b01a81cd38fc3062f04dc30e28d552cac53a37088bd21ec8c621e892e388850e396493f24f881a246454f0eb854e38f472b18f895d167c72a062444f00d8f6201d41a717f81a50ffc59e0ff84e204e842a04c8b2a035844d048c1220574f6715e857e1618ae13d8cee20604f4b14e8f493d4c5fa0008ea60f84f0f0178f0300b80753bec0a60904e9f3c38e8714e831d25ac96a0274e3300581cd07cc1f202b46871a18235139c5ae15f84e537bc796090868620b4ddf19d8dc5279c5862f2498b0568e9d197c78a02046571978656397493f05687d2262831d1bcc58217240131bc8011249c58238c8ded23dc76224f48a31d88df5206c15a3888da61f48f0117ac64217a44a303c84a1153cda63888816206854e3be487b0eb88c623489463888e4a2798519122c3f20fa8489170c6de1b88df903dc4de03d454b13b892514fc582377430311184d60c042ef05d82ee2288879128c82e20c86ce0e5853e05d854615285c205b84a114fc87a36988f6246853d1e9c7463958e861e94f4b1618f4a1704f473d48981256c5c2256836503ec0fa30946631ac80e20e08f45196c0f2309447b16984e224f83fe1d58436196847a1984f5322e837d387ce1e3d483d13d7c3a63904e6f0548e6d3d6c30a0f54f5724b83d53c3cf0e24643930e488d13b7c5a603886b23b74f3b14e88c62348e223928f393d4c8ca37c8ec53d3c92e0f44d9b0c386523664f4b2478df21c74f4706a83120ad4f430c480b13cfc0320694f3b2798dd13cdc1663b283d505ac59602e81693ccc15a21f47ab1ea83d13cbc3463244f170e78f153b7c446136848539acede37c88ca21788b6369815239a4e931628e91164c3061644e4339081713cac3a603c8f270c18f193c8c53a37b4edf0548edd1e3c58a1e34bcf0ff8bcd366cd9a1e94cc31608cc237b4f1724b8e15330c91a24b8da622d8cc1300cc0205d4eef1f38c0e1fd4edf166816537bc5822f247ab1ea8ded3adc8ca0e983d53a7c3a605d47ab23385121ea4e6b0e787ce330c1760f58c030af837d0d9c36639a4bff1e68bfd261c30e194836a300407f10384de01f46ab0d8815a0e786aa1448ded1aac39e05683621aa8dee1ea88cd1e8c77a05683ba1f48cc2374898226188ba23a87a20cc837939cc3623a64deb37a817539ac6521e947ab23a87a9164c39e1644dbf1488e092cac3ee36f441b213883d01bc1aa0c48e9d00ac06e00a41c713784bd03ec4ca03c8b2901bc1c603e841a01b417f13280f205f8e722ca43230e783ba31140570158321330c77a1f483ba39a41270498325105c4163c54bb72ed8cc13a7c1c60874bdb06381960a9478f14d8e9d1b0c2921b045b716d878d18bc4c62f641bb18b81b93abc7de20345bb16e840e3c54e1b0ee8e1903dc40e03d477318b87712e6c22a0df4b2b1b68b99164c5922ca8c0f3ad83d5300c15a3ab47b30c38eed186c15a0e78f19101c4061cf873a3004407303874630d40db06a821d025c5be13a85a21f78095034c0d20368029066cdda1858edd020c19a064835901fc43210a861a101400301f800202047a71e9850e1ec4f1f2528f0f38888bd1e3c15a1e3449f137849d12dc5922ca43e719d84b5070c3e60704dff0548dfd3c1c5be) (q (packedGroup 6 0x37c8da62328e0a0f483d6051830e0db417b10f80f2129851e05e417f03c817d090c3061a382410ccc52231b858630c8332037c4d2037452315485222358b71154c52223581520e78e3e1428f2a23188ca31c8c5e22d8df2154856e1658e45154cede2fa8ec63d8452330b833214e8bd62478df21618e45071c6ce071450b10b8e3d138c64e25e449b2508b0505ac15605a448b18d87bd112ceea336443b206885e2fb43c71f48f3e250433315b80262b28a5e0f1815a0cc8afe14e898610e8a762c085220d88aae1988a923d68f16231854222d8b990cccaca0f18a5e11289a20c185b62c08332126444b2c18a5e05683ba2b2890220686862c088c61338f5a18c443b297815a0f187ce330442f21888c9037c5c638f4027009842e0378b7615c8b7910bc56e009844a10b80de2de839a1f38796055858616a8e522fd88b62f285ca35f850a13084ce0c685522da835a10e83022ef8d961b881cd037c026037844b30d8b4e0ec85862fd8bca14484c9009c56e10b85be055858616987de00984e2126844a3c58489112c44a30c449b169865e114847e1268e620e186361d386a63ab44e315b842e16f87de1698026138833203788d62dd44831208e450ccc65e0cc44e310b85be1f785a600989fa2d3833230c88da2468da623e80f23b78c21112c8da2478df21c78b4d0ccc6b211f8e62126863637e80e211284e20cc448b2dd8b2e236893239e8905120c85e37c8da6247881510bc42e1dd84822df8b2e0c28b35120c39e05585863b3892e3d68bf110bc5861dd815610b87ae2ca8f162df442f161878a10b87721ed873616c442f1e2865e03885a61ac848a13884820cc856a158844a2ff841e10b47af31e8ece2dd47772d38ece30e477331f8ece2de45230e9853a3a388ce234894623a8e4a1488e861eb84ce193897a2bb47570c183aa0f588c62348e223928f7225f45c717188d11a6c23e2f7469724789e5037c3a60c18875035c0d603746332a48ede2bb456f305856e2d845732fd88d9153c6d60c1854d15bcc5a0e9830621d8ae107fccc634281fe35944b335081430508d290fcc2be34a43ef0fb83f212c831d08ec23a06d455f17d824f16887e21d58809050c24e336401b006800e05044fb1f4822a0ed8f4613e455719c8da9145c556159880513dc776243448313886b212044bb2e5809d12dc58212d84d21a6449318084062388695121c15a0e78f4d0d7c35e3ae4407180803e0f843fb17f81fe35d433701881d601d4333169848508dc1ce01a866906bcd42057ccfa029c2c6346401f0fe87c61f7801e029815e08d87ea04981ad08dc40608d8c0a2538c0508dc236219853214d8c3d08dcc2e3ac8c3106bc55e1f787ea00780a6057838a3bd8796055859a15b85be0598df224781ae0cc8a0a0cd873608d8e4d0cdc0a624d815d0ccc59a055816637c891e06b886e25d8ea108dc17617c833618c8e5d06bcc0a3c88c0505dc1260d6415f0078aa6029815e2b48a862b3415f007899a265815d029c7de029801e2b540a71f780a60078c41029c01e1f78b5a054858616a80a600787de15c87c62848a1606b83960578c4a1c78f4a132885e1308516369855205d849203a84ba30a40a71fa88262078235007c7de00780a62ae815630485863c58b41090cc0e1fe40a70fe801e0e682422ad80a62348e4a3c88ab1029c7de0e280a5090c59a3aa839a1f7838a23280a70f480a60f5401f0fe82420e6801e1f7838a1fa8d560d7833229f8796049835a0298e360838d410cccd561f1859a0cc87f625c886a2fb43330cc849f2fb88ae35f43fb16f865e341815d0f1c39e29742370498355007c1ae209801d06bc7ea0498de1007c7de0e28d56029849e1fa87ee208801e3be810a34e8d1e0b68d120d48d2e0cc832e34f8d021dc82121ef401f1f7838a1fa87ee0078d3a33a82e20b98d1e344819637b82360d481ca0088d2e17d832e06b8d01007c7de0e2801e33d83c6349879208383520fe401f1f7838a1fa87ee13d887a33882da3398dee08d8272007883521ec20e0d48837337832e33b44f70b882e60f18d0e083835233f832e34843c71fb831208d40a71fb83c613d8d6e0b082d20298d2913dc826356449f13d87de0e287c61278b26055839a0d782fe35388263548d320e683ca04288c620d8cf1127c1520c1839e21e835e3c687de15c80ea03c849e2ec487b0e787c63538dea0f288262318d5220dc8b60b8837d1e4c2d60b88d1513dc7de0908b161f789be270815d090c3621f78dc1029c2420298cf90c9c4f60c9452714983551bac642073801636145db19c86ed175c5d617686e918ec79218e47431d0847d20bc3ae21e46e700d8f511a1c39e24f45af01085ad097c7961a141f309781f10cec1f60ce46bb19c86b91b4c28e35145ef0a88ccd179c36a36645b705685823d545af184883606044ef1818d7504ac12a19e44e71818cd5110cb5a2d3873a2d5417705481750e8c58a14d87ce1ce85b50c7c3a20c7882e) (packedGroup 6 0xfcd6a1298d6214d845e1298d620458cda35a803e086859a357805604f88b1166c602116808a12a44a7046803d082c20a355445f00f81163368d6a11784a6357403f35a8d4200f85971c58d6110bc2c633e403f33181163368d6a350826600f8d5e1098d6608183e704383e633e411735a842e04581023588cfa16582320a386d234a82d6346820e36b8435165cd0a14882460958d2a02686ca1be8d6d10bcd42165823210b8d29165ccc63508d6a342803207b8262139855b2238846156444f07b844e01783dd164c35635b458f3778cf907ec1fa355456f1c38d61156c0720f745233428cc607d8cc600c84e6223884614845371c38d65148ccc601d805e142c10233e400700b80050f9c02e18a841a01c43373368cc6188833634282520f98d290cdccda0f18d0a00b80be214888a21083fa359850a33e8dce0cd8d19142cd0a33681f63c3445f331802e342826a1178d4207b84e62238007215884602f800601d445f342826a331802e1178d621098d660fe888e215862a0448cf9117cd0a09a8606331802e11780ce214888a0368d7513ec4da34a43f700f8d6a0fd8436138c4da3688d29136c2ba34682be18f82122578cf900fc03e09984621018db603341833368d4200f8d0a33481ee060844e2238006327419b0a483c60fd8d6210d845a086887218286c2066876635c44ab0428cf907dc1f6355445b1168ed5129cd0a331803e118840609a85ae23081fe075885a346862a3738cf9120ccda00b8d423428cd207b861227a80cd11ec5fa3b541e30788d550f1c08e02283c634a443f0468d6110bc2be0f7c0fe33e43db0b48d6d0f4cade03c8a590f2c2d633e43c71f98cf90efc4aa19f43b734682e635b43ab0b08d290d7c22a02c43570b88d290cfc15a3d743230b88cf905fc17e0c883c2356839e0ed8ad90c8ca562638a6d05fc3220cf8ae6298815a26a89b21e087de05f8df62bc874e1d787410cfca622b38b0a2618a7a0c18d420c48a960978bdd0c8ca622c38ae61648acd05ccad21ce8ac9059c21634640db3558d0a07d8cc5035c0d60f180d904cc8ba2608941036c02a31140d703680d600a8c461e283220f440d7036802a30f8c461de80b2035890e04c85963068ede19640d700a8c0631080d630f8c4637d873623b881a25940d700a80d631141333868eaa26040d70ef80d503dc2be33e40df2f48d6d036c02a2d440d71cf859a39f40d31ce843d01bc4461368bbe035402b0c184a600a8e6e27689d6120802a1de80d20368b860378b3e05584fa01b8b31037c02a0ea84820d884821de8e1d036c02a0ea84821de859a2868e022dc873e04f8b3d034c02a0ea84822c888be3798ebd01bc31201b402b10b833e00a8306037406f03681ca06a873201b83821a782b604b80d1037c0f60378132148833104cc3061e58ef60e981520f588ca37c8166165850a020815211e8f2a31540f705480de03d856e0cc40f70c1879605484820e983d62318da61f085ba2618bad00ac33e05c81520e983063ca83d631a88ca37c802a1568c7500aca4228f813204e80f600a41732ee84820da81520e982fe37a83ca03c88c631a8da605c851213883d90cfc42e2e2833e2cf815604f856e2dc433f0c184821e583620d78b720cf8e560c6890a0d58e7a3ce435f12083620d7830627689d60f788ca37c8e46165847a2d9435f1208b220d7813e2dc858e0e68ed23af435f1e585be1208b220da8b3e19487a62dc839a0d788ca37c88c622d815613a8ec6198837910bc5360c1842e0e985aa04f8c7216381523cd442f2e1839a10b453714d8306120838a16a8a9e30445ab0e9842f10b83d514dcb861208b3e1cf8935129c482161853a129433f163848214d83620cf422f1f6822e0df433f1d1833d0e8ce9219389660e88da636f451f0e785b50fec0320fe4407118840507cc5fe07c40df1e780dd146c3ba14644f733e82c635040d7035811d132c2be13d4483132851e12085861d5448316180de1208b8d147c0de320854e2e0450b1e585b9132c51e03783321e584ca16184820378586147833238f88d239285ca13385ba2db44cb037815613a8b823ca8bc6318443f04f83310f4c5b22fe40df0f4851e228843e0098586037443f2dc815210f8c7639b8b7110fca2e1fc89f611f8f2a37d85c231743d30f4858610f43d3132850a0f48e6e32143d3132850a37d87361e283d237f81523ca85ba31a450b2e185aa2e244cb0f484ca05487821428f2a16e8c65142ce6a132c50a2e144b71c784ca37c85121a543d314783d2161802612084b62de43d31478b7231c859a0f446af0b58d291a9c2d634646a33888d811a3cd9202746630c6835a192c52e17c8e59171c98e32145b30c68c9116ac6d60ea87ca19245a71b583aa192456f3b2855905fc8320e5817d15ac3060e445631ab86a1154c5320e4451f0c1851d148c58e054816637c8eb5147c58e3b48bc1129c92a2f2449f1ac8ec110fceca39143d30e781520598936127885e)))) (q (q (packedGroup 6 0x407b00180020118d6a0128d6601e8cda00e845608382020228cf900ec04a34281fe00180020118d6a0128d6601e8cda00e826a1158f6e223885602b80ca34a8086361407b01e820a331407b3318116342828e11580f6016c64208381ce36b805a357854a00d8079045c05634a82560458cc503dc0f6346411711583fa22388e61528d5e1c3846a358404b0128d1a04581430788cc5045c002011804a34680f63368d6a0458d0a187821a0598d2a3318006115806200b8142214815d059c2721a08239057c08e09680c9050c8423c041170018002011804a34680f63368d6a115826a00e89523db40f7015806b34a810a0f240571a08375012c04618d800232a8cae08581ce01a866a175879619240470008d6e012804634682e633e87e63bc40470158d66000804a0118292001845608385ee36b8cda35783c611e40470128d6e000800634280460158d6603d8cfa1f98d2a0948cda11b81071c08d6103dc0f60ed404317f845611d8d5e01083e103dcd6e342804600080f634a825233682e214240f7012881200040a7001845633181fe022405701280020158ef2000804a0158d1a35b87e6004405735b8dce33e88120d540473428056359804634a804a331807300184560fe888e21588e602b854a02940473428056011807201240a7357847633640733428d6617f8006115823e2298cda021803a032885222281fa35d40570158d2a3bc80020298d6d015c04a342804600087e633e8d6e3318056075881234640571da82e605940470128d6e000800611582460a7827e3368d2a02b885222282e23bc8cfa3738045012c04a0918d6e35a800203d805634a825a33686d201c4057000848e01540f735a804a342825634a826a0918449012cd6a0128d66039c6f635b40af00e8db9012c04a331800235b80ae086848e09c8d1a0788769012cd6a3318d0a35b804a33680f60398d1903dc0020b984a9039cd0a00c80023738cfa18a885222281f63db404b35b800201280af34a8ef2029cdce0c8404b000827a012805734682e602b404b000827a08581f61da40130b98cf9000cd4200184563318012012800209180a6336814219d805635982060228dc633e408b00b808a3c3841a030405733180063508012012800209180a6050805634680cf0b28d6e38e842d029c45611d85ee35781d202986e635940a700d81d20848d1a018807620e883e22588de0f885d2061405718f821238c88a5000c04a0048cc635080061158056336802e033885221080a6359820600040a70048d4213e804a00180123508cc6039805603d828638e80a503dcd4235b83aa0a18dde047405733180e600184760a885ee10d821234682ca0158d6d039c006115846611b8d5e3368036033885236c854a35980f634682ca35b80e613e40f71198d5e063845618f821237684d60f8831e18284da35c8d2a19d875206c404b0048cc635080061158d6a0128cda00b82660338852210810634a80f61654107136809103dc6fe35b80e635982062f48f0e33e40e718d83be029ccfa0298d8a38140af0688cf901cc6f6359404b35a8012350804a01c80931c48d6501ccd4235a86fe35b8ee60848d1a015c646014c2ba34a404b0388005004ccc635080061158caa32b8d0a00c81ee01280523368cd21208d5e03383ea188885222281f2335819e359860e35c80720158d6e19c86ba0048d2a0ae8d1a064863a107401332a8e3a004815d015c2c20158d2901cc3ea35080523428bda0a9805635b8636158872e2e48d49015c2d23678cf9014cd4234281ee00c845611d8d5e18485ae0f882462f788c22128072163404b3318d4234281ee00c80061158d6a09884ee223885601280ce336404b3508d6a1658d4235a8cc61bf8d6e012810633e82be1918d29012c0061158d4235a8d0a098803207b84ee1bf8d6e22388e611a8d5e1528d6618d88460aa83be01c8cf9011cd6617f81fa02b403f1c68d65001c03e001804a189829239d8d6e0148cda01183ee0668d5e0158dae086820e10c8d1a10482da024867634a40bf086804e06d4053189829239d823217b8d2a040820e1e48cf9012c00600f8d0a0118d620128cda0f183363578612116404b011800600f829e0408cfa014843601286220398e760268591014ccfa358803e05f828a35b84be12584d22b740470468007331803e05f8d42001804633680f63588116359843608183ea0158e1210c841202f8092014867605040bf00b803e02f88522108001045c0f63588d4200f81160a2870a35b4117001804633680f6350803e189818e0a183f634a8d5e0fa80560b08d6e18d86b6093869d03dccc63508046336800600f80f6359820636884b20f940f700f84e235040bf091828602f808e34a4093189818e15786c5014ca8a1318a8d011cd42001823234a803e0a8804602480f5001cd423318d0a07b81163368cd20608006357888e01480ad045ccc6350803e1a68d0a07b80321138d5e1568cd6014c60e0148d71) (q (packedGroup 6 0x3634007012800600a813e12e8b05001c00604f878a0128ada30e87b61cd8969001c04a2b68c4e001894d012c0660128052015406f151854218b404b0128066015802a0ca8a6201b8a7a0c3813e2be858a056839e1f3833e3c68eee0f582423ca814603b88c622d8f120de822e07088aa167406f00a8a62056839e26c89aa1f3878204f8afa0d3834204b858a0c182423ca87ba0d68f1a2b98af208580ea01b404b019805600a804a2c24067015802a012807229a815a019407301c839a160813e0c1855200340731608486147815a0e787ce394830e36988b6382837a14481460db8925016c3a615a4057016804a0158c3d016c05a015c796015405b0128b560168ad1017c3021b68c25015c34e1ed404b012805e00a80562c38a7a0da82fe0e683ce2328e0e3a4806b04f8af9012c04a017802a0158a96015805e00a8b0e00a81aa0c48a6204f82260e88af9017c0563108ace04f878e30b4057017805600c815a00a806704f8b02018c57a3c5405f0158ad600c805b0ec84b5015c0561608f222478e0e3a487ce24688b6369802a14e839a0e4813e297815a30040571e785721f38d8e04f8171014c02a2c3404b091838d011c13e11040431d18ac900fc54e29a403b37d878a3cb40372c5802a31240332d6802a29a40230d887a9004c7d20df400f2d3802a29740071e780d1000c00204280120008316331800e359800233e805e0048006091829234281fe0fe8ee2012400f00080120c580061858cfa32b8caa09f8d2a00386a5004c0120428001004c0020048d1a0858d660088d6e041811a000402300080123468216359820e3428cc600c8d5633e805e074800600e802234a807620f888606982de0cb8d5a0d48d49008c27e097401333e8042000c036350803e0008d1a0808d6e0048706359401300f8036000872a346400300f8d420008d661c6810e3584003000802a00d8cc635081de2778ba6278803e00186160438d620b284d21338d6e2e78ba219c863635e844617d80221df82ba15584720048d2900fc0363508cfa06b8052359870635b86ea0fc40373508056358803e00d80060118212367800200a80fe09240470018036350800200a8d1a0b28d6e01180b20ae8d2a0a1821d015c10e00dcd4233e83da06b805233e800600d85ea0978286089405333e8d420f68cfa00184f6346805200d823e04740533508cae32a803617a82ce356882a108404b0018f0201d8cda00c85ee34240470918e3a2f7404300185ce1ab403b19c8dd5005c01626a401313c87ea004883100bc02a2c2402319c86361bb84ae10a401316f8826004401700a8a01001c00635a8022005848e350802e084809100bc00600886ea00180160088d6e00b8cfa25785de3be402f12382d235040173428d6a0058d420988022000802a02c82b60268d86005800200a8d0a35a8d4209880b20ad8d6e0b483dd005cd0a0058d6a008802e0158cda09a804100bc0060858d660398d69005c00600886ea35b8006008800200a8d6a03686f61b58d662ea8ca60058ded008cd6a32b8caa001802e00e8d421c48d66084802100ec02e35a8cae32a8006083802200e8d6500bcd2a000802a35a8d0a095802e0aa80b1010c00200a8f4100bcd2a35a8d0a095800200a80b214882b1008c61e003c63e08d4007000802a3468d6a0108d420018cda09980b200b82ad001c0060108d42346800e08880220a080cd010c0063598d6a00ec70e10f40370fc8d41001c00200a8d1a35a80063508036336826602c82ae0b28d6e18d871601040370018d4234682c60f740230148d41001c00200a8d6a003821a3428006336826a3d0401315d80aa361400f00380120088d6500bc2c60b280de33e402335a871235040130038d1a3318d420088d6a00e87163588426357802e33680123a9840500bc02e00880361da403b35a8d4200b802200e404335883be10b403b0188d6a34280321398f7622340370a0805100bc24609982623368ee634240230768d55003c00e0018cda3468d6a0088cc600b800200a8ba6004883e21388de1018d5e36b824609c8d2a02382d60318cfa1348112358402300380063368d1a35a8d0a3db888e2118cc6004c0623c0400f0508d19001c0060158d1a35b81020044007040804a3464003000804600e80220a4862633180be359800607481e606d8d1a0038c8d001c002011803a008829218980be3598cc6001845600d8cda0f1802e0168d1a01880c2106807500dccc611584761b485ee3578d6608380361528f7a34640230368cc60008042346806a00e8046000800632a8cae065827e1f9823e229868a33e8cda00880aa029861618d8dca1ae40433428032011803a000800619085da111807a01981ce0858d66355881234a80720948cda01088e622381a60ce832e35c834a352407b00e804619085da135800500ec03a331404b1ab8cf900ec03a012820a359403b3318d6a0128d6615b807a3468002011803a0218cfa0b58d2a09c8cc9021c112) (packedGroup 5 0x1db806e19c88061cd85be19e814e1b7806a01288320e588a204f807201d80222948a660c183621798a4a0c48d35008c07a2c280222ac407b3c983fe0f4857e3c540772b38ad22958ac614e84ce12840731f785a21e5895613a874a002806e19c88061cd85be19e814e1b788320e588a201c813e01d802a12d8c0630f8ba6309836603c8726252407700a8b522ce8b4a2d58b1e16184ce14e895901cc02a1e585be10584ea16889563bd874a00287de1db806e19e814e1b7806a01286ce228813a102812202880960c4811e0ff84c201c8b522d28b462d5816205b88d901cc02a20c839612d8c1a05e8c2501bc40e1bb406b168880e0938881013c9ee00a8991002c4ea2ff856601385de168800a01a880a0a6840101ac00a1ff8069002c4ea2ff856601385a21fc880e1458cba01282460a582763228c9a19b800a1408cb5013c13e16884ea01b85f219081ca18f804e07a8bb501bc79a178813e05d406b32b84ea2ff40671378921017c786122404f22c804e06e8e4d015cd8a01f40531978a09012c0060e140470018389009c32604a400b1188491001c04600180260128ae60e08a9626b89a62b3832a0c28692298815a0e78e421868f5a051814a23188ca22d889a18b822a03b87d609b837206280b6002404b00180460098ace0e08a960e6830a298815a3ca8f1a2bc80ea3624047001802604f802a0e080b22d48046306816a21788f204d807e03e4047009800600a8b52055838202c822a0be83b201182ee1b3805d011c0ea03c8d8a3094027012804604f8026385802600a80060e088c623488b6392809e2bf8a9214e806e2f24047001845204f8026012802a0c180460f5404b0e6802500fc3ae00f404723188d23888e4a0278499009c006009813e2b2857a14c83820118bca2468da622788b6295879602c835e0ec82fa23e837203a80f20c68ac60d681be07182e9011c02604f8aca15e8ada2248a55009c0060e080b2055813e009804a3b3858601184521a38331011cc1e0118c39012cb46003804713480b9009c13e11584fe009403b29b802a2d7400700e800601285c6310403b012800600e8c4600a8b1100ec00600c803a10e83ba2c28a1a01a403b012803900ccb5200a8a61001c04a0018032011403f0f588c620b8da638885461508efd00cc00600c802a00f403300c8ece2b54047314802a2c64007011800637d87360d1853e2498f6a259850e0e586a1011c0061f285a600187ca16088922d58046))) (q (packedGroup 4 0x5c02e056839e00a80162c483c21f48f6a0c681320de401700b804611f800616f878a0058df6228805e2008022009835a0068666073402f013802e00a86aa1d18046015800a2be405700b802a0138e722c4404f001806e019804e00183b212d8aa5013c04e001802a2ad80660128046056805a2af801e3c5857a15f8aae2aa8762015405b00a868622484d215e8aaa23d8aad013c02a001839a0168abe1af82f600a800601986be0bc875a3a788fe15f84c203a8aaa013811d016c046001806614e802a0028aae15e8059019c0062ce802a29440571278055014cede015404b0918049013c0e201540230198df9005c0220148022273801624e8995008c04e008802a19789b5008c02200a8e72271406f2ac802a3014067019831d01ac39625b40631de8e81015c05600a80b1015ca4e0ec8a9602c80620158a9a01b8a4e1348a8a3658d8a1ec80ea147898a1958da623d891a027806901bc4ce2a3405702c804a2938d560d88a8204f806a027891a369898a03a8055018c06e2a880b201c86560028a4e01a815a018407302c8a721bc405703c8a8e04d805501bc0b21a18a4d01ac0b200a8a91008c796020400b1e580821f785a21e589563bd84ea1d2800a) (q (packedGroup 3 0x193857e2f38ac100ac04e001802a00b80360358b520548be630b800a0114037010893a00bc02a00b8b5630f80363b3800a313403329980122b4401b0068df5005c01600c404300a8b521418b5500fc04e010802f2b4802e30c40230088ad500dc02200d402f00a8b562588c3d009cf1e01840231fc8045006c666011874e1d887221e28006049801a3298359005cace004c15a005804a0118012002802a3c58f2a15e86323d94013011804a005815a0e7802a00483060f58f1a24b80f215f8af60148ae9004c3c2005815a0e7803e146887e22e831a14a80121498cb2132852d) (packedGroup 2 0x2006802a004804600180320138a560d88e9a0028039001c006004804e00a8032005853a0038a56009803a007836201a8e29004c02a00580120088aca00f8911008c01200a80320138022005853a0028ada1e88916)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13211 : (runProg 5 (evenMask 217) (s13211,get4 s13211 0) p13211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h16 h23 h27 h29 h30 h56 h64 h72 h76 h78 h87 h91 h92 h93 h120 h128
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zc 5 (by decide)
  have Xab:=zc 4 (by decide)
  have Xac:=zc 10 (by decide)
  have Xad:=zu 19 0 [23,27,51] (by decide)
  have Xae:=zu 23 0 [22,19,55] (by decide)
  have Xaf:=zl 20 1 [22,16,28,4,52] (by decide)
  have Xag:=zu 25 1 [24,29,9] (by decide)
  have Xai:=zu 21 1 [20,17,5] (by decide)
  have Xaj:=zu 29 1 [25,21,61] (by decide)
  have Xak:=zl 18 0 [19,16,26,2,50] (by decide)
  have Xal:=zu 22 0 [23,20,54] (by decide)
  have Xam:=zl 30 1 [31,28,22,14,62] (by decide)
  have Xan:=zu 19 1 [18,17,51] (by decide)
  have Xao:=zu 23 1 [21,19,7] (by decide)
  have Xap:=zu 21 0 [20,17,5] (by decide)
  have Xaq:=zu 26 1 [24,30,18] (by decide)
  have Xas:=zu 21 1 [23,17,53] (by decide)
  have Xat:=zl 29 1 [31,25,21,13,61] (by decide)
  have Xau:=zs 19 (by decide)
  have Xav:=zu 22 0 [23,6,54] (by decide)
  have Xaw:=zl 31 0 [30,29,27,15,63] (by decide)
  have Xax:=zl 19 1 [18,17,23,3,51] (by decide)
  have Xay:=zu 24 1 [25,26,56] (by decide)
  have Xaz:=zu 21 0 [23,17,53] (by decide)
  have XaA:=zu 27 0 [25,31,59] (by decide)
  have XaB:=zl 17 0 [16,19,21,1,49] (by decide)
  have XaC:=zu 21 1 [17,5,53] (by decide)
  have XaD:=zu 30 0 [31,28,62] (by decide)
  have XaE:=zu 19 0 [18,27,3] (by decide)
  have XaF:=zu 22 0 [20,6,54] (by decide)
  have XaH:=zl 20 1 [21,22,16,28,4] (by decide)
  have XaI:=zu 25 0 [24,27,57] (by decide)
  have XaJ:=zu 21 1 [20,23,17] (by decide)
  have XaK:=zl 28 0 [29,30,24,20,12] (by decide)
  have XaL:=zl 17 1 [16,19,21,25,49] (by decide)
  have XaM:=zl 21 1 [20,17,29,5,53] (by decide)
  have XaN:=zu 30 0 [28,22,14] (by decide)
  have XaO:=zu 19 0 [17,23,51] (by decide)
  have XaP:=zs 23 (by decide)
  have XaR:=zu 19 0 [23,3,51] (by decide)
  have XaS:=zu 23 0 [22,31,55] (by decide)
  have XaT:=zs 21 (by decide)
  have XaU:=zu 25 1 [24,29,57] (by decide)
  have XaW:=zu 21 1 [20,17,53] (by decide)
  have XaX:=zl 29 1 [28,31,25,21,13] (by decide)
  have XaY:=zu 18 1 [19,26,2] (by decide)
  have XaZ:=zu 22 0 [23,18,6] (by decide)
  have Xba:=zu 31 0 [30,27,23] (by decide)
  have Xbb:=zu 19 1 [18,23,51] (by decide)
  have Xbc:=zl 23 1 [22,21,19,31,55] (by decide)
  have Xbd:=zu 21 0 [20,17,53] (by decide)
  have Xbe:=zl 26 1 [27,24,30,10,58] (by decide)
  have Xbg:=zu 21 1 [23,29,5] (by decide)
  have Xbh:=zs 30 (by decide)
  have Xbi:=zu 19 0 [18,17,3] (by decide)
  have Xbj:=zu 22 0 [20,18,6] (by decide)
  have Xbk:=zl 31 0 [30,29,23,15,63] (by decide)
  have Xbl:=zl 19 1 [17,23,27,3,51] (by decide)
  have Xbm:=zl 24 1 [25,28,16,8,56] (by decide)
  have Xbn:=zu 21 0 [23,5,53] (by decide)
  have Xbo:=zu 27 0 [25,19,59] (by decide)
  have Xbp:=zl 17 0 [16,19,25,1,49] (by decide)
  have Xbq:=zl 21 1 [20,23,17,29,5] (by decide)
  have Xbr:=zu 30 0 [31,22,14] (by decide)
  have Xbs:=zu 19 0 [18,3,51] (by decide)
  have Xbt:=zu 22 0 [18,6,54] (by decide)
  have Xbv:=zl 20 1 [21,22,16,28,52] (by decide)
  have Xbw:=zu 25 0 [24,17,57] (by decide)
  have Xbx:=zl 14 0 [15,12,6,30,46] (by decide)
  have Xby:=zu 21 1 [20,23,29] (by decide)
  have Xbz:=zl 28 0 [29,30,24,20,60] (by decide)
  have XbA:=zl 17 1 [16,19,21,1,49] (by decide)
  have XbB:=zl 21 1 [23,17,29,5,53] (by decide)
  have XbC:=zu 30 0 [28,22,62] (by decide)
  have XbD:=zu 19 0 [17,27,3] (by decide)
  have XbE:=zu 23 0 [22,21,31] (by decide)
  have XbF:=zs 33 (by decide)
  have XbG:=zu 19 0 [27,3,51] (by decide)
  have XbH:=zu 23 0 [21,31,55] (by decide)
  have XbI:=zu 21 0 [20,23,17] (by decide)
  have XbJ:=zu 25 1 [24,9,57] (by decide)
  have XbL:=zu 21 1 [20,5,53] (by decide)
  have XbM:=zl 29 1 [28,31,25,13,61] (by decide)
  have XbN:=zu 18 1 [19,26,50] (by decide)
  have XbO:=zu 22 0 [23,18,54] (by decide)
  have XbP:=zl 31 0 [30,29,27,23,15] (by decide)
  have XbQ:=zu 19 1 [17,23,51] (by decide)
  have XbR:=zs 24 (by decide)
  have XbS:=zu 21 0 [20,5,53] (by decide)
  have XbT:=zl 26 1 [27,24,18,10,58] (by decide)
  have XbV:=zu 21 1 [23,29,53] (by decide)
  have XbW:=zu 30 0 [31,28,22] (by decide)
  have XbX:=zu 19 0 [18,23,27] (by decide)
  have XbY:=zu 22 0 [20,18,54] (by decide)
  have XbZ:=zl 31 0 [30,27,23,15,63] (by decide)
  have Xca:=zu 20 0 [21,22,28] (by decide)
  have Xcb:=zs 25 (by decide)
  have Xcc:=zu 21 0 [17,5,53] (by decide)
  have Xcd:=zu 27 0 [31,19,59] (by decide)
  have Xce:=zu 17 1 [19,21,25] (by decide)
  have Xcf:=zl 21 1 [20,23,17,29,53] (by decide)
  have Xcg:=zu 30 0 [31,22,62] (by decide)
  have Xch:=zu 19 0 [17,23,27] (by decide)
  have Xci:=zl 22 0 [23,20,18,30,54] (by decide)
  have Xck:=zl 20 1 [21,22,16,4,52] (by decide)
  have Xcl:=zu 25 0 [27,17,57] (by decide)
  have Xcm:=zl 14 0 [15,10,6,30,46] (by decide)
  have Xcn:=zu 21 1 [20,23,5] (by decide)
  have Xco:=zl 28 0 [29,30,24,12,60] (by decide)
  have Xcp:=zl 17 1 [16,19,25,1,49] (by decide)
  have Xcq:=zu 22 0 [23,20,18] (by decide)
  have Xcr:=zu 30 0 [28,14,62] (by decide)
  have Xcs:=zu 19 0 [17,27,51] (by decide)
  have Xct:=zu 23 0 [22,21,55] (by decide)
  have Xcu:=zl 33 0 [32,35,37,49,1] (by decide)
  have Xcv:=zu 19 1 [18,17,23] (by decide)
  have Xcw:=zu 23 0 [19,31,55] (by decide)
  have Xcx:=zu 21 0 [20,23,5] (by decide)
  have Xcy:=zu 25 1 [29,9,57] (by decide)
  have XcA:=zu 21 1 [23,17,5] (by decide)
  have XcB:=zl 29 1 [28,31,21,13,61] (by decide)
  have XcC:=zl 18 1 [19,16,22,2,50] (by decide)
  have XcD:=zu 22 0 [23,30,6] (by decide)
  have XcE:=zl 31 0 [30,29,27,23,63] (by decide)
  have XcF:=zl 19 1 [18,17,23,27,3] (by decide)
  have XcG:=zl 24 0 [25,26,16,8,56] (by decide)
  have XcH:=zu 21 0 [23,17,5] (by decide)
  have XcI:=zu 27 0 [25,31,19] (by decide)
  have XcJ:=zl 17 0 [16,19,21,25,1] (by decide)
  have XcK:=zu 21 1 [23,5,53] (by decide)
  have XcL:=zu 30 0 [31,28,14] (by decide)
  have XcM:=zu 19 0 [18,23,3] (by decide)
  have XcN:=zu 22 0 [20,30,6] (by decide)
  have XcO:=zl 31 0 [29,27,23,15,63] (by decide)
  have XcP:=zu 20 0 [22,28,52] (by decide)
  have XcQ:=zu 25 0 [24,27,17] (by decide)
  have XcR:=zl 21 0 [20,23,29,5,53] (by decide)
  have XcS:=zl 27 0 [26,25,19,11,59] (by decide)
  have XcT:=zu 17 1 [19,21,49] (by decide)
  have XcU:=zl 21 1 [20,23,29,5,53] (by decide)
  have XcV:=zu 30 0 [31,14,62] (by decide)
  have XcW:=zu 19 0 [17,23,3] (by decide)
  have XcX:=zl 22 0 [23,20,30,6,54] (by decide)
  have XcZ:=zl 20 1 [21,16,28,4,52] (by decide)
  have Xda:=zl 25 0 [24,27,29,9,57] (by decide)
  have Xdb:=zl 14 0 [12,10,6,30,46] (by decide)
  have Xdc:=zu 21 1 [20,23,53] (by decide)
  have Xdd:=zl 28 0 [29,30,20,12,60] (by decide)
  have Xde:=zs 18 (by decide)
  have Xdf:=zu 22 0 [23,20,6] (by decide)
  have Xdg:=zu 30 0 [22,14,62] (by decide)
  have Xdh:=zu 19 0 [17,3,51] (by decide)
  have Xdi:=zu 23 0 [22,19,31] (by decide)
  have Xdj:=zl 11 1 [10,9,3,27,43] (by decide)
  have Xdk:=zl 11 1 [10,15,3,27,43] (by decide)
  have Xdl:=zu 15 1 [14,11,7] (by decide)
  have Xdm:=zu 15 1 [11,7,31] (by decide)
  have Xdn:=zu 15 1 [11,7,47] (by decide)
  have Xdo:=zs 9 (by decide)
  have Xdq:=zu 61 1 [57,45,29] (by decide)
  have Xdr:=zu 7 1 [6,5,23] (by decide)
  have Xds:=zu 41 1 [33,57,9] (by decide)
  have Xdt:=zb 41 2 (by decide)
  have Xdv:=zu 55 0 [54,51,39] (by decide)
  have Xdx:=zl 36 0 [37,38,32,52,4] (by decide)
  have Xdy:=zb 3 2 (by decide)
  have Xdz:=zl 9 1 [8,13,1,25,41] (by decide)
  have XdC:=zu 57 0 [59,49,41] (by decide)
  have XdD:=zl 3 0 [1,7,11,19,35] (by decide)
  have XdE:=zl 37 1 [36,39,33,53,5] (by decide)
  have XdF:=zb 14 5 (by decide)
  have XdJ:=zl 5 0 [4,7,1,13,37] (by decide)
  have XdK:=zs 39 (by decide)
  have XdL:=zl 47 0 [46,45,43,39,15] (by decide)
  have XdM:=zl 53 1 [52,55,61,37,21] (by decide)
  have XdN:=zl 59 1 [57,63,51,43,27] (by decide)
  have XdP:=zl 62 0 [63,60,58,46,30] (by decide)
  have XdQ:=zu 7 1 [6,23,39] (by decide)
  have XdS:=zb 44 1 (by decide)
  have XdU:=zu 55 0 [53,51,23] (by decide)
  have XdX:=zb 5 2 (by decide)
  have XdZ:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Xea:=zu 51 0 [55,59,19] (by decide)
  have Xeb:=zu 57 1 [56,59,25] (by decide)
  have Xed:=zu 38 0 [39,36,6] (by decide)
  have Xee:=zb 17 5 (by decide)
  have Xeg:=zu 53 0 [55,37,21] (by decide)
  have Xeh:=zu 58 1 [56,42,26] (by decide)
  have Xei:=zu 5 1 [4,7,21] (by decide)
  have Xej:=zu 39 0 [37,47,55] (by decide)
  have Xek:=zb 31 4 (by decide)
  have Xem:=zu 54 0 [55,62,38] (by decide)
  have Xen:=zu 60 0 [62,44,28] (by decide)
  have Xep:=zu 62 1 [60,58,30] (by decide)
  have Xes:=zb 47 2 (by decide)
  have Xeu:=zl 55 0 [54,51,63,39,23] (by decide)
  have Xew:=zu 37 0 [33,53,5] (by decide)
  have Xex:=zb 13 1 (by decide)
  have Xey:=zl 13 0 [12,15,9,5,45] (by decide)
  have XeA:=zu 57 1 [59,61,41] (by decide)
  have XeC:=zl 38 0 [39,36,46,54,6] (by decide)
  have XeD:=zb 22 3 (by decide)
  have XeF:=zu 53 1 [52,37,21] (by decide)
  have XeG:=zl 59 0 [58,57,63,51,43] (by decide)
  have XeH:=zu 5 1 [7,21,37] (by decide)
  have XeI:=zb 33 2 (by decide)
  have XeK:=zu 54 1 [50,62,38] (by decide)
  have XeN:=zl 62 1 [63,60,58,46,30] (by decide)
  have XeO:=zu 9 1 [8,11,41] (by decide)
  have XeQ:=zb 47 5 (by decide)
  have XeS:=zl 56 1 [57,58,60,40,24] (by decide)
  have XeT:=zl 3 0 [2,1,7,11,19] (by decide)
  have XeU:=zu 37 1 [33,45,53] (by decide)
  have XeV:=zb 14 0 (by decide)
  have XeW:=zl 14 0 [15,12,10,30,46] (by decide)
  have XeZ:=zl 57 1 [56,59,61,49,25] (by decide)
  have Xfa:=zs 5 (by decide)
  have Xfb:=zl 38 1 [39,36,34,46,54] (by decide)
  have Xfc:=zb 27 0 (by decide)
  have Xfe:=zu 53 1 [61,37,21] (by decide)
  have Xff:=zl 59 0 [57,63,51,43,27] (by decide)
  have Xfg:=zu 6 0 [14,22,38] (by decide)
  have Xfi:=zb 38 0 (by decide)
  have Xfk:=zl 54 1 [52,50,62,38,22] (by decide)
  have Xfl:=zs 61 (by decide)
  have Xfm:=zl 33 1 [32,37,41,49,1] (by decide)
  have Xfn:=zl 61 1 [60,63,57,53,45] (by decide)
  have Xfo:=zu 7 1 [6,5,39] (by decide)
  have Xfp:=zl 41 1 [40,43,45,33,57] (by decide)
  have Xfq:=zb 41 4 (by decide)
  have Xfs:=zu 55 0 [54,51,23] (by decide)
  have Xfv:=zb 3 4 (by decide)
  have Xfz:=zu 57 0 [59,41,25] (by decide)
  have XfA:=zs 4 (by decide)
  have XfB:=zl 37 1 [36,39,45,53,5] (by decide)
  have XfC:=zb 17 1 (by decide)
  have XfG:=zl 5 0 [4,7,1,21,37] (by decide)
  have XfH:=zu 39 0 [38,37,47] (by decide)
  have XfI:=zb 31 0 (by decide)
  have XfJ:=zl 47 0 [46,45,43,63,15] (by decide)
  have XfK:=zl 53 1 [52,49,61,37,21] (by decide)
  have XfL:=zs 60 (by decide)
  have XfN:=zl 62 0 [63,60,54,46,30] (by decide)
  have XfO:=zu 7 1 [5,23,39] (by decide)
  have XfR:=zu 55 0 [53,39,23] (by decide)
  have XfT:=zs 37 (by decide)
  have XfU:=zb 5 4 (by decide)
  have XfV:=zu 12 0 [13,28,44] (by decide)
  have XfX:=zu 57 1 [56,61,41] (by decide)
  have XfZ:=zb 18 0 (by decide)
  have Xgb:=zl 53 0 [52,49,61,37,21] (by decide)
  have Xgc:=zu 58 1 [62,42,26] (by decide)
  have Xgd:=zu 5 1 [4,7,37] (by decide)
  have Xge:=zb 31 5 (by decide)
  have Xgg:=zu 54 0 [55,62,22] (by decide)
  have Xgh:=zu 60 0 [56,44,28] (by decide)
  have Xgj:=zu 62 1 [60,54,30] (by decide)
  have Xgm:=zb 47 3 (by decide)
  have Xgo:=zl 55 0 [53,51,63,39,23] (by decide)
  have Xgq:=zu 37 1 [39,33,53] (by decide)
  have Xgr:=zb 13 2 (by decide)
  have Xgs:=zl 13 0 [12,15,9,29,45] (by decide)
  have Xgu:=zu 57 1 [59,61,25] (by decide)
  have Xgw:=zl 38 0 [39,34,46,54,6] (by decide)
  have Xgx:=zb 24 0 (by decide)
  have Xgz:=zu 53 1 [49,61,37] (by decide)
  have XgA:=zl 59 0 [58,57,63,51,27] (by decide)
  have XgB:=zl 5 1 [4,1,13,21,37] (by decide)
  have XgD:=zb 33 4 (by decide)
  have XgF:=zl 54 1 [55,52,50,62,38] (by decide)
  have XgI:=zb 0 4 (by decide)
  have XgJ:=zu 9 1 [11,1,25] (by decide)
  have XgM:=zs 57 (by decide)
  have XgN:=zl 3 0 [2,1,7,19,35] (by decide)
  have XgO:=zu 37 1 [33,53,5] (by decide)
  have XgP:=zb 14 1 (by decide)
  have XgQ:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have XgS:=zs 58 (by decide)
  have XgT:=zu 5 0 [1,21,37] (by decide)
  have XgU:=zl 38 1 [39,36,34,46,6] (by decide)
  have XgV:=zb 28 0 (by decide)
  have XgX:=zl 53 1 [52,55,49,61,37] (by decide)
  have XgY:=zl 59 1 [58,57,63,43,27] (by decide)
  have XgZ:=zu 6 1 [7,4,38] (by decide)
  have Xhb:=zb 38 3 (by decide)
  have Xhc:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Xhd:=zu 55 0 [54,53,51] (by decide)
  have Xhe:=zl 61 0 [60,63,57,45,29] (by decide)
  have Xhf:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Xhg:=zs 34 (by decide)
  have Xhh:=zl 61 1 [60,63,57,45,29] (by decide)
  have Xhi:=zu 7 1 [6,15,23] (by decide)
  have Xhk:=zb 41 5 (by decide)
  have Xhm:=zu 55 0 [54,39,23] (by decide)
  have Xhp:=zb 3 5 (by decide)
  have Xht:=zu 57 0 [61,41,25] (by decide)
  have Xhv:=zl 37 1 [36,33,45,53,5] (by decide)
  have Xhw:=zb 17 2 (by decide)
  have Xhz:=zu 58 1 [59,42,26] (by decide)
  have XhA:=zl 5 0 [4,1,13,21,37] (by decide)
  have XhB:=zu 39 0 [38,37,55] (by decide)
  have XhC:=zb 31 1 (by decide)
  have XhD:=zl 47 0 [46,45,39,63,15] (by decide)
  have XhE:=zl 53 1 [55,49,61,37,21] (by decide)
  have XhI:=zl 62 0 [63,58,54,46,30] (by decide)
  have XhJ:=zu 7 1 [15,23,39] (by decide)
  have XhL:=zb 47 0 (by decide)
  have XhN:=zu 55 0 [51,39,23] (by decide)
  have XhO:=zs 2 (by decide)
  have XhP:=zu 37 0 [39,33,5] (by decide)
  have XhQ:=zb 5 5 (by decide)
  have XhR:=zu 12 0 [14,28,44] (by decide)
  have XhT:=zu 57 1 [56,61,25] (by decide)
  have XhV:=zl 38 0 [39,36,34,46,54] (by decide)
  have XhW:=zb 21 1 (by decide)
  have XhY:=zu 53 1 [52,61,37] (by decide)
  have XhZ:=zu 58 1 [50,42,26] (by decide)
  have Xia:=zu 5 1 [7,1,21] (by decide)
  have Xib:=zu 39 1 [38,37,7] (by decide)
  have Xic:=zc 11 (by decide)
  have Xie:=zu 54 0 [55,38,22] (by decide)
  have Xif:=zu 60 0 [52,44,28] (by decide)
  have Xig:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Xij:=zb 47 4 (by decide)
  have Xin:=zu 37 1 [39,33,5] (by decide)
  have Xio:=zb 13 4 (by decide)
  have Xip:=zl 13 0 [12,15,5,29,45] (by decide)
  have Xir:=zl 51 1 [50,49,55,59,19] (by decide)
  have Xis:=zu 57 1 [59,49,25] (by decide)
  have Xiu:=zu 38 1 [39,54,6] (by decide)
  have Xiv:=zb 24 4 (by decide)
  have Xix:=zu 53 1 [49,61,21] (by decide)
  have Xiy:=zl 59 0 [58,57,63,43,27] (by decide)
  have Xiz:=zs 6 (by decide)
  have XiB:=zb 33 5 (by decide)
  have XiD:=zl 54 1 [55,52,50,62,22] (by decide)
  have XiG:=zs 36 (by decide)
  have XiH:=zb 3 0 (by decide)
  have XiI:=zu 9 1 [11,1,41] (by decide)
  have XiL:=zu 57 0 [59,61,41] (by decide)
  have XiM:=zl 3 0 [2,1,11,19,35] (by decide)
  have XiN:=zl 37 1 [36,39,33,45,53] (by decide)
  have XiO:=zb 14 3 (by decide)
  have XiS:=zu 5 0 [13,21,37] (by decide)
  have XiT:=zl 38 1 [39,36,46,54,6] (by decide)
  have XiU:=zb 28 1 (by decide)
  have XiW:=zl 53 1 [52,55,49,61,21] (by decide)
  have XiX:=zl 59 1 [58,57,51,43,27] (by decide)
  have XiY:=zu 6 1 [7,2,38] (by decide)
  have XiZ:=zl 41 0 [40,43,45,33,9] (by decide)
  have Xja:=zb 38 5 (by decide)
  have Xjc:=zu 55 0 [54,53,39] (by decide)
  have Xjd:=zl 61 0 [60,63,53,45,29] (by decide)
  have Xjf:=zl 61 1 [60,63,53,45,29] (by decide)
  have Xjg:=zu 7 1 [6,15,39] (by decide)
  have Xji:=zb 44 0 (by decide)
  have Xjk:=zu 55 0 [53,51,39] (by decide)
  have Xjn:=zb 5 1 (by decide)
  have Xjo:=zs 12 (by decide)
  have Xjq:=zs 51 (by decide)
  have Xjr:=zu 57 1 [56,59,61] (by decide)
  have Xjt:=zl 37 1 [39,33,45,53,5] (by decide)
  have Xju:=zb 17 4 (by decide)
  have Xjw:=zu 53 0 [55,61,37] (by decide)
  have Xjy:=zl 5 0 [7,1,13,21,37] (by decide)
  have Xjz:=zu 39 0 [38,47,55] (by decide)
  have XjA:=zb 31 2 (by decide)
  have XjB:=zl 47 0 [46,43,39,63,15] (by decide)
  have XjC:=zs 54 (by decide)
  have XjD:=zu 60 0 [61,44,28] (by decide)
  have XjF:=zu 62 1 [60,58,54] (by decide)
  have XjG:=zl 7 1 [6,5,3,23,39] (by decide)
  have XjI:=zb 47 1 (by decide)
  have XjK:=zl 55 0 [54,53,51,63,39] (by decide)
  have XjM:=zu 37 0 [39,53,5] (by decide)
  have XjN:=zb 13 0 (by decide)
  have XjO:=zl 12 1 [13,14,8,4,28] (by decide)
  have XjQ:=zu 57 1 [59,61,49] (by decide)
  have XjS:=zl 38 0 [39,36,34,46,6] (by decide)
  have XjT:=zb 22 0 (by decide)
  have XjV:=zu 53 1 [52,61,21] (by decide)
  have XjW:=zs 59 (by decide)
  have XjX:=zu 5 1 [7,1,37] (by decide)
  have XjY:=zb 33 1 (by decide)
  have Xka:=zu 54 1 [52,62,38] (by decide)
  have Xkd:=zl 62 1 [63,60,58,54,46] (by decide)
  have Xke:=zu 9 1 [8,11,25] (by decide)
  have Xkf:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Xki:=zl 2 1 [3,6,10,18,34] (by decide)
  have Xkj:=zu 37 1 [39,53,5] (by decide)
  have Xkk:=zb 13 5 (by decide)
  have Xkl:=zl 14 0 [15,12,10,6,46] (by decide)
  have Xko:=zu 57 1 [61,49,41] (by decide)
  have Xkq:=zu 38 1 [34,54,6] (by decide)
  have Xkr:=zb 25 5 (by decide)
  have Xkt:=zu 53 1 [49,37,21] (by decide)
  have Xku:=zl 59 0 [58,63,51,43,27] (by decide)
  have Xkv:=zu 6 0 [4,14,22] (by decide)
  have Xkx:=zb 36 4 (by decide)
  have Xkz:=zl 54 1 [55,52,50,38,22] (by decide)
  have XkD:=zb 3 1 (by decide)
  have XkE:=zu 9 1 [11,25,41] (by decide)
  have XkH:=zu 57 0 [59,61,25] (by decide)
  have XkI:=zl 3 0 [2,7,11,19,35] (by decide)
  have XkJ:=zl 37 1 [36,39,33,45,5] (by decide)
  have XkK:=zb 14 4 (by decide)
  have XkO:=zl 5 0 [4,7,1,13,21] (by decide)
  have XkP:=zl 38 1 [39,34,46,54,6] (by decide)
  have XkQ:=zb 28 4 (by decide)
  have XkS:=zl 53 1 [52,55,49,37,21] (by decide)
  have XkT:=zl 59 1 [58,63,51,43,27] (by decide)
  have XkU:=zu 7 1 [6,5,15] (by decide)
  have XkV:=zl 41 0 [40,43,45,57,9] (by decide)
  have XkW:=zb 41 1 (by decide)
  have XkY:=zu 55 0 [54,53,23] (by decide)
  have XkZ:=zu 61 1 [57,53,29] (by decide)
  have Xla:=zc 3 (by decide)
  have Xlb:=zu 54 0 [55,52,22] (by decide)
  have Xld:=zu 7 1 [3,23,39] (by decide)
  have Xle:=zl 14 1 [12,10,6,30,46] (by decide)
  have Xlf:=zu 20 0 [22,28,4] (by decide)
  have Xlh:=zu 9 0 [13,1,41] (by decide)
  have Xli:=zl 28 0 [29,24,20,12,60] (by decide)
  have Xlk:=zu 39 0 [38,35,55] (by decide)
  have Xlm:=zu 11 1 [15,3,43] (by decide)
  have Xln:=zb 9 3 (by decide)
  have Xlo:=zl 35 0 [34,39,43,51,3] (by decide)
  have Xlq:=zb 37 2 (by decide)
  have Xlr:=zs 41 (by decide)
  have Xls:=zu 25 1 [24,17,9] (by decide)
  have Xlt:=zl 61 0 [63,57,53,45,29] (by decide)
  have Xlu:=zu 19 0 [18,23,51] (by decide)
  have Xlv:=zu 37 0 [36,53,5] (by decide)
  have Xlw:=zu 53 0 [61,37,21] (by decide)
  have Xlx:=zu 19 1 [17,23,3] (by decide)
  have Xly:=zu 37 1 [45,53,5] (by decide)
  have Xlz:=zl 57 1 [59,61,49,41,25] (by decide)
  have XlA:=zu 15 1 [14,7,31] (by decide)
  have XlB:=zu 33 0 [35,41,49] (by decide)
  have XlF:=zu 29 1 [31,21,61] (by decide)
  have XlG:=zl 47 1 [46,45,39,63,15] (by decide)
  have XlH:=zu 17 0 [21,1,49] (by decide)
  have XlJ:=zu 51 1 [50,59,19] (by decide)
  have XlK:=zu 6 0 [2,14,38] (by decide)
  have XlL:=zu 25 0 [24,17,9] (by decide)
  have XlN:=zb 38 1 (by decide)
  have XlO:=zu 21 1 [17,29,53] (by decide)
  have XlP:=zu 7 1 [6,3,39] (by decide)
  have XlQ:=zu 25 1 [29,17,57] (by decide)
  have XlR:=zu 61 1 [57,53,45] (by decide)
  have XlS:=zl 13 0 [15,9,5,29,45] (by decide)
  have XlT:=zu 31 1 [30,29,15] (by decide)
  have XlX:=zl 27 0 [26,25,31,19,11] (by decide)
  have XlY:=zl 62 1 [63,60,54,46,30] (by decide)
  have XlZ:=zl 33 0 [32,37,41,49,1] (by decide)
  have Xma:=zb 28 5 (by decide)
  have Xmb:=zu 23 1 [21,31,7] (by decide)
  have Xmd:=zu 59 1 [57,51,43] (by decide)
  have Xme:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Xmf:=zl 34 1 [35,32,38,50,2] (by decide)
  have Xmg:=zl 51 1 [50,49,55,35,19] (by decide)
  have Xmh:=zb 35 2 (by decide)
  have Xmi:=zu 21 1 [20,17,29] (by decide)
  have Xmj:=zu 39 1 [38,47,7] (by decide)
  have Xmk:=zu 6 1 [7,2,14] (by decide)
  have Xml:=zu 30 1 [31,14,62] (by decide)
  have Xmm:=zs 49 (by decide)
  have Xmn:=zl 52 1 [53,54,60,36,20] (by decide)
  have Xmo:=zu 3 1 [2,7,19] (by decide)
  have Xmp:=zl 21 1 [20,23,17,5,53] (by decide)
  have Xmq:=zl 41 1 [40,43,45,33,9] (by decide)
  have Xmr:=zu 57 1 [59,49,41] (by decide)
  have Xms:=zu 7 1 [5,3,15] (by decide)
  have Xmt:=zl 25 1 [24,27,29,17,57] (by decide)
  have Xmu:=zl 61 1 [60,63,57,53,29] (by decide)
  have Xmv:=zl 31 1 [30,29,27,23,63] (by decide)
  have Xmw:=zl 37 0 [36,39,45,53,5] (by decide)
  have Xmx:=zl 19 1 [18,23,27,3,51] (by decide)
  have Xmy:=zl 54 1 [55,50,62,38,22] (by decide)
  have Xmz:=zu 5 0 [4,13,21] (by decide)
  have XmA:=zl 8 1 [9,10,12,24,40] (by decide)
  have XmB:=zl 47 0 [46,45,43,39,63] (by decide)
  have XmC:=zb 0 1 (by decide)
  have XmD:=zl 33 1 [32,35,37,41,1] (by decide)
  have XmE:=zu 51 0 [50,55,35] (by decide)
  have XmF:=zu 39 0 [38,37,35] (by decide)
  have XmH:=zu 17 1 [21,25,1] (by decide)
  have XmI:=zu 35 0 [39,51,3] (by decide)
  have XmL:=zu 57 0 [61,49,41] (by decide)
  have XmM:=zu 6 1 [2,14,38] (by decide)
  have XmN:=zl 25 0 [24,29,17,9,57] (by decide)
  have XmP:=zl 61 0 [60,63,57,53,45] (by decide)
  have XmR:=zl 36 1 [37,38,32,52,4] (by decide)
  have XmS:=zu 53 0 [55,49,21] (by decide)
  have XmT:=zb 41 3 (by decide)
  have XmU:=zu 3 1 [1,11,19] (by decide)
  have XmV:=zu 57 1 [61,49,25] (by decide)
  have XmW:=zu 7 1 [5,15,39] (by decide)
  have XmY:=zl 61 1 [63,57,53,45,29] (by decide)
  have XmZ:=zu 14 1 [12,6,30] (by decide)
  have Xna:=zs 32 (by decide)
  have Xnb:=zb 24 3 (by decide)
  have Xnc:=zu 37 1 [36,53,5] (by decide)
  have Xnd:=zb 48 5 (by decide)
  have Xnf:=zu 19 1 [18,23,3] (by decide)
  have Xng:=zu 54 0 [55,50,22] (by decide)
  have Xni:=zl 57 1 [56,59,61,41,25] (by decide)
  have Xnj:=zb 27 1 (by decide)
  have Xnk:=zl 38 0 [36,34,46,54,6] (by decide)
  have Xnl:=zu 59 0 [57,51,27] (by decide)
  have Xnm:=zu 9 0 [13,25,41] (by decide)
  have Xnn:=zl 28 0 [30,24,20,12,60] (by decide)
  have Xno:=zl 47 1 [46,45,43,39,63] (by decide)
  have Xnq:=zu 51 0 [55,35,19] (by decide)
  have Xnt:=zl 11 1 [10,9,15,3,27] (by decide)
  have Xnv:=zb 9 4 (by decide)
  have Xnw:=zl 35 0 [33,39,43,51,3] (by decide)
  have Xny:=zb 37 3 (by decide)
  have Xnz:=zs 3 (by decide)
  have XnA:=zu 41 0 [33,57,9] (by decide)
  have XnB:=zu 57 1 [56,59,41] (by decide)
  have XnC:=zu 25 1 [24,17,57] (by decide)
  have XnD:=zs 45 (by decide)
  have XnE:=zu 61 1 [60,57,53] (by decide)
  have XnF:=zu 37 0 [39,33,53] (by decide)
  have XnG:=zb 44 4 (by decide)
  have XnI:=zu 54 0 [62,38,22] (by decide)
  have XnJ:=zl 7 1 [6,5,15,23,39] (by decide)
  have XnK:=zu 15 1 [14,7,47] (by decide)
  have XnL:=zu 33 0 [35,41,1] (by decide)
  have XnN:=zl 5 0 [4,7,13,21,37] (by decide)
  have XnP:=zu 9 1 [8,25,41] (by decide)
  have XnQ:=zl 47 1 [46,43,39,63,15] (by decide)
  have XnS:=zu 51 1 [49,59,19] (by decide)
  have XnT:=zu 39 0 [35,47,55] (by decide)
  have XnU:=zu 57 0 [56,59,41] (by decide)
  have XnX:=zb 38 2 (by decide)
  have XnY:=zu 41 1 [45,33,57] (by decide)
  have XnZ:=zs 14 (by decide)
  have Xoa:=zu 31 1 [30,23,15] (by decide)
  have Xob:=zl 37 0 [36,39,33,45,53] (by decide)
  have Xoc:=zl 19 1 [18,17,23,27,51] (by decide)
  have Xoe:=zl 27 0 [26,25,31,11,59] (by decide)
  have Xof:=zl 62 1 [63,58,54,46,30] (by decide)
  have Xog:=zu 15 1 [11,31,47] (by decide)
  have Xoh:=zu 33 1 [37,41,49] (by decide)
  have Xoi:=zl 50 1 [51,54,58,34,18] (by decide)
  have Xoj:=zl 55 0 [54,53,51,63,23] (by decide)
  have Xok:=zu 23 1 [19,31,7] (by decide)
  have Xol:=zu 43 1 [42,47,11] (by decide)
  have Xom:=zl 59 1 [58,57,63,51,43] (by decide)
  have Xon:=zu 9 1 [1,25,41] (by decide)
  have Xoo:=zl 29 1 [28,25,21,13,61] (by decide)
  have Xop:=zu 35 0 [33,39,51] (by decide)
  have Xoq:=zl 51 1 [50,49,59,35,19] (by decide)
  have Xor:=zb 35 3 (by decide)
  have Xos:=zu 39 1 [37,47,7] (by decide)
  have Xot:=zu 25 0 [27,9,57] (by decide)
  have Xov:=zu 30 1 [26,14,62] (by decide)
  have Xox:=zs 53 (by decide)
  have Xoy:=zb 41 0 (by decide)
  have Xoz:=zu 3 1 [2,11,19] (by decide)
  have XoA:=zl 41 1 [40,43,45,57,9] (by decide)
  have XoB:=zu 7 1 [5,3,23] (by decide)
  have XoC:=zl 25 1 [24,27,29,9,57] (by decide)
  have XoD:=zl 31 1 [30,29,27,15,63] (by decide)
  have XoE:=zb 22 5 (by decide)
  have XoF:=zl 37 0 [39,33,45,53,5] (by decide)
  have XoH:=zu 5 0 [4,13,37] (by decide)
  have XoI:=zu 23 0 [22,21,19] (by decide)
  have XoK:=zb 0 2 (by decide)
  have XoM:=zl 33 1 [32,35,37,49,1] (by decide)
  have XoN:=zu 51 0 [50,59,19] (by decide)
  have XoO:=zb 31 3 (by decide)
  have XoQ:=zu 24 1 [25,26,8] (by decide)
  have XoR:=zu 11 1 [9,15,3] (by decide)
  have XoT:=zu 17 1 [21,25,49] (by decide)
  have XoU:=zl 35 0 [34,33,39,43,51] (by decide)
  have XoW:=zb 36 5 (by decide)
  have XoX:=zu 21 1 [23,17,29] (by decide)
  have XoY:=zl 6 1 [4,2,14,22,38] (by decide)
  have XoZ:=zu 25 1 [24,29,17] (by decide)
  have Xpa:=zl 61 0 [60,63,57,53,29] (by decide)
  have Xpb:=zu 13 0 [12,9,5] (by decide)
  have Xpc:=zu 19 0 [18,17,51] (by decide)
  have Xpd:=zu 3 1 [7,11,19] (by decide)
  have Xpf:=zu 57 1 [61,41,25] (by decide)
  have Xpg:=zu 26 1 [24,30,58] (by decide)
  have Xpi:=zs 62 (by decide)
  have Xpj:=zl 14 1 [15,12,10,6,46] (by decide)
  have Xpk:=zl 49 1 [51,53,57,33,17] (by decide)
  have Xpl:=zb 49 1 (by decide)
  have Xpm:=zu 37 1 [33,45,5] (by decide)
  have Xpn:=zl 57 1 [56,59,49,41,25] (by decide)
  have Xpo:=zl 7 1 [6,5,3,15,23] (by decide)
  have Xpp:=zl 26 1 [27,30,18,10,58] (by decide)
  have Xpq:=zl 45 1 [47,41,37,61,13] (by decide)
  have Xpr:=zl 62 0 [60,58,54,46,30] (by decide)
  have Xps:=zu 15 1 [14,11,31] (by decide)
  have Xpu:=zb 27 3 (by decide)
  have Xpv:=zs 1 (by decide)
  have Xpw:=zu 20 1 [21,4,52] (by decide)
  have Xpx:=zu 38 1 [39,36,54] (by decide)
  have Xpz:=zu 59 0 [57,43,27] (by decide)
  have XpA:=zl 9 0 [8,11,1,25,41] (by decide)
  have XpB:=zu 29 1 [31,25,21] (by decide)
  have XpC:=zl 47 1 [46,45,43,39,15] (by decide)
  have XpD:=zb 0 5 (by decide)
  have XpF:=zu 51 0 [59,35,19] (by decide)
  have XpG:=zu 39 0 [37,35,47] (by decide)
  have XpI:=zu 6 0 [4,14,38] (by decide)
  have XpJ:=zu 25 0 [24,27,9] (by decide)
  have XpK:=zl 11 1 [10,9,15,3,43] (by decide)
  have XpL:=zb 9 5 (by decide)
  have XpM:=zl 17 1 [16,21,25,1,49] (by decide)
  have XpN:=zb 37 4 (by decide)
  have XpO:=zl 41 0 [40,43,45,33,57] (by decide)
  have XpP:=zu 7 1 [6,3,15] (by decide)
  have XpQ:=zu 61 1 [60,57,29] (by decide)
  have XpR:=zl 49 0 [51,53,57,33,17] (by decide)
  have XpS:=zu 19 0 [18,27,51] (by decide)
  have XpU:=zu 19 1 [17,3,51] (by decide)
  have XpW:=zl 7 1 [6,3,15,23,39] (by decide)
  have XpX:=zu 15 1 [14,31,47] (by decide)
  have XpY:=zb 28 3 (by decide)
  have XpZ:=zu 23 1 [21,19,31] (by decide)
  have Xqb:=zl 17 0 [16,19,21,25,49] (by decide)
  have Xqc:=zl 51 1 [50,49,55,59,35] (by decide)
  have Xqd:=zb 35 0 (by decide)
  have Xqe:=zu 39 1 [38,37,47] (by decide)
  have Xqf:=zu 57 0 [56,61,41] (by decide)
  have Xqg:=zu 6 1 [7,4,14] (by decide)
  have Xqh:=zu 25 0 [24,9,57] (by decide)
  have Xqj:=zu 30 1 [31,26,14] (by decide)
  have Xql:=zb 13 3 (by decide)
  have Xqm:=zu 25 1 [17,9,57] (by decide)
  have Xqo:=zu 31 1 [29,23,15] (by decide)
  have Xqp:=zb 21 3 (by decide)
  have Xqq:=zl 37 0 [36,39,33,45,5] (by decide)
  have Xqs:=zl 4 1 [5,6,12,20,36] (by decide)
  have Xqv:=zl 62 1 [60,58,54,46,30] (by decide)
  have Xqw:=zu 15 1 [7,31,47] (by decide)
  have Xqx:=zu 33 1 [37,41,1] (by decide)
  have Xqz:=zl 38 1 [36,34,46,54,6] (by decide)
  have XqA:=zl 55 0 [54,53,51,39,23] (by decide)
  have XqB:=zu 5 1 [4,21,37] (by decide)
  have XqC:=zu 43 1 [42,59,11] (by decide)
  have XqD:=zl 59 1 [58,57,63,51,27] (by decide)
  have XqE:=zb 5 0 (by decide)
  have XqF:=zu 35 0 [33,39,3] (by decide)
  have XqG:=zl 51 1 [50,55,59,35,19] (by decide)
  have XqH:=zb 35 4 (by decide)
  have XqJ:=zl 39 1 [38,37,35,47,55] (by decide)
  have XqK:=zu 6 1 [7,14,38] (by decide)
  have XqL:=zu 25 0 [17,9,57] (by decide)
  have XqN:=zu 19 0 [18,17,23] (by decide)
  have XqP:=zu 53 0 [52,55,61] (by decide)
  have XqQ:=zu 3 1 [1,7,11] (by decide)
  have XqR:=zl 41 1 [40,43,33,57,9] (by decide)
  have XqS:=zu 57 1 [59,41,25] (by decide)
  have XqT:=zu 7 1 [5,3,39] (by decide)
  have XqU:=zl 25 1 [24,27,17,9,57] (by decide)
  have XqV:=zl 31 1 [30,27,23,15,63] (by decide)
  have XqW:=zu 19 0 [23,27,3] (by decide)
  have XqX:=zu 37 1 [36,33,53] (by decide)
  have XqY:=zb 48 0 (by decide)
  have XqZ:=zs 20 (by decide)
  have Xra:=zu 5 0 [1,13,21] (by decide)
  have Xrb:=zs 43 (by decide)
  have Xrc:=zu 9 0 [8,13,41] (by decide)
  have Xrd:=zb 0 3 (by decide)
  have Xre:=zl 33 1 [32,35,41,49,1] (by decide)
  have Xrf:=zu 51 0 [49,55,59] (by decide)
  have Xrh:=zu 5 1 [1,21,37] (by decide)
  have Xrj:=zu 11 1 [9,15,43] (by decide)
  have Xrk:=zl 17 1 [16,19,21,25,1] (by decide)
  have Xrl:=zl 35 0 [34,33,39,43,3] (by decide)
  have Xrm:=zb 37 0 (by decide)
  have Xro:=zl 57 0 [56,59,49,41,25] (by decide)
  have Xrp:=zu 7 1 [6,5,3] (by decide)
  have Xrr:=zu 13 0 [9,5,45] (by decide)
  have Xrs:=zu 37 0 [36,39,5] (by decide)
  have Xrt:=zu 53 0 [55,61,21] (by decide)
  have Xru:=zu 57 1 [49,41,25] (by decide)
  have Xrv:=zu 7 1 [3,15,23] (by decide)
  have Xrw:=zu 26 1 [24,18,58] (by decide)
  have Xry:=zl 62 0 [63,60,58,54,46] (by decide)
  have Xrz:=zl 14 1 [15,12,10,30,46] (by decide)
  have XrB:=zb 24 5 (by decide)
  have XrC:=zb 51 1 (by decide)
  have XrD:=zu 19 1 [18,3,51] (by decide)
  have XrE:=zu 22 0 [20,18,30] (by decide)
  have XrG:=zl 57 1 [56,61,49,41,25] (by decide)
  have XrH:=zl 7 1 [6,5,3,15,39] (by decide)
  have XrI:=zl 26 1 [24,30,18,10,58] (by decide)
  have XrJ:=zu 15 1 [14,11,47] (by decide)
  have XrK:=zu 33 0 [35,37,41] (by decide)
  have XrL:=zb 27 4 (by decide)
  have XrM:=zu 38 1 [39,34,54] (by decide)
  have XrN:=zu 23 0 [21,19,55] (by decide)
  have XrO:=zu 29 1 [31,25,61] (by decide)
  have XrP:=zl 47 1 [46,45,43,63,15] (by decide)
  have XrQ:=zu 17 0 [19,21,25] (by decide)
  have XrS:=zl 51 0 [50,49,59,35,19] (by decide)
  have XrT:=zb 33 3 (by decide)
  have XrU:=zu 39 0 [37,35,55] (by decide)
  have XrV:=zu 6 0 [2,14,22] (by decide)
  have XrX:=zl 11 1 [10,9,15,27,43] (by decide)
  have XrY:=zu 21 1 [17,29,5] (by decide)
  have XrZ:=zu 7 1 [6,3,23] (by decide)
  have Xsa:=zu 25 1 [29,17,9] (by decide)
  have Xsb:=zu 61 1 [60,53,29] (by decide)
  have Xsc:=zl 13 0 [12,9,5,29,45] (by decide)
  have Xsd:=zu 31 1 [30,29,23] (by decide)
  have Xsf:=zu 19 1 [23,3,51] (by decide)
  have Xsh:=zl 7 1 [5,3,15,23,39] (by decide)
  have Xsj:=zl 33 0 [32,35,41,49,1] (by decide)
  have Xsl:=zu 43 1 [42,41,11] (by decide)
  have Xso:=zb 35 1 (by decide)
  have Xsp:=zu 57 0 [56,41,25] (by decide)
  have Xsq:=zu 25 0 [27,17,9] (by decide)
  have Xsr:=zu 30 1 [31,26,62] (by decide)
  have Xss:=zu 18 1 [26,2,50] (by decide)
  have Xst:=zb 38 4 (by decide)
  have Xsu:=zu 3 1 [2,7,11] (by decide)
  have Xsv:=zl 25 1 [24,27,29,17,9] (by decide)
  have Xsw:=zl 31 1 [30,29,27,23,15] (by decide)
  have Xsy:=zl 37 0 [36,39,33,53,5] (by decide)
  have XsA:=zl 19 1 [18,17,27,3,51] (by decide)
  have XsB:=zs 38 (by decide)
  have XsC:=zl 54 1 [55,52,62,38,22] (by decide)
  have XsD:=zl 22 0 [23,18,30,6,54] (by decide)
  have XsE:=zu 28 0 [30,24,20] (by decide)
  have XsF:=zs 47 (by decide)
  have XsG:=zb 0 0 (by decide)
  have XsH:=zl 33 1 [32,35,37,41,49] (by decide)
  have XsI:=zu 51 0 [50,55,59] (by decide)
  have XsK:=zu 21 0 [20,23,53] (by decide)
  have XsL:=zl 55 0 [54,53,63,39,23] (by decide)
  have XsN:=zu 17 1 [19,25,49] (by decide)
  have XsO:=zu 35 0 [33,51,3] (by decide)
  have XsP:=zl 51 1 [49,55,59,35,19] (by decide)
  have XsQ:=zb 35 5 (by decide)
  have XsS:=zu 21 1 [20,29,5] (by decide)
  have XsT:=zu 6 1 [4,14,38] (by decide)
  have XsV:=zs 31 (by decide)
  have XsW:=zb 14 2 (by decide)
  have XsX:=zu 19 0 [18,17,27] (by decide)
  have XsY:=zu 53 0 [52,55,37] (by decide)
  have XsZ:=zu 3 1 [1,7,19] (by decide)
  have Xta:=zl 41 1 [40,45,33,57,9] (by decide)
  have Xtb:=zu 7 1 [5,15,23] (by decide)
  have Xtc:=zl 25 1 [27,29,17,9,57] (by decide)
  have Xtd:=zl 61 1 [60,57,53,45,29] (by decide)
  have Xte:=zu 14 1 [15,6,30] (by decide)
  have Xtf:=zl 31 1 [29,27,23,15,63] (by decide)
  have Xtg:=zb 24 2 (by decide)
  have Xth:=zu 37 1 [36,33,5] (by decide)
  have Xti:=zb 48 4 (by decide)
  have Xtk:=zu 5 0 [1,13,37] (by decide)
  have Xtl:=zu 9 0 [13,1,25] (by decide)
  have Xtm:=zu 51 0 [55,59,35] (by decide)
  have Xto:=zu 39 0 [38,35,47] (by decide)
  have Xtq:=zu 11 1 [9,3,43] (by decide)
  have Xtr:=zb 9 0 (by decide)
  have Xts:=zl 35 0 [34,33,43,51,3] (by decide)
  have Xtt:=zb 37 1 (by decide)
  have Xtu:=zl 57 0 [56,61,49,41,25] (by decide)
  have Xtw:=zl 13 0 [12,15,9,5,29] (by decide)
  have Xtx:=zb 17 0 (by decide)
  have Xty:=zu 37 0 [36,33,5] (by decide)
  have Xtz:=zl 57 1 [56,59,61,49,41] (by decide)
  have XtA:=zu 7 1 [3,15,39] (by decide)
  have XtB:=zl 26 1 [27,24,30,18,10] (by decide)
  have XtC:=zl 14 1 [15,10,6,30,46] (by decide)
  have XtE:=zu 19 1 [18,17,3] (by decide)
  have XtF:=zu 37 1 [39,45,53] (by decide)
  have XtG:=zp true [25,31,41] [] 0 0 (by decide)
  have XtH:=zp false [17,23,29] [] 0 0 (by decide)
  have XtI:=zp true [31,47] [16] 1 0 (by decide)
  have XtJ:=zp true [13,41,61] [] 0 0 (by decide)
  have XtK:=zp true [31,47,61] [] 0 0 (by decide)
  have XtL:=zb 55 4 (by decide)
  have XtM:=zp false [23,29,63] [] 0 0 (by decide)
  have XtN:=zp true [47,62] [32] 0 1 (by decide)
  have XtO:=zp true [14,25,61] [] 0 0 (by decide)
  have XtP:=zp true [47,59,62] [] 0 0 (by decide)
  have XtQ:=zb 62 1 (by decide)
  have XtR:=zp true [13,21,25] [] 0 0 (by decide)
  have XtS:=zp true [14,47,59] [] 0 0 (by decide)
  have XtT:=zp false [54,63] [46] 0 1 (by decide)
  have XtU:=zp true [13,61] [32] 0 1 (by decide)
  have XtV:=zp true [13,31,37] [] 0 0 (by decide)
  have XtW:=zp true [21,25,47] [] 0 0 (by decide)
  have XtX:=zp true [25,47,61] [] 0 0 (by decide)
  have XtY:=zp false [18,23,29] [] 0 0 (by decide)
  have XtZ:=zp true [31,61] [16] 1 0 (by decide)
  have Xua:=zp true [13,47,62] [] 0 0 (by decide)
  have Xub:=zp true [31,61,62] [] 0 0 (by decide)
  have Xuc:=zb 59 2 (by decide)
  have Xud:=zp false [27,29,54] [] 0 0 (by decide)
  have Xue:=zp true [13,14,25] [] 0 0 (by decide)
  have Xuf:=zp true [14,31,47] [] 0 0 (by decide)
  have Xug:=zp false [17,27] [46] 0 1 (by decide)
  have Xuh:=zp true [13,25] [16] 1 0 (by decide)
  have Xui:=zp true [13,21,41] [] 0 0 (by decide)
  have Xuj:=zp true [19,21,31] [] 0 0 (by decide)
  have Xuk:=zp false [5,20,29] [] 0 0 (by decide)
  have Xul:=zp true [14,31] [32] 0 1 (by decide)
  have Xum:=zp true [13,31,59] [] 0 0 (by decide)
  have Xun:=zp true [21,31,38] [] 0 0 (by decide)
  have Xuo:=zp true [31,38,41] [] 0 0 (by decide)
  have Xup:=zp false [20,24,29] [] 0 0 (by decide)
  have Xuq:=zp true [38,47] [32] 0 1 (by decide)
  have Xur:=zp true [14,19,47] [] 0 0 (by decide)
  have Xus:=zp true [38,47,59] [] 0 0 (by decide)
  have Xut:=zc 1 (by decide)
  have Xuu:=zp false [29,39,63] [] 0 0 (by decide)
  have Xuv:=zp true [13,14,47] [] 0 0 (by decide)
  have Xuw:=zp true [14,37,41] [] 0 0 (by decide)
  have Xux:=zp false [23,51] [46] 0 1 (by decide)
  have Xuy:=zp true [13,41] [32] 0 1 (by decide)
  have Xuz:=zp true [13,21,62] [] 0 0 (by decide)
  have XuA:=zp true [19,31,38] [] 0 0 (by decide)
  have XuB:=zp false [6,18,29] [] 0 0 (by decide)
  have XuC:=zp true [19,31] [32] 0 1 (by decide)
  have XuD:=zp true [13,37,41] [] 0 0 (by decide)
  have XuE:=zp true [21,31,61] [] 0 0 (by decide)
  have XuF:=zp true [31,41,59] [] 0 0 (by decide)
  have XuG:=zp false [23,27,29] [] 0 0 (by decide)
  have XuH:=zp true [41,47] [32] 0 1 (by decide)
  have XuI:=zp true [14,21,47] [] 0 0 (by decide)
  have XuJ:=zp true [41,47,61] [] 0 0 (by decide)
  have XuK:=zb 61 4 (by decide)
  have XuL:=zp false [29,57,63] [] 0 0 (by decide)
  have XuM:=zp true [13,19,21] [] 0 0 (by decide)
  have XuN:=zp true [14,41,47] [] 0 0 (by decide)
  have XuO:=zp false [30,63] [46] 0 1 (by decide)
  have XuP:=zp true [13,47] [32] 0 1 (by decide)
  have XuQ:=zp true [13,25,47] [] 0 0 (by decide)
  have XuR:=zp true [19,38,61] [] 0 0 (by decide)
  have XuS:=zp false [6,27,29] [] 0 0 (by decide)
  have XuT:=zp true [31,37] [32] 0 1 (by decide)
  have XuU:=zp true [13,38,47] [] 0 0 (by decide)
  have XuV:=zp true [21,41,62] [] 0 0 (by decide)
  have XuW:=zp true [25,31,47] [] 0 0 (by decide)
  have XuX:=zp false [17,29,54] [] 0 0 (by decide)
  have XuY:=zp true [31,47] [32] 0 1 (by decide)
  have XuZ:=zp true [13,41,62] [] 0 0 (by decide)
  have Xva:=zp true [31,47,62] [] 0 0 (by decide)
  have Xvb:=zc 2 (by decide)
  have Xvc:=zp false [24,29,54] [] 0 0 (by decide)
  have Xvd:=zp true [59,62] [32] 0 1 (by decide)
  have Xve:=zp true [14,31,37] [] 0 0 (by decide)
  have Xvf:=zp true [47,61,62] [] 0 0 (by decide)
  have Xvg:=zb 62 2 (by decide)
  have Xvh:=zp true [13,21,31] [] 0 0 (by decide)
  have Xvi:=zp true [14,47,61] [] 0 0 (by decide)
  have Xvj:=zp false [3,29,63] [] 0 0 (by decide)
  have Xvk:=zp true [13,62] [16] 1 0 (by decide)
  have Xvl:=zp true [13,31,38] [] 0 0 (by decide)
  have Xvm:=zp true [21,25,59] [] 0 0 (by decide)
  have Xvn:=zp true [31,37,41] [] 0 0 (by decide)
  have Xvo:=zp false [18,29,54] [] 0 0 (by decide)
  have Xvp:=zp true [31,61] [32] 0 1 (by decide)
  have Xvq:=zp true [13,59,61] [] 0 0 (by decide)
  have Xvr:=zc 8 (by decide)
  have Xvs:=zp false [27,29,63] [] 0 0 (by decide)
  have Xvt:=zp true [13,14,31] [] 0 0 (by decide)
  have Xvu:=zp true [14,31,59] [] 0 0 (by decide)
  have Xvv:=zp false [17,51] [46] 0 1 (by decide)
  have Xvw:=zp true [13,31] [16] 1 0 (by decide)
  have Xvx:=zp true [13,21,47] [] 0 0 (by decide)
  have Xvy:=zp true [19,21,47] [] 0 0 (by decide)
  have Xvz:=zp false [5,23,29] [] 0 0 (by decide)
  have XvA:=zp true [14,47] [16] 1 0 (by decide)
  have XvB:=zp true [13,31,61] [] 0 0 (by decide)
  have XvC:=zp true [21,31,41] [] 0 0 (by decide)
  have XvD:=zp true [31,38,47] [] 0 0 (by decide)
  have XvE:=zp false [20,29,54] [] 0 0 (by decide)
  have XvF:=zp true [38,59] [32] 0 1 (by decide)
  have XvG:=zp true [14,19,61] [] 0 0 (by decide)
  have XvH:=zp true [38,47,61] [] 0 0 (by decide)
  have XvI:=zb 61 0 (by decide)
  have XvJ:=zp false [29,51,63] [] 0 0 (by decide)
  have XvK:=zp true [13,14,59] [] 0 0 (by decide)
  have XvL:=zp true [14,37,47] [] 0 0 (by decide)
  have XvM:=zp false [27,51] [46] 0 1 (by decide)
  have XvN:=zp true [13,47] [16] 0 0 (by decide)
  have XvO:=zp true [13,25,31] [] 0 0 (by decide)
  have XvP:=zp true [19,31,47] [] 0 0 (by decide)
  have XvQ:=zp false [6,20,29] [] 0 0 (by decide)
  have XvR:=zp true [21,31] [16] 1 0 (by decide)
  have XvS:=zp true [13,37,47] [] 0 0 (by decide)
  have XvT:=zp true [21,31,62] [] 0 0 (by decide)
  have XvU:=zp true [31,41,61] [] 0 0 (by decide)
  have XvV:=zp false [23,27,63] [] 0 0 (by decide)
  have XvW:=zp true [47,59] [32] 0 1 (by decide)
  have XvX:=zp true [14,21,61] [] 0 0 (by decide)
  have XvY:=zp true [41,47,62] [] 0 0 (by decide)
  have XvZ:=zb 61 5 (by decide)
  have Xwa:=zp true [13,19,41] [] 0 0 (by decide)
  have Xwb:=zp true [14,41,59] [] 0 0 (by decide)
  have Xwc:=zp true [13,59] [16] 1 0 (by decide)
  have Xwd:=zp true [13,25,59] [] 0 0 (by decide)
  have Xwe:=zp true [19,38,62] [] 0 0 (by decide)
  have Xwf:=zp false [6,29,54] [] 0 0 (by decide)
  have Xwg:=zp true [31,38] [32] 0 1 (by decide)
  have Xwh:=zp true [13,38,62] [] 0 0 (by decide)
  have Xwi:=zp true [21,47,59] [] 0 0 (by decide)
  have Xwj:=zp true [25,31,59] [] 0 0 (by decide)
  have Xwk:=zp false [17,29,63] [] 0 0 (by decide)
  have Xwl:=zp true [31,59] [16] 1 0 (by decide)
  have Xwm:=zp true [13,47,59] [] 0 0 (by decide)
  have Xwn:=zp true [31,59,61] [] 0 0 (by decide)
  have Xwo:=zb 59 0 (by decide)
  have Xwp:=zp false [24,29,63] [] 0 0 (by decide)
  have Xwq:=zp true [13,14,19] [] 0 0 (by decide)
  have Xwr:=zp true [14,31,38] [] 0 0 (by decide)
  have Xws:=zb 62 4 (by decide)
  have Xwt:=zp true [13,21,37] [] 0 0 (by decide)
  have Xwu:=zp true [14,47,62] [] 0 0 (by decide)
  have Xwv:=zp true [13,62] [32] 0 1 (by decide)
  have Xww:=zp true [13,31,41] [] 0 0 (by decide)
  have Xwx:=zp true [21,25,62] [] 0 0 (by decide)
  have Xwy:=zp true [31,37,47] [] 0 0 (by decide)
  have Xwz:=zp false [18,29,63] [] 0 0 (by decide)
  have XwA:=zp true [31,62] [32] 0 1 (by decide)
  have XwB:=zp true [13,61,62] [] 0 0 (by decide)
  have XwC:=zp true [37,41,47] [] 0 0 (by decide)
  have XwD:=zb 59 4 (by decide)
  have XwE:=zp false [29,30,63] [] 0 0 (by decide)
  have XwF:=zp true [13,14,37] [] 0 0 (by decide)
  have XwG:=zp true [14,31,61] [] 0 0 (by decide)
  have XwH:=zp false [20,63] [46] 0 1 (by decide)
  have XwI:=zp true [13,31] [32] 0 1 (by decide)
  have XwJ:=zp true [13,21,59] [] 0 0 (by decide)
  have XwK:=zp true [19,21,59] [] 0 0 (by decide)
  have XwL:=zp false [5,29,63] [] 0 0 (by decide)
  have XwM:=zp true [14,47] [32] 0 1 (by decide)
  have XwN:=zp true [13,31,62] [] 0 0 (by decide)
  have XwO:=zp true [21,31,47] [] 0 0 (by decide)
  have XwP:=zp true [31,38,61] [] 0 0 (by decide)
  have XwQ:=zp false [20,29,63] [] 0 0 (by decide)
  have XwR:=zp true [38,62] [32] 0 1 (by decide)
  have XwS:=zp true [14,21,31] [] 0 0 (by decide)
  have XwT:=zp true [38,47,62] [] 0 0 (by decide)
  have XwU:=zb 61 1 (by decide)
  have XwV:=zp false [29,53,63] [] 0 0 (by decide)
  have XwW:=zp true [13,14,61] [] 0 0 (by decide)
  have XwX:=zp true [14,38,41] [] 0 0 (by decide)
  have XwY:=zp false [29,63] [40] 1 0 (by decide)
  have XwZ:=zp true [13,47] [16] 1 0 (by decide)
  have Xxa:=zp true [13,25,37] [] 0 0 (by decide)
  have Xxb:=zp true [19,31,62] [] 0 0 (by decide)
  have Xxc:=zp false [6,23,29] [] 0 0 (by decide)
  have Xxd:=zp true [21,31] [32] 0 1 (by decide)
  have Xxe:=zp true [13,37,62] [] 0 0 (by decide)
  have Xxf:=zp true [21,41,47] [] 0 0 (by decide)
  have Xxg:=zp true [31,41,62] [] 0 0 (by decide)
  have Xxh:=zb 55 3 (by decide)
  have Xxi:=zp false [23,29,54] [] 0 0 (by decide)
  have Xxj:=zp true [47,61] [32] 0 1 (by decide)
  have Xxk:=zp true [14,25,31] [] 0 0 (by decide)
  have Xxl:=zp true [41,59,62] [] 0 0 (by decide)
  have Xxm:=zb 62 0 (by decide)
  have Xxn:=zp true [13,19,47] [] 0 0 (by decide)
  have Xxo:=zp true [14,41,61] [] 0 0 (by decide)
  have Xxp:=zp true [13,59] [32] 0 1 (by decide)
  have Xxq:=zp true [13,25,61] [] 0 0 (by decide)
  have Xxr:=zp true [19,47,62] [] 0 0 (by decide)
  have Xxs:=zp false [6,29,63] [] 0 0 (by decide)
  have Xxt:=zp true [31,41] [16] 1 0 (by decide)
  have Xxu:=zp true [13,41,47] [] 0 0 (by decide)
  have Xxv:=zp true [21,47,61] [] 0 0 (by decide)
  have Xxw:=zp true [25,31,61] [] 0 0 (by decide)
  have Xxx:=zp false [18,20,29] [] 0 0 (by decide)
  have Xxy:=zp true [31,59] [32] 0 1 (by decide)
  have Xxz:=zp true [13,47,61] [] 0 0 (by decide)
  have XxA:=zp true [31,59,62] [] 0 0 (by decide)
  have XxB:=zb 59 1 (by decide)
  have XxC:=zp false [27,29,30] [] 0 0 (by decide)
  have XxD:=zp true [13,14,21] [] 0 0 (by decide)
  have XxE:=zp true [14,31,41] [] 0 0 (by decide)
  have XxF:=zp false [17,23] [46] 0 1 (by decide)
  have XxG:=zb 62 5 (by decide)
  have XxH:=zp true [13,21,38] [] 0 0 (by decide)
  have XxI:=zp true [14,59,62] [] 0 0 (by decide)
  have XxJ:=zp false [5,17,29] [] 0 0 (by decide)
  have XxK:=zp true [14,31] [16] 1 0 (by decide)
  have XxL:=zp true [13,31,47] [] 0 0 (by decide)
  have XxM:=zp true [21,31,37] [] 0 0 (by decide)
  have XxN:=zp true [31,37,62] [] 0 0 (by decide)
  have XxO:=zp false [20,23,29] [] 0 0 (by decide)
  have XxP:=zp true [37,47] [32] 0 1 (by decide)
  have XxQ:=zp true [14,19,31] [] 0 0 (by decide)
  have XxR:=zp true [38,41,47] [] 0 0 (by decide)
  have XxS:=zc 0 (by decide)
  have XxT:=zp false [29,33,63] [] 0 0 (by decide)
  have XxU:=zp true [13,14,41] [] 0 0 (by decide)
  have XxV:=zp true [14,31,62] [] 0 0 (by decide)
  have XxW:=zp false [23,27] [46] 0 1 (by decide)
  have XxX:=zp true [13,38] [32] 0 1 (by decide)
  have XxY:=zp true [13,21,61] [] 0 0 (by decide)
  have XxZ:=zp true [19,31,37] [] 0 0 (by decide)
  have Xya:=zp false [6,17,29] [] 0 0 (by decide)
  have Xyb:=zp true [19,31] [16] 1 0 (by decide)
  have Xyc:=zp true [13,37,38] [] 0 0 (by decide)
  have Xyd:=zp true [21,31,59] [] 0 0 (by decide)
  have Xye:=zp true [31,41,47] [] 0 0 (by decide)
  have Xyf:=zp false [23,24,29] [] 0 0 (by decide)
  have Xyg:=zp true [41,47] [16] 1 0 (by decide)
  have Xyh:=zp true [14,21,41] [] 0 0 (by decide)
  have Xyi:=zp true [41,47,59] [] 0 0 (by decide)
  have Xyj:=zc 7 (by decide)
  have Xyk:=zp false [29,54,63] [] 0 0 (by decide)
  have Xyl:=zp true [13,14,62] [] 0 0 (by decide)
  have Xym:=zp true [14,38,59] [] 0 0 (by decide)
  have Xyn:=zp false [29,63] [46] 0 1 (by decide)
  have Xyo:=zp true [13,47] [32] 0 0 (by decide)
  have Xyp:=zp true [13,25,41] [] 0 0 (by decide)
  have Xyq:=zp false [6,24,29] [] 0 0 (by decide)
  have Xyr:=zp true [25,31] [16] 1 0 (by decide)
  have Xys:=zp true [13,38,41] [] 0 0 (by decide)
  have Xyt:=zp true [21,41,59] [] 0 0 (by decide)
  have Xyu:=zp true [31,47,59] [] 0 0 (by decide)
  have Xyv:=zc 9 (by decide)
  have Xyw:=zp false [23,29,57] [] 0 0 (by decide)
  have Xyx:=zp true [47,62] [16] 1 0 (by decide)
  have Xyy:=zp true [14,25,47] [] 0 0 (by decide)
  have Xyz:=zp true [41,61,62] [] 0 0 (by decide)
  have XyA:=zc 6 (by decide)
  have XyB:=zp true [13,19,59] [] 0 0 (by decide)
  have XyC:=zp true [14,41,62] [] 0 0 (by decide)
  have XyD:=zp true [13,61] [16] 1 0 (by decide)
  have XyE:=zp true [13,25,62] [] 0 0 (by decide)
  have XyF:=zp true [21,25,31] [] 0 0 (by decide)
  have XyG:=zp false [17,20,29] [] 0 0 (by decide)
  have XyH:=zp true [31,41] [32] 0 1 (by decide)
  have XyI:=zp true [13,41,59] [] 0 0 (by decide)
  have XyJ:=zu 33 1 [35,37,41] (by decide)
  have XyK:=zp true [21,47,62] [] 0 0 (by decide)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u8 := (R u72 (zs 7 (by decide)) 72)
  have u12 := (R u76 (zs 11 (by decide)) 76)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have u75 := (R u107 (R u91 (R u76 (zu 10 1 [11,26,42] (by decide)) 76) 91) 107)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xah:=bk1.1.2.2.2.1.2
  have Xar:=bk65.1.2.2.2.2.1
  have XaG:=bk1.2.1.2.2.1.1
  have XaQ:=bk65.2.1.2.2.2.1
  have XaV:=bk1.1.2.2.2.2.1
  have Xbf:=bk65.1.2.2.2.2.2
  have Xbu:=bk1.2.1.2.2.2.1
  have XbK:=bk1.2.1.1.1.1
  have XbU:=bk65.2.1.1.1.1
  have Xcj:=bk65.2.1.2.2.1.1
  have Xcz:=bk65.1.2.2.2.1.2
  have XcY:=bk65.2.1.2.2.1.2
  have Xdp:=bk1.1.1.1.1.2.1
  have Xdu:=bk49.1.2.2.1.2.2
  have Xdw:=bk1.1.2.1.1.2.1
  have XdA:=bk45.2.1.1.1.1
  have XdB:=bk113.2.1.1.1.2.2
  have XdG:=bk45.2.2.1.1.2.2
  have XdH:=bk113.2.2.1.2.2.1
  have XdI:=bk107.2.2.2.2.1.2
  have XdO:=bk65.1.1.1.2.1
  have XdR:=bk43.1.2.2.2.1.1
  have XdT:=bk49.1.2.1.1.2.2
  have XdV:=bk65.1.2.2.2.1.1
  have XdW:=bk109.1.1.2.2.2.1
  have XdY:=bk45.1.1.1.1.1
  have Xec:=bk65.2.2.1.2.1.2
  have Xef:=bk45.2.1.2.1.2.1
  have Xel:=bk49.1.1.1.1.2.2
  have Xeo:=bk65.1.1.2.2.1.2
  have Xeq:=bk65.2.2.2.2.2.2
  have Xer:=bk43.2.1.1.2.1.2
  have Xet:=bk113.1.2.2.2.1
  have Xev:=bk1.2.1.2.1.1
  have Xez:=bk109.2.1.1.2.1
  have XeB:=bk65.2.2.1.2.2.1
  have XeE:=bk109.2.1.2.2.2.1
  have XeJ:=bk113.1.1.2.2.1
  have XeL:=bk109.2.2.2.1.2.1
  have XeM:=bk1.1.2.1.1.2.2
  have XeP:=bk43.2.1.2.1.2.2
  have XeR:=bk113.1.2.1.2.1
  have XeX:=bk109.1.2.1.2.1
  have XeY:=bk113.2.2.1.2.1
  have Xfd:=bk43.2.2.1.2.1.1
  have Xfh:=bk107.1.2.1.2.1.1
  have Xfj:=bk113.1.1.2.2.2.1
  have Xfr:=bk49.1.2.2.1.2.1
  have Xft:=bk65.1.2.1.2.2.2
  have Xfu:=bk109.1.1.2.1.1
  have Xfw:=bk43.1.1.2.1.1
  have Xfx:=bk45.1.2.2.1.2.2
  have Xfy:=bk113.2.1.1.2.2.2
  have XfD:=bk45.2.1.2.2.2.2
  have XfE:=bk113.2.1.2.2.2.2
  have XfF:=bk107.2.2.2.1.2.2
  have XfM:=bk65.1.1.2.1.2.1
  have XfP:=bk43.1.2.2.1.1
  have XfQ:=bk113.1.2.2.1.1
  have XfS:=bk65.1.2.1.1.2.1
  have XfW:=bk109.1.2.2.2.2.2
  have XfY:=bk65.2.2.1.1.2.1
  have Xga:=bk45.2.1.2.1.1
  have Xgf:=bk113.1.1.1.2.1
  have Xgi:=bk65.1.2.1.1.1
  have Xgk:=bk65.2.2.2.2.1.2
  have Xgl:=bk107.1.2.2.1.2.2
  have Xgn:=bk113.1.2.2.1.2.2
  have Xgp:=bk65.2.1.1.2.1.2
  have Xgt:=bk109.2.1.1.2.2.2
  have Xgv:=bk65.2.2.1.2.2.2
  have Xgy:=bk109.2.1.2.1.2
  have XgC:=bk43.1.2.1.1.2.1
  have XgE:=bk113.1.1.2.1.2.1
  have XgG:=bk109.2.2.2.1.1
  have XgH:=bk1.1.2.1.2.1.1
  have XgK:=bk43.2.1.2.2.1.1
  have XgL:=bk113.2.1.2.1.2.2
  have XgR:=bk113.2.2.1.1.1
  have XgW:=bk43.2.2.1.1.2.1
  have Xha:=bk107.1.2.1.2.1.2
  have Xhj:=bk43.1.2.2.2.2.1
  have Xhl:=bk49.1.2.2.2.2.2
  have Xhn:=bk65.1.2.2.1.1
  have Xho:=bk109.1.1.2.2.1
  have Xhq:=bk43.1.1.1.2.1.2
  have Xhr:=bk45.1.2.1.2.1
  have Xhs:=bk113.2.1.1.1.2.1
  have Xhu:=bk1.2.2.1.2.1.2
  have Xhx:=bk45.2.1.2.2.2.1
  have Xhy:=bk113.2.1.2.2.2.1
  have XhF:=bk45.2.2.2.2.1.1
  have XhG:=bk65.1.1.2.1.2.2
  have XhH:=bk107.1.1.2.2.2.1
  have XhK:=bk43.2.1.1.1.2.1
  have XhM:=bk113.1.2.1.2.2.2
  have XhS:=bk109.1.2.2.2.1
  have XhU:=bk65.2.2.1.1.2.2
  have XhX:=bk45.2.2.1.2.1
  have Xid:=bk113.1.1.1.2.2.1
  have Xih:=bk65.2.2.2.2.1.1
  have Xii:=bk107.1.2.1.2.2.2
  have Xik:=bk113.2.1.1.1.1
  have Xil:=bk49.2.2.2.1.1
  have Xim:=bk65.2.1.1.1.2.2
  have Xiq:=bk109.1.2.1.2.2.2
  have Xit:=bk65.2.1.2.2.2.2
  have Xiw:=bk43.2.2.1.2.1.2
  have XiA:=bk107.1.2.1.1.2.1
  have XiC:=bk113.1.2.1.1.1
  have XiE:=bk109.2.2.2.2.2.2
  have XiF:=bk1.1.2.1.2.2.2
  have XiJ:=bk43.2.1.2.2.2.2
  have XiK:=bk113.2.1.2.2.1
  have XiP:=bk45.2.2.1.1.2.1
  have XiQ:=bk113.2.2.2.1.1
  have XiR:=bk43.2.2.2.2.1.2
  have XiV:=bk107.2.2.1.1.2.2
  have Xjb:=bk49.1.2.1.2.2.1
  have Xje:=bk65.1.1.1.1.2.1
  have Xjh:=bk43.2.1.1.1.1
  have Xjj:=bk49.1.2.2.2.2.1
  have Xjl:=bk65.1.2.2.1.2.2
  have Xjm:=bk109.1.1.2.1.2
  have Xjp:=bk45.2.1.1.2.2.2
  have Xjs:=bk1.2.2.1.1.2.2
  have Xjv:=bk45.2.1.2.1.2.2
  have Xjx:=bk107.2.2.2.1.1
  have XjE:=bk65.1.1.2.2.2.1
  have XjH:=bk43.1.2.1.2.2.1
  have XjJ:=bk113.1.2.1.2.2.1
  have XjL:=bk1.2.1.2.1.2.2
  have XjP:=bk109.2.1.1.1.1
  have XjR:=bk65.2.2.1.2.1.1
  have XjU:=bk109.2.1.2.2.1
  have XjZ:=bk113.1.1.2.1.2.2
  have Xkb:=bk109.2.2.2.1.2.2
  have Xkc:=bk1.1.2.1.2.1.2
  have Xkg:=bk113.1.2.2.2.2.2
  have Xkh:=bk113.2.2.2.1.2.1
  have Xkm:=bk109.1.2.2.1.1
  have Xkn:=bk49.2.1.2.2.2.2
  have Xkp:=bk65.2.2.1.1.1
  have Xks:=bk43.2.2.1.1.2.2
  have Xkw:=bk107.1.2.1.1.2.2
  have Xky:=bk113.1.1.2.2.2.2
  have XkA:=bk109.2.2.2.2.2.1
  have XkB:=bk1.1.2.2.1.1
  have XkC:=bk45.1.1.2.2.1
  have XkF:=bk45.1.2.2.2.1
  have XkG:=bk113.2.1.2.1.1
  have XkL:=bk45.2.2.1.1.1
  have XkM:=bk113.2.2.1.2.2.2
  have XkN:=bk107.2.2.2.2.1.1
  have XkR:=bk107.2.2.1.2.1.1
  have XkX:=bk49.1.2.1.2.1
  have Xlc:=bk43.1.2.2.1.2.1
  have Xlg:=bk43.2.1.2.1.2.1
  have Xlj:=bk65.1.2.1.2.1.1
  have Xll:=bk113.2.2.2.2.1.1
  have Xlp:=bk113.2.2.1.1.2.2
  have XlC:=bk113.2.1.1.2.2.1
  have XlD:=bk1.1.2.1.2.2.1
  have XlE:=bk43.2.1.1.2.2.2
  have XlI:=bk43.1.1.2.2.2.2
  have XlM:=bk45.1.1.2.2.2.1
  have XlU:=bk113.1.2.2.1.2.1
  have XlV:=bk107.1.2.2.2.1.2
  have XlW:=bk1.2.2.2.2.1.2
  have Xmc:=bk107.2.1.2.2.2.2
  have XmG:=bk113.1.1.1.1.2.2
  have XmJ:=bk49.2.2.1.1.2.2
  have XmK:=bk65.2.1.2.1.2.1
  have XmO:=bk109.1.2.1.2.2.1
  have XmQ:=bk49.1.2.2.2.1
  have XmX:=bk109.2.2.1.1.1
  have Xne:=bk1.1.1.1.2.1
  have Xnh:=bk1.2.2.1.2.1.1
  have Xnp:=bk43.1.1.2.1.2.2
  have Xnr:=bk65.1.2.2.1.2.1
  have Xns:=bk45.2.2.2.1.2.1
  have Xnu:=bk113.1.1.2.1.1
  have Xnx:=bk113.2.2.1.1.2.1
  have XnH:=bk65.1.1.1.2.2.1
  have XnM:=bk113.2.1.1.2.1
  have XnO:=bk107.2.1.2.1.2.2
  have XnR:=bk107.1.1.2.2.2.2
  have XnV:=bk113.1.2.1.1.2.2
  have XnW:=bk45.1.2.1.1.2.1
  have Xod:=bk107.2.1.1.1.1
  have Xou:=bk109.2.1.1.1.2
  have Xow:=bk49.1.2.1.2.2.2
  have XoG:=bk65.1.1.2.2.1.1
  have XoJ:=bk107.2.2.2.2.2.2
  have XoL:=bk1.1.2.2.2.2.2
  have XoP:=bk65.1.2.1.2.1.2
  have XoS:=bk113.1.1.1.1.2.1
  have XoV:=bk49.2.2.1.1.1
  have Xpe:=bk43.1.2.2.2.1.2
  have Xph:=bk109.2.1.2.2.2.2
  have Xpt:=bk113.2.1.2.1.2.1
  have Xpy:=bk43.2.1.2.2.2.1
  have XpE:=bk43.1.1.2.2.1.2
  have XpH:=bk113.2.2.2.2.2.2
  have XpT:=bk65.1.1.1.1.1
  have XpV:=bk107.1.2.2.2.2.1
  have Xqa:=bk107.2.1.2.2.1.1
  have Xqi:=bk109.1.2.2.1.2
  have Xqk:=bk113.1.2.1.1.2.1
  have Xqn:=bk45.2.1.2.2.1
  have Xqr:=bk65.1.1.1.2.2.2
  have Xqt:=bk107.1.2.2.1.2.1
  have Xqu:=bk107.2.2.1.1.2.1
  have Xqy:=bk1.1.2.2.1.2.2
  have XqI:=bk65.2.1.2.1.2.2
  have XqM:=bk109.1.1.1.2.1
  have XqO:=bk109.1.1.2.2.2.2
  have Xrg:=bk65.1.2.1.2.2.1
  have Xri:=bk45.1.2.1.2.2.1
  have Xrn:=bk65.2.1.1.2.2.1
  have Xrq:=bk109.1.2.1.1.2
  have Xrx:=bk109.2.2.1.1.2
  have XrA:=bk49.2.1.1.2.2.2
  have XrF:=bk43.1.2.1.2.2.2
  have XrR:=bk43.1.1.2.2.1.1
  have XrW:=bk109.1.2.2.2.2.1
  have Xse:=bk65.1.1.1.1.2.2
  have Xsg:=bk107.1.2.2.2.2.2
  have Xsi:=bk107.2.2.1.2.1.2
  have Xsk:=bk1.1.2.2.1.2.1
  have Xsm:=bk49.1.1.2.1.2.2
  have Xsn:=bk107.1.2.1.1.1
  have Xsx:=bk113.1.2.2.2.2.1
  have Xsz:=bk65.1.1.2.1.1
  have XsJ:=bk1.1.2.2.2.1.1
  have XsM:=bk113.1.1.1.2.2.2
  have XsR:=bk65.2.1.2.1.1
  have XsU:=bk109.1.1.1.1.2
  have Xtj:=bk65.1.1.2.2.2.2
  have Xtn:=bk65.1.2.1.1.2.2
  have Xtp:=bk113.2.2.2.1.2.2
  have Xtv:=bk109.2.1.2.1.1
  have XtD:=bk49.2.1.1.1.2.2
  by_cases h100 : (∃ i, (z i).2.val=35 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1)
  · have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
    have u68 := (R u100 (R u76 (R u72 (zu 3 1 [7,11,35] (by decide)) 72) 76) 100)
    have u36 := (R u100 (zs 35 (by decide)) 100)
    have u108 := (R u107 (R u100 (R u76 (zu 43 1 [42,35,11] (by decide)) 76) 100) 107)
    have u74 := (R (R (R u76 (R (R Xdj u68 68) u75 75) 76) u92 92) u108 108)
    have u80 := (R (R (R u76 (R (R Xdk u68 68) u75 75) 76) u92 92) u108 108)
    have u79 := (R u80 (R u76 (R u72 Xdl 72) 76) 80)
    have u96 := (R u80 (R u76 (R u72 Xdm 72) 76) 80)
    have u112 := (R u80 (R u76 (R u72 Xdn 72) 76) 80)
    have u10 := (R u74 Xdo 74)
    have good : Claims4 f s13211 := ⟨⟨⟨⟨⟨Xdp,(R u100 (zu 33 1 [35,41,49] (by decide)) 100),Xdq,(R XtG u96 96)⟩,⟨(R u72 Xdr 72),(R u74 Xds 74),Xdt,(R XtH u30 30)⟩,⟨Xad,Xdu,(R (R XtI u96 96) u112 112),Xad⟩,⟨(R u56 (R u23 Xae 23) 56),(R u56 Xdv 56),(R XtJ u78 78),(R u56 (R u23 Xae 23) 56)⟩⟩,⟨⟨Xdw,Xdx,Xdy,(R (R XtK u96 96) u112 112)⟩,⟨(R (R u74 Xdz 74) u78 78),XdA,XtL,(R (R (R XtM u30 30) u64 64) u128 128)⟩,⟨(R (R Xaf u87 87) u93 93),XdB,(R XtN u112 112),(R (R Xaf u87 87) u93 93)⟩,⟨(R u74 Xag 74),XdC,(R XtO u79 79),(R u74 Xag 74)⟩⟩,⟨⟨(R (R (R XdD u8 8) u12 12) u36 36),XdE,XdF,(R XtP u112 112)⟩,⟨(R u49 Xah 49),XdG,XtQ,(R u49 Xah 49)⟩,⟨Xai,XdH,(R XtR u78 78),Xai⟩,⟨Xaj,XdI,(R (R XtS u79 79) u112 112),Xaj⟩⟩,⟨⟨(R XdJ u8 8),XdK,Xaa,(R (R XtT u64 64) u128 128)⟩,⟨(R Xak u27 27),(R XdL u16 16),(R XtU u78 78),(R Xak u27 27)⟩,⟨(R u23 Xal 23),(R XdM u120 120),(R (R XtV u78 78) u96 96),(R u23 Xal 23)⟩,⟨(R (R (R (R Xam u79 79) u87 87) u93 93) u96 96),(R (R (R XdN u92 92) u108 108) u128 128),(R XtW u112 112),(R (R (R (R Xam u79 79) u87 87) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨XdO,(R u107 (R u100 (zu 34 1 [35,42,50] (by decide)) 100) 107),(R XdP u64 64),(R XtX u112 112)⟩,⟨(R u72 XdQ 72),XdR,XdS,(R XtY u30 30)⟩,⟨Xan,XdT,(R XtZ u96 96),Xan⟩,⟨(R u72 Xao 72),(R u56 XdU 56),(R (R Xua u78 78) u112 112),(R u72 Xao 72)⟩⟩,⟨⟨(R u74 XdV 74),XdW,XdX,(R Xub u96 96)⟩,⟨XdY,(R u45 XdZ 45),Xuc,(R (R Xud u30 30) u92 92)⟩,⟨Xap,(R u56 Xea 56),(R (R Xue u78 78) u79 79),Xap⟩,⟨(R u91 Xaq 91),Xeb,(R (R (R Xuf u79 79) u96 96) u112 112),(R u91 Xaq 91)⟩⟩,⟨⟨Xec,Xed,Xee,(R Xug u92 92)⟩,⟨(R u113 Xar 113),Xef,(R Xuh u78 78),(R u113 Xar 113)⟩,⟨Xas,(R u56 Xeg 56),(R Xui u78 78),Xas⟩,⟨(R (R Xat u78 78) u96 96),(R u107 (R u91 Xeh 91) 107),(R Xuj u96 96),(R (R Xat u78 78) u96 96)⟩⟩,⟨⟨(R u72 Xei 72),(R u56 Xej 56),Xek,(R Xuk u30 30)⟩,⟨Xau,Xel,(R (R Xul u79 79) u96 96),Xau⟩,⟨(R u23 Xav 23),(R u56 Xem 56),(R (R Xum u78 78) u96 96),(R u23 Xav 23)⟩,⟨(R (R (R Xaw u16 16) u30 30) u64 64),(R u45 (R u29 Xen 29) 45),(R Xun u96 96),(R (R (R Xaw u16 16) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Xeo,(R u100 (zu 35 1 [34,39,51] (by decide)) 100),Xep,(R Xuo u96 96)⟩,⟨(R u74 Xeq 74),Xer,Xes,(R Xup u30 30)⟩,⟨(R Xax u68 68),Xet,(R Xuq u112 112),(R Xax u68 68)⟩,⟨(R u91 Xay 91),(R (R u56 Xeu 56) u64 64),(R (R Xur u79 79) u112 112),(R u91 Xay 91)⟩⟩,⟨⟨Xev,Xew,Xex,(R Xus u112 112)⟩,⟨(R (R Xey u10 10) u16 16),Xez,Xut,(R (R (R Xuu u30 30) u64 64) u128 128)⟩,⟨Xaz,(R u100 (zu 51 1 [49,35,19] (by decide)) 100),(R (R (R Xuv u78 78) u79 79) u112 112),Xaz⟩,⟨XaA,XeA,(R Xuw u79 79),XaA⟩⟩,⟨⟨XeB,XeC,XeD,Xux⟩,⟨XaB,XeE,(R Xuy u78 78),XaB⟩,⟨XaC,XeF,(R Xuz u78 78),XaC⟩,⟨(R u29 XaD 29),(R XeG u64 64),(R XuA u96 96),(R u29 XaD 29)⟩⟩,⟨⟨(R u72 XeH 72),(R u100 (R u72 (zu 39 1 [37,35,7] (by decide)) 72) 100),XeI,(R XuB u30 30)⟩,⟨XaE,XeJ,(R XuC u96 96),XaE⟩,⟨(R u23 XaF 23),XeK,(R XuD u78 78),(R u23 XaF 23)⟩,⟨(R u49 XaG 49),XeL,(R XuE u96 96),(R u49 XaG 49)⟩⟩⟩,⟨⟨⟨XeM,(R (R u100 (R (zl 35 1 [34,39,43,51,3] (by decide)) u68 68) 100) u108 108),(R XeN u128 128),(R XuF u96 96)⟩,⟨(R u76 (R u74 XeO 74) 76),XeP,XeQ,(R (R XuG u30 30) u92 92)⟩,⟨(R (R XaH u87 87) u93 93),XeR,(R XuH u112 112),(R (R XaH u87 87) u93 93)⟩,⟨XaI,XeS,(R (R XuI u79 79) u112 112),XaI⟩⟩,⟨⟨(R (R XeT u8 8) u12 12),XeU,XeV,(R XuJ u112 112)⟩,⟨(R XeW u16 16),XeX,XuK,(R (R (R XuL u30 30) u64 64) u128 128)⟩,⟨XaJ,XeY,(R XuM u78 78),XaJ⟩,⟨(R (R u29 XaK 29) u30 30),XeZ,(R (R XuN u79 79) u112 112),(R (R u29 XaK 29) u30 30)⟩⟩,⟨⟨Xfa,Xfb,Xfc,(R (R XuO u64 64) u128 128)⟩,⟨XaL,(R u45 Xfd 45),(R (R XuP u78 78) u112 112),XaL⟩,⟨XaM,Xfe,(R (R XuQ u78 78) u112 112),XaM⟩,⟨(R u29 (R u23 XaN 23) 29),(R Xff u64 64),XuR,(R u29 (R u23 XaN 23) 29)⟩⟩,⟨⟨(R u23 Xfg 23),(R u109 Xfh 109),Xfi,(R (R XuS u30 30) u92 92)⟩,⟨XaO,Xfj,(R XuT u96 96),XaO⟩,⟨XaP,(R Xfk u87 87),(R (R XuU u78 78) u112 112),XaP⟩,⟨(R u113 XaQ 113),Xfl,XuV,(R u113 XaQ 113)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,Xfm,(R Xfn u128 128),(R (R XuW u96 96) u112 112)⟩,⟨(R u72 Xfo 72),(R Xfp u108 108),Xfq,(R XuX u30 30)⟩,⟨XaR,Xfr,(R (R XuY u96 96) u112 112),XaR⟩,⟨(R u56 (R u23 XaS 23) 56),(R u56 Xfs 56),(R XuZ u78 78),(R u56 (R u23 XaS 23) 56)⟩⟩,⟨⟨Xft,Xfu,Xfv,(R (R Xva u96 96) u112 112)⟩,⟨Xfw,Xfx,Xvb,(R Xvc u30 30)⟩,⟨XaT,Xfy,Xvd,XaT⟩,⟨XaU,Xfz,(R (R Xve u79 79) u96 96),XaU⟩⟩,⟨⟨XfA,XfB,XfC,(R Xvf u112 112)⟩,⟨(R u49 XaV 49),XfD,Xvg,(R u49 XaV 49)⟩,⟨XaW,XfE,(R (R Xvh u78 78) u96 96),XaW⟩,⟨(R (R (R XaX u78 78) u93 93) u96 96),XfF,(R (R Xvi u79 79) u112 112),(R (R (R XaX u78 78) u93 93) u96 96)⟩⟩,⟨⟨(R XfG u8 8),XfH,XfI,(R (R (R (R Xvj u30 30) u64 64) u68 68) u128 128)⟩,⟨(R u91 XaY 91),(R (R XfJ u16 16) u64 64),(R Xvk u78 78),(R u91 XaY 91)⟩,⟨(R u23 XaZ 23),XfK,(R (R Xvl u78 78) u96 96),(R u23 XaZ 23)⟩,⟨Xba,XfL,Xvm,Xba⟩⟩⟩,⟨⟨⟨XfM,(R u107 (R u100 (zu 34 1 [35,42,2] (by decide)) 100) 107),(R XfN u64 64),(R Xvn u96 96)⟩,⟨(R u72 XfO 72),XfP,Xab,(R Xvo u30 30)⟩,⟨Xbb,XfQ,(R Xvp u96 96),Xbb⟩,⟨(R (R (R Xbc u87 87) u96 96) u120 120),(R u56 XfR 56),(R Xvq u78 78),(R (R (R Xbc u87 87) u96 96) u120 120)⟩⟩,⟨⟨XfS,XfT,XfU,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112)⟩,⟨(R u45 (R u29 XfV 29) 45),XfW,Xvr,(R (R (R (R Xvs u30 30) u64 64) u92 92) u128 128)⟩,⟨Xbd,(R u100 (zu 51 1 [50,59,35] (by decide)) 100),(R (R (R Xvt u78 78) u79 79) u96 96),Xbd⟩,⟨(R (R u91 (R Xbe u75 75) 91) u92 92),XfX,(R (R Xvu u79 79) u96 96),(R (R u91 (R Xbe u75 75) 91) u92 92)⟩⟩,⟨⟨XfY,(zu 38 0 [39,54,6] (by decide)),XfZ,Xvv⟩,⟨(R u113 Xbf 113),Xga,(R (R Xvw u78 78) u96 96),(R u113 Xbf 113)⟩,⟨Xbg,Xgb,(R (R Xvx u78 78) u112 112),Xbg⟩,⟨Xbh,(R u107 (R u91 Xgc 91) 107),(R Xvy u112 112),Xbh⟩⟩,⟨⟨(R u72 Xgd 72),(R u100 (zu 39 1 [38,37,35] (by decide)) 100),Xge,(R Xvz u30 30)⟩,⟨Xbi,Xgf,(R (R XvA u79 79) u112 112),Xbi⟩,⟨(R u23 Xbj 23),(R u56 (R u23 Xgg 23) 56),(R (R XvB u78 78) u96 96),(R u23 Xbj 23)⟩,⟨(R (R (R Xbk u16 16) u30 30) u64 64),(R u45 (R u29 Xgh 29) 45),(R XvC u96 96),(R (R (R Xbk u16 16) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Xgi,(R u100 (zu 35 1 [33,39,51] (by decide)) 100),Xgj,(R (R XvD u96 96) u112 112)⟩,⟨(R u74 Xgk 74),Xgl,Xgm,(R XvE u30 30)⟩,⟨(R (R Xbl u68 68) u92 92),Xgn,XvF,(R (R Xbl u68 68) u92 92)⟩,⟨(R Xbm u93 93),(R (R u56 Xgo 56) u64 64),(R XvG u79 79),(R Xbm u93 93)⟩⟩,⟨⟨Xgp,Xgq,Xgr,(R XvH u112 112)⟩,⟨(R (R (R Xgs u10 10) u16 16) u30 30),Xgt,XvI,(R (R (R XvJ u30 30) u64 64) u128 128)⟩,⟨Xbn,(R u100 (zu 51 1 [59,35,19] (by decide)) 100),(R (R XvK u78 78) u79 79),Xbn⟩,⟨Xbo,Xgu,(R (R XvL u79 79) u112 112),Xbo⟩⟩,⟨⟨Xgv,Xgw,Xgx,(R XvM u92 92)⟩,⟨Xbp,Xgy,(R (R XvN u78 78) u112 112),Xbp⟩,⟨Xbq,Xgz,(R (R XvO u78 78) u96 96),Xbq⟩,⟨(R u23 Xbr 23),(R XgA u64 64),(R (R XvP u96 96) u112 112),(R u23 Xbr 23)⟩⟩,⟨⟨(R XgB u78 78),(R u45 XgC 45),XgD,(R XvQ u30 30)⟩,⟨Xbs,XgE,(R XvR u96 96),Xbs⟩,⟨(R u23 Xbt 23),(R XgF u120 120),(R (R XvS u78 78) u112 112),(R u23 Xbt 23)⟩,⟨(R u49 Xbu 49),XgG,(R XvT u96 96),(R u49 Xbu 49)⟩⟩⟩,⟨⟨⟨XgH,(R (R u100 (R (zl 35 1 [33,39,43,51,3] (by decide)) u68 68) 100) u108 108),XgI,(R XvU u96 96)⟩,⟨(R u76 (R u74 XgJ 74) 76),XgK,(zb 53 2 (by decide)),(R (R (R XvV u64 64) u92 92) u128 128)⟩,⟨(R (R Xbv u87 87) u93 93),XgL,(R XvW u112 112),(R (R Xbv u87 87) u93 93)⟩,⟨Xbw,XgM,(R XvX u79 79),Xbw⟩⟩,⟨⟨(R (R XgN u8 8) u36 36),XgO,XgP,(R XvY u112 112)⟩,⟨(R Xbx u16 16),(R u109 XgQ 109),XvZ,(R Xbx u16 16)⟩,⟨Xby,XgR,(R Xwa u78 78),Xby⟩,⟨(R (R u29 Xbz 29) u30 30),XgS,(R Xwb u79 79),(R (R u29 Xbz 29) u30 30)⟩⟩,⟨⟨XgT,XgU,XgV,(R (R (zp false [33,63] [46] 0 1 (by decide)) u64 64) u128 128)⟩,⟨XbA,(R u45 XgW 45),(R Xwc u78 78),XbA⟩,⟨XbB,(R XgX u120 120),(R Xwd u78 78),XbB⟩,⟨(R u29 (R u23 XbC 23) 29),(R (R (R XgY u92 92) u108 108) u128 128),Xwe,(R u29 (R u23 XbC 23) 29)⟩⟩,⟨⟨(R u72 XgZ 72),(R u109 Xha 109),Xhb,(R Xwf u30 30)⟩,⟨XbD,(R u113 Xhc 113),(R Xwg u96 96),XbD⟩,⟨(R u23 XbE 23),(R u56 Xhd 56),(R Xwh u78 78),(R u23 XbE 23)⟩,⟨XbF,(R (R Xhe u30 30) u64 64),(R Xwi u112 112),XbF⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Xhf 1),Xhg,(R Xhh u128 128),(R Xwj u96 96)⟩,⟨(R u80 (R u72 Xhi 72) 80),Xhj,Xhk,(R (R (R Xwk u30 30) u64 64) u128 128)⟩,⟨XbG,Xhl,(R Xwl u96 96),XbG⟩,⟨(R u56 XbH 56),(R u56 Xhm 56),(R (R Xwm u78 78) u112 112),(R u56 XbH 56)⟩⟩,⟨⟨Xhn,Xho,Xhp,(R Xwn u96 96)⟩,⟨Xhq,Xhr,Xwo,(R (R (R Xwp u30 30) u64 64) u128 128)⟩,⟨XbI,Xhs,(R (R Xwq u78 78) u79 79),XbI⟩,⟨(R u74 XbJ 74),Xht,(R (R Xwr u79 79) u96 96),(R u74 XbJ 74)⟩⟩,⟨⟨Xhu,Xhv,Xhw,(R (R (zp false [5,63] [46] 0 1 (by decide)) u64 64) u128 128)⟩,⟨(R u49 XbK 49),Xhx,Xws,(R u49 XbK 49)⟩,⟨XbL,Xhy,(R Xwt u78 78),XbL⟩,⟨(R (R (R XbM u78 78) u93 93) u96 96),(R u107 (R u91 Xhz 91) 107),(R (R Xwu u79 79) u112 112),(R (R (R XbM u78 78) u93 93) u96 96)⟩⟩,⟨⟨XhA,(R u56 XhB 56),XhC,(R (R (R (zp false [3,39,63] [] 0 0 (by decide)) u64 64) u68 68) u128 128)⟩,⟨(R u91 XbN 91),(R (R XhD u16 16) u64 64),(R Xwv u78 78),(R u91 XbN 91)⟩,⟨(R u23 XbO 23),(R XhE u120 120),(R (R Xww u78 78) u96 96),(R u23 XbO 23)⟩,⟨(R (R XbP u16 16) u30 30),XhF,Xwx,(R (R XbP u16 16) u30 30)⟩⟩⟩,⟨⟨⟨XhG,XhH,(R XhI u64 64),(R (R Xwy u96 96) u112 112)⟩,⟨(R u80 (R u72 XhJ 72) 80),XhK,XhL,(R (R (R Xwz u30 30) u64 64) u128 128)⟩,⟨XbQ,XhM,(R XwA u96 96),XbQ⟩,⟨XbR,(R u56 XhN 56),(R XwB u78 78),XbR⟩⟩,⟨⟨XhO,XhP,XhQ,(R XwC u112 112)⟩,⟨(R u45 (R u29 XhR 29) 45),XhS,XwD,(R (R (R XwE u30 30) u64 64) u128 128)⟩,⟨XbS,(R u100 (zu 51 1 [50,35,19] (by decide)) 100),(R (R XwF u78 78) u79 79),XbS⟩,⟨(R (R u91 (R XbT u75 75) 91) u92 92),XhT,(R (R XwG u79 79) u96 96),(R (R u91 (R XbT u75 75) 91) u92 92)⟩⟩,⟨⟨XhU,XhV,XhW,(R (R XwH u64 64) u128 128)⟩,⟨(R u113 XbU 113),XhX,(R (R XwI u78 78) u96 96),(R u113 XbU 113)⟩,⟨XbV,XhY,(R XwJ u78 78),XbV⟩,⟨(R u29 (R u23 XbW 23) 29),(R u107 (R u91 XhZ 91) 107),XwK,(R u29 (R u23 XbW 23) 29)⟩⟩,⟨⟨(R u72 Xia 72),(R u72 Xib 72),Xic,(R (R (R XwL u30 30) u64 64) u128 128)⟩,⟨XbX,Xid,(R (R XwM u79 79) u112 112),XbX⟩,⟨(R u23 XbY 23),(R u56 (R u23 Xie 23) 56),(R (R XwN u78 78) u96 96),(R u23 XbY 23)⟩,⟨(R (R XbZ u16 16) u64 64),(R u45 (R u29 Xif 29) 45),(R (R XwO u96 96) u112 112),(R (R XbZ u16 16) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Xig 65),(R (R u100 (R (zl 35 1 [34,33,39,43,3] (by decide)) u68 68) 100) u108 108),(zu 62 1 [58,54,30] (by decide)),(R XwP u96 96)⟩,⟨Xih,Xii,Xij,(R (R (R XwQ u30 30) u64 64) u128 128)⟩,⟨(R u29 (R u23 Xca 23) 29),Xik,XwR,(R u29 (R u23 Xca 23) 29)⟩,⟨Xcb,Xil,(R (R XwS u79 79) u96 96),Xcb⟩⟩,⟨⟨Xim,Xin,Xio,(R XwT u112 112)⟩,⟨(R (R Xip u16 16) u30 30),Xiq,XwU,(R (R (R XwV u30 30) u64 64) u128 128)⟩,⟨Xcc,(R Xir u120 120),(R (R XwW u78 78) u79 79),Xcc⟩,⟨Xcd,Xis,(R XwX u79 79),Xcd⟩⟩,⟨⟨Xit,Xiu,Xiv,(R (R (R XwY u30 30) u64 64) u128 128)⟩,⟨Xce,(R u45 Xiw 45),(R (R XwZ u78 78) u112 112),Xce⟩,⟨Xcf,Xix,(R Xxa u78 78),Xcf⟩,⟨(R u23 Xcg 23),(R Xiy u64 64),(R Xxb u96 96),(R u23 Xcg 23)⟩⟩,⟨⟨Xiz,(R u109 XiA 109),XiB,(R Xxc u30 30)⟩,⟨Xch,XiC,(R Xxd u96 96),Xch⟩,⟨(R u23 Xci 23),(R (R XiD u87 87) u120 120),(R Xxe u78 78),(R u23 Xci 23)⟩,⟨(R u113 Xcj 113),XiE,(R Xxf u112 112),(R u113 Xcj 113)⟩⟩⟩,⟨⟨⟨XiF,XiG,XiH,(R Xxg u96 96)⟩,⟨(R u76 (R u74 XiI 74) 76),XiJ,Xxh,(R Xxi u30 30)⟩,⟨(R Xck u87 87),XiK,(R Xxj u112 112),(R Xck u87 87)⟩,⟨Xcl,XiL,(R (R Xxk u79 79) u96 96),Xcl⟩⟩,⟨⟨(R (R XiM u12 12) u36 36),XiN,XiO,Xxl⟩,⟨(R Xcm u16 16),XiP,Xxm,(R Xcm u16 16)⟩,⟨Xcn,XiQ,(R (R Xxn u78 78) u112 112),Xcn⟩,⟨(R (R u29 Xco 29) u30 30),XiR,(R Xxo u79 79),(R (R u29 Xco 29) u30 30)⟩⟩,⟨⟨XiS,XiT,XiU,(R (R (zp false [53,63] [46] 0 1 (by decide)) u64 64) u128 128)⟩,⟨Xcp,(R u109 XiV 109),(R Xxp u78 78),Xcp⟩,⟨(R u23 Xcq 23),(R XiW u120 120),(R Xxq u78 78),(R u23 Xcq 23)⟩,⟨(R u29 Xcr 29),(R (R XiX u92 92) u108 108),(R Xxr u112 112),(R u29 Xcr 29)⟩⟩,⟨⟨(R u72 XiY 72),(R XiZ u10 10),Xja,(R (R (R Xxs u30 30) u64 64) u128 128)⟩,⟨Xcs,Xjb,(R Xxt u96 96),Xcs⟩,⟨(R u56 (R u23 Xct 23) 56),(R u56 Xjc 56),(R (R Xxu u78 78) u112 112),(R u56 (R u23 Xct 23) 56)⟩,⟨(R Xcu u36 36),(R (R Xjd u30 30) u64 64),(R Xxv u112 112),(R Xcu u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨Xje,(R u107 (R u100 (zu 34 1 [35,38,42] (by decide)) 100) 107),(R Xjf u128 128),(R Xxw u96 96)⟩,⟨(R u80 (R u72 Xjg 72) 80),Xjh,Xji,(R Xxx u30 30)⟩,⟨Xcv,Xjj,(R Xxy u96 96),Xcv⟩,⟨(R u56 Xcw 56),(R u56 Xjk 56),(R (R Xxz u78 78) u112 112),(R u56 Xcw 56)⟩⟩,⟨⟨(R u74 Xjl 74),Xjm,Xjn,(R XxA u96 96)⟩,⟨Xjo,Xjp,XxB,(R (R XxC u30 30) u92 92)⟩,⟨Xcx,Xjq,(R (R XxD u78 78) u79 79),Xcx⟩,⟨(R u74 Xcy 74),Xjr,(R (R XxE u79 79) u96 96),(R u74 Xcy 74)⟩⟩,⟨⟨Xjs,Xjt,Xju,XxF⟩,⟨(R u113 Xcz 113),Xjv,XxG,(R u113 Xcz 113)⟩,⟨XcA,(R u56 Xjw 56),(R XxH u78 78),XcA⟩,⟨(R (R (R XcB u78 78) u93 93) u96 96),Xjx,(R XxI u79 79),(R (R (R XcB u78 78) u93 93) u96 96)⟩⟩,⟨⟨(R Xjy u8 8),(R u56 Xjz 56),XjA,(R XxJ u30 30)⟩,⟨(R XcC u87 87),(R (R XjB u16 16) u64 64),(R (R XxK u79 79) u96 96),(R XcC u87 87)⟩,⟨(R u23 XcD 23),XjC,(R (R (R XxL u78 78) u96 96) u112 112),(R u23 XcD 23)⟩,⟨(R (R XcE u30 30) u64 64),(R u45 (R u29 XjD 29) 45),(R XxM u96 96),(R (R XcE u30 30) u64 64)⟩⟩⟩,⟨⟨⟨XjE,(R u100 (zu 35 1 [34,33,51] (by decide)) 100),XjF,(R XxN u96 96)⟩,⟨(R u72 (R XjG u68 68) 72),XjH,XjI,(R XxO u30 30)⟩,⟨(R (R XcF u68 68) u92 92),XjJ,(R XxP u112 112),(R (R XcF u68 68) u92 92)⟩,⟨(R XcG u27 27),(R (R u56 XjK 56) u64 64),(R (R XxQ u79 79) u96 96),(R XcG u27 27)⟩⟩,⟨⟨XjL,XjM,XjN,(R XxR u112 112)⟩,⟨(R (R (R XjO u78 78) u79 79) u93 93),XjP,XxS,(R (R (R XxT u30 30) u64 64) u128 128)⟩,⟨XcH,(R u100 (zu 51 1 [49,59,35] (by decide)) 100),(R (R XxU u78 78) u79 79),XcH⟩,⟨XcI,XjQ,(R (R XxV u79 79) u96 96),XcI⟩⟩,⟨⟨XjR,XjS,XjT,(R XxW u92 92)⟩,⟨XcJ,XjU,(R XxX u78 78),XcJ⟩,⟨XcK,XjV,(R XxY u78 78),XcK⟩,⟨(R u29 XcL 29),XjW,(R XxZ u96 96),(R u29 XcL 29)⟩⟩,⟨⟨(R u72 XjX 72),(R u100 (R u72 (zu 39 1 [38,35,7] (by decide)) 72) 100),XjY,(R Xya u30 30)⟩,⟨XcM,XjZ,(R Xyb u96 96),XcM⟩,⟨(R u23 XcN 23),Xka,(R Xyc u78 78),(R u23 XcN 23)⟩,⟨(R (R (R XcO u16 16) u30 30) u64 64),Xkb,(R Xyd u96 96),(R (R (R XcO u16 16) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Xkc,(R (R u100 (R (zl 35 1 [34,33,43,51,3] (by decide)) u68 68) 100) u108 108),(R Xkd u128 128),(R (R Xye u96 96) u112 112)⟩,⟨(R u76 (R u74 Xke 74) 76),(R (R u107 (R Xkf u75 75) 107) u108 108),Xac,(R Xyf u30 30)⟩,⟨(R u29 (R u23 XcP 23) 29),Xkg,(R Xyg u112 112),(R u29 (R u23 XcP 23) 29)⟩,⟨XcQ,Xkh,(R Xyh u79 79),XcQ⟩⟩,⟨⟨(R (R Xki u68 68) u75 75),Xkj,Xkk,(R Xyi u112 112)⟩,⟨(R Xkl u16 16),Xkm,Xyj,(R (R (R Xyk u30 30) u64 64) u128 128)⟩,⟨(R XcR u30 30),Xkn,(R (R Xyl u78 78) u79 79),(R XcR u30 30)⟩,⟨(R (R XcS u12 12) u27 27),Xko,(R Xym u79 79),(R (R XcS u12 12) u27 27)⟩⟩,⟨⟨Xkp,Xkq,Xkr,(R (R (R Xyn u30 30) u64 64) u128 128)⟩,⟨XcT,(R u45 Xks 45),(R (R Xyo u78 78) u112 112),XcT⟩,⟨XcU,Xkt,(R Xyp u78 78),XcU⟩,⟨XcV,(R Xku u64 64),(R (zp true [19,38,47] [] 0 0 (by decide)) u112 112),XcV⟩⟩,⟨⟨(R u23 Xkv 23),(R u109 Xkw 109),Xkx,(R Xyq u30 30)⟩,⟨XcW,Xky,(R Xyr u96 96),XcW⟩,⟨(R u23 XcX 23),(R (R Xkz u87 87) u120 120),(R Xys u78 78),(R u23 XcX 23)⟩,⟨(R u113 XcY 113),XkA,Xyt,(R u113 XcY 113)⟩⟩⟩,⟨⟨⟨XkB,XkC,XkD,(R (R Xyu u96 96) u112 112)⟩,⟨(R u76 (R u74 XkE 74) 76),XkF,Xyv,(R Xyw u30 30)⟩,⟨(R XcZ u93 93),XkG,(R Xyx u112 112),(R XcZ u93 93)⟩,⟨(R (R Xda u10 10) u30 30),XkH,(R (R Xyy u79 79) u112 112),(R (R Xda u10 10) u30 30)⟩⟩,⟨⟨(R (R (R XkI u8 8) u12 12) u36 36),XkJ,XkK,Xyz⟩,⟨Xdb,XkL,XyA,Xdb⟩,⟨Xdc,XkM,(R XyB u78 78),Xdc⟩,⟨(R (R u29 Xdd 29) u30 30),XkN,(R XyC u79 79),(R (R u29 Xdd 29) u30 30)⟩⟩,⟨⟨(R XkO u8 8),XkP,XkQ,(R (R (zp false [54,63] [40] 0 0 (by decide)) u64 64) u128 128)⟩,⟨Xde,(R u109 XkR 109),(R XyD u78 78),Xde⟩,⟨(R u23 Xdf 23),(R XkS u120 120),(R XyE u78 78),(R u23 Xdf 23)⟩,⟨(R u23 Xdg 23),(R (R (R XkT u92 92) u108 108) u128 128),(R XyF u96 96),(R u23 Xdg 23)⟩⟩,⟨⟨(R u80 (R u72 XkU 72) 80),(R XkV u10 10),XkW,(R XyG u30 30)⟩,⟨Xdh,XkX,(R XyH u96 96),Xdh⟩,⟨(R u23 Xdi 23),(R u56 XkY 56),(R XyI u78 78),(R u23 Xdi 23)⟩,⟨(R u100 XyJ 100),XkZ,(R XyK u112 112),(R u100 XyJ 100)⟩⟩⟩⟩⟩
    exact refute (finish_target 5 217 (init4 good) p13211 ok13211)
  · have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
    have good : Claims4 f s38621 := ⟨⟨⟨⟨⟨⟨Xdp,(zb 53 1 (by decide)),Xdp,Xdp⟩,⟨Xan,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u78 78) u100 100),Xan,Xan⟩,⟨Xkj,(zp true [38,41,59] [] 0 0 (by decide)),Xkj,Xkj⟩,⟨(R u56 (R u23 Xlb 23) 56),(R (R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u56 (R u23 Xlb 23) 56),(R u56 (R u23 Xlb 23) 56)⟩⟩,⟨⟨Xjs,(R (zp true [14,35] [32] 0 1 (by decide)) u100 100),Xjs,Xjs⟩,⟨(R u23 XbO 23),XvL,(R u23 XbO 23),(R u23 XbO 23)⟩,⟨Xlc,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),Xlc,Xlc⟩,⟨XeZ,(zp false [17,23,39] [] 0 0 (by decide)),XeZ,XeZ⟩⟩,⟨⟨(R u72 Xld 72),XyH,(R u72 Xld 72),(R u72 Xld 72)⟩,⟨(R (R u91 (R Xbe u75 75) 91) u92 92),(zp true [19,61,62] [] 0 0 (by decide)),(R (R u91 (R Xbe u75 75) 91) u92 92),(R (R u91 (R Xbe u75 75) 91) u92 92)⟩,⟨XeE,(R (R (zp false [3,54,63] [] 0 0 (by decide)) u64 64) u128 128),XeE,XeE⟩,⟨(R XfN u64 64),(zp false [20,24,53] [] 0 0 (by decide)),(R XfN u64 64),(R XfN u64 64)⟩⟩,⟨⟨(R Xle u75 75),XtN,(R Xle u75 75),(R Xle u75 75)⟩,⟨(R u113 XcY 113),(zp true [25,41,61] [] 0 0 (by decide)),(R u113 XcY 113),(R u113 XcY 113)⟩,⟨XgL,(R (R (zp false [6,20,63] [] 0 0 (by decide)) u64 64) u128 128),XgL,XgL⟩,⟨Xfc,(R (R (zp false [24,30,63] [] 0 0 (by decide)) u64 64) u128 128),Xfc,Xfc⟩⟩⟩,⟨⟨⟨Xgi,Xvr,Xgi,Xgi⟩,⟨(R u29 (R u23 Xlf 23) 29),(R Xwm u78 78),(R u29 (R u23 Xlf 23) 29),(R u29 (R u23 Xlf 23) 29)⟩,⟨Xgw,Xvf,Xgw,Xgw⟩,⟨(R u56 XkY 56),(R (R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u56 XkY 56),(R u56 XkY 56)⟩⟩,⟨⟨XgT,(zp true [19,47] [16] 1 0 (by decide)),XgT,XgT⟩,⟨(R u23 Xdi 23),XxI,(R u23 Xdi 23),(R u23 Xdi 23)⟩,⟨Xlg,(R (R (zp false [33,63] [40] 1 0 (by decide)) u64 64) u128 128),Xlg,Xlg⟩,⟨XjW,(R (R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),XjW,XjW⟩⟩,⟨⟨Xlh,(R (zp true [35,47] [16] 0 0 (by decide)) u100 100),Xlh,Xlh⟩,⟨(R (R u29 Xli 29) u30 30),(R (zp true [21,35,37] [] 0 0 (by decide)) u100 100),(R (R u29 Xli 29) u30 30),(R (R u29 Xli 29) u30 30)⟩,⟨(R (R XjB u16 16) u64 64),(zp false [5,17,23] [] 0 0 (by decide)),(R (R XjB u16 16) u64 64),(R (R XjB u16 16) u64 64)⟩,⟨XgI,(R (R (zp false [20,39,63] [] 0 0 (by decide)) u64 64) u128 128),XgI,XgI⟩⟩,⟨⟨(R u113 Xar 113),(R Xuv u78 78),(R u113 Xar 113),(R u113 Xar 113)⟩,⟨Xhg,Xvn,Xhg,Xhg⟩,⟨(R u56 Xea 56),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u30 30),(R u56 Xea 56),(R u56 Xea 56)⟩,⟨Xic,(R (R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),Xic,Xic⟩⟩⟩,⟨⟨⟨Xlj,(zb 62 3 (by decide)),Xlj,Xlj⟩,⟨Xaz,XwS,Xaz,Xaz⟩,⟨(R u56 Xlk 56),(R (zp false [9,29] [40] 1 0 (by decide)) u30 30),(R u56 Xlk 56),(R u56 Xlk 56)⟩,⟨Xll,(R (R (R (R (zp false [15,29,63] [] 0 0 (by decide)) u16 16) u30 30) u64 64) u128 128),Xll,Xll⟩⟩,⟨⟨Xiz,(zp true [21,61] [16] 0 0 (by decide)),Xiz,Xiz⟩,⟨Xcb,(zp true [19,25,59] [] 0 0 (by decide)),Xcb,Xcb⟩,⟨Xjp,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Xjp,Xjp⟩,⟨XhF,(R (R (zp false [17,54,63] [] 0 0 (by decide)) u64 64) u128 128),XhF,XhF⟩⟩,⟨⟨(R u76 Xlm 76),(zp true [37,61] [32] 0 1 (by decide)),(R u76 Xlm 76),(R u76 Xlm 76)⟩,⟨(R u23 Xcg 23),(zp true [21,41,61] [] 0 0 (by decide)),(R u23 Xcg 23),(R u23 Xcg 23)⟩,⟨XgE,(zp false [5,23,24] [] 0 0 (by decide)),XgE,XgE⟩,⟨Xln,(R (R (R XvV u64 64) u92 92) u128 128),Xln,Xln⟩⟩,⟨⟨XbA,(R Xvh u78 78),XbA,XbA⟩,⟨Xlo,Xva,Xlo,Xlo⟩,⟨Xlp,(R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u128 128),Xlp,Xlp⟩,⟨Xlq,(R (zp false [29,53,54] [] 0 0 (by decide)) u30 30),Xlq,Xlq⟩⟩⟩,⟨⟨⟨(R Xki u75 75),(R XxX u78 78),(R Xki u75 75),(R Xki u75 75)⟩,⟨Xbg,(R (zp true [14,31,35] [] 0 0 (by decide)) u100 100),Xbg,Xbg⟩,⟨Xlr,(zp false [18,23] [46] 0 1 (by decide)),Xlr,Xlr⟩,⟨Xjr,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Xjr,Xjr⟩⟩,⟨⟨(R u72 Xdr 72),(zp true [25,59] [16] 1 0 (by decide)),(R u72 Xdr 72),(R u72 Xdr 72)⟩,⟨Xls,(R (zp true [19,35,62] [] 0 0 (by decide)) u100 100),Xls,Xls⟩,⟨(R u109 XgQ 109),(R (zp false [3,20,29] [] 0 0 (by decide)) u30 30),(R u109 XgQ 109),(R u109 XgQ 109)⟩,⟨(R (R Xlt u30 30) u64 64),(R (zp false [18,29,51] [] 0 0 (by decide)) u30 30),(R (R Xlt u30 30) u64 64),(R (R Xlt u30 30) u64 64)⟩⟩,⟨⟨(R Xey u16 16),XuH,(R Xey u16 16),(R Xey u16 16)⟩,⟨(R (R (R Xbk u16 16) u30 30) u64 64),(R (zp true [25,35,41] [] 0 0 (by decide)) u100 100),(R (R (R Xbk u16 16) u30 30) u64 64),(R (R (R Xbk u16 16) u30 30) u64 64)⟩,⟨Xjj,(zp false [5,33,51] [] 0 0 (by decide)),Xjj,Xjj⟩,⟨XfC,(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u128 128),XfC,XfC⟩⟩,⟨⟨Xlu,(R Xxq u78 78),Xlu,Xlu⟩,⟨Xlv,(R (zp true [35,47,62] [] 0 0 (by decide)) u100 100),Xlv,Xlv⟩,⟨Xlw,(R (R (zp false [9,53,63] [] 0 0 (by decide)) u64 64) u128 128),Xlw,Xlw⟩,⟨XdS,(R (R (zp false [33,54,63] [] 0 0 (by decide)) u64 64) u128 128),XdS,XdS⟩⟩⟩⟩,⟨⟨⟨⟨XdO,(zb 55 1 (by decide)),XdO,XdO⟩,⟨Xlx,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Xlx,Xlx⟩,⟨Xly,XvH,Xly,Xly⟩,⟨(R u56 (R u23 Xie 23) 56),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30),(R u56 (R u23 Xie 23) 56),(R u56 (R u23 Xie 23) 56)⟩⟩,⟨⟨XhU,XvA,XhU,XhU⟩,⟨(R u23 Xbj 23),XwX,(R u23 Xbj 23),(R u23 Xbj 23)⟩,⟨XjH,(R (R (R (zp false [27,63] [46] 0 1 (by decide)) u64 64) u92 92) u128 128),XjH,XjH⟩,⟨Xlz,(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u128 128),Xlz,Xlz⟩⟩,⟨⟨(R u72 XjG 72),Xwl,(R u72 XjG 72),(R u72 XjG 72)⟩,⟨XcI,XtW,XcI,XcI⟩,⟨(R u45 Xks 45),(zp false [5,9,53] [] 0 0 (by decide)),(R u45 Xks 45),(R u45 Xks 45)⟩,⟨Xep,(R (zp false [20,29,30] [] 0 0 (by decide)) u30 30),Xep,Xep⟩⟩,⟨⟨(R u72 XlA 72),(zp true [59,62] [32] 0 0 (by decide)),(R u72 XlA 72),(R u72 XlA 72)⟩,⟨XlB,(zp true [25,47,62] [] 0 0 (by decide)),XlB,XlB⟩,⟨XlC,(R (R XuS u30 30) u92 92),XlC,XlC⟩,⟨XgV,(R (R (zp false [24,57,63] [] 0 0 (by decide)) u64 64) u128 128),XgV,XgV⟩⟩⟩,⟨⟨⟨XlD,Xut,XlD,XlD⟩,⟨(R (R Xbv u87 87) u93 93),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R (R Xbv u87 87) u93 93),(R (R Xbv u87 87) u93 93)⟩,⟨Xiu,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Xiu,Xiu⟩,⟨(R u56 Xjk 56),(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),(R u56 Xjk 56),(R u56 Xjk 56)⟩⟩,⟨⟨(R XfG u8 8),(zp true [19,61] [16] 1 0 (by decide)),(R XfG u8 8),(R XfG u8 8)⟩,⟨(R u56 XbH 56),(R (zp true [19,21,35] [] 0 0 (by decide)) u100 100),(R u56 XbH 56),(R u56 XbH 56)⟩,⟨XlE,(R (R (zp false [53,63] [40] 1 0 (by decide)) u64 64) u128 128),XlE,XlE⟩,⟨(R XgA u64 64),(R (zp false [17,29,51] [] 0 0 (by decide)) u30 30),(R XgA u64 64),(R XgA u64 64)⟩⟩,⟨⟨(R u76 XeO 76),(R (zp true [35,59] [32] 0 1 (by decide)) u100 100),(R u76 XeO 76),(R u76 XeO 76)⟩,⟨XlF,(R (zp true [21,35,59] [] 0 0 (by decide)) u100 100),XlF,XlF⟩,⟨(R XlG u128 128),(zp false [5,17,33] [] 0 0 (by decide)),(R XlG u128 128),(R XlG u128 128)⟩,⟨Xac,(zp false [20,53,57] [] 0 0 (by decide)),Xac,Xac⟩⟩,⟨⟨XlH,(R XuM u78 78),XlH,XlH⟩,⟨XlI,XxN,XlI,XlI⟩,⟨XlJ,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),XlJ,XlJ⟩,⟨XgD,(R (R (R XwE u30 30) u64 64) u128 128),XgD,XgD⟩⟩⟩,⟨⟨⟨Xjl,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Xjl,Xjl⟩,⟨XaJ,XuI,XaJ,XaJ⟩,⟨(R u56 Xej 56),(R (R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64) u128 128),(R u56 Xej 56),(R u56 Xej 56)⟩,⟨XgM,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),XgM,XgM⟩⟩,⟨⟨XlK,(zp true [21,62] [16] 1 0 (by decide)),XlK,XlK⟩,⟨XlL,XxZ,XlL,XlL⟩,⟨XhS,(R (zp false [3,17,29] [] 0 0 (by decide)) u30 30),XhS,XhS⟩,⟨(R u45 (R u29 Xgh 29) 45),(R (R (zp false [18,20,63] [] 0 0 (by decide)) u64 64) u128 128),(R u45 (R u29 Xgh 29) 45),(R u45 (R u29 Xgh 29) 45)⟩⟩,⟨⟨(R (R u76 (R Xdj u75 75) 76) u92 92),(zp true [37,62] [32] 0 1 (by decide)),(R (R u76 (R Xdj u75 75) 76) u92 92),(R (R u76 (R Xdj u75 75) 76) u92 92)⟩,⟨(R u29 Xcr 29),XyK,(R u29 Xcr 29),(R u29 Xcr 29)⟩,⟨Xfj,(zp false [5,23,53] [] 0 0 (by decide)),Xfj,Xfj⟩,⟨Xex,(R (zp false [23,29,51] [] 0 0 (by decide)) u30 30),Xex,Xex⟩⟩,⟨⟨(R Xak u27 27),(R Xui u78 78),(R Xak u27 27),(R Xak u27 27)⟩,⟨XlM,(R (zp true [35,37,38] [] 0 0 (by decide)) u100 100),XlM,XlM⟩,⟨XkM,(zp false [9,24,57] [] 0 0 (by decide)),XkM,XkM⟩,⟨XlN,(zp false [30,33,39] [] 0 0 (by decide)),XlN,XlN⟩⟩⟩,⟨⟨⟨(R XiM u12 12),(R XvN u78 78),(R XiM u12 12),(R XiM u12 12)⟩,⟨XlO,Xuf,XlO,XlO⟩,⟨XkV,(R (R (zp false [20,63] [40] 1 0 (by decide)) u64 64) u128 128),XkV,XkV⟩,⟨XhT,(zp false [17,18,54] [] 0 0 (by decide)),XhT,XhT⟩⟩,⟨⟨(R u72 XlP 72),(zp true [25,62] [32] 0 1 (by decide)),(R u72 XlP 72),(R u72 XlP 72)⟩,⟨XlQ,(zp true [19,37,61] [] 0 0 (by decide)),XlQ,XlQ⟩,⟨XdG,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),XdG,XdG⟩,⟨XlR,(R (R (zp false [18,39,63] [] 0 0 (by decide)) u64 64) u128 128),XlR,XlR⟩⟩,⟨⟨(R (R XlS u16 16) u30 30),(zp true [41,62] [32] 0 1 (by decide)),(R (R XlS u16 16) u30 30),(R (R XlS u16 16) u30 30)⟩,⟨XlT,(zp true [25,37,41] [] 0 0 (by decide)),XlT,XlT⟩,⟨XlU,(zp false [5,51,53] [] 0 0 (by decide)),XlU,XlU⟩,⟨XfZ,(zp false [23,53,54] [] 0 0 (by decide)),XfZ,XfZ⟩⟩,⟨⟨Xch,(R Xvl u78 78),Xch,Xch⟩,⟨Xew,(zp true [37,38,41] [] 0 0 (by decide)),Xew,Xew⟩,⟨XeF,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),XeF,XeF⟩,⟨XjI,(R (R (zp false [39,51,63] [] 0 0 (by decide)) u64 64) u128 128),XjI,XjI⟩⟩⟩⟩,⟨⟨⟨⟨XfM,XtL,XfM,XfM⟩,⟨(R XcF u92 92),(R XuU u78 78),(R XcF u92 92),(R XcF u92 92)⟩,⟨XfB,Xyi,XfB,XfB⟩,⟨(R XgF u120 120),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R XgF u120 120),(R XgF u120 120)⟩⟩,⟨⟨Xit,(zp true [19,21] [16] 0 0 (by decide)),Xit,Xit⟩,⟨(R u23 Xbt 23),XuN,(R u23 Xbt 23),(R u23 Xbt 23)⟩,⟨XlV,(R (zp false [29,54] [46] 0 1 (by decide)) u30 30),XlV,XlV⟩,⟨XdI,(zp false [17,24,57] [] 0 0 (by decide)),XdI,XdI⟩⟩,⟨⟨XlW,XtZ,XlW,XlW⟩,⟨(R (R XlX u12 12) u27 27),(R (zp true [21,31,35] [] 0 0 (by decide)) u100 100),(R (R XlX u12 12) u27 27),(R (R XlX u12 12) u27 27)⟩,⟨(R u109 XiV 109),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u109 XiV 109),(R u109 XiV 109)⟩,⟨(R XlY u128 128),(R (zp false [20,29,53] [] 0 0 (by decide)) u30 30),(R XlY u128 128),(R XlY u128 128)⟩⟩,⟨⟨(R u76 (R u72 Xdn 72) 76),(R Xwq u78 78),(R u76 (R u72 Xdn 72) 76),(R u76 (R u72 Xdn 72) 76)⟩,⟨XlZ,(R (zp true [31,35,37] [] 0 0 (by decide)) u100 100),XlZ,XlZ⟩,⟨Xhs,(R (zp false [6,29,53] [] 0 0 (by decide)) u30 30),Xhs,Xhs⟩,⟨Xma,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u30 30) u92 92),Xma,Xma⟩⟩⟩,⟨⟨⟨XiF,(zb 61 2 (by decide)),XiF,XiF⟩,⟨XaT,XxQ,XaT,XaT⟩,⟨XiT,(zp false [5,17] [40] 1 0 (by decide)),XiT,XiT⟩,⟨(R (R u56 XjK 56) u64 64),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),(R (R u56 XjK 56) u64 64),(R (R u56 XjK 56) u64 64)⟩⟩,⟨⟨(R u72 Xei 72),(zp true [21,31] [32] 0 0 (by decide)),(R u72 Xei 72),(R u72 Xei 72)⟩,⟨(R u72 Xmb 72),Xvy,(R u72 Xmb 72),(R u72 Xmb 72)⟩,⟨Xmc,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Xmc,Xmc⟩,⟨Xmd,(R (R (R Xwk u30 30) u64 64) u128 128),Xmd,Xmd⟩⟩,⟨⟨(R u76 XkE 76),(zp true [37,38] [32] 0 1 (by decide)),(R u76 XkE 76),(R u76 XkE 76)⟩,⟨(R (R XcB u78 78) u93 93),(zp true [21,37,59] [] 0 0 (by decide)),(R (R XcB u78 78) u93 93),(R (R XcB u78 78) u93 93)⟩,⟨(R u49 Xme 49),(R (zp false [5,18,29] [] 0 0 (by decide)) u30 30),(R u49 Xme 49),(R u49 Xme 49)⟩,⟨Xfv,(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),Xfv,Xfv⟩⟩,⟨⟨Xbp,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Xbp,Xbp⟩,⟨(R Xmf u100 100),XwP,(R Xmf u100 100),(R Xmf u100 100)⟩,⟨(R (R Xmg u100 100) u120 120),(zp false [9,20,23] [] 0 0 (by decide)),(R (R Xmg u100 100) u120 120),(R (R Xmg u100 100) u120 120)⟩,⟨Xmh,(R (R (R XxT u30 30) u64 64) u128 128),Xmh,Xmh⟩⟩⟩,⟨⟨⟨XjL,(R (zp true [13,31] [16] 0 0 (by decide)) u78 78),XjL,XjL⟩,⟨Xmi,Xxk,Xmi,Xmi⟩,⟨(R u72 Xmj 72),(R Xug u92 92),(R u72 Xmj 72),(R u72 Xmj 72)⟩,⟨XiL,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),XiL,XiL⟩⟩,⟨⟨(R u72 Xmk 72),(zp true [25,31] [32] 0 0 (by decide)),(R u72 Xmk 72),(R u72 Xmk 72)⟩,⟨Xcl,(zp true [19,31,59] [] 0 0 (by decide)),Xcl,Xcl⟩,⟨Xgt,(zp false [3,17,54] [] 0 0 (by decide)),Xgt,Xgt⟩,⟨XgG,(zp false [18,23,51] [] 0 0 (by decide)),XgG,XgG⟩⟩,⟨⟨(R u45 (R u29 XfV 29) 45),Xuq,(R u45 (R u29 XfV 29) 45),(R u45 (R u29 XfV 29) 45)⟩,⟨Xml,(R (zp true [25,31,35] [] 0 0 (by decide)) u100 100),Xml,Xml⟩,⟨Xmm,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Xmm,Xmm⟩,⟨Xkk,(R (R (R XtM u30 30) u64 64) u128 128),Xkk,Xkk⟩⟩,⟨⟨(R XcC u87 87),(R Xuz u78 78),(R XcC u87 87),(R XcC u87 87)⟩,⟨Xho,(R (zp true [35,38,41] [] 0 0 (by decide)) u100 100),Xho,Xho⟩,⟨Xmn,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Xmn,Xmn⟩,⟨Xja,(R (R (zp false [30,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xja,Xja⟩⟩⟩,⟨⟨⟨(R u72 Xmo 72),(R Xwc u78 78),(R u72 Xmo 72),(R u72 Xmo 72)⟩,⟨Xmp,(R (zp true [14,35,37] [] 0 0 (by decide)) u100 100),Xmp,Xmp⟩,⟨Xmq,(R (zp false [23,29] [46] 0 1 (by decide)) u30 30),Xmq,Xmq⟩,⟨Xmr,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Xmr,Xmr⟩⟩,⟨⟨(R u72 Xms 72),(R (zp true [31,35] [32] 0 1 (by decide)) u100 100),(R u72 Xms 72),(R u72 Xms 72)⟩,⟨(R Xmt u92 92),Xwe,(R Xmt u92 92),(R Xmt u92 92)⟩,⟨Xjv,(R (zp false [3,29,39] [] 0 0 (by decide)) u30 30),Xjv,Xjv⟩,⟨(R Xmu u128 128),(R XxO u30 30),(R Xmu u128 128),(R Xmu u128 128)⟩⟩,⟨⟨(R Xbx u16 16),XvW,(R Xbx u16 16),(R Xbx u16 16)⟩,⟨(R (R Xmv u92 92) u128 128),(zp true [25,37,62] [] 0 0 (by decide)),(R (R Xmv u92 92) u128 128),(R (R Xmv u92 92) u128 128)⟩,⟨Xet,(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u128 128),Xet,Xet⟩,⟨XeD,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u64 64) u128 128),XeD,XeD⟩⟩,⟨⟨Xcs,(R XvB u78 78),Xcs,Xcs⟩,⟨Xmw,(zp true [37,41,62] [] 0 0 (by decide)),Xmw,Xmw⟩,⟨Xfe,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Xfe,Xfe⟩,⟨Xac,(R (R (zp false [39,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xac,Xac⟩⟩⟩⟩,⟨⟨⟨⟨XjE,Xvb,XjE,XjE⟩,⟨(R Xmx u92 92),(R Xxu u78 78),(R Xmx u92 92),(R Xmx u92 92)⟩,⟨Xed,Xxl,Xed,Xed⟩,⟨(R (R Xmy u87 87) u120 120),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u30 30),(R (R Xmy u87 87) u120 120),(R (R Xmy u87 87) u120 120)⟩⟩,⟨⟨Xmz,Xyb,Xmz,Xmz⟩,⟨XaP,XtS,XaP,XaP⟩,⟨Xii,(R (R (R Xyn u30 30) u64 64) u128 128),Xii,Xii⟩,⟨(R u107 (R u91 Xeh 91) 107),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R u107 (R u91 Xeh 91) 107),(R u107 (R u91 Xeh 91) 107)⟩⟩,⟨⟨(R XmA u75 75),XwA,(R XmA u75 75),(R XmA u75 75)⟩,⟨(R (R u29 XaK 29) u30 30),XwO,(R (R u29 XaK 29) u30 30),(R (R u29 XaK 29) u30 30)⟩,⟨(R XmB u64 64),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R XmB u64 64),(R XmB u64 64)⟩,⟨XmC,(zp false [20,30,51] [] 0 0 (by decide)),XmC,XmC⟩⟩,⟨⟨(R u49 XaV 49),(R (R (zp true [13,14,35] [] 0 0 (by decide)) u78 78) u100 100),(R u49 XaV 49),(R u49 XaV 49)⟩,⟨(R XmD u100 100),(R (zp true [31,35,59] [] 0 0 (by decide)) u100 100),(R XmD u100 100),(R XmD u100 100)⟩,⟨(R u56 XmE 56),(R (R (zp false [6,39,63] [] 0 0 (by decide)) u64 64) u128 128),(R u56 XmE 56),(R u56 XmE 56)⟩,⟨XjA,(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),XjA,XjA⟩⟩⟩,⟨⟨⟨Xdw,Xxm,Xdw,Xdw⟩,⟨Xap,(zp true [14,19,59] [] 0 0 (by decide)),Xap,Xap⟩,⟨XmF,(R (zp false [5,29] [46] 0 1 (by decide)) u30 30),XmF,XmF⟩,⟨(R (R u56 Xeu 56) u64 64),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u30 30),(R (R u56 Xeu 56) u64 64),(R (R u56 Xeu 56) u64 64)⟩⟩,⟨⟨(R u72 XjX 72),(zp true [21,41] [32] 0 1 (by decide)),(R u72 XjX 72),(R u72 XjX 72)⟩,⟨(R XcG u27 27),(zp true [19,25,31] [] 0 0 (by decide)),(R XcG u27 27),(R XcG u27 27)⟩,⟨XdA,(R (R (zp false [3,6,63] [] 0 0 (by decide)) u64 64) u128 128),XdA,XdA⟩,⟨(R XiX u92 92),(zp false [17,51,57] [] 0 0 (by decide)),(R XiX u92 92),(R XiX u92 92)⟩⟩,⟨⟨Xhq,(zp true [37,47] [32] 0 0 (by decide)),Xhq,Xhq⟩,⟨(R u29 (R u23 XbW 23) 29),(zp true [21,38,59] [] 0 0 (by decide)),(R u29 (R u23 XbW 23) 29),(R u29 (R u23 XbW 23) 29)⟩,⟨XmG,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),XmG,XmG⟩,⟨XdX,(R (R XuG u30 30) u92 92),XdX,XdX⟩⟩,⟨⟨XmH,(R XyB u78 78),XmH,XmH⟩,⟨XmI,XvU,XmI,XmI⟩,⟨XmJ,(zp false [9,23,24] [] 0 0 (by decide)),XmJ,XmJ⟩,⟨Xkx,(R (R (R Xuu u30 30) u64 64) u128 128),Xkx,Xkx⟩⟩⟩,⟨⟨⟨XmK,(R (R (zp true [13,35] [16] 1 0 (by decide)) u78 78) u100 100),XmK,XmK⟩,⟨XbL,Xyy,XbL,XbL⟩,⟨(R u109 XiA 109),Xvv,(R u109 XiA 109),(R u109 XiA 109)⟩,⟨XmL,(R (R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),XmL,XmL⟩⟩,⟨⟨XmM,(zp true [25,47] [16] 0 0 (by decide)),XmM,XmM⟩,⟨(R XmN u30 30),(R (zp true [19,35,38] [] 0 0 (by decide)) u100 100),(R XmN u30 30),(R XmN u30 30)⟩,⟨XmO,(zp false [3,18,51] [] 0 0 (by decide)),XmO,XmO⟩,⟨(R XmP u64 64),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),(R XmP u64 64),(R XmP u64 64)⟩⟩,⟨⟨(R (R XjO u78 78) u93 93),XwR,(R (R XjO u78 78) u93 93),(R (R XjO u78 78) u93 93)⟩,⟨Xba,XuW,Xba,Xba⟩,⟨XmQ,(R (zp false [5,29,39] [] 0 0 (by decide)) u30 30),XmQ,XmQ⟩,⟨XiO,(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u128 128),XiO,XiO⟩⟩,⟨⟨Xbi,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Xbi,Xbi⟩,⟨XmR,(R (zp true [35,41,61] [] 0 0 (by decide)) u100 100),XmR,XmR⟩,⟨(R u56 XmS 56),(R (R (R (zp false [9,29,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),(R u56 XmS 56),(R u56 XmS 56)⟩,⟨XmT,(zp false [33,39,53] [] 0 0 (by decide)),XmT,XmT⟩⟩⟩,⟨⟨⟨(R u76 XmU 76),(R Xvk u78 78),(R u76 XmU 76),(R u76 XmU 76)⟩,⟨(R u23 Xcq 23),(R (zp true [14,35,59] [] 0 0 (by decide)) u100 100),(R u23 Xcq 23),(R u23 Xcq 23)⟩,⟨Xhj,Xux,Xhj,Xhj⟩,⟨XmV,(R (R (zp false [17,20,63] [] 0 0 (by decide)) u64 64) u128 128),XmV,XmV⟩⟩,⟨⟨(R u72 XmW 72),(zp true [31,38] [16] 1 0 (by decide)),(R u72 XmW 72),(R u72 XmW 72)⟩,⟨(R u91 Xaq 91),(zp true [19,47,61] [] 0 0 (by decide)),(R u91 Xaq 91),(R u91 Xaq 91)⟩,⟨XmX,(zp false [3,30,51] [] 0 0 (by decide)),XmX,XmX⟩,⟨(R XmY u128 128),(zp false [20,23,53] [] 0 0 (by decide)),(R XmY u128 128),(R XmY u128 128)⟩⟩,⟨⟨XmZ,Xxj,XmZ,XmZ⟩,⟨Xna,(zp true [25,38,61] [] 0 0 (by decide)),Xna,Xna⟩,⟨XeR,(R (R (zp false [6,17,63] [] 0 0 (by decide)) u64 64) u128 128),XeR,XeR⟩,⟨Xnb,(R (zp false [24,29,30] [] 0 0 (by decide)) u30 30),Xnb,Xnb⟩⟩,⟨⟨XaR,(R (R (zp true [13,35,41] [] 0 0 (by decide)) u78 78) u100 100),XaR,XaR⟩,⟨Xnc,(zp true [37,59,61] [] 0 0 (by decide)),Xnc,Xnc⟩,⟨(R XdM u120 120),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),(R XdM u120 120),(R XdM u120 120)⟩,⟨Xnd,(R (R (zp false [51,57,63] [] 0 0 (by decide)) u64 64) u128 128),Xnd,Xnd⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xne,(zb 53 5 (by decide)),Xne,Xne⟩,⟨Xnf,(R Xyc u78 78),Xnf,Xnf⟩,⟨XeU,(zp true [38,41,61] [] 0 0 (by decide)),XeU,XeU⟩,⟨(R u56 (R u23 Xng 23) 56),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R u56 (R u23 Xng 23) 56),(R u56 (R u23 Xng 23) 56)⟩⟩,⟨⟨Xnh,(zp true [14,38] [32] 0 1 (by decide)),Xnh,Xnh⟩,⟨(R u23 XcD 23),(zp true [14,37,59] [] 0 0 (by decide)),(R u23 XcD 23),(R u23 XcD 23)⟩,⟨XfP,(R XvM u92 92),XfP,XfP⟩,⟨Xni,(zp false [17,23,51] [] 0 0 (by decide)),Xni,Xni⟩⟩,⟨⟨(R u72 XhJ 72),XtI,(R u72 XhJ 72),(R u72 XhJ 72)⟩,⟨(R (R u91 (R XbT u75 75) 91) u92 92),XyF,(R (R u91 (R XbT u75 75) 91) u92 92),(R (R u91 (R XbT u75 75) 91) u92 92)⟩,⟨Xgy,(R (zp false [5,6,29] [] 0 0 (by decide)) u30 30),Xgy,Xgy⟩,⟨(R XhI u64 64),(R (R (zp false [20,24,63] [] 0 0 (by decide)) u64 64) u128 128),(R XhI u64 64),(R XhI u64 64)⟩⟩,⟨⟨(R u76 (R u72 Xdl 72) 76),(zp true [59,61] [32] 0 1 (by decide)),(R u76 (R u72 Xdl 72) 76),(R u76 (R u72 Xdl 72) 76)⟩,⟨(R u113 XaQ 113),(zp true [25,41,62] [] 0 0 (by decide)),(R u113 XaQ 113),(R u113 XaQ 113)⟩,⟨XiK,(R Xxc u30 30),XiK,XiK⟩,⟨Xnj,(zp false [24,51,57] [] 0 0 (by decide)),Xnj,Xnj⟩⟩⟩,⟨⟨⟨(R u65 Xig 65),(zb 59 3 (by decide)),(R u65 Xig 65),(R u65 Xig 65)⟩,⟨(R u29 (R u23 XcP 23) 29),(R Xxz u78 78),(R u29 (R u23 XcP 23) 29),(R u29 (R u23 XcP 23) 29)⟩,⟨Xnk,(zp true [59,61,62] [] 0 0 (by decide)),Xnk,Xnk⟩,⟨(R u56 Xdv 56),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30),(R u56 Xdv 56),(R u56 Xdv 56)⟩⟩,⟨⟨XiS,(zp true [19,47] [32] 0 0 (by decide)),XiS,XiS⟩,⟨(R u56 (R u23 Xae 23) 56),(zp true [14,61,62] [] 0 0 (by decide)),(R u56 (R u23 Xae 23) 56),(R u56 (R u23 Xae 23) 56)⟩,⟨XgK,(R (R (zp false [39,63] [40] 0 0 (by decide)) u64 64) u128 128),XgK,XgK⟩,⟨Xnl,(R (zp false [17,29,30] [] 0 0 (by decide)) u30 30),Xnl,Xnl⟩⟩,⟨⟨Xnm,(R (zp true [35,47] [32] 0 0 (by decide)) u100 100),Xnm,Xnm⟩,⟨(R u29 Xnn 29),(R (zp true [21,35,38] [] 0 0 (by decide)) u100 100),(R u29 Xnn 29),(R u29 Xnn 29)⟩,⟨(R Xno u128 128),(zp false [5,17,24] [] 0 0 (by decide)),(R Xno u128 128),(R Xno u128 128)⟩,⟨Xab,(zp false [20,51,54] [] 0 0 (by decide)),Xab,Xab⟩⟩,⟨⟨(R u113 Xbf 113),(R XvK u78 78),(R u113 Xbf 113),(R u113 Xbf 113)⟩,⟨Xnp,Xwy,Xnp,Xnp⟩,⟨(R u56 Xnq 56),(R (R (R (zp false [9,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u56 Xnq 56),(R u56 Xnq 56)⟩,⟨XjY,(R (R (R (zp false [27,57,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),XjY,XjY⟩⟩⟩,⟨⟨⟨Xnr,Xws,Xnr,Xnr⟩,⟨Xbn,(R (zp true [14,21,35] [] 0 0 (by decide)) u100 100),Xbn,Xbn⟩,⟨(R u56 Xjz 56),(R (R (zp false [9,63] [40] 1 0 (by decide)) u64 64) u128 128),(R u56 Xjz 56),(R u56 Xjz 56)⟩,⟨Xkh,(R (R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xkh,Xkh⟩⟩,⟨⟨(R u23 Xkv 23),(zp true [21,61] [16] 1 0 (by decide)),(R u23 Xkv 23),(R u23 Xkv 23)⟩,⟨XcQ,(zp true [19,25,61] [] 0 0 (by decide)),XcQ,XcQ⟩,⟨(R u45 XdZ 45),(zp false [3,17,18] [] 0 0 (by decide)),(R u45 XdZ 45),(R u45 XdZ 45)⟩,⟨Xns,(R (R (zp false [17,57,63] [] 0 0 (by decide)) u64 64) u128 128),Xns,Xns⟩⟩,⟨⟨(R (R u76 (R Xnt u75 75) 76) u92 92),(zp true [37,62] [16] 0 0 (by decide)),(R (R u76 (R Xnt u75 75) 76) u92 92),(R (R u76 (R Xnt u75 75) 76) u92 92)⟩,⟨XcV,XuV,XcV,XcV⟩,⟨Xnu,(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),Xnu,Xnu⟩,⟨Xnv,(R (zp false [23,29,30] [] 0 0 (by decide)) u30 30),Xnv,Xnv⟩⟩,⟨⟨Xcp,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u78 78) u100 100),Xcp,Xcp⟩,⟨Xnw,Xwn,Xnw,Xnw⟩,⟨Xnx,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Xnx,Xnx⟩,⟨Xny,(R (R (R XwV u30 30) u64 64) u128 128),Xny,Xny⟩⟩⟩,⟨⟨⟨Xnz,(R (zp true [13,41] [16] 0 0 (by decide)) u78 78),Xnz,Xnz⟩,⟨XbV,Xve,XbV,XbV⟩,⟨XnA,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),XnA,XnA⟩,⟨XnB,(R (zp false [17,18,29] [] 0 0 (by decide)) u30 30),XnB,XnB⟩⟩,⟨⟨(R u72 Xfo 72),(zp true [25,59] [32] 0 1 (by decide)),(R u72 Xfo 72),(R u72 Xfo 72)⟩,⟨XnC,(zp true [19,37,41] [] 0 0 (by decide)),XnC,XnC⟩,⟨XnD,(R (zp false [3,23,29] [] 0 0 (by decide)) u30 30),XnD,XnD⟩,⟨XnE,(R Xvo u30 30),XnE,XnE⟩⟩,⟨⟨(R (R Xgs u16 16) u30 30),(zp true [41,59] [32] 0 1 (by decide)),(R (R Xgs u16 16) u30 30),(R (R Xgs u16 16) u30 30)⟩,⟨(R (R XbZ u16 16) u64 64),(R (zp true [25,35,47] [] 0 0 (by decide)) u100 100),(R (R XbZ u16 16) u64 64),(R (R XbZ u16 16) u64 64)⟩,⟨XdT,(zp false [5,33,53] [] 0 0 (by decide)),XdT,XdT⟩,⟨Xhw,(zp false [23,51,53] [] 0 0 (by decide)),Xhw,Xhw⟩⟩,⟨⟨XaE,(R XyE u78 78),XaE,XaE⟩,⟨XnF,(R (zp true [35,59,61] [] 0 0 (by decide)) u100 100),XnF,XnF⟩,⟨Xgb,(R (R (zp false [9,57,63] [] 0 0 (by decide)) u64 64) u128 128),Xgb,Xgb⟩,⟨XnG,(R (R (zp false [33,57,63] [] 0 0 (by decide)) u64 64) u128 128),XnG,XnG⟩⟩⟩⟩,⟨⟨⟨⟨XnH,(zb 55 2 (by decide)),XnH,XnH⟩,⟨XbQ,(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),XbQ,XbQ⟩,⟨XiN,XwT,XiN,XiN⟩,⟨(R u23 XnI 23),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),(R u23 XnI 23),(R u23 XnI 23)⟩⟩,⟨⟨XjR,(zp true [14,47] [32] 0 0 (by decide)),XjR,XjR⟩,⟨(R u23 XbY 23),(zp true [14,38,47] [] 0 0 (by decide)),(R u23 XbY 23),(R u23 XbY 23)⟩,⟨Xer,(R (zp false [29,30] [40] 1 0 (by decide)) u30 30),Xer,Xer⟩,⟨XgS,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),XgS,XgS⟩⟩,⟨⟨(R u72 XnJ 72),(zp true [31,59] [32] 0 0 (by decide)),(R u72 XnJ 72),(R u72 XnJ 72)⟩,⟨XaA,Xvm,XaA,XaA⟩,⟨(R u45 Xfd 45),(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u128 128),(R u45 Xfd 45),(R u45 Xfd 45)⟩,⟨Xgj,(R (zp false [20,29,33] [] 0 0 (by decide)) u30 30),Xgj,Xgj⟩⟩,⟨⟨(R u72 XnK 72),Xvd,(R u72 XnK 72),(R u72 XnK 72)⟩,⟨XnL,(zp true [25,59,61] [] 0 0 (by decide)),XnL,XnL⟩,⟨XnM,(R (zp false [6,29,30] [] 0 0 (by decide)) u30 30),XnM,XnM⟩,⟨XiU,(R (R XxC u30 30) u92 92),XiU,XiU⟩⟩⟩,⟨⟨⟨XeM,XvI,XeM,XeM⟩,⟨(R Xck u87 87),(R XwB u78 78),(R Xck u87 87),(R Xck u87 87)⟩,⟨Xkq,(R (zp false [3,29] [40] 1 0 (by decide)) u30 30),Xkq,Xkq⟩,⟨(R u56 XdU 56),(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),(R u56 XdU 56),(R u56 XdU 56)⟩⟩,⟨⟨(R XnN u8 8),(zp true [19,61] [32] 0 1 (by decide)),(R XnN u8 8),(R XnN u8 8)⟩,⟨(R u56 Xcw 56),(zp true [19,21,37] [] 0 0 (by decide)),(R u56 Xcw 56),(R u56 Xcw 56)⟩,⟨XnO,(R (R XtT u64 64) u128 128),XnO,XnO⟩,⟨(R Xiy u64 64),(R (zp false [17,29,53] [] 0 0 (by decide)) u30 30),(R Xiy u64 64),(R Xiy u64 64)⟩⟩,⟨⟨XnP,(R (zp true [35,61] [16] 1 0 (by decide)) u100 100),XnP,XnP⟩,⟨Xaj,(R (zp true [21,35,61] [] 0 0 (by decide)) u100 100),Xaj,Xaj⟩,⟨(R XnQ u128 128),(zp false [5,17,51] [] 0 0 (by decide)),(R XnQ u128 128),(R XnQ u128 128)⟩,⟨XiH,(R (R (zp false [20,53,63] [] 0 0 (by decide)) u64 64) u128 128),XiH,XiH⟩⟩,⟨⟨XcJ,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),XcJ,XcJ⟩,⟨XnR,Xuo,XnR,XnR⟩,⟨XnS,(R (zp false [9,17,29] [] 0 0 (by decide)) u30 30),XnS,XnS⟩,⟨XiB,(R (zp false [29,33,39] [] 0 0 (by decide)) u30 30),XiB,XiB⟩⟩⟩,⟨⟨⟨XdV,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),XdV,XdV⟩,⟨Xby,(zp true [14,21,59] [] 0 0 (by decide)),Xby,Xby⟩,⟨(R u56 XnT 56),(zp false [17,18] [46] 0 1 (by decide)),(R u56 XnT 56),(R u56 XnT 56)⟩,⟨XnU,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),XnU,XnU⟩⟩,⟨⟨(R u23 Xfg 23),(zp true [21,62] [32] 0 1 (by decide)),(R u23 Xfg 23),(R u23 Xfg 23)⟩,⟨Xbw,XuA,Xbw,Xbw⟩,⟨XjP,(zp false [3,17,30] [] 0 0 (by decide)),XjP,XjP⟩,⟨(R u45 (R u29 Xif 29) 45),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),(R u45 (R u29 Xif 29) 45),(R u45 (R u29 Xif 29) 45)⟩⟩,⟨⟨(R (R u76 (R Xdk u75 75) 76) u92 92),(zp true [38,41] [32] 0 1 (by decide)),(R (R u76 (R Xdk u75 75) 76) u92 92),(R (R u76 (R Xdk u75 75) 76) u92 92)⟩,⟨(R u23 Xdg 23),(zp true [21,59,61] [] 0 0 (by decide)),(R u23 Xdg 23),(R u23 Xdg 23)⟩,⟨XnV,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u128 128),XnV,XnV⟩,⟨Xgr,(R (zp false [23,29,53] [] 0 0 (by decide)) u30 30),Xgr,Xgr⟩⟩,⟨⟨(R u91 XaY 91),(R Xvx u78 78),(R u91 XaY 91),(R u91 XaY 91)⟩,⟨XnW,(R (zp true [35,37,41] [] 0 0 (by decide)) u100 100),XnW,XnW⟩,⟨XdH,(R (R (zp false [9,24,63] [] 0 0 (by decide)) u64 64) u128 128),XdH,XdH⟩,⟨XnX,(zp false [30,33,53] [] 0 0 (by decide)),XnX,XnX⟩⟩⟩,⟨⟨⟨(R (R XkI u8 8) u12 12),(R XwZ u78 78),(R (R XkI u8 8) u12 12),(R (R XkI u8 8) u12 12)⟩,⟨XaC,Xvu,XaC,XaC⟩,⟨XnY,(R (R XwH u64 64) u128 128),XnY,XnY⟩,⟨XjQ,(R (R (zp false [17,18,63] [] 0 0 (by decide)) u64 64) u128 128),XjQ,XjQ⟩⟩,⟨⟨(R u72 Xhi 72),(R (zp true [31,35] [16] 0 0 (by decide)) u100 100),(R u72 Xhi 72),(R u72 Xhi 72)⟩,⟨Xcy,(zp true [19,37,62] [] 0 0 (by decide)),Xcy,Xcy⟩,⟨XfD,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),XfD,XfD⟩,⟨XkZ,(R (R (zp false [18,53,63] [] 0 0 (by decide)) u64 64) u128 128),XkZ,XkZ⟩⟩,⟨⟨XnZ,(zp true [47,59] [16] 0 0 (by decide)),XnZ,XnZ⟩,⟨Xoa,(zp true [25,37,47] [] 0 0 (by decide)),Xoa,Xoa⟩,⟨XhM,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u128 128),XhM,XhM⟩,⟨XhW,(zp false [23,53,57] [] 0 0 (by decide)),XhW,XhW⟩⟩,⟨⟨XcW,(R Xww u78 78),XcW,XcW⟩,⟨Xob,XwC,Xob,Xob⟩,⟨Xgz,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Xgz,Xgz⟩,⟨Xes,(zp false [39,53,54] [] 0 0 (by decide)),Xes,Xes⟩⟩⟩⟩,⟨⟨⟨⟨XhG,(zb 57 3 (by decide)),XhG,XhG⟩,⟨(R Xoc u92 92),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R Xoc u92 92),(R Xoc u92 92)⟩,⟨Xhv,XuJ,Xhv,Xhv⟩,⟨(R (R XiD u87 87) u120 120),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R (R XiD u87 87) u120 120),(R (R XiD u87 87) u120 120)⟩⟩,⟨⟨Xkp,(zp true [19,21] [16] 1 0 (by decide)),Xkp,Xkp⟩,⟨(R u23 Xci 23),Xwb,(R u23 Xci 23),(R u23 Xci 23)⟩,⟨Xod,(R (zp false [29,57] [40] 1 0 (by decide)) u30 30),Xod,Xod⟩,⟨XfF,(R (R (zp false [17,24,63] [] 0 0 (by decide)) u64 64) u128 128),XfF,XfF⟩⟩,⟨⟨Xeq,(zp true [31,61] [32] 0 0 (by decide)),Xeq,Xeq⟩,⟨(R (R Xoe u12 12) u27 27),XxM,(R (R Xoe u12 12) u27 27),(R (R Xoe u12 12) u27 27)⟩,⟨(R u109 XkR 109),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),(R u109 XkR 109),(R u109 XkR 109)⟩,⟨(R Xof u128 128),(R XvE u30 30),(R Xof u128 128),(R Xof u128 128)⟩⟩,⟨⟨(R u76 Xog 76),(R XxD u78 78),(R u76 Xog 76),(R u76 Xog 76)⟩,⟨Xoh,(R (zp true [31,35,38] [] 0 0 (by decide)) u100 100),Xoh,Xoh⟩,⟨Xoi,(R Xwf u30 30),Xoi,Xoi⟩,⟨Xaa,(R (R Xud u30 30) u92 92),Xaa,Xaa⟩⟩⟩,⟨⟨⟨XkB,(zb 61 3 (by decide)),XkB,XkB⟩,⟨XbI,(R (zp true [14,19,35] [] 0 0 (by decide)) u100 100),XbI,XbI⟩,⟨XkP,(zp false [5,17] [46] 0 1 (by decide)),XkP,XkP⟩,⟨(R (R u56 Xoj 56) u64 64),(R (R (R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64) u92 92) u128 128),(R (R u56 Xoj 56) u64 64),(R (R u56 Xoj 56) u64 64)⟩⟩,⟨⟨(R u72 Xgd 72),Xxd,(R u72 Xgd 72),(R u72 Xgd 72)⟩,⟨(R u72 Xok 72),XwK,(R u72 Xok 72),(R u72 Xok 72)⟩,⟨(R u107 (R u76 Xol 76) 107),(R (zp false [3,5,29] [] 0 0 (by decide)) u30 30),(R u107 (R u76 Xol 76) 107),(R u107 (R u76 Xol 76) 107)⟩,⟨(R Xom u128 128),(zp false [17,30,51] [] 0 0 (by decide)),(R Xom u128 128),(R Xom u128 128)⟩⟩,⟨⟨Xon,(zp true [37,41] [16] 1 0 (by decide)),Xon,Xon⟩,⟨(R (R Xoo u78 78) u93 93),(zp true [21,37,61] [] 0 0 (by decide)),(R (R Xoo u78 78) u93 93),(R (R Xoo u78 78) u93 93)⟩,⟨Xgf,(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u128 128),Xgf,Xgf⟩,⟨Xhp,(R Xyf u30 30),Xhp,Xhp⟩⟩,⟨⟨Xce,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Xce,Xce⟩,⟨Xop,(zp true [31,38,62] [] 0 0 (by decide)),Xop,Xop⟩,⟨(R Xoq u100 100),(R (zp false [9,20,29] [] 0 0 (by decide)) u30 30),(R Xoq u100 100),(R Xoq u100 100)⟩,⟨Xor,(R (zp false [29,39,51] [] 0 0 (by decide)) u30 30),Xor,Xor⟩⟩⟩,⟨⟨⟨Xev,(R Xvw u78 78),Xev,Xev⟩,⟨Xai,(R (zp true [14,25,35] [] 0 0 (by decide)) u100 100),Xai,Xai⟩,⟨(R u72 Xos 72),(R (zp false [17,29] [40] 1 0 (by decide)) u30 30),(R u72 Xos 72),(R u72 Xos 72)⟩,⟨XkH,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),XkH,XkH⟩⟩,⟨⟨(R u72 XiY 72),(zp true [25,31] [32] 0 1 (by decide)),(R u72 XiY 72),(R u72 XiY 72)⟩,⟨Xot,(zp true [19,31,61] [] 0 0 (by decide)),Xot,Xot⟩,⟨Xou,(R (R (zp false [3,17,63] [] 0 0 (by decide)) u64 64) u128 128),Xou,Xou⟩,⟨XiE,(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u128 128),XiE,XiE⟩⟩,⟨⟨(R u45 (R u29 XhR 29) 45),XvF,(R u45 (R u29 XhR 29) 45),(R u45 (R u29 XhR 29) 45)⟩,⟨(R u91 Xov 91),(zp true [25,31,37] [] 0 0 (by decide)),(R u91 Xov 91),(R u91 Xov 91)⟩,⟨Xow,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Xow,Xow⟩,⟨XeV,(zp false [23,30,51] [] 0 0 (by decide)),XeV,XeV⟩⟩,⟨⟨Xau,(R XvO u78 78),Xau,Xau⟩,⟨Xjm,(R (zp true [35,38,47] [] 0 0 (by decide)) u100 100),Xjm,Xjm⟩,⟨Xox,(R (R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),Xox,Xox⟩,⟨Xoy,(zp false [30,51,57] [] 0 0 (by decide)),Xoy,Xoy⟩⟩⟩,⟨⟨⟨(R u76 Xoz 76),(R Xxp u78 78),(R u76 Xoz 76),(R u76 Xoz 76)⟩,⟨XcU,(R (zp true [14,35,38] [] 0 0 (by decide)) u100 100),XcU,XcU⟩,⟨XoA,(zp false [23,33] [40] 1 0 (by decide)),XoA,XoA⟩,⟨Xis,(R XyG u30 30),Xis,Xis⟩⟩,⟨⟨(R u72 XoB 72),(zp true [31,37] [16] 1 0 (by decide)),(R u72 XoB 72),(R u72 XoB 72)⟩,⟨(R XoC u92 92),(zp true [19,41,47] [] 0 0 (by decide)),(R XoC u92 92),(R XoC u92 92)⟩,⟨Xef,(R (zp false [3,29,51] [] 0 0 (by decide)) u30 30),Xef,Xef⟩,⟨(R Xhh u128 128),(zp false [20,23,30] [] 0 0 (by decide)),(R Xhh u128 128),(R Xhh u128 128)⟩⟩,⟨⟨(R Xcm u16 16),(zp true [47,61] [16] 0 0 (by decide)),(R Xcm u16 16),(R Xcm u16 16)⟩,⟨(R (R XoD u92 92) u128 128),(zp true [25,38,41] [] 0 0 (by decide)),(R (R XoD u92 92) u128 128),(R (R XoD u92 92) u128 128)⟩,⟨Xgn,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Xgn,Xgn⟩,⟨XoE,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),XoE,XoE⟩⟩,⟨⟨Xdh,(R XwN u78 78),Xdh,Xdh⟩,⟨XoF,(zp true [37,47,59] [] 0 0 (by decide)),XoF,XoF⟩,⟨(R XgX u120 120),(R (R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R XgX u120 120),(R XgX u120 120)⟩,⟨XeQ,(zp false [51,53,54] [] 0 0 (by decide)),XeQ,XeQ⟩⟩⟩⟩,⟨⟨⟨⟨XoG,Xwo,XoG,XoG⟩,⟨(R Xbl u92 92),(R XyI u78 78),(R Xbl u92 92),(R Xbl u92 92)⟩,⟨XhV,Xyz,XhV,XhV⟩,⟨(R Xfk u87 87),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R Xfk u87 87),(R Xfk u87 87)⟩⟩,⟨⟨XoH,XuC,XoH,XoH⟩,⟨(R u23 XoI 23),Xvi,(R u23 XoI 23),(R u23 XoI 23)⟩,⟨(R u107 (R Xkf u75 75) 107),(zp false [30,51] [46] 0 1 (by decide)),(R u107 (R Xkf u75 75) 107),(R u107 (R Xkf u75 75) 107)⟩,⟨XoJ,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),XoJ,XoJ⟩⟩,⟨⟨Xdo,(R (zp true [35,37] [32] 0 1 (by decide)) u100 100),Xdo,Xdo⟩,⟨(R (R u29 Xbz 29) u30 30),Xyd,(R (R u29 Xbz 29) u30 30),(R (R u29 Xbz 29) u30 30)⟩,⟨(R XdL u16 16),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R XdL u16 16),(R XdL u16 16)⟩,⟨XoK,(R (R (zp false [20,30,63] [] 0 0 (by decide)) u64 64) u128 128),XoK,XoK⟩⟩,⟨⟨(R u49 XoL 49),(R XwF u78 78),(R u49 XoL 49),(R u49 XoL 49)⟩,⟨(R XoM u100 100),(R (zp true [31,35,61] [] 0 0 (by decide)) u100 100),(R XoM u100 100),(R XoM u100 100)⟩,⟨XoN,(R (R (zp false [6,53,63] [] 0 0 (by decide)) u64 64) u128 128),XoN,XoN⟩,⟨XoO,(R (R (R (zp false [27,30,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),XoO,XoO⟩⟩⟩,⟨⟨⟨XoP,XyA,XoP,XoP⟩,⟨Xbd,XvG,Xbd,Xbd⟩,⟨XfH,(zp false [5,57] [40] 1 0 (by decide)),XfH,XfH⟩,⟨(R (R u56 Xgo 56) u64 64),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u30 30),(R (R u56 Xgo 56) u64 64),(R (R u56 Xgo 56) u64 64)⟩⟩,⟨⟨(R u72 XeH 72),(zp true [21,47] [16] 1 0 (by decide)),(R u72 XeH 72),(R u72 XeH 72)⟩,⟨(R u91 XoQ 91),(R (zp true [19,25,35] [] 0 0 (by decide)) u100 100),(R u91 XoQ 91),(R u91 XoQ 91)⟩,⟨Xfx,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Xfx,Xfx⟩,⟨(R (R XkT u92 92) u128 128),(R (R (zp false [17,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R XkT u92 92) u128 128),(R (R XkT u92 92) u128 128)⟩⟩,⟨⟨(R u76 XoR 76),XxP,(R u76 XoR 76),(R u76 XoR 76)⟩,⟨(R u29 XcL 29),(zp true [21,38,61] [] 0 0 (by decide)),(R u29 XcL 29),(R u29 XcL 29)⟩,⟨XoS,(R Xuk u30 30),XoS,XoS⟩,⟨XfU,(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),XfU,XfU⟩⟩,⟨⟨XoT,(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),XoT,XoT⟩,⟨XoU,Xxg,XoU,XoU⟩,⟨XoV,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),XoV,XoV⟩,⟨XoW,(R (zp false [29,51,53] [] 0 0 (by decide)) u30 30),XoW,XoW⟩⟩⟩,⟨⟨⟨Xgp,(R (R (zp true [13,35] [32] 0 1 (by decide)) u78 78) u100 100),Xgp,Xgp⟩,⟨XoX,(zp true [14,25,59] [] 0 0 (by decide)),XoX,XoX⟩,⟨(R u109 Xkw 109),(zp false [17,53] [40] 1 0 (by decide)),(R u109 Xkw 109),(R u109 Xkw 109)⟩,⟨Xht,(R (R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xht,Xht⟩⟩,⟨⟨(R XoY u87 87),(zp true [25,47] [16] 1 0 (by decide)),(R XoY u87 87),(R XoY u87 87)⟩,⟨XoZ,(R (zp true [19,35,41] [] 0 0 (by decide)) u100 100),XoZ,XoZ⟩,⟨XeX,(zp false [3,18,54] [] 0 0 (by decide)),XeX,XeX⟩,⟨(R (R Xpa u30 30) u64 64),(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),(R (R Xpa u30 30) u64 64),(R (R Xpa u30 30) u64 64)⟩⟩,⟨⟨Xpb,(zp true [41,47] [16] 0 0 (by decide)),Xpb,Xpb⟩,⟨(R (R XbP u16 16) u30 30),Xwj,(R (R XbP u16 16) u30 30),(R (R XbP u16 16) u30 30)⟩,⟨Xdu,(R (zp false [5,29,51] [] 0 0 (by decide)) u30 30),Xdu,Xdu⟩,⟨XkK,(zp false [23,39,51] [] 0 0 (by decide)),XkK,XkK⟩⟩,⟨⟨Xpc,(R Xyp u78 78),Xpc,Xpc⟩,⟨XfT,(R (zp true [35,41,62] [] 0 0 (by decide)) u100 100),XfT,XfT⟩,⟨(R u56 Xjw 56),(R (R (zp false [9,33,63] [] 0 0 (by decide)) u64 64) u128 128),(R u56 Xjw 56),(R u56 Xjw 56)⟩,⟨Xfq,(R (R (zp false [33,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xfq,Xfq⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Xpd 72) 76),(R Xwv u78 78),(R u76 (R u72 Xpd 72) 76),(R u76 (R u72 Xpd 72) 76)⟩,⟨(R u23 Xdf 23),(R (zp true [14,35,61] [] 0 0 (by decide)) u100 100),(R u23 Xdf 23),(R u23 Xdf 23)⟩,⟨Xpe,(R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u128 128),Xpe,Xpe⟩,⟨Xpf,(zp false [17,23,24] [] 0 0 (by decide)),Xpf,Xpf⟩⟩,⟨⟨(R u72 XfO 72),(zp true [31,38] [32] 0 0 (by decide)),(R u72 XfO 72),(R u72 XfO 72)⟩,⟨(R u91 Xpg 91),Xxr,(R u91 Xpg 91),(R u91 Xpg 91)⟩,⟨Xph,(R (R (zp false [3,30,63] [] 0 0 (by decide)) u64 64) u128 128),Xph,Xph⟩,⟨Xpi,(zp false [20,23,57] [] 0 0 (by decide)),Xpi,Xpi⟩⟩,⟨⟨(R Xpj u75 75),(zp true [47,62] [16] 0 0 (by decide)),(R Xpj u75 75),(R Xpj u75 75)⟩,⟨(R u49 XaG 49),(zp true [25,38,62] [] 0 0 (by decide)),(R u49 XaG 49),(R u49 XaG 49)⟩,⟨Xpk,(R XuB u30 30),Xpk,Xpk⟩,⟨Xiv,(R Xvc u30 30),Xiv,Xiv⟩⟩,⟨⟨XbG,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u100 100),XbG,XbG⟩,⟨Xgq,(zp true [37,59,62] [] 0 0 (by decide)),Xgq,Xgq⟩,⟨XfK,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u30 30),XfK,XfK⟩,⟨Xpl,(R (R (zp false [53,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xpl,Xpl⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Xhf 1),Xla,(R u1 Xhf 1),(R u1 Xhf 1)⟩,⟨Xbb,(R XuD u78 78),Xbb,Xbb⟩,⟨Xpm,(zp true [38,41,62] [] 0 0 (by decide)),Xpm,Xpm⟩,⟨(R u56 Xem 56),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R u56 Xem 56),(R u56 Xem 56)⟩⟩,⟨⟨Xec,(zp true [14,41] [32] 0 1 (by decide)),Xec,Xec⟩,⟨(R u23 Xav 23),(zp true [14,37,61] [] 0 0 (by decide)),(R u23 Xav 23),(R u23 Xav 23)⟩,⟨XhK,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),XhK,XhK⟩,⟨Xpn,(zp false [17,23,53] [] 0 0 (by decide)),Xpn,Xpn⟩⟩,⟨⟨(R u72 Xpo 72),XuY,(R u72 Xpo 72),(R u72 Xpo 72)⟩,⟨(R (R u91 (R Xpp u75 75) 91) u92 92),(R (zp true [21,25,35] [] 0 0 (by decide)) u100 100),(R (R u91 (R Xpp u75 75) 91) u92 92),(R (R u91 (R Xpp u75 75) 91) u92 92)⟩,⟨(R Xpq u78 78),(zp false [5,9,20] [] 0 0 (by decide)),(R Xpq u78 78),(R Xpq u78 78)⟩,⟨Xpr,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Xpr,Xpr⟩⟩,⟨⟨(R u76 Xps 76),(zp true [59,62] [16] 0 0 (by decide)),(R u76 Xps 76),(R u76 Xps 76)⟩,⟨XbF,(zp true [25,47,59] [] 0 0 (by decide)),XbF,XbF⟩,⟨Xpt,(R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u128 128),Xpt,Xpt⟩,⟨Xpu,(R (R (zp false [24,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xpu,Xpu⟩⟩⟩,⟨⟨⟨Xpv,XwD,Xpv,Xpv⟩,⟨Xpw,(R Xua u78 78),Xpw,Xpw⟩,⟨Xpx,(zp false [3,17] [46] 0 1 (by decide)),Xpx,Xpx⟩,⟨(R u56 Xfs 56),(R (R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u56 Xfs 56),(R u56 Xfs 56)⟩⟩,⟨⟨(R XkO u8 8),(zp true [19,47] [32] 0 1 (by decide)),(R XkO u8 8),(R XkO u8 8)⟩,⟨(R u56 (R u23 XaS 23) 56),(zp true [19,21,25] [] 0 0 (by decide)),(R u56 (R u23 XaS 23) 56),(R u56 (R u23 XaS 23) 56)⟩,⟨Xpy,(R (R (zp false [39,63] [46] 0 1 (by decide)) u64 64) u128 128),Xpy,Xpy⟩,⟨Xpz,(R (zp false [17,29,33] [] 0 0 (by decide)) u30 30),Xpz,Xpz⟩⟩,⟨⟨(R XpA u12 12),(R (zp true [35,47] [32] 0 1 (by decide)) u100 100),(R XpA u12 12),(R XpA u12 12)⟩,⟨XpB,(R (zp true [21,35,41] [] 0 0 (by decide)) u100 100),XpB,XpB⟩,⟨XpC,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),XpC,XpC⟩,⟨XpD,(zp false [20,51,57] [] 0 0 (by decide)),XpD,XpD⟩⟩,⟨⟨(R u113 XbU 113),(R XwW u78 78),(R u113 XbU 113),(R u113 XbU 113)⟩,⟨XpE,(zp true [31,37,59] [] 0 0 (by decide)),XpE,XpE⟩,⟨XpF,(zp false [9,17,23] [] 0 0 (by decide)),XpF,XpF⟩,⟨XeI,(R (zp false [29,30,54] [] 0 0 (by decide)) u30 30),XeI,XeI⟩⟩⟩,⟨⟨⟨Xft,XxG,Xft,Xft⟩,⟨Xcc,(zp true [14,21,37] [] 0 0 (by decide)),Xcc,Xcc⟩,⟨XpG,(R (R (zp false [15,29] [46] 0 0 (by decide)) u16 16) u30 30),XpG,XpG⟩,⟨XpH,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),XpH,XpH⟩⟩,⟨⟨XpI,(zp true [21,61] [32] 0 0 (by decide)),XpI,XpI⟩,⟨XpJ,(zp true [19,25,62] [] 0 0 (by decide)),XpJ,XpJ⟩,⟨XfW,(zp false [3,17,23] [] 0 0 (by decide)),XfW,XfW⟩,⟨(R u45 (R u29 XjD 29) 45),(R Xxx u30 30),(R u45 (R u29 XjD 29) 45),(R u45 (R u29 XjD 29) 45)⟩⟩,⟨⟨(R u76 (R XpK u75 75) 76),(zp true [37,62] [16] 1 0 (by decide)),(R u76 (R XpK u75 75) 76),(R u76 (R XpK u75 75) 76)⟩,⟨(R u29 (R u23 XaN 23) 29),Xwi,(R u29 (R u23 XaN 23) 29),(R u29 (R u23 XaN 23) 29)⟩,⟨XiC,(R Xvz u30 30),XiC,XiC⟩,⟨XpL,(R (zp false [23,29,33] [] 0 0 (by decide)) u30 30),XpL,XpL⟩⟩,⟨⟨XpM,(R Xwt u78 78),XpM,XpM⟩,⟨XiG,XxA,XiG,XiG⟩,⟨XgR,(R (zp false [9,24,29] [] 0 0 (by decide)) u30 30),XgR,XgR⟩,⟨XpN,(R (R (R Xyk u30 30) u64 64) u128 128),XpN,XpN⟩⟩⟩,⟨⟨⟨(R (R XeT u8 8) u12 12),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R (R XeT u8 8) u12 12),(R (R XeT u8 8) u12 12)⟩,⟨XcK,Xwr,XcK,XcK⟩,⟨XpO,(R (R (zp false [18,63] [46] 0 1 (by decide)) u64 64) u128 128),XpO,XpO⟩,⟨Xeb,(zp false [17,18,39] [] 0 0 (by decide)),Xeb,Xeb⟩⟩,⟨⟨(R u72 XpP 72),(zp true [25,61] [32] 0 1 (by decide)),(R u72 XpP 72),(R u72 XpP 72)⟩,⟨XbJ,(zp true [19,37,47] [] 0 0 (by decide)),XbJ,XbJ⟩,⟨XiP,(zp false [3,23,51] [] 0 0 (by decide)),XiP,XiP⟩,⟨XpQ,(R (R (R Xwz u30 30) u64 64) u128 128),XpQ,XpQ⟩⟩,⟨⟨(R (R Xip u16 16) u30 30),(zp true [41,61] [16] 1 0 (by decide)),(R (R Xip u16 16) u30 30),(R (R Xip u16 16) u30 30)⟩,⟨(R (R (R XcO u16 16) u30 30) u64 64),(R (zp true [25,35,61] [] 0 0 (by decide)) u100 100),(R (R (R XcO u16 16) u30 30) u64 64),(R (R (R XcO u16 16) u30 30) u64 64)⟩,⟨XpR,(zp false [5,39,51] [] 0 0 (by decide)),XpR,XpR⟩,⟨Xju,(zp false [23,51,54] [] 0 0 (by decide)),Xju,Xju⟩⟩,⟨⟨XpS,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u100 100),XpS,XpS⟩,⟨XhP,(R (zp true [35,59,62] [] 0 0 (by decide)) u100 100),XhP,XhP⟩,⟨XhY,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),XhY,XhY⟩,⟨Xab,(zp false [39,51,53] [] 0 0 (by decide)),Xab,Xab⟩⟩⟩⟩,⟨⟨⟨⟨XpT,Xxh,XpT,XpT⟩,⟨XpU,(R Xxe u78 78),XpU,XpU⟩,⟨XkJ,(zp true [38,59,61] [] 0 0 (by decide)),XkJ,XkJ⟩,⟨Xka,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Xka,Xka⟩⟩,⟨⟨XeB,XwM,XeB,XeB⟩,⟨(R u23 XcN 23),Xym,(R u23 XcN 23),(R u23 XcN 23)⟩,⟨XpV,(R (zp false [29,33] [40] 1 0 (by decide)) u30 30),XpV,XpV⟩,⟨XiR,(R (zp false [17,24,29] [] 0 0 (by decide)) u30 30),XiR,XiR⟩⟩,⟨⟨(R u72 XpW 72),Xxy,(R u72 XpW 72),(R u72 XpW 72)⟩,⟨Xbo,(zp true [21,25,61] [] 0 0 (by decide)),Xbo,Xbo⟩,⟨(R u45 XgW 45),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u45 XgW 45),(R u45 XgW 45)⟩,⟨(R Xkd u128 128),(R (zp false [20,29,39] [] 0 0 (by decide)) u30 30),(R Xkd u128 128),(R Xkd u128 128)⟩⟩,⟨⟨XpX,(zp true [61,62] [16] 1 0 (by decide)),XpX,XpX⟩,⟨Xcu,(zp true [25,59,62] [] 0 0 (by decide)),Xcu,Xcu⟩,⟨XdB,(R (zp false [6,29,33] [] 0 0 (by decide)) u30 30),XdB,XdB⟩,⟨XpY,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u30 30) u92 92),XpY,XpY⟩⟩⟩,⟨⟨⟨XgH,XwU,XgH,XgH⟩,⟨(R XcZ u93 93),(zp true [14,19,21] [] 0 0 (by decide)),(R XcZ u93 93),(R XcZ u93 93)⟩,⟨Xfb,(zp false [3,51] [46] 0 1 (by decide)),Xfb,Xfb⟩,⟨(R u56 XfR 56),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),(R u56 XfR 56),(R u56 XfR 56)⟩⟩,⟨⟨XhA,(zp true [21,31] [16] 0 0 (by decide)),XhA,XhA⟩,⟨XpZ,(zp true [19,21,38] [] 0 0 (by decide)),XpZ,XpZ⟩,⟨Xqa,(R (R (zp false [57,63] [40] 1 0 (by decide)) u64 64) u128 128),Xqa,Xqa⟩,⟨(R Xku u64 64),(R XuX u30 30),(R Xku u64 64),(R Xku u64 64)⟩⟩,⟨⟨(R u76 XgJ 76),(R (zp true [35,61] [32] 0 1 (by decide)) u100 100),(R u76 XgJ 76),(R u76 XgJ 76)⟩,⟨(R (R XaX u78 78) u93 93),(R (zp true [21,35,62] [] 0 0 (by decide)) u100 100),(R (R XaX u78 78) u93 93),(R (R XaX u78 78) u93 93)⟩,⟨Xel,(zp false [5,17,53] [] 0 0 (by decide)),Xel,Xel⟩,⟨XkD,(R (R (zp false [20,54,63] [] 0 0 (by decide)) u64 64) u128 128),XkD,XkD⟩⟩,⟨⟨Xqb,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Xqb,Xqb⟩,⟨XhH,XvD,XhH,XhH⟩,⟨(R (R Xqc u100 100) u120 120),(zp false [9,17,57] [] 0 0 (by decide)),(R (R Xqc u100 100) u120 120),(R (R Xqc u100 100) u120 120)⟩,⟨Xqd,(R (zp false [29,33,51] [] 0 0 (by decide)) u30 30),Xqd,Xqd⟩⟩⟩,⟨⟨⟨XfS,(R Xuh u78 78),XfS,XfS⟩,⟨Xcn,XvX,Xcn,Xcn⟩,⟨Xqe,(zp false [17,23] [40] 1 0 (by decide)),Xqe,Xqe⟩,⟨Xqf,(R (R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xqf,Xqf⟩⟩,⟨⟨(R u72 Xqg 72),(zp true [25,31] [16] 0 0 (by decide)),(R u72 Xqg 72),(R u72 Xqg 72)⟩,⟨Xqh,(zp true [19,31,41] [] 0 0 (by decide)),Xqh,Xqh⟩,⟨Xqi,(zp false [3,17,33] [] 0 0 (by decide)),Xqi,Xqi⟩,⟨Xkb,(R XtY u30 30),Xkb,Xkb⟩⟩,⟨⟨Xjo,(zp true [38,47] [16] 0 0 (by decide)),Xjo,Xjo⟩,⟨(R u91 Xqj 91),(zp true [21,59,62] [] 0 0 (by decide)),(R u91 Xqj 91),(R u91 Xqj 91)⟩,⟨Xqk,(zp false [5,24,53] [] 0 0 (by decide)),Xqk,Xqk⟩,⟨Xql,(R Xxi u30 30),Xql,Xql⟩⟩,⟨⟨(R u91 XbN 91),(R XwJ u78 78),(R u91 XbN 91),(R u91 XbN 91)⟩,⟨Xdx,(R (zp true [35,37,47] [] 0 0 (by decide)) u100 100),Xdx,Xdx⟩,⟨XfE,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u30 30) u92 92),XfE,XfE⟩,⟨Xhb,(R (R (zp false [30,33,63] [] 0 0 (by decide)) u64 64) u128 128),Xhb,Xhb⟩⟩⟩,⟨⟨⟨(R (R XdD u8 8) u12 12),(R Xyo u78 78),(R (R XdD u8 8) u12 12),(R (R XdD u8 8) u12 12)⟩,⟨Xbq,XwG,Xbq,Xbq⟩,⟨Xds,(zp false [23,24] [46] 0 1 (by decide)),Xds,Xds⟩,⟨XeA,(zp false [17,20,23] [] 0 0 (by decide)),XeA,XeA⟩⟩,⟨⟨(R u72 Xjg 72),(R (zp true [31,35] [16] 1 0 (by decide)) u100 100),(R u72 Xjg 72),(R u72 Xjg 72)⟩,⟨Xqm,(zp true [19,38,41] [] 0 0 (by decide)),Xqm,Xqm⟩,⟨Xqn,(R (R (R (zp false [3,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),Xqn,Xqn⟩,⟨Xdq,(zp false [20,23,24] [] 0 0 (by decide)),Xdq,Xdq⟩⟩,⟨⟨(R Xkl u16 16),(zp true [47,59] [16] 1 0 (by decide)),(R Xkl u16 16),(R Xkl u16 16)⟩,⟨Xqo,(zp true [25,37,59] [] 0 0 (by decide)),Xqo,Xqo⟩,⟨XjJ,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u128 128),XjJ,XjJ⟩,⟨Xqp,(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u128 128),Xqp,Xqp⟩⟩,⟨⟨XaO,(R XxL u78 78),XaO,XaO⟩,⟨Xqq,(zp true [37,41,59] [] 0 0 (by decide)),Xqq,Xqq⟩,⟨Xix,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u30 30),Xix,Xix⟩,⟨Xgm,(zp false [39,53,57] [] 0 0 (by decide)),Xgm,Xgm⟩⟩⟩⟩,⟨⟨⟨⟨Xqr,(zb 57 4 (by decide)),Xqr,Xqr⟩,⟨Xax,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),Xax,Xax⟩,⟨Xjt,XvY,Xjt,Xjt⟩,⟨(R (R Xkz u87 87) u120 120),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R (R Xkz u87 87) u120 120),(R (R Xkz u87 87) u120 120)⟩⟩,⟨⟨Xqs,(zp true [19,21] [32] 0 0 (by decide)),Xqs,Xqs⟩,⟨(R u23 XcX 23),Xxo,(R u23 XcX 23),(R u23 XcX 23)⟩,⟨Xqt,(R (R (R (zp false [29,63] [40] 0 0 (by decide)) u30 30) u64 64) u128 128),Xqt,Xqt⟩,⟨(R u107 (R u91 Xhz 91) 107),(R (R (zp false [17,27,29] [] 0 0 (by decide)) u30 30) u92 92),(R u107 (R u91 Xhz 91) 107),(R u107 (R u91 Xhz 91) 107)⟩⟩,⟨⟨Xgk,Xvp,Xgk,Xgk⟩,⟨(R (R XcS u12 12) u27 27),Xun,(R (R XcS u12 12) u27 27),(R (R XcS u12 12) u27 27)⟩,⟨(R u109 Xqu 109),(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u30 30),(R u109 Xqu 109),(R u109 Xqu 109)⟩,⟨Xqv,(R (zp false [20,29,57] [] 0 0 (by decide)) u30 30),Xqv,Xqv⟩⟩,⟨⟨(R u72 Xqw 72),(R Xue u78 78),(R u72 Xqw 72),(R u72 Xqw 72)⟩,⟨Xqx,(R (zp true [31,35,41] [] 0 0 (by decide)) u100 100),Xqx,Xqx⟩,⟨Xjq,(R (zp false [6,29,57] [] 0 0 (by decide)) u30 30),Xjq,Xjq⟩,⟨XfI,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u30 30) u92 92),XfI,XfI⟩⟩⟩,⟨⟨⟨Xqy,XuK,Xqy,Xqy⟩,⟨Xcx,(zp true [14,19,41] [] 0 0 (by decide)),Xcx,Xcx⟩,⟨Xqz,(zp false [5,24] [40] 1 0 (by decide)),Xqz,Xqz⟩,⟨(R u56 XqA 56),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u30 30),(R u56 XqA 56),(R u56 XqA 56)⟩⟩,⟨⟨XqB,(R (zp true [21,35] [16] 1 0 (by decide)) u100 100),XqB,XqB⟩,⟨(R (R Xbc u87 87) u120 120),(zp true [19,21,61] [] 0 0 (by decide)),(R (R Xbc u87 87) u120 120),(R (R Xbc u87 87) u120 120)⟩,⟨(R u107 (R u76 XqC 76) 107),(zp false [3,5,33] [] 0 0 (by decide)),(R u107 (R u76 XqC 76) 107),(R u107 (R u76 XqC 76) 107)⟩,⟨(R (R XqD u92 92) u128 128),(R (R (zp false [17,30,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R XqD u92 92) u128 128),(R (R XqD u92 92) u128 128)⟩⟩,⟨⟨(R Xdz u78 78),(zp true [37,41] [32] 0 1 (by decide)),(R Xdz u78 78),(R Xdz u78 78)⟩,⟨(R Xat u78 78),(zp true [21,37,62] [] 0 0 (by decide)),(R Xat u78 78),(R Xat u78 78)⟩,⟨Xid,(zp false [5,20,23] [] 0 0 (by decide)),Xid,Xid⟩,⟨XqE,(zp false [23,24,53] [] 0 0 (by decide)),XqE,XqE⟩⟩,⟨⟨XcT,(R Xwa u78 78),XcT,XcT⟩,⟨XqF,Xye,XqF,XqF⟩,⟨(R (R XqG u100 100) u120 120),(zp false [9,20,53] [] 0 0 (by decide)),(R (R XqG u100 100) u120 120),(R (R XqG u100 100) u120 120)⟩,⟨XqH,(R (zp false [29,39,53] [] 0 0 (by decide)) u30 30),XqH,XqH⟩⟩⟩,⟨⟨⟨XqI,(R (zp true [13,31] [32] 0 0 (by decide)) u78 78),XqI,XqI⟩,⟨XaW,(zp true [14,25,37] [] 0 0 (by decide)),XaW,XaW⟩,⟨(R (R XqJ u100 100) u120 120),(R (zp false [17,29] [46] 0 1 (by decide)) u30 30),(R (R XqJ u100 100) u120 120),(R (R XqJ u100 100) u120 120)⟩,⟨XdC,(R (R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),XdC,XdC⟩⟩,⟨⟨(R u72 XqK 72),(zp true [25,38] [32] 0 1 (by decide)),(R u72 XqK 72),(R u72 XqK 72)⟩,⟨XqL,Xxb,XqL,XqL⟩,⟨Xiq,(zp false [3,18,23] [] 0 0 (by decide)),Xiq,Xiq⟩,⟨XkA,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u30 30) u92 92),XkA,XkA⟩⟩,⟨⟨XqM,(zp true [38,61] [16] 1 0 (by decide)),XqM,XqM⟩,⟨(R (R Xam u87 87) u93 93),(zp true [25,31,38] [] 0 0 (by decide)),(R (R Xam u87 87) u93 93),(R (R Xam u87 87) u93 93)⟩,⟨Xjb,(R (R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),Xjb,Xjb⟩,⟨XgP,(zp false [23,30,54] [] 0 0 (by decide)),XgP,XgP⟩⟩,⟨⟨XqN,(R (R (zp true [13,25,35] [] 0 0 (by decide)) u78 78) u100 100),XqN,XqN⟩,⟨XqO,(R (zp true [35,41,47] [] 0 0 (by decide)) u100 100),XqO,XqO⟩,⟨(R u56 XqP 56),(R (zp false [9,29,30] [] 0 0 (by decide)) u30 30),(R u56 XqP 56),(R u56 XqP 56)⟩,⟨XkW,(R (R (zp false [30,54,63] [] 0 0 (by decide)) u64 64) u128 128),XkW,XkW⟩⟩⟩,⟨⟨⟨(R u76 (R u72 XqQ 72) 76),(R XyD u78 78),(R u76 (R u72 XqQ 72) 76),(R u76 (R u72 XqQ 72) 76)⟩,⟨XaM,(R (zp true [14,35,41] [] 0 0 (by decide)) u100 100),XaM,XaM⟩,⟨XqR,(zp false [23,33] [46] 0 1 (by decide)),XqR,XqR⟩,⟨XqS,(zp false [17,20,53] [] 0 0 (by decide)),XqS,XqS⟩⟩,⟨⟨(R u72 XqT 72),XuT,(R u72 XqT 72),(R u72 XqT 72)⟩,⟨(R XqU u92 92),(zp true [19,41,61] [] 0 0 (by decide)),(R XqU u92 92),(R XqU u92 92)⟩,⟨Xga,(R (zp false [3,29,54] [] 0 0 (by decide)) u30 30),Xga,Xga⟩,⟨(R Xjf u128 128),(zp false [20,23,33] [] 0 0 (by decide)),(R Xjf u128 128),(R Xjf u128 128)⟩⟩,⟨⟨Xdb,(zp true [47,61] [16] 1 0 (by decide)),Xdb,Xdb⟩,⟨(R (R XqV u92 92) u128 128),(zp true [25,38,47] [] 0 0 (by decide)),(R (R XqV u92 92) u128 128),(R (R XqV u92 92) u128 128)⟩,⟨Xik,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),Xik,Xik⟩,⟨Xgx,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Xgx,Xgx⟩⟩,⟨⟨XqW,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u100 100),XqW,XqW⟩,⟨XqX,(zp true [37,47,61] [] 0 0 (by decide)),XqX,XqX⟩,⟨(R XiW u120 120),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R XiW u120 120),(R XiW u120 120)⟩,⟨XqY,(R (R (zp false [51,53,63] [] 0 0 (by decide)) u64 64) u128 128),XqY,XqY⟩⟩⟩⟩,⟨⟨⟨⟨Xeo,XxB,Xeo,Xeo⟩,⟨XqZ,(R XtJ u78 78),XqZ,XqZ⟩,⟨XjS,(zp true [47,59,61] [] 0 0 (by decide)),XjS,XjS⟩,⟨(R u56 Xhd 56),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R u56 Xhd 56),(R u56 Xhd 56)⟩⟩,⟨⟨Xra,(R (zp true [19,35] [32] 0 1 (by decide)) u100 100),Xra,Xra⟩,⟨(R u23 XbE 23),Xwu,(R u23 XbE 23),(R u23 XbE 23)⟩,⟨Xrb,(R (R XuO u64 64) u128 128),Xrb,Xrb⟩,⟨(R u107 (R u91 Xgc 91) 107),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),(R u107 (R u91 Xgc 91) 107),(R u107 (R u91 Xgc 91) 107)⟩⟩,⟨⟨Xrc,(R (zp true [35,38] [32] 0 1 (by decide)) u100 100),Xrc,Xrc⟩,⟨(R (R u29 Xco 29) u30 30),XuE,(R (R u29 Xco 29) u30 30),(R (R u29 Xco 29) u30 30)⟩,⟨(R (R XfJ u16 16) u64 64),(R (R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R (R XfJ u16 16) u64 64),(R (R XfJ u16 16) u64 64)⟩,⟨Xrd,(zp false [20,39,51] [] 0 0 (by decide)),Xrd,Xrd⟩⟩,⟨⟨(R u49 XbK 49),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u49 XbK 49),(R u49 XbK 49)⟩,⟨(R Xre u100 100),(R (zp true [31,35,62] [] 0 0 (by decide)) u100 100),(R Xre u100 100),(R Xre u100 100)⟩,⟨(R u56 Xrf 56),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R u56 Xrf 56),(R u56 Xrf 56)⟩,⟨Xek,(R (R (R (zp false [27,33,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),Xek,Xek⟩⟩⟩,⟨⟨⟨Xrg,XtQ,Xrg,Xrg⟩,⟨XbS,(zp true [14,19,62] [] 0 0 (by decide)),XbS,XbS⟩,⟨(R u56 XhB 56),(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u128 128),(R u56 XhB 56),(R u56 XhB 56)⟩,⟨Xil,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u30 30),Xil,Xil⟩⟩,⟨⟨Xrh,(zp true [21,47] [32] 0 1 (by decide)),Xrh,Xrh⟩,⟨(R u91 Xay 91),(zp true [19,25,41] [] 0 0 (by decide)),(R u91 Xay 91),(R u91 Xay 91)⟩,⟨Xri,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u30 30),Xri,Xri⟩,⟨(R (R XdN u92 92) u128 128),(zp false [17,53,57] [] 0 0 (by decide)),(R (R XdN u92 92) u128 128),(R (R XdN u92 92) u128 128)⟩⟩,⟨⟨(R u76 Xrj 76),(zp true [37,59] [32] 0 1 (by decide)),(R u76 Xrj 76),(R u76 Xrj 76)⟩,⟨(R u29 XaD 29),Xxf,(R u29 XaD 29),(R u29 XaD 29)⟩,⟨XjZ,(zp false [5,20,53] [] 0 0 (by decide)),XjZ,XjZ⟩,⟨XhQ,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),XhQ,XhQ⟩⟩,⟨⟨Xrk,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Xrk,Xrk⟩,⟨Xrl,Xyu,Xrl,Xrl⟩,⟨Xkn,(R (zp false [9,23,29] [] 0 0 (by decide)) u30 30),Xkn,Xkn⟩,⟨Xrm,(R (zp false [29,51,54] [] 0 0 (by decide)) u30 30),Xrm,Xrm⟩⟩⟩,⟨⟨⟨Xrn,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),Xrn,Xrn⟩,⟨XcA,XtO,XcA,XcA⟩,⟨(R u109 Xfh 109),(zp false [17,53] [46] 0 1 (by decide)),(R u109 Xfh 109),(R u109 Xfh 109)⟩,⟨Xro,(R (R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xro,Xro⟩⟩,⟨⟨(R u72 Xrp 72),(zp true [25,47] [32] 0 0 (by decide)),(R u72 Xrp 72),(R u72 Xrp 72)⟩,⟨Xag,(R (zp true [19,35,47] [] 0 0 (by decide)) u100 100),Xag,Xag⟩,⟨Xrq,(R (R (zp false [3,18,63] [] 0 0 (by decide)) u64 64) u128 128),Xrq,Xrq⟩,⟨(R (R Xhe u30 30) u64 64),(R (R (R (zp false [18,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),(R (R Xhe u30 30) u64 64),(R (R Xhe u30 30) u64 64)⟩⟩,⟨⟨Xrr,Xyg,Xrr,Xrr⟩,⟨(R (R XcE u30 30) u64 64),Xxw,(R (R XcE u30 30) u64 64),(R (R XcE u30 30) u64 64)⟩,⟨Xfr,(R (zp false [5,29,53] [] 0 0 (by decide)) u30 30),Xfr,Xfr⟩,⟨XdF,(zp false [23,39,53] [] 0 0 (by decide)),XdF,XdF⟩⟩,⟨⟨XbX,(R XuQ u78 78),XbX,XbX⟩,⟨Xrs,(R (zp true [35,47,59] [] 0 0 (by decide)) u100 100),Xrs,Xrs⟩,⟨(R u56 Xrt 56),(zp false [9,39,53] [] 0 0 (by decide)),(R u56 Xrt 56),(R u56 Xrt 56)⟩,⟨Xhk,(R (R (zp false [33,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xhk,Xhk⟩⟩⟩,⟨⟨⟨XfA,XxK,XfA,XfA⟩,⟨(R u23 Xal 23),(R (zp true [14,35,62] [] 0 0 (by decide)) u100 100),(R u23 Xal 23),(R u23 Xal 23)⟩,⟨Xjh,(zp false [24,53] [46] 0 1 (by decide)),Xjh,Xjh⟩,⟨Xru,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Xru,Xru⟩⟩,⟨⟨(R u72 Xrv 72),Xwg,(R u72 Xrv 72),(R u72 Xrv 72)⟩,⟨(R u91 Xrw 91),(zp true [19,59,61] [] 0 0 (by decide)),(R u91 Xrw 91),(R u91 Xrw 91)⟩,⟨Xrx,(R (R (zp false [3,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xrx,Xrx⟩,⟨(R Xry u64 64),(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xry u64 64),(R Xry u64 64)⟩⟩,⟨⟨(R Xrz u75 75),Xyx,(R Xrz u75 75),(R Xrz u75 75)⟩,⟨(R u49 Xbu 49),(zp true [25,41,47] [] 0 0 (by decide)),(R u49 Xbu 49),(R u49 Xbu 49)⟩,⟨XrA,(R (R (zp false [6,18,63] [] 0 0 (by decide)) u64 64) u128 128),XrA,XrA⟩,⟨XrB,(R (zp false [24,29,57] [] 0 0 (by decide)) u30 30),XrB,XrB⟩⟩,⟨⟨Xcv,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u100 100),Xcv,Xcv⟩,⟨Xin,(zp true [37,61,62] [] 0 0 (by decide)),Xin,Xin⟩,⟨(R XhE u120 120),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),(R XhE u120 120),(R XhE u120 120)⟩,⟨XrC,(R (R (zp false [53,57,63] [] 0 0 (by decide)) u64 64) u128 128),XrC,XrC⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xje,(zb 55 0 (by decide)),Xje,Xje⟩,⟨XrD,(R XvS u78 78),XrD,XrD⟩,⟨XgO,Xus,XgO,XgO⟩,⟨(R u56 (R u23 Xgg 23) 56),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),(R u56 (R u23 Xgg 23) 56),(R u56 (R u23 Xgg 23) 56)⟩⟩,⟨⟨XfY,(zp true [14,47] [16] 0 0 (by decide)),XfY,XfY⟩,⟨(R u23 XrE 23),(zp true [14,37,62] [] 0 0 (by decide)),(R u23 XrE 23),(R u23 XrE 23)⟩,⟨XrF,(R (R (R (zp false [27,63] [40] 1 0 (by decide)) u64 64) u92 92) u128 128),XrF,XrF⟩,⟨XrG,(zp false [17,23,57] [] 0 0 (by decide)),XrG,XrG⟩⟩,⟨⟨(R u72 XrH 72),(zp true [31,59] [16] 0 0 (by decide)),(R u72 XrH 72),(R u72 XrH 72)⟩,⟨(R u91 (R XrI u75 75) 91),(zp true [21,25,41] [] 0 0 (by decide)),(R u91 (R XrI u75 75) 91),(R u91 (R XrI u75 75) 91)⟩,⟨(R u45 Xiw 45),(zp false [5,9,23] [] 0 0 (by decide)),(R u45 Xiw 45),(R u45 Xiw 45)⟩,⟨XjF,(R (R (R (zp false [20,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),XjF,XjF⟩⟩,⟨⟨(R u76 XrJ 76),(zp true [59,62] [16] 1 0 (by decide)),(R u76 XrJ 76),(R u76 XrJ 76)⟩,⟨XrK,XtX,XrK,XrK⟩,⟨XkG,(R Xyq u30 30),XkG,XkG⟩,⟨XrL,(R (R (zp false [24,53,63] [] 0 0 (by decide)) u64 64) u128 128),XrL,XrL⟩⟩⟩,⟨⟨⟨Xkc,XxS,Xkc,Xkc⟩,⟨(R (R XaH u87 87) u93 93),(R Xvq u78 78),(R (R XaH u87 87) u93 93),(R (R XaH u87 87) u93 93)⟩,⟨XrM,(zp false [3,23] [46] 0 1 (by decide)),XrM,XrM⟩,⟨(R u56 Xhm 56),(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u30 30) u92 92),(R u56 Xhm 56),(R u56 Xhm 56)⟩⟩,⟨⟨(R XdJ u8 8),(zp true [19,59] [32] 0 1 (by decide)),(R XdJ u8 8),(R XdJ u8 8)⟩,⟨(R u56 XrN 56),Xuj,(R u56 XrN 56),(R u56 XrN 56)⟩,⟨XiJ,(R (R (zp false [51,63] [46] 0 1 (by decide)) u64 64) u128 128),XiJ,XiJ⟩,⟨(R XeG u64 64),(R (zp false [17,29,39] [] 0 0 (by decide)) u30 30),(R XeG u64 64),(R XeG u64 64)⟩⟩,⟨⟨(R u76 Xke 76),(R (zp true [35,59] [16] 1 0 (by decide)) u100 100),(R u76 Xke 76),(R u76 Xke 76)⟩,⟨XrO,(R (zp true [21,35,47] [] 0 0 (by decide)) u100 100),XrO,XrO⟩,⟨(R XrP u128 128),(R XxJ u30 30),(R XrP u128 128),(R XrP u128 128)⟩,⟨Xaa,(R (R (zp false [20,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xaa,Xaa⟩⟩,⟨⟨XrQ,(R Xyl u78 78),XrQ,XrQ⟩,⟨XrR,(zp true [31,37,61] [] 0 0 (by decide)),XrR,XrR⟩,⟨XrS,(zp false [9,17,24] [] 0 0 (by decide)),XrS,XrS⟩,⟨XrT,(R (zp false [29,30,57] [] 0 0 (by decide)) u30 30),XrT,XrT⟩⟩⟩,⟨⟨⟨Xhn,(zp true [59] [16,32] 0 1 (by decide)),Xhn,Xhn⟩,⟨(R XcR u30 30),Xyh,(R XcR u30 30),(R XcR u30 30)⟩,⟨(R u56 XrU 56),(R (R (R (zp false [15,63] [40] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u56 XrU 56),(R u56 XrU 56)⟩,⟨XeS,(R (R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),XeS,XeS⟩⟩,⟨⟨(R u23 XrV 23),(zp true [21,61] [32] 0 1 (by decide)),(R u23 XrV 23),(R u23 XrV 23)⟩,⟨XaI,(R (zp true [19,31,35] [] 0 0 (by decide)) u100 100),XaI,XaI⟩,⟨XrW,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),XrW,XrW⟩,⟨(R u45 (R u29 Xen 29) 45),(zp false [18,20,51] [] 0 0 (by decide)),(R u45 (R u29 Xen 29) 45),(R u45 (R u29 Xen 29) 45)⟩⟩,⟨⟨(R (R u76 (R XrX u75 75) 76) u92 92),(zp true [37,62] [32] 0 0 (by decide)),(R (R u76 (R XrX u75 75) 76) u92 92),(R (R u76 (R XrX u75 75) 76) u92 92)⟩,⟨(R u29 (R u23 XbC 23) 29),Xxv,(R u29 (R u23 XbC 23) 29),(R u29 (R u23 XbC 23) 29)⟩,⟨Xky,(zp false [5,23,51] [] 0 0 (by decide)),Xky,Xky⟩,⟨XjN,(R (zp false [23,29,39] [] 0 0 (by decide)) u30 30),XjN,XjN⟩⟩,⟨⟨Xde,(R XxH u78 78),Xde,Xde⟩,⟨XkC,Xub,XkC,XkC⟩,⟨XiQ,(zp false [9,24,53] [] 0 0 (by decide)),XiQ,XiQ⟩,⟨Xfi,(R (R (R XuL u30 30) u64 64) u128 128),Xfi,Xfi⟩⟩⟩,⟨⟨⟨(R XgN u8 8),(R Xuy u78 78),(R XgN u8 8),(R XgN u8 8)⟩,⟨XrY,XxE,XrY,XrY⟩,⟨XiZ,(R (zp false [20,29] [46] 0 1 (by decide)) u30 30),XiZ,XiZ⟩,⟨XfX,(zp false [17,18,51] [] 0 0 (by decide)),XfX,XfX⟩⟩,⟨⟨(R u72 XrZ 72),(zp true [25,62] [16] 1 0 (by decide)),(R u72 XrZ 72),(R u72 XrZ 72)⟩,⟨Xsa,(zp true [19,37,59] [] 0 0 (by decide)),Xsa,Xsa⟩,⟨XkL,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u128 128),XkL,XkL⟩,⟨Xsb,(zp false [18,39,54] [] 0 0 (by decide)),Xsb,Xsb⟩⟩,⟨⟨(R Xsc u30 30),(zp true [41,61] [32] 0 1 (by decide)),(R Xsc u30 30),(R Xsc u30 30)⟩,⟨Xsd,(R (zp true [25,35,62] [] 0 0 (by decide)) u100 100),Xsd,Xsd⟩,⟨XfQ,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u128 128),XfQ,XfQ⟩,⟨Xee,(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xee,Xee⟩⟩,⟨⟨Xbs,(R XtV u78 78),Xbs,Xbs⟩,⟨XjM,(R (zp true [35,61,62] [] 0 0 (by decide)) u100 100),XjM,XjM⟩,⟨XjV,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),XjV,XjV⟩,⟨XhL,(zp false [39,51,54] [] 0 0 (by decide)),XhL,XhL⟩⟩⟩⟩,⟨⟨⟨⟨Xse,Xyv,Xse,Xse⟩,⟨Xsf,(R Xys u78 78),Xsf,Xsf⟩,⟨XdE,(zp true [38,61,62] [] 0 0 (by decide)),XdE,XdE⟩,⟨XeK,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),XeK,XeK⟩⟩,⟨⟨Xgv,(zp true [14,62] [32] 0 1 (by decide)),Xgv,Xgv⟩,⟨(R u23 XaF 23),(zp true [14,38,62] [] 0 0 (by decide)),(R u23 XaF 23),(R u23 XaF 23)⟩,⟨Xsg,(R (zp false [29,51] [40] 1 0 (by decide)) u30 30),Xsg,Xsg⟩,⟨XkN,(zp false [17,24,53] [] 0 0 (by decide)),XkN,XkN⟩⟩,⟨⟨(R u72 Xsh 72),(zp true [31,61] [16] 0 0 (by decide)),(R u72 Xsh 72),(R u72 Xsh 72)⟩,⟨Xcd,Xwx,Xcd,Xcd⟩,⟨(R u109 Xsi 109),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),(R u109 Xsi 109),(R u109 Xsi 109)⟩,⟨(R XeN u128 128),(R (zp false [20,29,51] [] 0 0 (by decide)) u30 30),(R XeN u128 128),(R XeN u128 128)⟩⟩,⟨⟨(R u76 (R u72 Xdm 72) 76),(zp true [61,62] [32] 0 1 (by decide)),(R u76 (R u72 Xdm 72) 76),(R u76 (R u72 Xdm 72) 76)⟩,⟨Xsj,(zp true [25,61,62] [] 0 0 (by decide)),Xsj,Xsj⟩,⟨Xfy,(R (zp false [6,29,51] [] 0 0 (by decide)) u30 30),Xfy,Xfy⟩,⟨XkQ,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u30 30) u92 92),XkQ,XkQ⟩⟩⟩,⟨⟨⟨Xsk,Xyj,Xsk,Xsk⟩,⟨(R (R Xaf u87 87) u93 93),(zp true [14,19,25] [] 0 0 (by decide)),(R (R Xaf u87 87) u93 93),(R (R Xaf u87 87) u93 93)⟩,⟨XgU,(zp false [5,9] [40] 1 0 (by decide)),XgU,XgU⟩,⟨(R u56 XhN 56),(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),(R u56 XhN 56),(R u56 XhN 56)⟩⟩,⟨⟨(R Xjy u8 8),XvR,(R Xjy u8 8),(R Xjy u8 8)⟩,⟨(R u72 Xao 72),(zp true [19,21,41] [] 0 0 (by decide)),(R u72 Xao 72),(R u72 Xao 72)⟩,⟨(R u107 (R u76 Xsl 76) 107),(R (R (zp false [57,63] [46] 0 1 (by decide)) u64 64) u128 128),(R u107 (R u76 Xsl 76) 107),(R u107 (R u76 Xsl 76) 107)⟩,⟨(R Xff u64 64),(R (zp false [17,29,57] [] 0 0 (by decide)) u30 30),(R Xff u64 64),(R Xff u64 64)⟩⟩,⟨⟨(R u76 XiI 76),(R (zp true [35,62] [32] 0 1 (by decide)) u100 100),(R u76 XiI 76),(R u76 XiI 76)⟩,⟨(R (R XbM u78 78) u93 93),(zp true [21,37,47] [] 0 0 (by decide)),(R (R XbM u78 78) u93 93),(R (R XbM u78 78) u93 93)⟩,⟨Xsm,(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u128 128),Xsm,Xsm⟩,⟨Xdy,(R (R (zp false [20,57,63] [] 0 0 (by decide)) u64 64) u128 128),Xdy,Xdy⟩⟩,⟨⟨XaB,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u100 100),XaB,XaB⟩,⟨Xsn,(zp true [31,38,59] [] 0 0 (by decide)),Xsn,Xsn⟩,⟨(R Xir u120 120),(R (R (zp false [9,17,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xir u120 120),(R Xir u120 120)⟩,⟨Xso,(R (zp false [29,33,54] [] 0 0 (by decide)) u30 30),Xso,Xso⟩⟩⟩,⟨⟨⟨XhO,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),XhO,XhO⟩,⟨Xdc,(zp true [14,21,62] [] 0 0 (by decide)),Xdc,Xdc⟩,⟨(R u72 Xib 72),XxF,(R u72 Xib 72),(R u72 Xib 72)⟩,⟨Xsp,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Xsp,Xsp⟩⟩,⟨⟨(R u72 XgZ 72),Xyr,(R u72 XgZ 72),(R u72 XgZ 72)⟩,⟨Xsq,XvP,Xsq,Xsq⟩,⟨Xez,(zp false [3,17,51] [] 0 0 (by decide)),Xez,Xez⟩,⟨XeL,(zp false [18,23,39] [] 0 0 (by decide)),XeL,XeL⟩⟩,⟨⟨XdY,(zp true [38,47] [32] 0 0 (by decide)),XdY,XdY⟩,⟨(R u91 Xsr 91),(zp true [21,61,62] [] 0 0 (by decide)),(R u91 Xsr 91),(R u91 Xsr 91)⟩,⟨(R u113 Xhc 113),(R (R (zp false [5,24,63] [] 0 0 (by decide)) u64 64) u128 128),(R u113 Xhc 113),(R u113 Xhc 113)⟩,⟨Xio,(R Xyw u30 30),Xio,Xio⟩⟩,⟨⟨(R u91 Xss 91),(R XxY u78 78),(R u91 Xss 91),(R u91 Xss 91)⟩,⟨Xfu,(R (zp true [35,37,62] [] 0 0 (by decide)) u100 100),Xfu,Xfu⟩,⟨Xhy,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Xhy,Xhy⟩,⟨Xst,(zp false [30,39,54] [] 0 0 (by decide)),Xst,Xst⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Xsu 72) 76),(R XuP u78 78),(R u76 (R u72 Xsu 72) 76),(R u76 (R u72 Xsu 72) 76)⟩,⟨Xcf,XxV,Xcf,Xcf⟩,⟨Xfp,(R XxW u92 92),Xfp,Xfp⟩,⟨Xgu,(zp false [17,20,24] [] 0 0 (by decide)),Xgu,Xgu⟩⟩,⟨⟨(R u72 XdQ 72),(R (zp true [31,35] [32] 0 0 (by decide)) u100 100),(R u72 XdQ 72),(R u72 XdQ 72)⟩,⟨(R Xsv u92 92),XuR,(R Xsv u92 92),(R Xsv u92 92)⟩,⟨Xhx,(R (zp false [3,29,33] [] 0 0 (by decide)) u30 30),Xhx,Xhx⟩,⟨(R Xfn u128 128),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),(R Xfn u128 128),(R Xfn u128 128)⟩⟩,⟨⟨(R XeW u16 16),(zp true [47,59] [32] 0 0 (by decide)),(R XeW u16 16),(R XeW u16 16)⟩,⟨(R Xsw u92 92),(zp true [25,37,61] [] 0 0 (by decide)),(R Xsw u92 92),(R Xsw u92 92)⟩,⟨Xsx,(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xsx,Xsx⟩,⟨XjT,(R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u128 128),XjT,XjT⟩⟩,⟨⟨XbD,(R Xum u78 78),XbD,XbD⟩,⟨Xsy,(zp true [37,41,61] [] 0 0 (by decide)),Xsy,Xsy⟩,⟨Xkt,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Xkt,Xkt⟩,⟨Xij,(R (R (zp false [39,53,63] [] 0 0 (by decide)) u64 64) u128 128),Xij,Xij⟩⟩⟩⟩,⟨⟨⟨⟨Xsz,(zb 57 5 (by decide)),Xsz,Xsz⟩,⟨(R XsA u92 92),(R Xwh u78 78),(R XsA u92 92),(R XsA u92 92)⟩,⟨XsB,(zp true [41,59,61] [] 0 0 (by decide)),XsB,XsB⟩,⟨(R (R XsC u87 87) u120 120),(R (R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R (R XsC u87 87) u120 120),(R (R XsC u87 87) u120 120)⟩⟩,⟨⟨Xfa,(zp true [19,21] [32] 0 1 (by decide)),Xfa,Xfa⟩,⟨(R u23 XsD 23),XyC,(R u23 XsD 23),(R u23 XsD 23)⟩,⟨Xgl,(R (R (R XwY u30 30) u64 64) u128 128),Xgl,Xgl⟩,⟨Xjx,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Xjx,Xjx⟩⟩,⟨⟨Xih,(zp true [31,62] [16] 1 0 (by decide)),Xih,Xih⟩,⟨(R u29 XsE 29),XvC,(R u29 XsE 29),(R u29 XsE 29)⟩,⟨XsF,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),XsF,XsF⟩,⟨XsG,(R (R (R XwQ u30 30) u64 64) u128 128),XsG,XsG⟩⟩,⟨⟨(R u49 Xah 49),(R Xvt u78 78),(R u49 Xah 49),(R u49 Xah 49)⟩,⟨(R XsH u100 100),(R (zp true [31,35,47] [] 0 0 (by decide)) u100 100),(R XsH u100 100),(R XsH u100 100)⟩,⟨(R u56 XsI 56),(R (R (R Xxs u30 30) u64 64) u128 128),(R u56 XsI 56),(R u56 XsI 56)⟩,⟨XhC,(R (R (R (R Xvs u30 30) u64 64) u92 92) u128 128),XhC,XhC⟩⟩⟩,⟨⟨⟨XsJ,XvZ,XsJ,XsJ⟩,⟨XsK,Xur,XsK,XsK⟩,⟨XdK,(R (zp false [5,29] [40] 1 0 (by decide)) u30 30),XdK,XdK⟩,⟨(R (R u56 XsL 56) u64 64),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u30 30),(R (R u56 XsL 56) u64 64),(R (R u56 XsL 56) u64 64)⟩⟩,⟨⟨(R u72 Xia 72),(R (zp true [21,35] [32] 0 1 (by decide)) u100 100),(R u72 Xia 72),(R u72 Xia 72)⟩,⟨XbR,(zp true [19,21,62] [] 0 0 (by decide)),XbR,XbR⟩,⟨XkF,(zp false [3,5,51] [] 0 0 (by decide)),XkF,XkF⟩,⟨(R (R XgY u92 92) u128 128),(R (R (zp false [17,39,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R XgY u92 92) u128 128),(R (R XgY u92 92) u128 128)⟩⟩,⟨⟨Xfw,(zp true [37,47] [16] 0 0 (by decide)),Xfw,Xfw⟩,⟨Xbh,(zp true [21,38,47] [] 0 0 (by decide)),Xbh,Xbh⟩,⟨XsM,(zp false [5,20,24] [] 0 0 (by decide)),XsM,XsM⟩,⟨Xjn,(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u128 128),Xjn,Xjn⟩⟩,⟨⟨XsN,(R Xxn u78 78),XsN,XsN⟩,⟨XsO,XuF,XsO,XsO⟩,⟨(R (R XsP u100 100) u120 120),(R (R (zp false [9,20,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R XsP u100 100) u120 120),(R (R XsP u100 100) u120 120)⟩,⟨XsQ,(R (zp false [29,39,54] [] 0 0 (by decide)) u30 30),XsQ,XsQ⟩⟩⟩,⟨⟨⟨XsR,(R XwI u78 78),XsR,XsR⟩,⟨XsS,(zp true [14,25,41] [] 0 0 (by decide)),XsS,XsS⟩,⟨(R u45 XgC 45),(zp false [17,30] [46] 0 1 (by decide)),(R u45 XgC 45),(R u45 XgC 45)⟩,⟨Xfz,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),Xfz,Xfz⟩⟩,⟨⟨XsT,(zp true [25,41] [32] 0 1 (by decide)),XsT,XsT⟩,⟨(R Xda u30 30),(R (zp true [19,35,37] [] 0 0 (by decide)) u100 100),(R Xda u30 30),(R Xda u30 30)⟩,⟨Xkm,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Xkm,Xkm⟩,⟨Xfl,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Xfl,Xfl⟩⟩,⟨⟨XsU,(zp true [38,61] [32] 0 1 (by decide)),XsU,XsU⟩,⟨XsV,XtG,XsV,XsV⟩,⟨XkX,(R (zp false [5,29,33] [] 0 0 (by decide)) u30 30),XkX,XkX⟩,⟨XsW,(R (R (zp false [23,30,63] [] 0 0 (by decide)) u64 64) u128 128),XsW,XsW⟩⟩,⟨⟨XsX,(R Xxa u78 78),XsX,XsX⟩,⟨XdW,(R (zp true [35,41,59] [] 0 0 (by decide)) u100 100),XdW,XdW⟩,⟨(R u56 XsY 56),(R (zp false [9,29,57] [] 0 0 (by decide)) u30 30),(R u56 XsY 56),(R u56 XsY 56)⟩,⟨Xdt,(zp false [33,39,51] [] 0 0 (by decide)),Xdt,Xdt⟩⟩⟩,⟨⟨⟨(R u72 XsZ 72),(R XtU u78 78),(R u72 XsZ 72),(R u72 XsZ 72)⟩,⟨XbB,(R (zp true [14,35,47] [] 0 0 (by decide)) u100 100),XbB,XbB⟩,⟨Xta,(zp false [23,51] [40] 1 0 (by decide)),Xta,Xta⟩,⟨Xko,(zp false [17,20,57] [] 0 0 (by decide)),Xko,Xko⟩⟩,⟨⟨(R u72 Xtb 72),(zp true [31,38] [16] 0 0 (by decide)),(R u72 Xtb 72),(R u72 Xtb 72)⟩,⟨(R Xtc u92 92),(zp true [19,47,59] [] 0 0 (by decide)),(R Xtc u92 92),(R Xtc u92 92)⟩,⟨XhX,(R (R (R Xvj u30 30) u64 64) u128 128),XhX,XhX⟩,⟨Xtd,(zp false [20,23,51] [] 0 0 (by decide)),Xtd,Xtd⟩⟩,⟨⟨Xte,(zp true [47,61] [32] 0 0 (by decide)),Xte,Xte⟩,⟨(R (R Xtf u92 92) u128 128),(zp true [25,38,59] [] 0 0 (by decide)),(R (R Xtf u92 92) u128 128),(R (R Xtf u92 92) u128 128)⟩,⟨Xkg,(R Xya u30 30),Xkg,Xkg⟩,⟨Xtg,(R (R (R (zp false [24,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),Xtg,Xtg⟩⟩,⟨⟨Xad,(R (R (zp true [13,35,38] [] 0 0 (by decide)) u78 78) u100 100),Xad,Xad⟩,⟨Xth,(zp true [37,47,62] [] 0 0 (by decide)),Xth,Xth⟩,⟨(R XkS u120 120),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),(R XkS u120 120),(R XkS u120 120)⟩,⟨Xti,(R (R (zp false [51,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xti,Xti⟩⟩⟩⟩,⟨⟨⟨⟨Xtj,Xuc,Xtj,Xtj⟩,⟨(R u29 (R u23 Xca 23) 29),(R XuZ u78 78),(R u29 (R u23 Xca 23) 29),(R u29 (R u23 Xca 23) 29)⟩,⟨XeC,XtP,XeC,XeC⟩,⟨(R u56 Xjc 56),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R u56 Xjc 56),(R u56 Xjc 56)⟩⟩,⟨⟨Xtk,(zp true [19,47] [16] 0 0 (by decide)),Xtk,Xtk⟩,⟨(R u56 (R u23 Xct 23) 56),(zp true [14,59,61] [] 0 0 (by decide)),(R u56 (R u23 Xct 23) 56),(R u56 (R u23 Xct 23) 56)⟩,⟨XeP,(R (R (zp false [33,63] [40] 0 0 (by decide)) u64 64) u128 128),XeP,XeP⟩,⟨(R u107 (R u91 XhZ 91) 107),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R u107 (R u91 XhZ 91) 107),(R u107 (R u91 XhZ 91) 107)⟩⟩,⟨⟨Xtl,(R (zp true [35,41] [32] 0 1 (by decide)) u100 100),Xtl,Xtl⟩,⟨(R (R u29 Xdd 29) u30 30),XvT,(R (R u29 Xdd 29) u30 30),(R (R u29 Xdd 29) u30 30)⟩,⟨(R (R XhD u16 16) u64 64),(zp false [5,17,20] [] 0 0 (by decide)),(R (R XhD u16 16) u64 64),(R (R XhD u16 16) u64 64)⟩,⟨Xla,(zp false [20,39,54] [] 0 0 (by decide)),Xla,Xla⟩⟩,⟨⟨(R u113 Xcz 113),(R XxU u78 78),(R u113 Xcz 113),(R u113 Xcz 113)⟩,⟨Xfm,(zp true [31,37,38] [] 0 0 (by decide)),Xfm,Xfm⟩,⟨(R u56 Xtm 56),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u56 Xtm 56),(R u56 Xtm 56)⟩,⟨Xge,(R (R (R (zp false [27,51,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),Xge,Xge⟩⟩⟩,⟨⟨⟨Xtn,Xvg,Xtn,Xtn⟩,⟨XcH,(zp true [14,21,25] [] 0 0 (by decide)),XcH,XcH⟩,⟨Xto,(R (R (zp false [6,63] [46] 0 1 (by decide)) u64 64) u128 128),Xto,Xto⟩,⟨Xtp,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u30 30),Xtp,Xtp⟩⟩,⟨⟨(R XgB u78 78),(zp true [21,59] [32] 0 1 (by decide)),(R XgB u78 78),(R XgB u78 78)⟩,⟨(R Xbm u93 93),(zp true [19,25,47] [] 0 0 (by decide)),(R Xbm u93 93),(R Xbm u93 93)⟩,⟨Xhr,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Xhr,Xhr⟩,⟨XfL,(R (R (zp false [17,53,63] [] 0 0 (by decide)) u64 64) u128 128),XfL,XfL⟩⟩,⟨⟨(R u76 Xtq 76),(zp true [37,61] [16] 1 0 (by decide)),(R u76 Xtq 76),(R u76 Xtq 76)⟩,⟨(R u23 Xbr 23),Xyt,(R u23 Xbr 23),(R u23 Xbr 23)⟩,⟨XeJ,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u128 128),XeJ,XeJ⟩,⟨Xtr,(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),Xtr,Xtr⟩⟩,⟨⟨XaL,(R XtR u78 78),XaL,XaL⟩,⟨Xts,XtK,Xts,Xts⟩,⟨XeY,(zp false [9,23,53] [] 0 0 (by decide)),XeY,XeY⟩,⟨Xtt,(R (R (R XvJ u30 30) u64 64) u128 128),Xtt,Xtt⟩⟩⟩,⟨⟨⟨Xim,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Xim,Xim⟩,⟨Xas,(zp true [14,25,62] [] 0 0 (by decide)),Xas,Xas⟩,⟨(R u109 Xha 109),(R (R (zp false [17,63] [46] 0 1 (by decide)) u64 64) u128 128),(R u109 Xha 109),(R u109 Xha 109)⟩,⟨Xtu,(zp false [17,18,23] [] 0 0 (by decide)),Xtu,Xtu⟩⟩,⟨⟨(R u72 XkU 72),(zp true [25,47] [32] 0 1 (by decide)),(R u72 XkU 72),(R u72 XkU 72)⟩,⟨XaU,(R (zp true [19,35,61] [] 0 0 (by decide)) u100 100),XaU,XaU⟩,⟨Xtv,(zp false [3,20,23] [] 0 0 (by decide)),Xtv,Xtv⟩,⟨(R (R Xjd u30 30) u64 64),(R (zp false [18,29,30] [] 0 0 (by decide)) u30 30),(R (R Xjd u30 30) u64 64),(R (R Xjd u30 30) u64 64)⟩⟩,⟨⟨(R (R Xtw u16 16) u30 30),(zp true [41,47] [32] 0 0 (by decide)),(R (R Xtw u16 16) u30 30),(R (R Xtw u16 16) u30 30)⟩,⟨(R (R (R Xaw u16 16) u30 30) u64 64),(zp true [25,31,62] [] 0 0 (by decide)),(R (R (R Xaw u16 16) u30 30) u64 64),(R (R (R Xaw u16 16) u30 30) u64 64)⟩,⟨Xhl,(R (R (R XwL u30 30) u64 64) u128 128),Xhl,Xhl⟩,⟨Xtx,(zp false [23,39,54] [] 0 0 (by decide)),Xtx,Xtx⟩⟩,⟨⟨XcM,(R Xwd u78 78),XcM,XcM⟩,⟨Xty,(R (zp true [35,47,61] [] 0 0 (by decide)) u100 100),Xty,Xty⟩,⟨(R u56 Xeg 56),(R (R (zp false [9,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R u56 Xeg 56),(R u56 Xeg 56)⟩,⟨Xji,(R (R (zp false [33,53,63] [] 0 0 (by decide)) u64 64) u128 128),Xji,Xji⟩⟩⟩,⟨⟨⟨Xhu,Xul,Xhu,Xhu⟩,⟨(R u23 XaZ 23),Xuw,(R u23 XaZ 23),(R u23 XaZ 23)⟩,⟨XdR,(R (R (zp false [24,63] [46] 0 1 (by decide)) u64 64) u128 128),XdR,XdR⟩,⟨Xtz,(R XtH u30 30),Xtz,Xtz⟩⟩,⟨⟨(R u72 XtA 72),Xxt,(R u72 XtA 72),(R u72 XtA 72)⟩,⟨(R (R u91 (R XtB u75 75) 91) u92 92),(zp true [19,59,62] [] 0 0 (by decide)),(R (R u91 (R XtB u75 75) 91) u92 92),(R (R u91 (R XtB u75 75) 91) u92 92)⟩,⟨XjU,(R (R (zp false [3,53,63] [] 0 0 (by decide)) u64 64) u128 128),XjU,XjU⟩,⟨(R XdP u64 64),(R Xup u30 30),(R XdP u64 64),(R XdP u64 64)⟩⟩,⟨⟨(R XtC u75 75),(zp true [47,62] [32] 0 0 (by decide)),(R XtC u75 75),(R XtC u75 75)⟩,⟨(R u113 Xcj 113),(zp true [25,41,59] [] 0 0 (by decide)),(R u113 Xcj 113),(R u113 Xcj 113)⟩,⟨XtD,(R XvQ u30 30),XtD,XtD⟩,⟨Xkr,(R (R (R Xwp u30 30) u64 64) u128 128),Xkr,Xkr⟩⟩,⟨⟨XtE,(R (R (zp true [13,35,61] [] 0 0 (by decide)) u78 78) u100 100),XtE,XtE⟩,⟨XtF,XxR,XtF,XtF⟩,⟨XjC,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),XjC,XjC⟩,(zb 51 4 (by decide))⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
