import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s18531 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136350985551916) (lf 57349) (lf 57349)) (node (lf 130304812884139) (lf 12617859114) (lf 130304812884139) (lf 130304812884139)) (lf 1777865) (lf 3350935)) (node (node (lf 13624500363) (lf 138551887888456) (lf 13624500363) (lf 13624500363)) (lf 9224227823600260169882) (lf 16443547845) (lf 3359063)) (node (node (lf 14295408787) (lf 6493884492663606050824) (lf 14295408787) (lf 14295408787)) (lf 44535120437257) (lf 1135039063399415980) (lf 138548129792016)) (node (node (lf 126455112851590) (lf 90169885884436) (lf 126455112851590) (lf 126455112851590)) (lf 62127843385361) (lf 1135043461982748884) (lf 9150485867354883948574))) (node (node (node (lf 2483200005) (lf 1835104) (lf 2483200005) (lf 2483200005)) (node (lf 62125695672361) (lf 134152230699056) (lf 62125695672361) (lf 62125695672361)) (lf 1663131) (lf 3473695)) (node (node (lf 43432789811215) (lf 138555109113976) (lf 43432789811215) (lf 43432789811215)) (lf 4228341791) (lf 15503777959) (lf 3309923)) (node (node (lf 1319049) (lf 96766150443016) (lf 1319049) (lf 1319049)) (lf 8560262142083443769540) (lf 1974385) (lf 9371954874934276915216)) (node (node (lf 92919941079177) (lf 855781796473192498) (lf 92919941079177) (lf 92919941079177)) (lf 1745107) (lf 16712130805) (lf 9372062969021915398174))) (node (node (node (lf 2617368583) (lf 136352864600136) (lf 2617368583) (lf 2617368583)) (node (lf 106114751766673) (lf 127556100358206) (lf 106114751766673) (lf 106114751766673)) (lf 1585320401457315920) (lf 3309867)) (node (node (lf 44531361898505) (lf 8855446071655795523656) (lf 44531361898505) (lf 44531361898505)) (lf 175926223028272) (lf 9150634525732254580904) (lf 3449251)) (node (node (lf 1302559) (lf 6493992581253686394892) (lf 1302559) (lf 1302559)) (lf 1495254455284219916) (lf 132507191877809) (lf 9150359766565317345310)) (node (node (lf 128104984289417) (lf 91270471270436) (lf 128104984289417) (lf 128104984289417)) (lf 729111) (lf 17114816699) (lf 116559507521576))) (node (node (node (lf 13490004103) (lf 109963645616186) (lf 13490004103) (lf 13490004103)) (lf 4228276263) (lf 1990891) (lf 3408201)) (node (node (lf 97316510998665) (lf 1044957720103157796) (lf 97316510998665) (lf 97316510998665)) (lf 125908377215173) (lf 1941613) (lf 86871082516496)) (node (node (lf 123708011454623) (lf 846774595876175884) (lf 123708011454623) (lf 123708011454623)) (lf 1712209) (lf 2007157) (lf 123155906297886)) (node (node (lf 26941055131661) (lf 104464611000356) (lf 26941055131661) (lf 26941055131661)) (lf 9076798002143725928598) (lf 9335178535360133824700) (lf 9150539916047970631720)))) (node (node (node (node (lf 1106053) (lf 136350985551916) (lf 1106053) (lf 1106053)) (node (lf 130304007577741) (lf 134151828045866) (lf 130304007577741) (lf 130304007577741)) (lf 1007643) (lf 3293455)) (node (node (lf 139277) (lf 139651802185806) (lf 139277) (lf 139277)) (lf 139101174472877) (lf 1892455) (lf 3391835)) (node (node (lf 253975) (lf 792721504474628104) (lf 253975) (lf 253975)) (lf 99135164195684672269221896) (lf 69826572574799) (lf 109960827043856)) (node (node (lf 26940786663461) (lf 792723705108496420) (lf 26940786663461) (lf 26940786663461)) (lf 132506252353743) (lf 1040503) (lf 9298086841542593069086))) (node (node (node (lf 11074084997) (lf 2080894) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446953) (lf 12617924658) (lf 62126769446953) (lf 62126769446953)) (lf 16980386013) (lf 3195173)) (node (node (lf 87420906365063) (lf 9371900854828492554298) (lf 87420906365063) (lf 87420906365063)) (lf 106115691405471) (lf 66528037642281) (lf 3228009)) (node (node (lf 253979) (lf 114358336749576) (lf 253979) (lf 253979)) (lf 8560262142083443769480) (lf 62129856913457) (lf 92369580261406)) (node (node (lf 128104984289447) (lf 127555966599272) (lf 128104984289447) (lf 128104984289447)) (lf 64327135043605) (lf 1121531563521933528) (lf 1376296))) (node (node (node (lf 11208351879) (lf 131955220676686) (lf 11208351879) (lf 11208351879)) (node (lf 132504104607913) (lf 129757942218856) (lf 132504104607913) (lf 132504104607913)) (lf 1013431976714764496) (lf 3244337)) (node (node (lf 44533509398541) (lf 9298239990318203011150) (lf 44533509398541) (lf 44533509398541)) (lf 106115691421873) (lf 7315742763) (lf 3375485)) (node (node (lf 86441664369572064459407374) (lf 90169349013516) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 61028331806735) (lf 132506789224625) (lf 109961766567966)) (node (node (lf 1342104577746755594) (lf 8707628904894762926116) (lf 1342104577746755594) (lf 1342104577746755594)) (lf 581655) (lf 2072701) (lf 138549740404776))) (node (node (node (lf 13490266249) (lf 136351925076026) (lf 13490266249) (lf 13490266249)) (lf 34638576115755) (lf 7047258181) (lf 3457357)) (node (node (lf 114910844690577) (lf 14966718512) (lf 114910844690577) (lf 114910844690577)) (lf 125357748953220) (lf 7584194605) (lf 92368640737296)) (node (node (lf 123708011454609) (lf 1044938477039058956) (lf 123708011454609) (lf 123708011454609)) (lf 5436465169) (lf 66528306045013) (lf 139648580960286)) (node (node (lf 59926403964941) (lf 134151425392676) (lf 59926403964941) (lf 59926403964941)) (lf 8120901717) (lf 14093884496544902398014) (lf 9371954888128416448552)))) (node (node (node (node (lf 1204359) (lf 8855337969871575646252) (lf 1204359) (lf 1204359)) (node (lf 130304812884109) (lf 12617908272) (lf 130304812884109) (lf 130304812884109)) (lf 1810635) (lf 3375389)) (node (node (lf 95117487743109) (lf 139652204838996) (lf 95117487743109) (lf 95117487743109)) (lf 138551351550124) (lf 16040927463) (lf 3375457)) (node (node (lf 10671546515) (lf 6493992579054663139336) (lf 10671546515) (lf 10671546515)) (lf 114912455614601) (lf 132507192058063) (lf 136349106503696)) (node (node (lf 57727649128487) (lf 103365234393126) (lf 57727649128487) (lf 57727649128487)) (lf 123709085524113) (lf 17114783987) (lf 9298113863140357341214))) (node (node (node (lf 13221601413) (lf 113262583201856) (lf 13221601413) (lf 13221601413)) (node (lf 11216124835161333661736) (lf 13154877508) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 778319) (lf 3162407)) (node (node (lf 927820697673220230) (lf 9372026955618059157562) (lf 927820697673220230) (lf 927820697673220230)) (lf 105565935583390) (lf 108807456308923179341512744) (lf 3162479)) (node (node (lf 10671579275) (lf 738678309214519308) (lf 10671579275) (lf 10671579275)) (lf 614411) (lf 62129722499121) (lf 7822176178857304195102)) (node (node (lf 11879653541) (lf 1062953976402378814) (lf 11879653541) (lf 11879653541)) (lf 134704470204565) (lf 8389615675) (lf 123156577386536))) (node (node (node (lf 7305658333200028598407) (lf 139652204838996) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1080961228892078224) (lf 1013431976446263456) (lf 3375425)) (node (node (lf 79724190736521) (lf 9298276022413756923988) (lf 79724190736521) (lf 79724190736521)) (lf 106115691323553) (lf 15906726091) (lf 3506557)) (node (node (lf 8191210140627843104910) (lf 6567806579146423091212) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 100949364644900102929432590) (lf 1085498367650955440) (lf 136350046027806)) (node (node (lf 129205167038635) (lf 8707655926492527198244) (lf 129205167038635) (lf 129205167038635)) (lf 1777863) (lf 208915598835820) (lf 8265006128515753967656))) (node (node (node (lf 2885804043) (lf 113262583201856) (lf 2885804043) (lf 2885804043)) (lf 103916399583387) (lf 6778560549) (lf 3440975)) (node (node (lf 7674638256168252833928) (lf 14161526846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 6912811079) (lf 132507057873069) (lf 8855193839290336739344)) (node (node (lf 94569275629700) (lf 104463000387596) (lf 94569275629700) (lf 94569275629700)) (lf 6510223433) (lf 139104933028069) (lf 9371783745845017919518)) (node (node (lf 59926403915789) (lf 12617826342) (lf 59926403915789) (lf 59926403915789)) (lf 15101272277) (lf 140204310388927) (lf 9372062974519473537064)))) (node (node (node (node (lf 2483101701) (lf 1572928) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486540) (lf 107763951239216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1826971) (lf 3490077)) (node (node (lf 94567664820362) (lf 139653010145376) (lf 94567664820362) (lf 94567664820362)) (lf 69823350956091) (lf 16577847527) (lf 3490145)) (node (node (lf 1237129) (lf 8560036922513145774088) (lf 1237129) (lf 1237129)) (lf 128106595131529) (lf 1080995317913796814) (lf 9150422809263519252496)) (node (node (lf 57727112224777) (lf 11409817642) (lf 57727112224777) (lf 57727112224777)) (lf 1008921229322158224) (lf 13872496543863466164312) (lf 9150666011339979096094))) (node (node (node (lf 7231862348606289805445) (lf 136352327729216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 91882494649641645356941328) (lf 1099008064067895404) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1827023) (lf 3326247)) (node (node (lf 1187857) (lf 9298239982621621616704) (lf 1187857) (lf 1187857)) (lf 1581121) (lf 136905372803273) (lf 3252619)) (node (node (lf 156132396138508) (lf 1062937482385784844) (lf 156132396138508) (lf 156132396138508)) (lf 7315529741) (lf 132507192107217) (lf 9297915704756752678942)) (node (node (lf 15637749925) (lf 15973220462) (lf 15637749925) (lf 15637749925)) (lf 9002984002601856041108) (lf 16980599019) (lf 102265856147496))) (node (node (node (lf 79791760605864921497911300) (lf 139653010145376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1466419) (lf 1925349) (lf 3506497)) (node (node (lf 88520417992841) (lf 1044957718224109576) (lf 88520417992841) (lf 88520417992841)) (lf 12953460897) (lf 16040943787) (lf 3473791)) (node (node (lf 12953329823) (lf 846773496364531724) (lf 12953329823) (lf 12953329823)) (lf 8781650092566125297862) (lf 16443662515) (lf 105563719991326)) (node (node (lf 1053944578930204810) (lf 1044938478649671716) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 1827015) (lf 1139548161054703836) (lf 8265069178910537269288))) (node (node (node (lf 13624254603) (lf 138551351017536) (lf 13624254603) (lf 13624254603)) (lf 9224227824150620029098) (lf 15638241445) (lf 3391829)) (node (node (lf 12013723795) (lf 15973736558) (lf 12013723795) (lf 12013723795)) (lf 13490512007) (lf 139104396091565) (lf 105562780467216)) (node (node (lf 125355869642884) (lf 129751768203276) (lf 125355869642884) (lf 125355869642884)) (lf 6510223377) (lf 1135043461982863588) (lf 9150449838557864919070)) (node (node (lf 103915460059301) (lf 8707655929791062081578) (lf 103915460059301) (lf 103915460059301)) (lf 15101272265) (lf 1148553160883421374) (lf 113261241024556))))) (node (node (node (node (node (lf 90117) (lf 138550008840236) (lf 90117) (lf 90117)) (node (lf 130303739125901) (lf 8781505956480817807402) (lf 130303739125901) (lf 130303739125901)) (lf 2040025) (lf 3227913)) (node (node (lf 1155085) (lf 139651399532616) (lf 1155085) (lf 1155085)) (lf 106115557187757) (lf 16443547813) (lf 3408215)) (node (node (lf 14295408773) (lf 846753704886501384) (lf 14295408773) (lf 14295408773)) (lf 57729259970569) (lf 1135037413930598572) (lf 139647641436176)) (node (node (lf 126455112851590) (lf 93468420816916) (lf 126455112851590) (lf 126455112851590)) (lf 62128917192721) (lf 2023543) (lf 9298059819944828796958))) (node (node (node (lf 4630814725) (lf 1966192) (lf 4630814725) (lf 4630814725)) (node (lf 35737416605713) (lf 882808893003563058) (lf 35737416605713) (lf 35737416605713)) (lf 2056347) (lf 3490079)) (node (node (lf 43432789794823) (lf 139654620758136) (lf 43432789794823) (lf 43432789794823)) (lf 8523341883) (lf 9076870068535266164902) (lf 3342691)) (node (node (lf 1777825) (lf 12617580552) (lf 1777825) (lf 1777825)) (lf 7969930299079227113608) (lf 62129856946281) (lf 9298239956233342550032)) (node (node (lf 128104447402149) (lf 1062947379332612146) (lf 128104447402149) (lf 128104447402149)) (lf 1990867) (lf 16712130793) (lf 9372080983420424912926))) (node (node (node (lf 9597689991) (lf 138551887888456) (lf 9597689991) (lf 9597689991)) (node (lf 132504104607917) (lf 130854635290686) (lf 132504104607917) (lf 132504104607917)) (lf 193520556818520) (lf 3326251)) (node (node (lf 44533509398543) (lf 9298239987019668127816) (lf 44533509398543) (lf 44533509398543)) (lf 175926223028272) (lf 9150666052579047833768) (lf 3506553)) (node (node (lf 10551960965571011592206) (lf 6567779557548658819084) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1495254455284170764) (lf 132507057856721) (lf 1294366)) (node (node (lf 15637749897) (lf 6494019616045590200356) (lf 15637749897) (lf 15637749897)) (lf 679959) (lf 16846315707) (lf 123156577386536))) (node (node (node (lf 9731907717) (lf 113262180548666) (lf 9731907717) (lf 9731907717)) (lf 1581225) (lf 133056612319460) (lf 3424585)) (node (node (lf 114908697043081) (lf 1004399485067329574) (lf 114908697043081) (lf 114908697043081)) (lf 117111478853765) (lf 7584194667) (lf 6862900443329807499280)) (node (node (lf 12953329809) (lf 8707664920497642422284) (lf 12953329809) (lf 12953329809)) (lf 5436465225) (lf 68727597867123) (lf 131951999451166)) (node (node (lf 59926672416811) (lf 107763145932836) (lf 59926672416811) (lf 59926672416811)) (lf 1777753) (lf 1139544861982818492) (lf 8855446054063609479208)))) (node (node (node (node (lf 1138821) (lf 138550008840236) (lf 1138821) (lf 1138821)) (node (lf 103915460010125) (lf 936852088397889584) (lf 103915460010125) (lf 103915460010125)) (lf 12765696389844098957338) (lf 3457297)) (node (node (lf 3020038157) (lf 131955623329876) (lf 3020038157) (lf 3020038157)) (lf 105565801365676) (lf 7449944167) (lf 3490139)) (node (node (lf 1237139) (lf 103364831543304) (lf 1237139) (lf 1237139)) (lf 114912455614661) (lf 13503521126143666995278) (lf 113259361976336)) (node (node (lf 22542605918217) (lf 103365100175396) (lf 22542605918217) (lf 22542605918217)) (lf 123709085573265) (lf 16712130803) (lf 8265096195010743402526))) (node (node (node (lf 13221568645) (lf 123157785346106) (lf 13221568645) (lf 13221568645)) (node (lf 62125695639569) (lf 127555295051826) (lf 62125695639569) (lf 62125695639569)) (lf 16980353237) (lf 3227941)) (node (node (lf 113809185431687) (lf 8855446063959214129210) (lf 113809185431687) (lf 113809185431687)) (lf 140200686117051) (lf 62129453998121) (lf 3309929)) (node (node (lf 483355) (lf 127552476479496) (lf 483355) (lf 483355)) (lf 8560262142083443753096) (lf 62129856716849) (lf 92369580261406)) (node (node (lf 11342766217) (lf 129754989854828) (lf 11342766217) (lf 11342766217)) (lf 12544308436063486623812) (lf 2056315) (lf 102265856147496))) (node (node (node (lf 13355835527) (lf 123159530176596) (lf 13355835527) (lf 13355835527)) (node (lf 132503030800529) (lf 134155988795496) (lf 132503030800529) (lf 132503030800529)) (lf 8302034753247350751392) (lf 3309873)) (node (node (lf 44533509398537) (lf 9298276019115222040654) (lf 44533509398537) (lf 44533509398537)) (lf 106115691421857) (lf 7449960491) (lf 3391869)) (node (node (lf 105014166282383) (lf 6494001588452941152268) (lf 105014166282383) (lf 105014166282383)) (lf 100949364644900102929465414) (lf 1085498367919587536) (lf 116558836432926)) (node (node (lf 1342130966965354539) (lf 93469494558756) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 974871) (lf 1711436586065756268) (lf 139649252048936))) (node (node (node (lf 7379454313395251101828) (lf 138550948364346) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11585104751532957843482) (lf 7047258149) (lf 3490125)) (node (node (lf 6493974569610265067656) (lf 1540179) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 125358554259588) (lf 8389500973) (lf 92368640737296)) (node (node (lf 1315075283132653572) (lf 1062952875548573708) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 44535523123217) (lf 139104933028083) (lf 8264979101420431556638)) (node (node (lf 26941055082509) (lf 93469628776486) (lf 26941055082509) (lf 26941055082509)) (lf 6510288969) (lf 14093884494345342271550) (lf 9150666016837537234984)))) (node (node (node (node (lf 1204363) (lf 9150485875051465343020) (lf 1204363) (lf 1204363)) (node (lf 6936768500368374268044) (lf 8560145030894435418160) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 2056413) (lf 3391773)) (node (node (lf 774698310208405636) (lf 131956428636256) (lf 774698310208405636) (lf 774698310208405636)) (lf 1564735) (lf 16577798375) (lf 3408225)) (node (node (lf 10671546503) (lf 8560027915313891016712) (lf 10671546503) (lf 10671546503)) (lf 128107132035269) (lf 140203907735759) (lf 138548129792016)) (node (node (lf 57727112241161) (lf 11141382182) (lf 57727112241161) (lf 57727112241161)) (lf 132505178546321) (lf 17114783975) (lf 9371900839435329765406))) (node (node (node (lf 11074183301) (lf 116561118134336) (lf 11074183301) (lf 11074183301)) (node (lf 11216124826914660876304) (lf 13960183888) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1040479) (lf 3211559)) (node (node (lf 927828394321764490) (lf 9372062984415078187066) (lf 927828394321764490) (lf 927828394321764490)) (lf 139650863194298) (lf 136905372803303) (lf 3342703)) (node (node (lf 12550660251) (lf 765699906978791436) (lf 12550660251) (lf 12550660251)) (lf 128656686538890) (lf 62129454063665) (lf 8264898036627138740254)) (node (node (lf 97318121808009) (lf 12751994942) (lf 97318121808009) (lf 97318121808009)) (lf 9003002018649834406084) (lf 8523833403) (lf 131952670539816))) (node (node (node (lf 1122313) (lf 131956428636256) (lf 1122313) (lf 1122313)) (lf 1080969475564863632) (lf 876647) (lf 3408193)) (node (node (lf 88520417992845) (lf 1004392885984198664) (lf 88520417992845) (lf 88520417992845)) (lf 12953559217) (lf 15906726059) (lf 3359103)) (node (node (lf 8191210140627843072142) (lf 846770197829599244) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 131405666967695) (lf 1085497268139327664) (lf 138549069316126)) (node (node (lf 102266125508746) (lf 96768029491236) (lf 102266125508746) (lf 102266125508746)) (lf 2023641) (lf 139105067245805) (lf 8855301938875533361192))) (node (node (node (lf 9597722763) (lf 116561118134336) (lf 9597722763) (lf 9597722763)) (lf 138001394393259) (lf 15906709733) (lf 3457359)) (node (node (lf 1543675923) (lf 14966833214) (lf 1543675923) (lf 1543675923)) (lf 4899528711) (lf 139104127639725) (lf 94567664025616)) (node (node (lf 125355869667493) (lf 8707800028486463782924) (lf 125355869667493) (lf 125355869667493)) (lf 7583965257) (lf 139104933028053) (lf 7379562407478526738462)) (node (node (lf 103915728511147) (lf 104464745218086) (lf 103915728511147) (lf 103915728511147)) (lf 14564368585) (lf 1148555360443678942) (lf 1409068)))) (node (node (node (node (lf 4630585349) (lf 1638472) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 114361021104176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 2056403) (lf 3359007)) (node (node (lf 94567463469188) (lf 136355548954736) (lf 94567463469188) (lf 94567463469188)) (lf 4362592287) (lf 16040911047) (lf 3514795)) (node (node (lf 1319061) (lf 91268592222216) (lf 1319061) (lf 1319061)) (lf 128107668971721) (lf 1144046262788374734) (lf 9371783738148436525072)) (node (node (lf 57727649128457) (lf 1044931881311469616) (lf 57727649128457) (lf 57727649128457)) (lf 1080987069898670224) (lf 1693419988264583256) (lf 9298239963929923944478))) (node (node (node (lf 1105927) (lf 138551351017536) (lf 1105927) (lf 1105927)) (node (lf 106114751766697) (lf 15839232108) (lf 106114751766697) (lf 106114751766697)) (lf 2089183) (lf 3162411)) (node (node (lf 9346855575561) (lf 8265069196502723313736) (lf 9346855575561) (lf 9346855575561)) (lf 175926223028272) (lf 9150666052579048063176) (lf 3375481)) (node (node (lf 19059130388) (lf 1098966279404814348) (lf 19059130388) (lf 19059130388)) (lf 7315431437) (lf 132507192107185) (lf 94568603549726)) (node (node (lf 128104447385737) (lf 16375873652) (lf 128104447385737) (lf 128104447385737)) (lf 9003002017000365523092) (lf 16980598971) (lf 105564391079976))) (node (node (node (lf 9740205152083120300038) (lf 138554572243056) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12483715218) (lf 1990885) (lf 3522881)) (node (node (lf 114908697059465) (lf 14161182740) (lf 114908697059465) (lf 114908697059465)) (lf 869299194305052832) (lf 16846250155) (lf 3506559)) (node (node (lf 15100813471) (lf 8560081960708442816524) (lf 15100813471) (lf 15100813471)) (lf 8191291231262545068174) (lf 16577880243) (lf 109961766567966)) (node (node (lf 128655344099466) (lf 1062952877159186468) (lf 128655344099466) (lf 128655344099466)) (lf 2023623) (lf 1139548161054703804) (lf 8855364989270316662824))) (node (node (node (lf 11476787339) (lf 139650862661696) (lf 11476787339) (lf 11476787339)) (lf 9224227824150620029082) (lf 16443613413) (lf 3424597)) (node (node (lf 1220629) (lf 16376291444) (lf 1220629) (lf 1220629)) (lf 13893165191) (lf 139104127590573) (lf 116557896908816)) (node (node (lf 1324114368224616454) (lf 134149814779916) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 7583965201) (lf 1135043461982863572) (lf 9298023791147809767454)) (node (node (lf 95119232770189) (lf 96768432144426) (lf 95119232770189) (lf 95119232770189)) (lf 16711950553) (lf 9408965512754617893054) (lf 116559775957036))))) (node (node (node (node (node (lf 90119) (lf 102266124582956) (lf 90119) (lf 90119)) (node (lf 97318390243469) (lf 104465013653546) (lf 97318390243469) (lf 97318390243469)) (lf 1007691) (lf 3293449)) (node (node (lf 106507) (lf 136353267253326) (lf 106507) (lf 106507)) (lf 139101174472891) (lf 15369543845) (lf 3473751)) (node (node (lf 116558232961156) (lf 8559919828922833928200) (lf 116558232961156) (lf 116558232961156)) (lf 57729796874249) (lf 1135039063399366828) (lf 102264245534736)) (node (node (lf 15436406918) (lf 96766955749396) (lf 15436406918) (lf 15436406918)) (lf 123709085573321) (lf 8523817079) (lf 7822347315643144585246))) (node (node (node (lf 9463472261) (lf 2031736) (lf 9463472261) (lf 9463472261)) (node (lf 62125695672337) (lf 1044938479589195826) (lf 62125695672337) (lf 62125695672337)) (lf 9224371956932425629850) (lf 3522847)) (node (node (lf 9961593089371192508422) (lf 139654889193596) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 69823216705567) (lf 1908841) (lf 3178857)) (node (node (lf 1777801) (lf 104462731952136) (lf 1777801) (lf 1777801)) (lf 8560226109437932765320) (lf 62129856946257) (lf 9372026932528314974224)) (node (node (lf 11879653543) (lf 11946688562) (lf 11879653543) (lf 11879653543)) (lf 1728659) (lf 16712114409) (lf 94569274638376))) (node (node (node (lf 11208302727) (lf 116562057658446) (lf 11208302727) (lf 11208302727)) (node (lf 132503030833297) (lf 8707800059272789360708) (lf 132503030833297) (lf 132503030833297)) (lf 193520556818512) (lf 3178801)) (node (node (lf 26939175837705) (lf 9150539936938691559502) (lf 26939175837705) (lf 26939175837705)) (lf 21475369008) (lf 9150666052578913616040) (lf 3187075)) (node (node (lf 10551960982613777399830) (lf 846766899294666764) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1695823) (lf 132507057856689) (lf 102265185058846)) (node (node (lf 8560081976655523119240) (lf 6567806592340562624548) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 778263) (lf 16846250171) (lf 131952670539816))) (node (node (node (lf 13490004101) (lf 123157785346106) (lf 13490004101) (lf 13490004101)) (lf 2040001) (lf 1876069) (lf 3375437)) (node (node (lf 114909770817677) (lf 1044957720237375526) (lf 114909770817677) (lf 114909770817677)) (lf 125908377182341) (lf 8389533805) (lf 9297870661063897497616)) (node (node (lf 15100813457) (lf 855787292689154060) (lf 15100813457) (lf 15100813457)) (lf 6510223439) (lf 66528306159701) (lf 136350046027806)) (node (node (lf 24741897609229) (lf 127554355527716) (lf 24741897609229) (lf 24741897609229)) (lf 6510288981) (lf 2089087) (lf 9150593959243499175976)))) (node (node (node (node (lf 1204357) (lf 139649520484396) (lf 1204357) (lf 1204357)) (node (lf 130304812884133) (lf 1044938479454978096) (lf 130304812884133) (lf 130304812884133)) (lf 1827037) (lf 3490065)) (node (node (lf 368653) (lf 136353669906516) (lf 368653) (lf 368653)) (lf 138551351550138) (lf 7047274535) (lf 3539291)) (node (node (lf 1302679) (lf 10738532360) (lf 1302679) (lf 1302679)) (lf 128106595147973) (lf 140203907735787) (lf 123154966773776)) (node (node (lf 57727112241189) (lf 11007164452) (lf 57727112241189) (lf 57727112241189)) (lf 132505178595473) (lf 17114800375) (lf 8855392005370522796062))) (node (node (node (lf 10000375941) (lf 136351925076026) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446929) (lf 1062953978281427006) (lf 62126769446929) (lf 62126769446929)) (lf 138553499295956) (lf 3309861)) (node (node (lf 113810124972175) (lf 9150593969139103825978) (lf 113810124972175) (lf 113810124972175)) (lf 140200686117023) (lf 66527500509225) (lf 3342697)) (node (node (lf 3959676955) (lf 134149546344456) (lf 3959676955) (lf 3959676955)) (lf 1663051) (lf 62129722695761) (lf 6862945487022662680606)) (node (node (lf 15637749927) (lf 134153036365940) (lf 15637749927) (lf 15637749927)) (lf 12544182333624451366932) (lf 8523849851) (lf 105564391079976))) (node (node (node (lf 11208417415) (lf 131955623329876) (lf 11208417415) (lf 11208417415)) (node (lf 132504104607889) (lf 134156257230956) (lf 132504104607889) (lf 132504104607889)) (lf 1013431976714764448) (lf 3522875)) (node (node (lf 10035389090457605750796) (lf 9371954912317672259668) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12953575601) (lf 16040960235) (lf 3416479)) (node (node (lf 8191075032088930599054) (lf 8560036924712169029644) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 100948774286038799349235726) (lf 1085498367919587504) (lf 123155906297886)) (node (node (lf 1342130966025822218) (lf 846773497975144484) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 103367511432038938879508502) (lf 208915598884980) (lf 9150422822457658785832))) (node (node (node (lf 1006739467) (lf 139650460008506) (lf 1006739467) (lf 1006739467)) (lf 105016045559987) (lf 7315693637) (lf 3359055)) (node (node (lf 7674638256168252850316) (lf 1728700) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1630279) (lf 110016824881924623630630956) (lf 7084306408210998558736)) (node (node (lf 10773348923201055662084) (lf 1098981672567603212) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 62128917192783) (lf 136905641320661) (lf 8855274911780210950174)) (node (node (lf 59926672416805) (lf 8560081975002093977638) (lf 59926672416805) (lf 59926672416805)) (lf 8120967257) (lf 115457101795695841518534718) (lf 9298239969427482083368)))) (node (node (node (node (lf 80273610948740) (lf 9150666019036560490540) (lf 80273610948740) (lf 80273610948740)) (node (lf 8707709976289488486564) (lf 8781505959779352690736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1810587) (lf 3440925)) (node (node (lf 79174300680324) (lf 136354475212896) (lf 79174300680324) (lf 79174300680324)) (lf 4362592315) (lf 15638257863) (lf 3440993)) (node (node (lf 1237141) (lf 90169080578056) (lf 1237141) (lf 1237141)) (lf 114912455598217) (lf 9372026984762366017742) (lf 139647641436176)) (node (node (lf 26940786647049) (lf 792727003643379754) (lf 26940786647049) (lf 26940786647049)) (lf 132506252353681) (lf 1144050661371822310) (lf 9298167906335885885470))) (node (node (node (lf 13221666949) (lf 123158187999296) (lf 13221666949) (lf 13221666949)) (node (lf 11216124835161333661712) (lf 1062977068025610344) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 778271) (lf 3227943)) (node (node (lf 927828394321764486) (lf 8855365002464456196160) (lf 927828394321764486) (lf 927828394321764486)) (lf 1144019871287689374) (lf 136905372803301) (lf 3457393)) (node (node (lf 12550627475) (lf 792721504743063564) (lf 12550627475) (lf 12550627475)) (lf 7315529797) (lf 13577312605488510992432) (lf 8855193846986918133790)) (node (node (lf 128104984289445) (lf 15570567272) (lf 128104984289445) (lf 128104984289445)) (lf 8117540287063797563540) (lf 17114833147) (lf 136350717116456))) (node (node (node (lf 40134926016521) (lf 136354475212896) (lf 40134926016521) (lf 40134926016521)) (lf 1080969475564830864) (lf 1594336947366314084) (lf 3440961)) (node (node (lf 97316511015053) (lf 1004393985495842824) (lf 97316511015053) (lf 97316511015053)) (lf 12953559201) (lf 16846282987) (lf 3383707)) (node (node (lf 8191210140077751713934) (lf 8707628891700623392780) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 131405532717199) (lf 16577896691) (lf 139648580960286)) (node (node (lf 128655344107691) (lf 8707664933691781955620) (lf 128655344107691) (lf 128655344107691)) (lf 1777815) (lf 139104664527069) (lf 8855337967672552390696))) (node (node (node (lf 10403029131) (lf 131954281152576) (lf 10403029131) (lf 10403029131)) (lf 105015911276715) (lf 16443580645) (lf 3539279)) (node (node (lf 10403094675) (lf 14161576004) (lf 10403094675) (lf 10403094675)) (lf 13893181639) (lf 139104396091621) (lf 8855211853688846254096)) (node (node (lf 1026915284316102788) (lf 127552744914956) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 5436416017) (lf 136905641205973) (lf 7822284265248361283614)) (node (node (lf 97318390292621) (lf 127554489745446) (lf 97318390292621) (lf 97318390292621)) (lf 16711885013) (lf 1148555360443547838) (lf 105564659515436)))) (node (node (node (node (lf 1409392645) (lf 1687630) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488437388) (lf 127555160834096) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1728667) (lf 3408159)) (node (node (lf 94567664820356) (lf 138554572243056) (lf 94567664820356) (lf 94567664820356)) (lf 8523358271) (lf 16040911015) (lf 3539297)) (node (node (lf 1220745) (lf 846773496096096264) (lf 1220745) (lf 1220745)) (lf 119311039013001) (lf 1144046262788341966) (lf 8855301925681393827856)) (node (node (lf 97318121824421) (lf 1062946279820984368) (lf 97318121824421) (lf 97318121824421)) (lf 1080987069898621072) (lf 1693419988264484952) (lf 9372026940224896368670))) (node (node (node (lf 1006706695) (lf 139650862661696) (lf 1006706695) (lf 1006706695)) (node (lf 97318390276241) (lf 15973449838) (lf 97318390276241) (lf 97318390276241)) (lf 1826975) (lf 3195179)) (node (node (lf 26939175854093) (lf 8855365006862502707272) (lf 26939175854093) (lf 26939175854093)) (lf 175926223028272) (lf 9150666052579048063144) (lf 3408249)) (node (node (lf 19059130380) (lf 10738565132) (lf 19059130380) (lf 19059130380)) (lf 1495254455284219972) (lf 132507192074449) (lf 94568603549726)) (node (node (lf 11879653513) (lf 6494001601647080685604) (lf 11879653513) (lf 11879653513)) (lf 729159) (lf 17114816755) (lf 109962437656616))) (node (node (node (lf 9740205152083120300036) (lf 138555109113976) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 16241868979) (lf 1925351) (lf 3547567)) (node (node (lf 114909770817679) (lf 1004393987374891044) (lf 114909770817679) (lf 114909770817679)) (lf 1613893) (lf 15772246187) (lf 3539327)) (node (node (lf 106113677910161) (lf 8707655913298387664908) (lf 106113677910161) (lf 106113677910161)) (lf 8781650092566125297806) (lf 16846315699) (lf 113260301500446)) (node (node (lf 1417261) (lf 12617809956) (lf 1417261) (lf 1417261)) (lf 1630359) (lf 1139548161054572732) (lf 9150512894450206359592))) (node (node (node (lf 13624270987) (lf 131954818023496) (lf 13624270987) (lf 13624270987)) (lf 9224227824150619963546) (lf 15906676933) (lf 3473749)) (node (node (lf 5704425491) (lf 16376389748) (lf 5704425491) (lf 5704425491)) (lf 1035941177416278150) (lf 1135039063399416036) (lf 123154966773776)) (node (node (lf 11275657350) (lf 12617629710) (lf 11275657350) (lf 11275657350)) (lf 62128917192777) (lf 1117027414004498644) (lf 7822320294045380313118)) (node (node (lf 130303739125925) (lf 8707664936990316838954) (lf 130303739125925) (lf 130303739125925)) (lf 1843417) (lf 3252619) (lf 123156845821996))))) (node (node (node (node (node (lf 1161938600137375748) (lf 123156845821996) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 103915728511117) (lf 107763548586026) (lf 103915728511117) (lf 103915728511117)) (lf 614427) (lf 3162383)) (node (node (lf 3020038157) (lf 138552290541646) (lf 3020038157) (lf 3020038157)) (lf 139100906021037) (lf 9003074085041038983332) (lf 3359067)) (node (node (lf 1237015) (lf 81372987424776) (lf 1237015) (lf 1237015)) (lf 99135754527527676485877828) (lf 1957999) (lf 105562780467216)) (node (node (lf 1384489) (lf 765702107344224292) (lf 1384489) (lf 1384489)) (lf 114912858284177) (lf 991351) (lf 9150512888952648220702))) (node (node (node (lf 10000343173) (lf 2064508) (lf 10000343173) (lf 10000343173)) (node (lf 35737416572945) (lf 1062952878098710578) (lf 35737416572945) (lf 35737416572945)) (lf 15101305045) (lf 3178789)) (node (node (lf 87420906365067) (lf 9150485882748046737466) (lf 87420906365067) (lf 87420906365067)) (lf 8523341855) (lf 66528037642313) (lf 3211625)) (node (node (lf 972865490509791368) (lf 107761266884616) (lf 972865490509791368) (lf 972865490509791368)) (lf 8560262138234951729288) (lf 62129856946225) (lf 9298275985030361579536)) (node (node (lf 97318121824393) (lf 104466222415934) (lf 97318121824393) (lf 97318121824393)) (lf 1744981) (lf 16712016089) (lf 9150359772062875484200))) (node (node (node (lf 10134610055) (lf 123159127523406) (lf 10134610055) (lf 10134610055)) (node (lf 106114751733905) (lf 127557308317776) (lf 106114751733905) (lf 106114751733905)) (lf 123709622460577) (lf 3211569)) (node (node (lf 44531361882121) (lf 8855446074954330406990) (lf 44531361882121) (lf 44531361882121)) (lf 12953575613) (lf 7449976939) (lf 3219847)) (node (node (lf 10551960982613777399822) (lf 8707601870102859120652) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 44535523139599) (lf 132507057660081) (lf 105563719991326)) (node (node (lf 1400875) (lf 846770199440212004) (lf 1400875) (lf 1400875)) (lf 974919) (lf 9372081034555501134010) (lf 136350717116456))) (node (node (node (lf 13490069641) (lf 131953878499386) (lf 13490069641) (lf 13490069641)) (lf 2039977) (lf 7315726437) (lf 3391821)) (node (node (lf 114910844559501) (lf 1044957720908464176) (lf 114910844559501) (lf 114910844559501)) (lf 116561655931012) (lf 68727060930605) (lf 9371657637358869921808)) (node (node (lf 15101075617) (lf 936852085981970444) (lf 15101075617) (lf 15101075617)) (lf 7583965263) (lf 68727597867093) (lf 138549069316126)) (node (node (lf 59926403964965) (lf 129753378816036) (lf 59926403964965) (lf 59926403964965)) (lf 5973385289) (lf 14093884496544902529118) (lf 9298167911833444024360)))) (node (node (node (node (lf 1138823) (lf 9150422824656682041388) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 1062952877964492848) (lf 130303739076749) (lf 130303739076749)) (lf 1810643) (lf 3522833)) (node (node (lf 95117487743115) (lf 138552693194836) (lf 95117487743115) (lf 95117487743115)) (lf 138551150198956) (lf 7449927719) (lf 3318163)) (node (node (lf 1237127) (lf 6125057697579801018376) (lf 1237127) (lf 1237127)) (lf 128107132035271) (lf 140203907735783) (lf 131951059927056)) (node (node (lf 26940786663433) (lf 792724804620124198) (lf 26940786663433) (lf 26940786663433)) (lf 132506252353737) (lf 16712130791) (lf 9150539910550412492830))) (node (node (node (lf 11074117765) (lf 139650460008506) (lf 11074117765) (lf 11074117765)) (node (lf 11215908654132547092496) (lf 12752224318) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 794719) (lf 3326245)) (node (node (lf 711647915559436422) (lf 9371954898024021098554) (lf 711647915559436422) (lf 711647915559436422)) (lf 140200551866527) (lf 108807751488355205487820840) (lf 3195245)) (node (node (lf 10671579283) (lf 720657313635139596) (lf 10671579283) (lf 10671579283)) (lf 647243) (lf 62129722695729) (lf 7379454321087469649950)) (node (node (lf 128104447402121) (lf 1540256) (lf 128104447402121) (lf 128104447402121)) (lf 12544308436063486623764) (lf 8389615731) (lf 113260972589096))) (node (node (node (lf 13356032135) (lf 138552693194836) (lf 13356032135) (lf 13356032135)) (lf 864788446778294416) (lf 1013431976714698912) (lf 3350935)) (node (node (lf 10035389090457605734408) (lf 9150666041026793046100) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12953575585) (lf 16846266603) (lf 3473789)) (node (node (lf 8191210140627843104918) (lf 6494019602851450667020) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 100949364644900102929465358) (lf 1085498367919390896) (lf 131951999451166)) (node (node (lf 102815948431499) (lf 8560081973902582349860) (lf 102815948431499) (lf 102815948431499)) (lf 1777875) (lf 208915598884972) (lf 9371783751342576058408))) (node (node (node (lf 2885787659) (lf 109964048269376) (lf 2885787659) (lf 2885787659)) (lf 105016045559979) (lf 7315693605) (lf 3408207)) (node (node (lf 7674638256168252850312) (lf 1827004) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 5302198343) (lf 139104396091627) (lf 7379454313390888255504)) (node (node (lf 125905692565637) (lf 12617613324) (lf 125905692565637) (lf 125905692565637)) (lf 53331750412305) (lf 139104664576213) (lf 9150422816960100646942)) (node (node (lf 59926672416781) (lf 96768163708966) (lf 59926672416781) (lf 59926672416781)) (lf 8120901705) (lf 140204578889919) (lf 9298275998224501112872)))) (node (node (node (node (lf 872488965) (lf 1523770) (lf 872488965) (lf 872488965)) (node (lf 8707655931444491223180) (lf 104465416306736) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 2056415) (lf 3473693)) (node (node (lf 774698310208405636) (lf 138553498501216) (lf 774698310208405636) (lf 774698310208405636)) (lf 35738356244511) (lf 15638257831) (lf 3473761)) (node (node (lf 1319063) (lf 6494001586253917896712) (lf 1319063) (lf 1319063)) (lf 128107668906181) (lf 1144046262788374758) (lf 8264979093723850162192)) (node (node (lf 57727649128485) (lf 1062942981286101034) (lf 57727649128485) (lf 57727649128485)) (lf 1080987069898670280) (lf 2039929) (lf 9371954882630858309662))) (node (node (node (lf 13221798021) (lf 131954281152576) (lf 13221798021) (lf 13221798021)) (node (lf 11216124835161333628944) (lf 15570796648) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 1843423) (lf 3309863)) (node (node (lf 927828394254614662) (lf 8855446067257749012544) (lf 927828394254614662) (lf 927828394254614662)) (lf 139650796044446) (lf 132506789388489) (lf 3482023)) (node (node (lf 12550627467) (lf 103364831576076) (lf 12550627467) (lf 12550627467)) (lf 5436383245) (lf 132507192107241) (lf 9150341752166807830558)) (node (node (lf 11342749833) (lf 15839002732) (lf 11342749833) (lf 11342749833)) (lf 9003002018649834406036) (lf 16980599027) (lf 139649252048936))) (node (node (node (lf 9740061023700435124228) (lf 138553498501216) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8855301943827363070096) (lf 1892581) (lf 3473729)) (node (node (lf 114908697059469) (lf 1004399483054063624) (lf 114908697059469) (lf 114908697059469)) (lf 106115557105825) (lf 16040943819) (lf 3408255)) (node (node (lf 10805829777) (lf 93467883945996) (lf 10805829777) (lf 10805829777)) (lf 131405532684431) (lf 16846332147) (lf 102265185058846)) (node (node (lf 128654404575370) (lf 855787294299766820) (lf 128654404575370) (lf 128654404575370)) (lf 2023635) (lf 139104664527037) (lf 9298059825442386935848))) (node (node (node (lf 11476770955) (lf 136352327729216) (lf 11476770955) (lf 11476770955)) (lf 7010609527555859234970) (lf 15638241477) (lf 3375445)) (node (node (lf 12013707411) (lf 15839518828) (lf 12013707411) (lf 12013707411)) (lf 15503794375) (lf 132507057823917) (lf 1179664)) (node (node (lf 125355601207428) (lf 9003074034455920082956) (lf 125355601207428) (lf 125355601207428)) (lf 7584096337) (lf 139104664461525) (lf 8855301933377975222302)) (node (node (lf 130304007577771) (lf 846773498377797674) (lf 130304007577771) (lf 130304007577771)) (lf 1777877) (lf 1148555359906676926) (lf 109962706092076)))) (node (node (node (node (lf 2483134469) (lf 1736788) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 129754184122416) (lf 1450033) (lf 1450033)) (lf 2056395) (lf 3440927)) (node (node (lf 1171471) (lf 139654083887216) (lf 1171471) (lf 1171471)) (lf 69823350956063) (lf 16577781927) (lf 3228003)) (node (node (lf 1777813) (lf 8560081958509419560968) (lf 1777813) (lf 1777813)) (lf 128107132035209) (lf 1144045712696983758) (lf 9150485859658302554128)) (node (node (lf 11342766245) (lf 11812470832) (lf 11342766245) (lf 11342766245)) (lf 696403) (lf 1693419988130267224) (lf 9298275992726942973982))) (node (node (node (lf 2617319431) (lf 123158724870216) (lf 2617319431) (lf 2617319431)) (node (lf 132503030833321) (lf 16376103028) (lf 132503030833321) (lf 132503030833321)) (lf 1843297) (lf 3244331)) (node (node (lf 26939175854089) (lf 9371873840927309676616) (lf 26939175854089) (lf 26939175854089)) (lf 21475369022) (lf 8855486620552901755048) (lf 3424633)) (node (node (lf 19059081228) (lf 6272631652368769122316) (lf 19059081228) (lf 19059081228)) (lf 1495239061718728716) (lf 132507192074417) (lf 7822194193255813709854)) (node (node (lf 15637815465) (lf 8560036937906308562980) (lf 15637815465) (lf 15637815465)) (lf 974937) (lf 17114816747) (lf 113260972589096))) (node (node (node (lf 9731907719) (lf 139654889193596) (lf 9731907719) (lf 9731907719)) (lf 16241811602) (lf 1990887) (lf 3375433)) (node (node (lf 114910844559503) (lf 1004399484933111844) (lf 114910844559503) (lf 114910844559503)) (lf 5704851525) (lf 9224444023324234301610) (lf 86871082516496)) (node (node (lf 123705863954577) (lf 96766418878476) (lf 123705863954577) (lf 123705863954577)) (lf 8781650092566125265038) (lf 9224480056519836713138) (lf 116558836432926)) (node (node (lf 26941055131685) (lf 8781505953182282924068) (lf 26941055131685) (lf 26941055131685)) (lf 2023575) (lf 1139548160517701820) (lf 8855392010868080934952))) (node (node (node (lf 11476885643) (lf 136352864600136) (lf 11476885643) (lf 11476885643)) (lf 9224218816401005428890) (lf 15906676901) (lf 3490133)) (node (node (lf 5704425477) (lf 6124949611188743929864) (lf 5704425477) (lf 5704425477)) (lf 1646665) (lf 1080994218402152620) (lf 131951059927056)) (node (node (lf 15436415143) (lf 1062937482922655764) (lf 15436415143) (lf 15436415143)) (lf 53331750363153) (lf 1135041812513980628) (lf 8855337962174994251806)) (node (node (lf 103915460059277) (lf 1062952877561839658) (lf 103915460059277) (lf 103915460059277)) (lf 16711885001) (lf 3293443) (lf 131952938975276))))))
set_option maxRecDepth 524288 in
private def p18531 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c5c04b8795be16725c2c5b308660a8c2c485e895e316cc09582a515e20f041df8a6497070fb42d982a515e12e062c3859c875b0e7c1d64b7f811204f25bec1290c4710d43114b7b8c26194a5bcc4cd169d204625484ad102129f60b28a7c96630fd459842c384520b0a5bbcadd0fe917fe16f8306800f001c34785fe96eb09dc09b8a82876f0e8421583b696e7019c1c980ee94a710d41538a5296e3100403380f101de01cc04d8031005a0c8c5b7c3dd024d19fe34d867e8c1f1974307466d8daa19b25b6c42916d710dc0ad83fd08992da62d48b0d15c92d9e204813a96630e845984b61885e2d8235ac6b70d690ece17083b296cb10ec2c685f4966315cc5984b638d321a6c32c82c496c32c3c5a04adb886a2b6a5afc6cb0ca529962198a6496bb19e42cd4b0188662c0259ec42f0b5a2cf25adc6190d361b42532ca6502892d1e21d8b4696b3104c20a827a96af0e7c2b383ae8c47188c0a24b5586a602ca59dc437167519e633c86bc96a7018c02f801495ef161457b4ae7885e0fb45734b51873e0b7c1d546818daa1a041e64b4f8b22164c2314b0588122c121dbc3f7076d2d3621b838f07f2112232dc65d0cb52d2e36c86738d6e19ca5a4ca51080e04f25a3c5b50be9298e21a82a714c52d16044893896870aac14282da96830fb42214b3f885e161c2d982a3167b17a4585844296770e542274a35894e139451a4a59887a0abc52c4b3987de2cde253859c966b0e8c2124b2d850a2cb2599c47902e50aa621e82a894c716b45318a5286ff0fac1bf844085530aa452c4b3188560eda58cc6d50da62c1a30dc6510cb21b5434d861b0d322c640a24ab387422aca312c65d0c49163e21185dc8b17163c2c5846294c7298c5824adb95b60512597c5ad15fd2cb62dd85dc95ff0a7457f8b06965710ec156814f084617d258acb150c352ca62df85bd08c52c361d185bd0abd188e3118b0d05812c9e1d083b6964b0e841d94b238d361a62562c4cd0a6e2b12590c12b02752b9625a8ae4830712442398182963f026458ec08912dd2c661e084428ad7163421d856b0ae216d458c4b1b8b62173258cc5f3162f1434287846295e310cc5784b158daa1a42578c4430d221b5430d86d315e12c0e21b8b02962704c4053814c96232954587c2bf0d322c3634d865896171a44584c6d50da52c1e2198589053a17a2582c4330b120a9c2f44af3853e2bca581c3f5084e1132580c5e915ff1b4c36a8651057d2bf62c4829d15ed2bae21b8aea95f70bd41944a7194e21732365c6cd0d952be621a8297025a0512330c6cd0cc119ee360867a95ef10cc2d68ad90bd22bd636586cd0dad2bce21985ad15b21b2c366861d0dae2bc60a283cb0bd12bbe2e0858d15db10ec15585f495d70fec5704ae9892217ca573c5cd088629c653886ca95cb163421d84b308c616fc28685f295c715ac2b884628c271b343094ae18852113256fc6990d361b0a56ec29b14b62b6e15f861b0daa194256cc5ad0b992b5e0948a5b02762b5630d86d50c212b4e0868a588a0b10dc2824ad18262053a567c02302d92b3603b8a828943128424f83e095971564231404f8942013a564c07701252b1e23984bc958b11cc27f4ac381aa024a54aca950c512b062eb847b0a052afe03f8424813b093404cc09900160272543c49d09b22a1c0c24abd89a6075255dc4810af12ae62658ab4956f125c0d48a96888f0f441e98446956b01c40e64ab3884e0eda558c07b03ad2abe03c809a955b00240574aab8ab2097a554c2f900292a9e3148a9504612a961f983e0830714dc25f404f809e060a1d8c03507611aa635c86a8954704dc09a8014954318fc2fe8a80953f118428b4a9d817a08ba318c6310d8a191411745e3952208da2edc5db0826178a54dc491097d1abe24884bc89db13b41188a950d5d2a66017820b02e12a5e0248180952b1b1c32346a38d8a18c231ac037090a05da2fec5fd0c69180622a86010d450d5e025835709360bf2549c231152318c43628644951f18cc31ec6c70c792a3622e81d69517134c0eb4a89806e1214174463b8d8a18ea543c00f03ad2a1601b848502e918ae35c862a83b3137404081d88d3f17f434f8454950713640eb4505884e0fc422545018a0211642824a81808205ea53fc6d50c3502d623e85d8816702cc00780b4902700fc3efc48d02f51e9e3d384ab10251dfe3f687eb0ace1f7a397c07b09a6076a223c437088e17cc20f8358898b1314397878109521dfa53ec43707f20e4422544c5898a1cdc2538734898b12ac25687988987131422b84c2922706440c4891294db10e45364a7b80ee07d4049430d862e0c341f045c589b214622e1c5c50b86118a26bca5f02aa0cae0988014864b0cac1e8832487630ec424082ea89ab135c26a842494f31a4c33cc6cd0cf129de33d86c10c2929d609c844114e7184c538c6cd0d2529be197833e8bdf10ec1f085ef08490f161e583c50bd129b617a835e94d717042fb4a698b761782533c26504c61cda28ec4d903b5146e28e845d0a3529962f48a638c461a6c36d427984e201fc0ec427784f2108c13b4a618916132c2854a5f822204bc0aa4a5d88ea12ea52dc4350252295a279c4f309f6118a52cc133029d295e14d8a5294ab10bc1f2844294a704240a24a5186f20cfa03cc07500f21092527c0f704bd) (ReplayFast.packedGroup 6 0x3216209841504f9155e5c685569907075c26c84d30a9d1b3601680310769029e08880a6865716d427786cc814f029c089c11102a60544089832a99032d3c2fc4c3b805e30ea63fc07301612bb62e08aec98fb12c463dc68d0c5d31e61ea83dd064d306660c8ba698ef0d943ae4c7588c215f2088c12f0222053a639c39301e131c608882a898df097c00981d698db12c402c86ab8c0a1aaa635c353073531a6197834e98cf13e42ef4c65885230265a385b50b22177460485de8d830dcc19782ef0d81318e16f8c6181122fea5e1cbc3089a317e1e983d516552f0e20a8413055a2f0c15685f487f30fe41c8845098bb159c4dd4c5b89ca16c42e74c5987f20e3c22846d188c213fa33ec2df0cf91a2634486d098af15ec4dd4c5584261cbc10e4c5389f20872626cc4d18aa314c4fb4c5583be07ac4a94c5383ca2562626c9cd189a271a628c1df03da27fa627c1e7141d31360f0894482f3120c0bc4c4b85460a9c3a249a185422682624c4f90429311e01a82ea988b0c6c18783e09887125424983e09883120c2be4c3f8cce0d0260fc475183d30f60ef8470987711fc1078178875b0b7c1d6459b9026166a61cc00b03ad30de2758a38986b0b7c5fd4c3380e20722227c389089d30c61018a8a981701dc6054b5d8ace2d7231ec63d0c8d30be095813c985b0e0c2224c2b8c2604f2614c37901121aca613c5670b3530963498c238c262fb2610c6cb0b99305660a8610983f11cc2ed4c1d80ee075a60dcb050d21306658a8a54982f2f845eb4c1594fe2f5a609c3df02a93046150812d0d2229fc5d34c0f89ba02040eb4c0d8b0a166a605c45903ad302623d857c980f13342314bd58b8209ea50cc0a117aa0d3a4c2ca1907522612602cb27164a17640818c0388fa0ba25fcc5f30bea141c149867506a119c625383ef0b0a0cbc177850906962fe43384a538252294a600c66d06992ffe094814497fb0bf41f04a65821229925d6c0a1175919f61d5867d06852fee537867d07552fe6347859c8ceb19d4312814697ef184453f866d17b32f640a14bf588be15e25f9ca7308852fc659184428aaf155c2bc4bef880a0d025f6c12902752fae591844489df13d42774be9865e1a1a5f3c3d307be049a173c03105cd2f9617786c697c701240c24be1962a11025efc5b517bb16342f94bdb8ce61a5a5ecc3c906992f5e150812d174d2f56203814297a70bd41cd4bd1899a13fa5e7c2dd0ac22c925e6c6730db217aa5e5c4910a312d765ae83ae979300c41744bc78cfe172a5e2c073012d2f0e1ef814e97830b7407d83b4977f0d045dec6690c2d29960968a64976f02642728bb697770abc5dcc5c10be92ede0448978976b101c19f4bb3880a179a582ca7f16122c1452946b987e21ae25d8c13302a92a0e03d8a82971f16142f444d58ac22e3a1aac4d506aa0cca5d7c58516792eb6177834c97570fec2284ba987f611225cec44302522e0e3488a7f02852b5656a81428cfb19a433e467989020ba22c0c679075515ee2c0845b0af529962d982a114c92a560b68a9504712d062b38a79888229e41d74b3f893a061256fc5b50bed11560038454959f11dc1744a7580ee026a489c037090a05e2409cadf08811b562da85f28d9b2e742f946c7865e0d2a362c03505d11b06284834a804f009c01583b48d7f03ec1dc46b9884e112235bc36709ca186e19e834b0cda1992217c42f0c35135e21e84d68d6710bc53a46b1825a2e0a356c3ed167d0dfe217837e88e311c456746a1885e2d0234dc18f122519760c98812828f10d40a3434d88620d321d7c39f075d0eae1cf83aa888b10bc22245e9886617a20a4c4350291050e21a81428bcf10cc2f345ed886617b21a8c43106a10d2e218834a869f10c41a7464d8cba1932344c69b0d11183634d860c8c331a6c30c46038d72180a314c6c70c5119a635b86688c171adc305468f8d821afa342c6cd0d09199e36686668d0f1b54343464f8c9e1aca346c64f0d59182634786088c0b1a3c302468b8d8a1ac2303c6c50c0d1156350845488171a3420546898d16102a343c68708151a16344840a879b1a141e646838d060f325d3c109028b10d40a24441885e110207cc55901f2097a2f5c4330bd5295e21a8a56876710ac1d94ae988762ba25c5c40117152b4621e8ad095a710f45694ae188762b82535c43b14d5157e1d1855e889f10dc227444d886e1132225c4370895112621b844887770e841dd43b587420ed21dcc3a107710d6e21c835a88a310dc228435d88720d721acc43906b10d7e21c835e8bf710ec2fd45f3887617ca2fbc43b0bed054e21e8152829b10f40a6414f887a053a0a8c43d02a117d621d85f48bf310ec2fc4b658b6a2d92586c5911619297e21e8a5e974b042c0934155887a05525d1c2f5070e0ca25d0c4b90b512e7e22f84bc87670e842bb83b295d3164c5744b9d8aee15bc58b44ef89de2d3a5cdc49309812e6621c82f507c12c4e21e8b12972f10dc1ff838f08a12e560948a628cd71a6c335467f8cfe1b42330c2ef14de0c243308666972711e425f40a7814e02a400a4a59821a2962221c42f08852e462c3859a95cf16c457345998d7a16625c7c0fb164d2e362dc85b708c5198e3608662971704340ab8067024d2e262148b4c8da7167435d86d508661b4c2f446c3886e2b8234cc6990d36)) (q (ReplayFast.packedGroup 6 0xf1c2208bdb06951b6636c86db0ce62c8c1a583bd08811b0628486c10b122f323d3c3f700c6040c093457792b227340f88a0e85d307540ed8077043900ae015847706320ba22adc4d308fe07f427f44ef83f600bc04d448183fa328212cc7c5094e1ef209bc137032e06440cd890e826f1e9c0cc818d122d02762da8577112a11645b285f7168e16442c9809d0ab6098c446881104b212042ee85db09e613bc23e81368e831d0450847a7937a24423a0c9dd03d625ba09bc57704c60b6c5a383db07a6302409b8121064d12062da857708b2098c16d8b470b260f6c1ef83d30bee2d9423d84810bbe31946048411082a182c09083270e8214641ce835b026e085410e8077155a025209bc577168e16442da85f716ca026440a87a7026e284c626488d983e2c5c4eb48118b2231044d085da84b302742bb8b470b2616442da85f704b2204427982150bbe136403b841503b609ec604825f10cb003404a48118aee302404c461f93b225a40f58a0c84b309642adc42b16f109662bb809d04b22d1c2c985910b6a17dc5bc855b0c3e176a3a0c5130732154a2adc4cd09e6156a30fcb650baa15f410e84590ab72054515409d8aee2d1c2c98591112a307c04e855b0c3e13cc11d8a370aee176c2b085b50bbe10a45a3858316ca1d0441184a910491d063e287c710ca1f0a30fc61f112a223404e855b0b6a2d1c1e98577183e116412c85930b220f7c2fb8b65048e058c3d2851919462de440a8b590e82289440880671745205612f825d0026075c64247a78f4a20443d388148c3f225404e89fd0ab716d45a3857708b209642c885f70a76090c2ef85db0902187c642855b144e258419d8a22813b250c121809c928716d45a388950aee116412c859307b617dc4a185df082225440fa8c850ab628a24a1c45909f611ec04c85dd01aa039c208835b0a31223644a84590aee2d1c2c983db0b6a17dc0ee894309de11ec2ee841114f2223404c4a798aee250c23d845908fe29e465589dc94f316d42bb85dd082207745a3859307b617dc558851906b625944fec26304a1259607489ae9287077422c82590aee2d1c2c885b50bee177c2ed8411090625444a1861f98de187a4a1cc850ab6250a4a8cb470b260f6c2da85f701320934446c88d0a3122562bb8b470b2216d42fb8b65169e13342ef85db085615f2446c0d501ce0d6a432c3ed06ee166a386c537158d187e09b8a1289af11fc0ba426987ca29e212cc96504b209a412187f284d32de4215825909ae15dc4b28b470b222d943f984f9042a31042ed425984c609642bb8a2e84b309642bb84d704d22802307c60f0d3909662bb825916f22d643868b750c3d1c362bb825916f22d645b288688c3f2d945a385930aee275c51b460b82b2053a26bc57704b22de45ac842908562d1c2c985910b0616d42fb84d705b6302413181590e1a2d943058caf10ca187c38888950eca22341bd8bd707ca2f8230fc4a90c3d2196432889a8c172d94305895110ce219638788930ec60de41f68c168e1b284c28e84f900ee176c58b84830439182e29089d70e1a1c443b288690c161f1a386c70d0f72187e39587c317ae0a8430f8a168e1b258c432870d0ec2182e11589fc89af15dc12c8b7916b210a421584110b6a17dc5a385930b22160c1ed83df07a62d9410f8a13048208ec0fb82430a3a17144eb85db001e002c03d857d0902135c1ad8361073a0c9c0298caf0c161d943b1876112c61caa657c86910ce1ee44b188648c172f5c310860b0dee033e04480ce995b0904604496592ca2de2655c96f03ca2802654c1670d85329e241817296eb219c25487b892cb259412c81dd16ea205a4ebcc1f0979259612c81dd16ea15dc5a389d7181202640ee85b50bee25945098c4d13ee254c4d081ef13fd275e12c81dd16ea15dc2da85f71426329c04c8ca892cb09a44b281e903ca28b44d089d6995332a4134808d12c932a60468952994f10a44a88b470b06091c12687a91046258c4104ca5805e05c2604c16305b52de62bb8b4707a616d42fb8b651812177c05a8b7896eb15dc2da85f716ea09ea615cc2b0c3928165f0814293d70a843a149a1899a11fc5a7457785aa268205ac42b0aee02d459249e794e604f24eac9d3129207bc4f3427984d226620ecc1d909b209e421249a184c627146528b47050a0a242da85f70b262682409c3ed102616724d0c17f142627ac50282d3142e26840ef89d493d709844f58269102d284e26c81d493fb0a8450949d593c209844e049bd832626f24e2c2890fe5258e1f684a9170e110a4a8cb651049250e4a8894303ce07944b1494393aa07a44a1495193fa27140f8895093430f7c1e98171005200cc093480f964a04123a0c80f13421d02652c2850ab62692651c153015a1462650c47f02e500b6016810497c712745f144938926165264fc42b09ea15dc2ec4c9d855a029a64dc099127932660188c9780e602525a4c6930cce184c5a44c9580ee0252649c3991923154c1a9854c991f161c3b24c8d858e26ba2fdc033006e0ed20c2c1850b2612742fd4c8b8b82205a60dc3ed166f306c221432b8bbe0cac2ee437d87da0df44098b3690171394274880a8c3f0fb430f8a7f0d1e1a442ce8533088130fe61f8692826f09dc13d813703ad32261f884270899321e23d85788ab709742ae855b0be9) (q (ReplayFast.packedGroup 6 0x118c2e18b3497b30cbc0508bd89a73177c2ee84f50af92fce5f981389a6f310c25e4d3588861a543478b90970312a45c0434d81060d3264fc5b5193e2ca2695c56118192ca659485f495d326340c4899294bb2c0469582be89772ba425d8a5d0bb134ce32786388cf30ed433c8b268da716143694d31806605c2486c90d131a062c4c94d2f81d603c41c380b6807310040818038869b03ac078809f06c20d32696c2bf0b0a2c04695c6530c262d9a217c42f057d34a658a8a5a967710a459d4d27831e289a610c5b118410c26177836306111a6625486989a4b11f423d8b249a472b7440c4d219a3e34745de8bee9a3f13ac68e8b5b96b6173a5bdc2c116f604f2227c44f0e01188e08486229a3b023409e4c2787d2309a687c3fd1a1d346e25489a89a331b3404a403985c6009c36685fb0071345e223851307121044209835907b617ca5f2c36317c934561978bbd067d2d7e2d88b5f0b9914161c885049a2701cc0784ab38572344a2cdc3ed0b350c1e183822d15652aee1da8abb164d344e14689ae867b173c202833c9a230e4c2a94bf7933e24340ca898c967302841978bf702790c1e25383ef0d1e0c1c1e38b38858b08a41624d0f872a11425dfc089177e2dfa1d5c2df07d20eaa17cc10f05f1211e4298513108d2b260fd8ac89a1b0ac42fa4d0b848a31ca684c2f5070e330a683c3890d7119d609b87a48bff0dcc2ff4375814219d41ba4d0589ba0cca5d6c22d05890dd61ba832f17592f3e2b3881e95671954162488b87e22aca42dc88b11390c8623e84730641167e253886e860f1a3c331859f179e0c1a227c22d10b5111e2898389089e111c2244d03962e17ca680c1df13b912ee23984ba80bb0cbc02e4cff870e29b267ec45909ee076c10b4cfb805e334a5fac45717e91286250818099c7115c6714cf98ace224267bc043015d31ce0338c7299eb14e42f94cf3806605da678cc43158d33be0be817f009a1282654c3f1156619e4654422589d20894045895c954b02040ed42f985f22a92368c45b0da133b615082a7115d33ae29084a904b12b3e1898ace96af0fa45ab447f88fe05da674c501136d339e26984fc99cb11d45fa84bc99c7117427e457988b211842bc4ce18b6216b43e74cdf8906081464b4cdd88f611f41dd4cdb88b6118427e4cd986ca1102055c0ab01dd335e0e7827c99ab18d41924cd3890605da668c2cf135d333e2da85de999b0aac5354ccb89e2118a659c29301392f4e1938bd3064931d665983249117159c4454c4d88b231d22c0c5670b011bbe25384a90ddd1dc614e8c4d0ee12d7e5af82c090f3002400580ae8ba313942e8487390f2159c4394cc9811e024400a4ba587ee04045d24cc788b211742604051821e01425b7cca102e6120c2ec43d187a22dba662c2f900a1330e194832308ee0baa634c043004a01aa02ec39f0d09016e02d800100b92d2e28485eb169631a22c0c3e9094e0b7c2c0859e875f0fa41d74061821e01840934cc18b22097a1eac38b08960f441ea835b08420532487c191121d258e2c3896280fb104403e4cbf83c2225240ac3771029313e0ef8c4e95e704a45794b078b5a2c1a386c4910e19182e086860a89df01dc2774cb780f6074a154c10d055132a61f88cb697870ff4654416182c22f0a65ec42917510ece1f983b2997716cc14c8b8e9973059c64442a982b20aa2594c5930b222ca458b85f6954b0e845524355884a01f603e83548c370cbc30d46b7865e1ada34bc37906861a5c5064bc7826605324dfc5b30695247e197834a875f159c1d749198846177a34dc177026f04dc48f869b137e065448c49ed854a17a41e5814485d30ba410a49cf8b76177a34bc6690d2d247e09b891f139e062c4f641b5836a328a1d7cbc7075d32de21383b495c30ff45704b4187da2d0265ac109028532ce0188cb188fa0baa657c009001602da618c1d303aa002c65748d780ee30c226fc4df08c522f602088bc91a7234c46b44d7805e135a657c45902e932ae03b81d2994711e464bc02f02e931f624b817e98df065c0f587a4922f06bc5ed48e78c5a181402b48e188ba13fa46cc1e1122d234e46988d9032a2382469c19711a5237e18f806a91af237c46b819911cd319626481cc91a7066c46948e3893a05fa46ec04902f9235646a88e311ae062c46f48d591aa06240c788d291ab23540ca88dc989b0a5c14c8754988301140c04c17808a05f2604c63d04692f6e0228497030123965ed8c0911ba065c4724c09832206244704bdb91be239c0c688e2979b14243d74ba38e521ec43db8c1b0f6929962c48a6496f30fac59b4a27807e289a5bac1a7008a12740c04b47808602da59ec4390876146a556c4cb03992a462948a79891612c2514c041144f123c0bd4a25887210ec29b851a9447132c48847df80821f7a509c07b0a3904e60948138941b0f9422049fd8b120f9459e49d98c0619224dec68d0c7124460388911045d268624e8a9692d30ff42264961803205b20fbc4d303ee2ac24a8c48b12a1245e037891692a311ac63e801f803e05b24a1c3151511245e2658233122318f40e6490f8082123445ec233152205ea44ac06f0399223601280d1192d20561b283711179204626684fc8db70fd42158573164919f61f3867c8db311cc23d85a8830b01240c2434b86da142436c85e7077e) (ReplayFast.packedGroup 6 0x20c0788361061f11143488a7f19690bb607a8013048231c4053814d058e31540ed80d719aa0852170c4010f0e299c3c7832f06ca04dc50687d90d220bb4600426982c6019c200812700a2116c22c8457048200e46848479096e11cc23a8477020a004400983a501ea060413482e1061e03bc19182f7016d0ca63d0876f0f0e0cbc4df413997e60f0409c40b781de0ccc21f842d084a171c64e80b686470aa405b414982920ca446888c50c1e233a170c401094a0c8c1b0890d05c10bde14485da85c30e941f0858310261f1a134c43b11aa145413488e911f223f447b85270efd09a620b840d05121782028c16300ce100409380390482311c0bb805105ee0c9c1918361092e129408283a5188623543e380f78b0e204a028c16302ee019c1208401024e00e468481050022004c0288289058e044407b80b716e503de0b18067048200e40c08401024e311c07d84bd026e0c941b0807d0157020c697408f8fd61f7448f87f080fb10fc134405182c6019c200812700720414008818101ee0e940bb8241188e03ec028821500fa2e3427984f9097a33c4192832706c20f6c047407d82c605dc1208051042a019c20081270072041407a80f7188e004c1d28d0901f610fc216857b05b60a4c03e839309e2330c192833308c60f642528425161a16ac41283ed0da622442c38b5d114901f625e84fd064e134426783d9084901460b18067048210040938039188e041400983a501ea03dc0288011030205dc684843f040602ac1c98b7319860f64170842d00f90ca61f28bf30ec901f62a784d900fa170c0ed42e18a9e136428f8b4303b502ae101808302c6019c1208401024e00e462380fb087e12f409b8325064e0d8406b83db029a02ac134c2e10293052434c40ab971a023c2be85da811f157c2b0808f04d21f82047c5870b3501460bb816300ce090420080391a12342c10e8d3b097a134c193833308c613f41ed83d90b6e157c2ea84248073058c0338ba5074209042008039010602440478cc91552018408780fb04c61f640558289076610ac61f83b100a20ca427c8505198a33c404f8729021204e2282ccef02fe125c46987a8865308542f08a690b72076a0a4c3ed02521aca055c0ab0292019c0b18ba50072332403080fb0106141441083ed17e504e60948ad5027102ae0a4806702c609045d28039199202ac2008091011e2aa413180830a0a0e84028832918ee1d32194c067015610043998393065212943a683ed08821a543478c8f0b3902ae1c380aa8e671d8434cc6990e660cbc3ae469987da1e6c34c87388e670fb422086930cce0d042728762829310040338163174a00e46648091011e2aa413187d9048205221c8c13905c7184c349844485c31fbc3ee87eb0c1e1f920a4c16304c6018407d80830742019c20080510ea20524471804919de05fc67f840d086e125c5fa8b2511a60b741704149821e018407d8067198a027c084814885c31f743f283651a2a2fb20a4c12915aa2fb2028c43d015233bc028403982c6019c5d282410802342c07580f1013e0d841c8803904c60b8c1708283058e029c39987e911ba1d44131806702c60904075809f1a16052407d80611a5e01ec10b8ce3158e04dc3da47e984c610046698635077203ec0a487508e67027c399874285c334ec03d8aa90fb2087426984fd05c2338c56383268fb318d40bb8479064d1cce084872f10411a6634c844085c7019c20082e30f4e040c1dc8ce518f11cbe09483ed1409052641681491846187201cc06702c60904078838707220d840758d0b08020ecc21580390512027c5d283a104c605dc10e82130e5e01ec1548b43002a043c0248cf10f6a161c5ce87330fd21f8c3ec82a716952e7639483ed02122e72678c8d519e204da61fc06708020c8c193839301ae12f424b80508c1f0cbc1b284e5187e1112066cbe90c1e03320aac2af02662ee453583df150605526a8c47f043205c26a7c9e105a628ba6a4c2ad02b20aa46a4811104b6352e6a589b29a9b0564086858d1655352e4c982611349278650b89f30322063c0c48a41124a278467ec02919d711e40bb487d806633f212ccceb04b212b6256887c9a9301246a3c26302f905260968109054205226a2c03d002e02ec02c4d4388ce1234182852d0961315662a803308fe05dc10c8459182701ec0ed4945801602c22bbc57712890d561aa8c12869f19b4584834e86b3144c5ef42fb86b20d7417d80ae9a83065c00f45779a8215dc0f5896a9a8307c40f68958928b276c4a2857683ab136c0ea4be986f211125d9c43117d10f7621585b50bb10d461d083a30afd0d3e1a8834f078e2eca1eac0ad07aa057c208841506b60f740a64d3f88e613025bec29b02122df2616c39517552d8e1168b63185934f62698ab0962b2f5c58a86a0976f200c62c83f90ffe14045db86f299d3139429085c919d12d1604c8b4498d304b414b8146879319b453f83c8877b18845f08673077a0d423b8c29b0ee10f560af83d480fb108403e43ad87ce0eb2552c0d118d10186200806089bb1374552467186ce19c2602c42b180919861b1866093db04b45848a7f0b6627b269dc21908fe084a4a2c1ef1289327e2d685ce966b0e941d1825e94330ac464f46018932165222ac38308810cc619884548793028450c83c906a1158e2b186008b87)))) (q (q (ReplayFast.packedGroup 6 0x55409982af07662ec42fb82810a2601f4660414382861a441e084408ff3184c5bf460d849a0b6a2fcc1651859033e067860d0575127e0bf88e3093e17e2089c8dd02fa002408947f788be13023f8c2cf01391fae6508ca70bb51fa60b2831a865710ac2da832a8fc30e3c35c4447888e144c2098bdc85f70bec05947dd88ee2f223dac48d096226f454047a18d16142a3ccc3f71649175601481708083123402085d48f1f01cc561477f891a17522bcc5d70af2140a3afc75f1266077c498475f83d607844c3473b8e6624f44cf81e113311cd623085028e67077404c47318e6207bc0f489948e63265c0f0899c8e5f24d449c81e312651c7e54283b8878b1b5c30e85b3078a2be2379c04901611b4e1448c66869b0bbc197834d14dd02160428a0c8d8f16345b446c18b1a2ee2359c13308491a6600780948d0b16345dd45e98ae6166a1dfc6110c262c2434985e9077e110a33fc16515d5053e099810d02ae053a13ec10d02ae2f1a13bc3ef0ace30d209ac27704fa04d4555466f825202241b48b388c9b0acc4d3460d8c1a1962320c457092215fc2d4460f86a6146a2f7c4791a6d179e2418cf284f3123c26582788bc31a8c31d8a8108a62ad22eac17b137a12ba2e3c4f90039170e1578b648b37322408d888a80eb01d404a45838eb60b7c3af455989b61d9a14dc29b052a1d1228ac4ab0e3d13ee27d89888a0b07a44e144fb932a079449a44b78e2212dc37d44f190e621da26dc5670ebd134642d889a899f2f3c41344b78ace1c4a243c7fd08ff11fc0ad873b02ce2dda23fc487100212dc616847e896f1bcc243880108fe2eac5cb838919121fdc3fc87fb05be02241f3866100aa099c3d2448788fe0ff422683fd0d86200c21387fb0ace0fa418d8bb706c20e241ca87f70ff2318c379447f8ffe25a42148ce9100510d621a8c51189e27da21ac9cd13b6078c4e3440b8ace2c6c33f8b5687b30aac04e43d59546335a1e3c3930972335409b43bb80be019c08c8bfc8767055c52c435788061634086843d02b625a42078413082a0f845ee835702990ec60ad831a8247048c08b83e0803f11bc0f8801e814710a405143af8cda2c2436383c70bcd0e9657a8c5a872323c467789f2869f0b1c1698a16852f0fb45d7426b877e2fc2051c0a3197903ce2c4829d14b9028e2da858d19ea15ac2ec4085869e1a4200ec5bb050e177a003c297065e04a421a868708161a1430886250c9a19bc09e8b2118d22be41358be5003a021407980a31572001c32043878c263472013c0270cf10d2e1b2844117661a42199c2310c9217f4514432995422ad2193ccdd07762c9c1f98bc8864b125c54b432389922ad218dc3fd08a103e6261847501f2156425e8c4307e615f2187c0e7013101360278181009a0f82105c3190415024e049807502990c2e007800b00d50bb62d3831b09850b8631c864304f305ec00281cc84d3057c1fc420b88ee13020a4c16512d104e615386c0821f0ab404e410782ce25a207bc66d14fe04a45ec40f587160f5205bc10f02ae02a40a640ab936609e44d24091831606544f7408f92460c0c518407d8022004c0584061801601f2028c0090022041403040398072058c1fc88208073098c0b18067048200e4083810d0216043c664808f0ea203c41b080eb013e0142047c3ed02c6019c1208039021e042c66480f106c203ac04f8d0b021a041c22086950d1e1cbc3b18b810e5101460948b83088900e601c816300ce0904200812700a200240058091006600d468580eb01e20d841c380ab016e087410b832305120b1c033840102c6049c07d81db0a3a116422e84db097a17dc09b80f5011e33843f740f58f822d043e440b78802019c0b180510012049c12080911a1600cc00580f5158e11746718289016e084a07ac0670802058c0938051006a0c9c1ed8009015600cc1208137007203ec04884e1001603d414182891a5e2cac1708ce10f9103d6033840102c6049c028800900660904048800b0426134c05bc16300ce34bc15481da8157013c0c08497064d01f603d8d3a80a3019c0b180390802049c028845904d2041409c82411a12004c19984570022060407d80f708760bb4688807d026e334c31a82f7064a0d84055814880fb019c0b182410072014413484011a121164093810500260ccc09c80f708760bb407a83a501f610fc05b8cd30c6a0bdc192842d06c2109403e85ab010603ac04f830b0696082a185c129061d02de0338163048200e402882690802342422c8127020a004c199813901ee10ec17684570022060407a83a508b6293c21f8329085a15ec21284870b8202dc18585ef1a950d2e39c84e50e690ca61448b4305d10bb622b8401024e0414008818101ea0e9407d843f09c213ec658847f09ee33c42168325084a0d842d5820b184a1112170c7c90f820ebc3e3420b8e72299c1d78730827303d41208c71014e053417682c718aa035c63a40f780a2115c0b180670802049c01c8105002206040098269048203ec09c83ed01ee02ac5f940f78e5604dc31a832506c20e4c07b84a90ec504e6028845702c6019c200812700720414008818101ea09a422d8a4f0482342407d8139013e03bc5b980eb06c2020c1c887a10f0e299c3cc832f026e0ca41a584ef041616ac13f413980ce10046848163024e03ec17081390252) (ReplayFast.packedGroup 6 0x16fc09589411a3a0a9409585b3086618443098a7f16121a4c0a2814707820f0c1e5809f08821a1c2f68361065a0d1c283835d10390efe2df8941079a2f0c37b812b010e0efc3b0813d0c261a4c350889384ca1d921dfc087025616cc15283bf104108862df83cd12822f0c110893f11250886169822117862082110c5bf12820f3416a8af1133e0884131872a92832514414410580220024082493f95e21d8a1a1c37305be0d0a489c54d0726331a468c0d70131024e012897f01250f3613283cc8a0b24fc28241d383a632dc335c07f02990f365e18821021e16fc1e688288b7f0a143358757021e21b416389fb0b7d19ae14281290cd60e1e1c3861c8cd704a45298ba7196621b20bcc42b122605e446843bf877e04f20f5c1df03d6255a0f2c1e513a51416335894103e214124a0c94103ce253a4fdc2a3102d257e006809a83cb27ec0f2895e943f287c513c1f112bd272e4a489d303c2272a510c21f13aa07b40f58978923326dc16b8a1e8dab1b5436148f18fda129c3eb48658b7608240fa85db11e209fc555801310c91f9622f8a9e8f93116c0bb47ab8f560a8c3db47c18c1610545b547bb8b1a0a6c2fa469185a626ba1d2c3a51709041e39487ab0b9205043dd8691020e1f92348c12d17ae187453f86130d961a4409e85b1088a0ce42e747bb828209943e187b915e21f2c202c29b1231041e2cb810714421f0a083c72b0f921ee40968add0212161c15087bb020e1f041fe81670ace114451384050dd5289e1fc838b0f7a0eac3df4107884e1cac56e81070f7528863e3872b162a1ee2340c07d0d0127e62bd84cf1375274613187aa92bb057c575456b8ad62832398c5090c15172e1d485ca8e5f1704140466b927e27444fc81e512b9186604486190cd62ed45bf42c9859202721ebc7310e5d0d561eb8354941f0a545b04a0d87fe16345d043ad94ee0eb2502c2d5133d269615789a493ef010c1a980db00f602c24c8c46b033205b2470c45711c118f606a8c7e8467078c05f89970c7a08ca171c2e3027d16fe4fb89b28b7b0b644d744d58b7a16fc58b8c808047008c54a429b8536322c12e84231272264413285b5140a1d940958ae70d4213542ac4a0584ca2c544124991932209724d4c4c3146d264620981071041242e4c8890b1351097612e881893ef0b5451742b188ee11d4592429b8b6a209a12ec5b5104e09742e085b505720a3414d841316d6208441189af02ae2d8c37b425d8b8216d415c828d0536104c5b588210b7a097440b829516c226bc412815708061b1c13386f70ac21ea41138b5e8537170414d82b9056217042da82b9051a28ba26ac69307ee13524f9c6f7045a208a4c5cb53024d16ae1fb8aba89ab16ac20986130d9604ec26a85cc921712940c9818d0b52242c439898a93cf18d41da426b857e2c041358658917b02f445e49db83221f7a4e6c00b03b527260d08c40938f1814325822e938711ac0c6848d096126fe24883a308e6301a4dec53b099a14624dcc03d017e01624aac48f145234cc2854947941e25640f489f6927f24fc0f581ef03c2272249fc93f128e077c4aa493f83c607b449f451788ae116428b49b187ce2d42447c88f05be22020e6c4cb144e2a3c0e6475f802e031c02c44fb8ebe13ea4d2c13317a91bce03980d706a61bca4d1c54118d526760ae8c9c80c301cc030499983d635024cbc1e3064523162c688c4932b035c64c4873805221ca0dac2050369135e10784d68103020468247fb952e117455846cf87ee3012202c7fb17fd0d061a08407080a2d6c5bf434181120d045df866908121b3c2e74985821a1e9c053497f804a2f1238fcca70e3d24be237816c83f32614510416b89a62b020a8c16b196e05420f9c46f12c10546284816b02a204c40e9416b82d60a0c2848a1302a204c428e416b83e6080414181f903fe07744c985090222267c4dc82b9131a06240b5892f12fe007c2938aa682d70624010816b0c52191c118852704b626c413089a29263116c5cf43ab87d20e7c21882ef0755171e21485c68dab0f4c36a466d8aee1e921e4c56712ed0ef60b483f8828f04a40a3436f87d62f943368930828704a41b780a1077a0f240a1498982d232224c3c50905b52516163809c92730ab4305434d8b6210c4197834c872b0e543f44935940228440f18a3a8b33173436585989267021c4f349318d22336248fcbe117fd24662c68d0c91fb0a4c58848f98ca60afa35ecc270ace308435e441b837633f220bc41b082e0f8247bc40d081e310a478c415123123a62fd8cea91a310ac59248cf850a0a0c28040e581ca0262327c4f71995112621484488c87193c32148c587f616a235bc2ef05be1ada448c33b12dd21ce0db8cd290b7132465f468388620cbc34386648d03041400489448cbf010c18580b08a130b3c646436d8b660db21e6c6ad10490db65c78b0b0d41014e218836305de0e7c16f86830d020f34333865f0ce6014a042c36d0a12021225dc5b509751ffe3ff8be88d9302245f48a73027d1a260948ada875f0d9c27285ad193e14241d786c88ccb19941a0434d8d12316a14cc29905810c261c4845080a70c24029834c8cef057c61643ab8d0219dc1d5481387161fa20bcc5fb02f1200e04481291856295a400c0b916891ffe5398b7e8ffb04a452987fb8ff218720aac3df0b6a)) (q (ReplayFast.packedGroup 6 0x2cdc3a1429993e60a6440b42238142088c410829d14aa1a7432d82c304ce1ea2111c85914aa1a7432d82c504ce1eda103c22d05720ad43b88223142e28bc103808912e10af611680b904460a1c50888651639088e116822285771c1438a8a650dc10a5656e86e084470a7423f82c1044619442048b1884ff0a54417405d8b6604ac5c286d700ba221a136c827165e09760508828842f0a744fe40a18142209207bc1571565028e0ad8a5881430af415c85f5074e09a412e8bdd0a1e1434223839504ce1634051826d118a343447180a109c211ec4de8cf50a062b2c5d58ba90242105410b820d01ed085e270827f090203de09b872b0dd61efc1b480f6814317d41d382690142087c3dd829305761a6432840a1874e17d413482b9057a09742c6826d1a1a23141338bdd11c6111c051850f0f760e5421d8553071e0e8c13782910142085c669848310e600241a882fd02461474207c98f1336064c4844217842e04dc185c02506160252050c2b904ba02821d1c5f5057a09b42a9838f04ce0ae41d3826904ba2f74471858d118a111c051850f072a100c21d83a319a6120c004835105fa048c15c825d0b1a242c05043a38bea0af41368553071e231413382b9074e09a412e8bdd11c6163468684470146143c2868395080610ec29f8969081e10542528aab04fe10d410e81cf012a00941d144358132075c21a830b026d14fe2c683a7057a17d413382b904d209745ee88e3088e0e5409083a3826e0282136c2b904ba2f7428784470746100c133826c8a3b089c37b40a18e561bac3df87bd0252028225ac51d142619aa1d1c4030b1a10ec25c85a515ca1b1c1d184a504b510d6148866c84eb04844d7426d857209745ee87bb11c612d42d285370a7e1b1c13682750ae205cc21a87a50aff2774508818913e115c610a840d04311296008810b17f9118610a8cfb04310d5e5388442857b208c15e85f486231b6418842bd86ae19d415e4357874e09a43a142bd95ba0af2188c4290ae2176215ec58d057209742f983a704d20c4415e8267094a1b941ab881308be1182252c67f0dc10d5e201858d0dca15fc3208165118a0fe425f42bd84d21eec2c682b904ba17cc283829304ce08a425282bc8623115c22c851910261b7a114c2290e5109a6201858d087604341ab815b07622dac1348385081e10541f0814d06221a0424a45f590420ae412e858d11fa17d234cca7f14b61d0a32bc41d0299041e08387e68a6b1a144ae815f156511862308518894b139432986570d961ad42e884a50a6919d61168b7c8ccb057c52c45f182c6343a2eecc95042903be68980ee8ba702245f486930c2630ba20fc5090f810cbe004869881ef022419780f70cc9104614189ae868313941bd834086d7104420f85dc81430284177836b17f1135626a8b2885a328441688a2e8447021c1118b7a8b73090c14482da8b6f0a6c5ee415582aa2eea2aec793165e1e422abcbeb0cb115563a088d70bd90d562e08133087a0abc5dd835514d512962b084a51189147e47887ee89eb08741098d2519cd12ce13880818102109224ac3fd02b604340934417887a097c12d8b350aba1aca206c02f19d5066649189dd033228da1dfc0ef004a03b21a3c3cb00590ba62dd8b2d082a09fa15bc163049a23fc15b82e90a860d1c07888d704c613e465083bb8bda1fca1a3c2e911fe0994131880d056e13d4260849508be2e6c031811d0232049447b84170cf234e2174c263056e13e41a382e9049a058c40383be868f0ba415b84f911fe098c1268ca10e810ba615b84f911fe098c1268ca111ae0ba2013c3f7023a009a195c3f707421b3455742e98bda174a15bc8ff04ca098c0b1824d05b6176c19585530a9a0e3447182b707761034207842b189a0ba4259834701d6147c155810f182632bc69d81e31aa219d2259c5f10aaa1652174c8ff0bb609340b18265077610ac62682db0656154c1c682b70a9a098c67d84b30ba6312417483d90a3d12ce0ee8c1d08690eee126816311fe0b6c132832b0aa60e3415b854d0bbe333c2dc851e868f04941dd42b78a9a176c22b845f0a1e15f421583f70b6e177c15b810d0aad0cae47f85db04ca098c0b1824d101a2f0c60f8b9b098212cc24a842b07ee0cac47485b70bbe105c08a8119021a19e41da803118a60d1c0758cb70a0923fe0a289c48fef116c3fb480d84ca058c1268039028d201e46e8c1701d51f7e2f187de8efb0024007809a8ec300fc2468c6c8ba709343d287610efa28740c6819913de174c490477d849a065c0ca81891256174c4fa4761849a27944e9819b032224544e085d381c6011459f85508aaf174c2ab854d0936126420b473d8b7609fa343ca1103c307845004609814a182432545ed9402340450844b388be12cc2be41d58b7607521e1c077078516fe61c81748b6f0a144e7436f8a0e1df41b7878485d30ba460981fb10e603aa2b7c54f0922154a218c42b0b6e15bc2ee405d88620172220c371123d10ce2198191031e2412219c8ff033625321e6c9011296064c4ad41e183c225ba0f1c94703c60f340f0896a879b27fc0f1c1ef03c6254a1e5c01312bd0f0e012809a877f1e944cf89930726064459989b487272ba44cf4347900e20344028af10e79088654c8171005203aa0a3c39316e105161e6874305aa08841df8b3b1042) (q (ReplayFast.packedGroup 6 0x9a63508034800f165c003425d81be2d52116c1871a9d08a6479839081f3169407c4227830e2782111c6d10bb5057e23d8578829b0a941e2413f86c609da07bc4a90a3d033e64480cf01ee04fc0ad8752827f2cbc067407980f23462067c0cf02b62b743aa41238bf6084a067c0cf0fc200d468b85970236109c1f884370742222c2d5867917ea164400482fd024503de14f80351a5a0afc07b8688819f033c56e815b0e9d03de07d86550782222c3478d2a81eb00d421383f1060d033e0ad8165019e03d41168b7d0ea503d6372844f16f9033e1a0815b02ca0a5205bc08906f62eb432986590c2618645e0813e80ab04340ab8b13131500d64128007800e00d405b80f501ee166c2b985610bf2053402a8af30ffa1c0202ac14d0b3615d42b685730ac21ae41b08427169a17e40af8267053a2bf43c1873900aa089c067414d8446200c0a642238b361ae41c48427169a32241d085f9086e168408d81231952002417e849b0b6e1c0a0a6c59b0ada15d40a6875482bf09740a6c58d0536340a07bc5f90df6200c3a540f5816e03d401a8add0e9e03dc2f4875281ef03dc21385c90682052412e40f7829e1d4c35c83610f760a4c1fd82b511f103d656e8035000e1d2a05bc03501ee02dc07b814d006a001c4108add02be1e4c2c48aff053a03d415f84090df6194432986591612184c59185eb1a3a1114283873f06c2091427c854e82bf2f7c1ac856b06dd053601a80f7000e053405bc0b7166203ec56b40b7816e1d540a7c6db166215cc1fa83a1087616345ef83dd0b52099c08a830d030505360a6815f15ba1e4c14e814e829b2d941498821029a053e3c683770aae0afa0a6c223109903de0a68035000e08a456e874d029e09a412e826904d603dc3d1426b84d22cbc3aa42698b6e1eec286850f052609b212ec6e7165e1b920a6cadd006a09741148269029a00d43aa827d0ea616b4135427d853a1d520a6c14d0f2d09a613e82690b6e099c47181290f760a4c2db8a5b0c46188410f867304ce141c29088470f622f9441f8067078d09f63dd82930b6e143c286874d04db0afc32c8b2308860fac3a48a0d0ada15d42314229806a097413e8add045209b43ce8b2f0f3509b63a983f5057508a63a7875305721014133822904da158436082930582194c36585d084db0fd4136427f972a226213ec03515ba1d32136c377088a1a4c30986670d9609fa12ec035000e09740af8add029d09a609487bb052610ba0a7c55d0b6e1eec2898293029e1e1212ec007006a2134425874b04470ddc694844482bf2b743c54035806a2db401a800702b62c0c4278269165e21420a5c08712dd01f603e8a5e8267056c58140f382b6322205ac341113d00d605a8035000e03cc05b829d02661bea079c0b5006a09b407980f7853a03d2079cb2f0e0102d601a800701e603dc0a580b502be1b6c16e81010e29057e0a580b510b1052e37d814b119a174c454414b8df62d94149813381ea212a07bc0f301ee20a2080c08916922fa207bc03510421eec37b829305720a34559814b12fa0afc32c81211646248c060844481eb2c3c5f440f3806a001c07980f501ee2cc421e83a10b7604cc2158425065a1b6c16e80fb020202245288bbd027d04062e1870281ef170c42c40f5800e00d407980f501ee0de4044868507ea2fa4364869301f6184c33386cb16fe101c204833f05ba0ee42b085cd10bd03de342870281eb1a1442c40f38d0a214201ac00701ee00d40af895d0cee322407a884f109a0ebc422403581ee001c1118035016f2cc407d80f2806b088c01a815705720a342f2829d0c9900d612e8b310db600d408080b684bb09740ab8ad305262cbc2c482bf14ba196407d8b231716110c1f5884284bb055c5698293057e19445848b0710ad088e11182b90bca0acc14e8589080604340ab8b130222297407d898a84470a74425827d108a053e12e82be81ef03dc0a7815f1911053e07b80070a6a214207bc00701ee088c0a742bd805a03aa111c85116621b6c01a81570202088c05bc10d02ae2c4c09980b7002909761b28556829f03dc00382b904ba04cc4288859029e09f405b8293021a055c3d38b13057e19645918443088a0fac1b288bf002a04045c542bb86ee111434982b58c26199c36582b481ef001c07b881f016b16d42c6843d07420fd42b98b310db602d42d486c5021a0c3215ac5d10ac209fe27285cf067a2d9c16e86be84bb0a340ab82b9056609fc4d340f78d0a03da111c2b90566029a003c0071049081e20a858e814304a4095876e800f081c050825d056a088c2fc82bb197a0e245c482bd03ba171c094839f14b61874309813d01121c14384870b0b66001a15ec47f02520e1c52d42bb844617e40948a5b0c3a189430986dd027a2c1c0448712844717e41d386e101120aec5c48cbd0eb6160c1c483e70eba198402a822285772cbc3b342b584ba028415a422384ce1caa0a6cb2f0f290286050814d044620a414e8b1084472db441042178112088a0a6c207074e085c086815b16d610540a683b10712316433b8681092a099c32f4217814220a41368217104d09b6597889684470eb409f4207904609b411180a1058620a433f82bd040e0aea14cc7430532205c4f68650857b0af433f8294858709b45b6822284fb02b413e42238446208a15ac82107ca) (ReplayFast.packedGroup 6 0x25e50880251476038c4a18a3108da2b24500893505620bfc18f8097146e25f429789970f6a18fc4f886a9096212244e442b1804a038c5648a01142228ec1ce8399068a0bf44be82b9132e28dc2a6863f0a2217f44e482b0857314840dd83150a7a011415c8a3c862b009407188de812f28ec51b8467142214bc017807301ae025c0fd8a0109920c344f886f3147a1534548848b07361a941a287a0861b1234258868d05c10c2606b8c9307390c1e017839d0a4208cc5648a0085db277449188ed11de061c0cc818b0a9227c41768cee8607148c53c41a58a4215242a08a37147a0c0c53c418193ba248c47688ef066a28c40c081870332062c3ee831719de27c20c0c361124600640f9862d0c5e18143468379060e115c23b8a37060a14b414a805913e200ec0d28180860f00c44918bc905d60bfc1f98059007600f401f897d13e22adc57d863c81b7036c03542fd8052010c64881bb00d50b9e24881bb17250a8e0ee820080df01bc03682a314010b7621f839d05a30ce451942c3946628ec2a9833505850b1623e8bc885871f7451840d381a626ba160c16507f1072e19c833b14660c5451841c98b4601320e0ca3b140213240c381dd038206cc0d38a37043627c4446848d065225f2002c6a30c7630cc0e481cb12fa001422984cb02f628f44d089f0857f235c26b85ec857327c426389548563276c4f8405387ce014a157c193146d0a8e0fb897c85330d4c2e24069818602fc519892300d20e7213fc18b0f4909f61b38373117506960c381bf037a06c40d28a37124627744f8846b12c231ec4e1426d832206240c78a3704fa27720edc2a10531056e26984dd157e076a0a5c78305be1e4209fc18f138104e60ee8145051d017602e88208267116c39a40b5995617b2049c2d1135d0176049805d016a2f0c09982650252077465c881f02720ef42f88501027e202c0a588a11102023444783730ce2221c1c5897305ce29120a5c5ad1a3d04fe44e82c3113504e640f816703ba04fc290880b0a0204e40ee80990af612dc0468976827f059c09f81390e2504fe0b381dd027e140438784eb100104fe0b383fd18b20c2409c87090e161c44046813e82672f0c65c826503ba04cc29085011016207c2bd814b056a1d943b3808d0b0225dc3ad83bd0131052e0ee85210a02202c154828f1472052c43582a30a1228b20a5c567056104ce13281dd02660aa4147814b02b62272099c57b03ba0ad4099876282b715ec0ee814b0a02134461b414b83ba17c41608099029504ce2f8808d013225ea05acd2300ba001c05a813302b62baa099c133000e1d640ee829107f6001c13685f90a020a9c046827f12d509b60ee829104d90a9e27484eb117109b60ee8099011a25ba099c00702661d1a05ac05d055e09b40ee8007052213c42bd80b5135909fe1e5834700a9056e0ad875884db322405ac15b0299024e049885904da099405a413983ba02e40438c9a816b059c5e183fd114a228c15f80b50e29024e02e8007113221ec3b48265000e21ec154886d03ba2f0c14788a5021a059c45182bf0e2a021c09c881f0af633e4205896d01f6024c24a4139800e32e443d40f38b7a284202ec4870272017407982a719da09fc1448298854f04e4079805d10b20a0c153829999a228ba13fc27f112d04e614c805d81e601745e18d228247048c69d4079874201e202ec0f3057220a413280f3197211fc40f87fd172a04e4141871310d6204c02e413985821c4c44e83bd110204e44098886858716b42c283e90ace16641318258858315ec2f884b7147d02d605a866f0612222215fc989077a17c440f88830b02227a15cc26d000e2e5441d42b1874a21a2134c007107503ce13480f310410abe0038b6d0e8d0a7e003883684d309a4243429d800e20e2134c26910410a66003883484d309a4080841f0eaa224c625876715ee32e426d427d8836248a136c007107909a608081558506059c4d7414d800e1d1a080c007103102ae0038706806b12d40554007800e09a469480350e8501f61fb8cee806b00d4003829d04d900d6003803504fa205a01ac007105200d41d986f704d21a7432d8bad104500d615783b3006a055456f82870a262eec4d2807d198100d61d98a590dee09a434a868f006a0fb45c88561099e0fdc08d83b905ba04020a0c2b10979001e003882081eb19bc40e400795ba001c079cb6d0e85033e279801c816f24c4249400795ba209c0678743006a159c05b800702b6315a067c81f016f0ae469182c1016e0afc05c80cf028203cc290829881e702dc067829f02520afc07987f9029903ce2138867169a341c430837510c5033e01a80b7057e109c161812b19761fe436b40b78572348c06783f1084e03d453e8b89058a03cc05b86e0858b2db43b140f5884e0b14079875b029203d437042c5857e033c15c8b6d0ed228643b142c396d61d5a15fcadd057e0b06079842702921b7a15fc3f1084e02dc56e80cf057e2e2416042bf95ba0afc160c0f30e9d0afe06785bb07e2109c1d084371a0e171c367847f02f20cac04685bb12de25242eb897903ce12cc4ab40f5870203d20abc15713090aee247850a856b15643b242b385a62812152cd310e3d037e06f89a2852b064c6a1427d941e00d2100c019132105ae100816a84ef11ac4cc426d96c200d2135c031159d))))) (q (q (q (ReplayFast.packedGroup 6 0x6fc0004097803e18b43028339012e28ca00bc1e7002d03362f18d2681930fac22040bd84ba284a04bcd4505fe0e72020c4910531008600c88e703e5005e2f0862703e5000e003871c8003008451d89f11422000c0208a370a5e005c000802901d2025c4b780c9017a25f40e580da819328440c8896f147614bc51980c9121e1bc406c897c812f284451b81910f4a000c51d852f002e00043f18467012e07ec5198a01019a132417f830c81d300844f88003008228dc00b8a111476000401481dd126a07bc0ba8c0b12dd00065088191147614bc00389dd03da1e9410e800104620bfc3248aa50bfa276c4be40179422064451d852f000e1f4c233848d124603a40c687a500ae28f40d2896f0432031400b84d9121e1d844be8305011e284c51984850c1e2d3c57641a583221e9401f8a3b0a5e119c246802f03f6334c50085db147e132417087ed0ac61dfa0c6ca111476077449a81ef02e725bc6058c9681d3248c51d8467142214bc00389dd01d207b400c832d1465010601089f10006284451d826d0082248c0b987b30a62149c51981a5147905ce0208923147628440b9800304da1e9410e818d14660c7c071830a831b14c43f180cd06320632066c53106e21f52020c003142209b451d8173000e01040668a3300ae28f41b4831314621034448418b817e2442066c26d02e6001c29880cb067a08e451e864906d2180c17f805a808328ec508817304da1e9400389dd042a01040f982ff0c4e18a435186471a4e28f42488a9b08ee28c419a8a33053225f405f822e80af149c19e4041807e284451d89dd042a00640f986270c5a1a8c3028d2700b226e451e80cb12fa124414c8a328007284451d85210006165c02b8a370aa61534246846703220104257897d0d4a1a8c31d818b019a27dc04b8a0110b625ba0c5c65d1245015e5088a3b000e12e40b9826d0f4a015c491818b0a7a0b0c20d821c80af09b40b98521067a28f429e8a33019608e4324862b03e60cd418189dc800714845088a3b000628dc2a9854d091a064402b80cd012e25bc0f787a5043227dc45e897c819b28440c88a3b000e27740f687a5042a27dc4be8a9313b5015e5088003146e064451d8467091a154c290892301d2015c05c8d11151228c404780cc80af14840018a370aa61234508819101d2248c01f8a3b000e082c4b780c5002e07bc11c80570c91082e5088a37032228ec233848d0aa6148410582ff096213bc3468a01126a0d9a105ca11146e28ec105830912f9082e0c8830681d3248c51d84671422001c4ee81ed003208043d28a950c5e087405f868d12fa12c44ca808e8007284451d800701d2000c491818b092214f41058a33031b0cd4518418b947628440b987a50a42001c2a78a3d063e0ccc4be80db154a00a410e400382e61e94290803f067a28f429e8a33019608e432486450c56180c31d81f313ba0d4417f832900b225bc00181fb18ca28020b9c1dd03de07b44b78ca313b903a61368a10819b006c3b0403795261972010c021019a00dc0b9896f048202343d240378646001c010896f006e0914126808d0fe900de51d802112de033407489dd04ea14844b789f11476248c00b8037146e119c0b982430f4a2a14043808f0ec105ce00387ac806f25bc2a48173146600dc19b8a3082e7001c2a48479146605d406382430dd903a600381f10f4a091412180890dd9033651d802112de05cc4d780cd01d20b420b9c02113e20c5c4b78a3b032628dc2a482d0819b16f412a408382e605c422c8c3880430634010831503ea28ec51e808301aa039c4be8a33181e0d24292835d1091020e0fa82508043063401080d501ce038451d89f1140225f451989230106090406689dd036a2a1451b8467032614b404787b4819b079c13f408393e2001c07089231476020c4ee820519be1fd42ed82a68107062c3d64021831a28ec500831d13e2020c10f825703ba08144ee802103160c5a010c0070fa61f443768383019a0b8c2f080210c4e24ba0c6c18d062a07d451e800706de0354073824d12fa28cc607834906ba20c21b7c1f5013106360c68205194906362de8a3b13e228044ee800703ce1eb441a87f5031a091451b86f90a920de4519436988f22a6a1b3c4c905c10d960be817f001e2a321accc4d13990d1e1a380cb018a259a1a8c49108f213021a3c903019224a219eca931a4d072624b85a703910cb60658a94865717f432e425d8a82097414c860f09322eea194c2ff0c060cec3af8a31062628ca191c255063b0b64348431589b20c5218bc27512450c560fa8c1c81b303644d743038c6a28c205ec0bd121d0bf60fd8acc81b7010c06d41a5863e0692173c045035e0c5202bc60300ad0826104809884f30d1428541a58a7a0b9a06ec0dd135d05b604c820513ba07d450081dd087e248c0c08a3305da07cc313863b02da0c8c4be416d8132077410289dd03e618bc34686270c761a8c23781f51402326406f8a31147a069413c839d13e20bfc55b8303146d0006235848d13861a9435386a30c5205ec000816c85772ab4001816c8563248c518808f05610ae629c8bd08563006c23489b90d562a42035c187004a23b447780e3159228041588a37032227c4022811900d60c7425042b18992038c18f8315073a0e6455280450a4214f41a2897d13e228f44cb86430575) (ReplayFast.packedGroup 6 0x44be80bf017a28dc2398037147a349c03486370d4628cc3028645009a08bc25f81dd11c1007e343801f0e8102f65088923017e063c003800113b618dc35186050c8a08bc15f80bb83ba248c4b787411a8a2a140474037800213344be8a11124611cc3868183092202ec28c84cd05ea0d6c01b8810817702fc0c7800700020134302864b045e07745624069819601a204bc00103ba2f4200dc001073a0bfc1898a310036016406289af12de235c0728a01041e30f44ee406b899a0d4c5e540698a560332026c2ff062626e400d8a30808b07f469e402b88ae00aa01dc497158e11cc25f83ff099a26fc512858b009900de571836a805711742814025902a23041b188c680470ddc13e402188d6006454a401f83fa134c2df4005868e24744ac80c71415000e12f873c80030004002819f1476000c002801f03f625bc19d8302803f2a14518833b02e5001600f8263003e061c4ee8a3b000a28440f6800100462cfc5f1803b008a25f449180bf0041008e00280071476284451e8527106e28ec0028a11147a149c00f818713ba07b400380010a9a06bc4918aa703e5007e4ee8a3b000a28440f68001003e1e9410e80231422238c51e85270f65008e51d8a1108de07b44718a3d0a4e001c011401f803e2772011c54d0a9e0c9413582e712fa28c449180bf0045007e5088195032e0092002c9dd00060004002801f005608ec543402b9476000c00f831512de07c400081a71246061c00380370fea08f4015401f800206a451b8a3b147a148c035801f0476091c034406b800206a451b8a3b147a148c0c38003000e00dc45b806b12de07c44a887f505fe08f416e406b947a148c00381f50132303c06a80e712fa28cc1ae8349116900de003824b047e026401b87f4800b16f40024069813200de0f8896e800b001c3d6800118fa305c0cc4003947600040018005006e28442978a37034631f201bc0050006148451d8001033a31f451b852d146616f40ce896504a900160018a01147600044ee81e7000a284410a852f146e06b43d28195122e248a002c9dd0006148451d8001000a061c0d481a7146e248c2918a3d006e08ec123809912de00ae04b802a806f27740008005034e280451d81e7000e1fd410d823d02da20d2002c5bd140228ec4ee81e70006148400380010fea086c00287d1006e28f45ba825501ce060451940378a46149451b8a3305ce039c0b64005800e280451d89dd03ce1fd410d8001000a28f45ba8c7d0331001651d80030002148c2928a3714660b9c1764003800200140cf8005030e000c51d8a01000e00044ee81e708de007c5088041006e28f2020c2310c921914315863b057500de0d5818712460104015cbe312f9007e11d824704922c7c37a40059402001c51d8001003e284449a8005134225f44cb80370c7628dc322823103360c5a002c01f1476280450889350056132400388eb147a00dc51b8467091601a43f184ed0462192432286a90d3e1a2c00284b10b5e298409583eb069501a650888ef11da00040cd892300af011408c8125094100de63e80008057007c49a8a11006e28040038a3b000201a410c8057005501a65088a3b000e2a145188069134225f44cb833b0c7625bc322823501720262034ca85146228ec2a68ca3112100de51d8a01000227740f3801f142208543d28195032e248c48b8a36803f16f4001c0070002000c0c3801f033a068c0d08a11126a248c3fa8041043225f401b86f30aa628cc06580d30e3900de2a6829e803f000c51d8a01000e00044ee81e70fea086c10a81a7047e08f40b688b6800728040038a3b0002007c0018a11126a1fd410c803700af26844be89970c7619141188235017e030c491806b146500de0038003126a1fd401587d3142226bc0908923033615c451b402b8ae21532012ca3717b6248a001c00111c6007c500800111ba25f414f8007147600944b781e90fea09140018316804b06d4102854b01ce093a00fc007000220dc0038a01147627740f387f5042a086c122832f02f9005e24b89d6800702ec05540018006098c0004003800e27c451d8001030e00ac51b8003142214bc00b896f03de1fd410e81b7000e248c06282390656192200bc275005628dc00189f10002061c49181c509de28ec508852f000e24d401b4003800206f400089230362005c4b7802b146e001c4f88a3b0002061c4ee81f1003e1fd4317823f047a086c3468097052a25f451980bd147a148c0448002802f00ac0038a3b0002005c07081b3004a29ec4ee8a0103ce07043fa4017946e119c4f88187002e0814017878f12fa01a43da852d00ad01a6491830500af0c3c5194017924628dc4f8818713ba015c291852d147a28cc18a80df1402005c4be4057853e092c11f8098808328440038a3b140224d4264818a8057001c06c8a11147600ac4b781ef00021fd40dc821c805703645088a3b000200ac29085270a6228f451981b904d628c42488a11000e28ec000818713ba07b423887f50c520854323829912fa08bc05c8068805706e451d89f1142200ac4be8007030e27740f687f5042a01040e18922808311bc0f680070032015c54a8a3d019628cc29e80408057001c0c3802b13ba06ec4918233017e280411b86490bfa349c17e8a3c8057001c0f6846f04621924315896108e2248c0158a3081b3)) (q (ReplayFast.packedGroup 6 0x134449d402185a6006a00fc79f0f0e01343b7401b8036007c33f8037003e01642028037007e006c00f83fb053616341888cbd17ba1eec2148021050e09bc04c8253057214141338b6e803f0ff421b801b0852052401b829b007e0164224803b00f2001c383808900920e1425d801f12e900ee1b08007103e0534094829d10ea1c1c5bf80490c2a185c1c286630cf619a401e886e803f21d42cf8876803700dc14d803f000e0a3400d801f17ba141c0a488130582109c1348833000e0a7c43886b710dd007e332800702920b042138d23003d006e01f826900360a7a00fc01f007500fe01b8d1700de05840388395007e1d44388866f110900fe03781670636316465c8037072a01c401f805b02c2345c039881f0082159c07a870b00d61c22039c06f1972207c1f4816706360d8462c8037072a00fc02d81611a2e1564370875d0b063182038c06f00d200da037c05900e200da02cc0370146016201fc03703ba01cc01f83fb0f762bbc16586c3051d00fe03981dd006e345c0468081051e333401f808f1972059c1ca857b06360264037853909d625dc40084b6811f3334046816103ba32e40b38395103e15ec18d80990a72010427583c88083207c0208712807f01cc01b808102c200fc3b24081978601ca01fc08d006e01cc0b081dd1a2e0a3c6668cb902ce0e5440f857b056a316418d809907d20d8429c803f09d625da039c03703ba0a2c148842906aa01c668b800700920e54383406f919619bc393406d825a0e7c1a68884803f007c3bb406b8b0e04241d54069858e1eea02dc28908fd01665b6828c808b0b7c022404d8b621a0a024c00710e219bc3ac404585de186a020c08906c20fa462c8389007e19bc443403f856a052c5fd8788807b129c1f7808905be085c2ff89b106860cfc07f80fd05e20bcc2b4856509c60cc201dc0070ef500de21f805c80430a1c23f401f8ee61de42c0877480370d04055401984e60202002c101000316f449180070002284400f8521004200640ca819b13ba28dc26b85370a8625bc51e8a33000a006c4be8045140207842658c091129006e2908007007a01b41a480a50c0e191404682348033008400d801911ba25f200cc021003e14845088923000e000405f8037147a00ec11b86490c8a18ac3018607007e28dc158804113ba006410089b900b602ea020c1fd150900fe01e800108e6150c519834900b2029417f830100da28c45e4896e806f02fc01e8521000e000429c8537146628dc182803f00b1008600f85211422248c0038001030e00dc0348a3d004202e406280cb12de28cc4ca80990a8628c40ee8203041e28dc2348a0100822772010c069147a006c01b8049030e007c2908a111246001c000804d146e15442458021000e132c46c823712de191403980d70d1609e40584069806e2f8c00d4037830e007c2908a110036248c003800112fa02fc0d68a37006e28f415882370c9218ac301819f13ba006413b89b912de016e17f82c4807f18143258236806f25f450880bf035a28dc000853914660c140c38521000e08dc3248603137200640cf89dc803f006c01b88dd006e2844491801f146e066c00d8007000225f405f88e3147a14a4158823708fa1924315803b00d2000201dca110002280401d88d909ae25ba01bca111246007c51b801b006e2f8c51e803f14660c1406585290336001c11b86490c06016a01fc01b006e2844491801f146e00fc05c80c512de26541ce840117a500fe5088be3147a14a401f4021940234f402281dd0042277201fc0dd0dfd00de5088923003e28dc0cd801b12fa00dc51e82b1142202fc0cd80070a5208dc324862b000211f401f806989a6156c27f82a313b900fe0cf803a806f248c4be801f0036127400084cd142202fc01e8a370336001c28c8345006e235c543896f03ba01b43048a9c806f28440038001140201c405286070c8a025c117401f803623bc4768001092e11cc00f8187039212f200fc01b092e248c01b801f007e2a5c026c1ad003500fe5088a3d146614ac0008473092e25f41a481ad0fb629b425f401f892e007c4be81ad152d007e01b8a3d000211cc24b8a11000e02fc0d684bf009a1814325822f03ba007c26b84ff09a600ee5088007140217b45114037800206b401d401b924600044f8801b007e093429d85470492151451e8a33146e064c034897d03ee2804035803712dd01a606086e8807f006c29089f11246001c508818f00d200fc51e85511a4e0cf435181dd0c8a08dc062896f01ca26ba01fc9f11246006c5088069146e12340c78521007e001c00085391466032c3ef897d017a030a034c18f000e000429b8543147a01a4519406b83260004037808d0399006e2de801a806f000406a82088037098c4f88923000e0004508818f006e01ac51e848f1a4e01a431986370c7228cc31486050d1a006c51b8529067a031c232847d011e2a4200dca11031e00fc003800108e6031c06180b90035031e0ee88d1003f007c000406b93e2098c01b89231422063c01f8007000201ac51b848d017a031c51980cb0a660c1411c89d900b1031e0c7803f000e030c05c8c6a818718c40bd40bd83ba2a0c04bc5ed18760782035ca11031e00fc003800108e601ac0c18a3305fe032c04b89c700b300043af805912de006426b89dc806f248c508818f000e) (q (ReplayFast.packedGroup 6 0x1be12c87c7113612ac43f406d887e0002011c35f0046291c0cd8a1a80d7084c10e81d109f901964138055102e099458a85b10252347c3ff82a10212202438880c9007221fa02cc03f103e01b404e829300aa04a460c403f904e019402c803f00aa01ac15585c10bee141c2898143103901ae40f826510520f94221869300d6209202cc82700aa208c032881f02520e0c1f284430d26199c04484e517de0f9422186930d96022427286970b9630a201fc827102e016401982650e8a207c019803e80cb1bdc03782b7103e015403283e502c601c42cb89f880e32cdc4128aef105101be0378263103e295434a868f07ca208c5c087a880df20940328aef00db207c02a83e5166e20a2035c6cb0ace2b6202cc059103d019640b881f00aa01666088a5480ab00cc3a1405380661d42021cc43026d00d62ee821c8067001c40c8015802a24e420a8055006a014c097815918be098c08682ad02a604c421185f70a2602c4021812700660614154890d0f71014e08782a900b2014c147405580aa00d4154886712c6274202ac015006a3534032405382b2043415681530152090c49c8c5f026204bc154899d00aa1354664887c806b05640868015055a24e40978423084210541548417006a17da012c2b301e5005600a8053004a01ac1f686a10d2a1a3c03582a902b221b460685610e62142410385b902722012035c26500cb0aa4416402580a60194154802510d90196154805304ca20b2029c029055220a44fd836c80530994412402590d627ec14b401584c6142418e87a9004a0564088810d15a2054c0218015087a182c20e805307250096284806502b20aa403680250052182c20e826502b2043421e806b00de103c115882280df130c20085ee80d705645fb402982b2044a00ac029002901960ac8690804b098c01682650e1e1bac012850905520564086843d0c1604440a98ad1083a096c021801500a60194261806f045a27d41308a2a804b01ac016843f004a0944144800080df1bbc28a406b8a120094035828902b20b6a035c43f00d60b1c000406b805a099437580250c16107420a8159021a01bc261840100e2049a016c26300d610fc040843f04ca00b401c8509010900b60ac8265055201cc3e28025021a074c3f9808d0c1604440378415083a00b2046c2c70fd617b2037c1590c16044c037813680e7098c035807304ca10fc2848039048202160ac810d0222054c05480ad19920e5c078407380d610fc039808185a60002039c02504ca01cc28481590c1604440898415083a01bc01681370f6d00b6086843d09862e2c200802c80e714241548159021a074c0128265087a182c08881530226105420e809f015a146c0378073023e00b409b87ab0f4a2f3450a8a0303be277a016c4c31262310c0a08595005a3114078407382b204345c5812709860fdc40f8085026e1eba037c423082a2dba012c265055210f4012806f023a098c09286eb010221cc31a83b9096e23ec51f8053058e01ca040c06f004a098c375812504c605640868081011a0b1c166857e811b04340ac8263024a02041548073811a08b2037c43f04ca00940ac810d0002098c03780730dd502364fd8714810310f446e865719dd01ce086811f04c6056416382d30c16105420e8071822200cc0a9843d022604dc2618931188605042ca8b990d0100ce2f386350066203a037c12707ee100425b857b0986292c12c8710804b0994012806b8a12018c0ac80a6804b056421f82a9000e01ac120898704c600e4261824103ba04340ac8b1305520b1c0888153022602a4056851b00de047c01287ab026e33cc0b78014804b29041148925069e290c294802480df05640868153015a146c05482a90222096c30584230842044c01c84c304822c4c0938be702a20f441fb84a30af6157c037820d002a05bc26f406f898604dc036c7ab136501ae147800080d30f4c2c88aba80b7097c555822280b30ab40ae860c80af08ac079405384c6015a012c18f0679008e0118024809b10cc1e64049850a0ba2022c8b312c61f3a020c9d51442289c48c403f8b620f941ab85670ea100f60ee8037157a00ee5108a1f13a900de0f281eb13950086273808d06ee348200fc9330d41006e00d803700d2006c5e1803f0042226c450801f006e006c40980211312207c0b0803b05061d940368868807700dc00d801f09ca0ef43f48361102600844c4881f051e3334283887f008a2212010c037007e006c00f8989103e0ef40b08813004200ec268879b118601ac464403b804200fc00d801f077a00dc13184c3102626242bd881f02d2058407b803b0482292c15a88871102161c0848052807700fc280847f09d22922010c01f003626242bd801b1312207c0b48c5c803f00dc00d8437003e10a42da828505120b54164805b089a1b541e781d90e75007e01b801b007e32e41fe816708a200ec01082830e22226c45084e5011205840508361103e0e7c01e82b5003e19f41c28780807b02240b080a10cde04f44428617070a19a41a188408077006c65c857b02ce207c010803b096e26ea01dc01b050600dc0b0803f011200f401d8763025204f460a8866807b1d9c094813d182a21aa01dc56709ca25ec1088a4c8043006c65c8167007e140404c802108fe15ec046803b096e25dc27584e90e4500ee046857b044a) (ReplayFast.packedGroup 6 0x2c03d80ed01d60e342a1811d024a05ac60188e50772207c2168009003100ee0c38001010600ec3f9402d805a01dc46b8acd009b244c641404b8a7203b2024c0010fe6058c12684fa80230124126818700020044618802e8023093400080110fe5012600082b7051d011e02c805c808700043f981c7006e0c9c40f81f903be27a44f183a9130100f650489830752281a01ac0010fe60514411880b006a0b544db4035800223fc280402780021fcc0a28027006a098c020802f994205c4017803c808300041dd4035806a16ec01380010fe605141668c85026a2cb201ac035008200043f98145043e00cc40b89eb0125010602083f7004e00043f9814502f217b2020c0590069009e00081d5008200d415b87f3028a010c0138058808700045458abd002601fc2dd8001059a016c13d4041800200d41318083056e1fcc0a2816304ca01040218577008b34f4075404380020d940418cab00ee0f6415481d708b2117425e81370f8e1f2c60d872a808300043f9814504ca098c04182b700ce130c03783c30c3d00d64108429178619fc1fe816515c22cec2258a7d0716001c01a401580021fcc02082d70029010600080410fe500f60f182190fe500e61018a74806b21bc43a887b10e219c443b402d83fe3072013c42b0bbd00962ea817119422ccc01781e301d61fec207804d03de26aa00ecca115320f5a00bc0250b92019400089af003a0f8c1f9844309861a4c4da8613098a04a409e81ef18de005c4db401d80020a944c681ed119e26da00bcca1131900564c689b703e224f2008c0b50079002647d88f50752236a001c065020d00061318009000205a400d8241130d0006000801500b90006004801500020adc05c802d04ca005c0018289003a00443e6401d87da007439586b10f9500763e78b370e59005e004801500020adc05c802d0512000c01c81630986005c00e81db0ec90076459876f16f2229a00bcd1b0ec6306c44f40158112000400482890856053c01c802700090006001800100ca0172000c00300ca1f0c000800300ca225a000c00100120ab40ae810d1a92054a000c0090482005414d87bb17ba0b1c4718000802b000c0328009048220ac42a80170876161c35e881f07420fdc00a401785421d3200accef044e0b1c000ca11000227c40c4819113ba106c51b400984c600243d4401183b61cda004c2650012087c00b828901e5002600b8bc30012004400a88a300ba2bc40294015800622cc38c88ad002a1ff43b74011802e0a2400180091786004402e828909f2176c2b083ed1a6900460088159130d004600e80110d5a0172008c0350b0e2264008889e806b1c844b18724803b061c00e80350b0a010c3b580110ed9010e02184a9183622aa021c0430b0a16741f6805c80872c1435d403591620114457401d8e2e1c6c60d86e280230fb42548b8708a900261328017013a0b343f88289030e000c570801d00b20024008401d8b6a10ec14483a108560fdc03c8ccf02b6048a004c4f905ee11841ac8008802f005c00e82d90047006c4d7401d802e006c0b38986802f208400180648023004450840038006058c20840118dfa08ac429400f80d601a4048813e80070c74001400999a600d2001c00f0b76000c369842b0b8e0222001c26504c6000c00783d905522f0c5d1400385520a0c131800300c2003c02b826510f2237467b804b008e02cc21c83d917860024167801d0986004400b401d8802014417c87d90862124c09b401799ee21e4261839d026e0bec669836a80132f0c1ec80090111004628b869a80130e841fb807107c202dc09b400384ca003c00882cf07b2098c0018b3d11c61f9428b86010d5e00242be83a107ee10ac00e84f309360f8408c811513ce04da004c263001e0f6428b86af0fca18044718b3d0506176c279849b008602140244003801e098c5e18011059e0a0c004808101120fdc2158431024610ac3668d1900ea004c00140099786005c0bf8c1702fa013c22b845f001205dc4698023074201f2011c009103e0144082857d05d60e7401180728103004400782cf010210ac00e808583fa0e4a021cb3504be0034085817707c2049409b401184c6003c2dd828300222d6413d841d083202041fb807119de0b6c21881170242010c0674011801e098c5e18283166a004416d81210236022403883b711aa03e409b4081801e2f0c044400f82aa003a039c92d124e0ea4483406b80d224540c4891a80d3248404889d280af0184057401182fe05f422f801104bd003e154800f00ba003c132874310522e5460d885c801f0aac1418cad00ae0aac5dc85910b260a0c5778263001e090c16d864f00d1003e141826305562ee402b83d30b7a01c42e0800f00d5015e02b8aef00b22152038c3f7010201c2007c00f00160f52035c08500d601ca02bc05701130164410405785060aac577826300ae090c26a82db177213dc0b18069823601a45ac8cc1001a022401a405784c60a0c04687a91046258c02b86fc811b098c57780390f522bbc261808d095212b2046c163136902266698070810b346427a406b96b2321455581cf001a025401a847b00d5020631a85e719a60ed40068aab16b101ce1fb8b5900e60ee40818a4f19b600d2039c07305ca00c40354073812a00d423e806a80e30fdc31a879907722d6408187c9149d)))) (q (q (ReplayFast.packedGroup 4 0xb94018850309a600da006c2b70002058c3f989b709d6209a004c7b1000b0994006800f0012061c002892311da23bc1fe82c119de130c15789f0801b003c004818700ce099400689a8801f002401a400d830e019c0374009849a061c0b180010fe600441548009001e0aac5768a6b0a260b6c00c800d0026058c12680110552003c57682ab14d6144c0068001030e0b6c00c84d5093e002400e87f2801b0f7c0068063195e1e9c15e8be6803b04dc239853d0a0a03bc04d401380be2a8c3978cc100262d1c00e804b0a09007600083ca803305c46578220801f003c00c8009049a0102007c019049a0074012802b01a2003a015c019049a0994008801d058e0004004818702c6051c012802d07961fdc12f87dd0efa00bc1df802b15461304140847508261e64023402f81c6003a015c2650012006400e8187004a00b4000824d056e058c0a3856f005634fa016c163049a00040a385f1056e04dc08e812500c6038c2a98c0302be0ee440f842d008600f2012c0010efa351a00ec0190012012200cc009049a061c0b180010fe600740174009849a061c0b180010fe60024012800904ca09340c380010032235c03b8acd009a075a00cc24d00021d043f94009802209940c3800106ca09340b18001030e00b4639808304e217c415b803b1516) (ReplayFast.packedGroup 3 0x360ee82a4800300043f9400b83ba057a004c169004500161318003804e00241328003000a058c00087f300ca0aa402c800b002e1fba005c0031046002400180050016161c1be87d700ce00d4036400b8012001403282a900021fcc3958129004100260138265001200040018501077a130c00d8005104e1ef44118a350f8d000e00185f1056e001401f87c28007058c1268001028e0fdc2f882b7000a0994152800d0016300c007813302ae321c00183b90f3204745278413082a0a0401c8044801f093400087f3058e1552005c00d07ee00041528265056e09343f9800b0206003c54585ec801f00043f9815f0772)) (q (ReplayFast.packedGroup 2 0xcc3a1812900b2004400982ab15de00043998035199a2bb426a83d307b60034005853908fa0c841dc80fb0276184c34986f706fe206a006c3d300020054131800c8027001401987430002051409480130e2a298c389401380661d0c0948001010e04f43088a7f14a620a2008c10102720002007c0010201) (q (ReplayFast.packedGroup 1 0x2440c4001801e000405c87328003022c0028101000220840b3893680070404000c05500520004094801f04c6000c37b4005803620840038819000a) (ReplayFast.packedGroup 0 0x21bdc0018821000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18531 : (runProg 6 (evenMask 217) (s18531,get4 s18531 0) p18531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h30 h64 h76 h78 h87 h90 h91 h92 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4369 u23 23) u26 26) u87 87) u90 90)
  have u81 := (R (R (R (R Z4370 u23 23) u26 26) u87 87) u90 90)
  have u33 := (R (R (R (R Z4371 u23 23) u26 26) u87 87) u90 90)
  have u97 := (R (R (R (R Z4372 u23 23) u26 26) u87 87) u90 90)
  have u14 := (R (R (R (R (R Z5102 u23 23) u26 26) u78 78) u87 87) u90 90)
  have u27 := (R (R (R (R (R Z5509 u23 23) u26 26) u87 87) u90 90) u91 91)
  have u38 := (R (R (R (R (R Z5513 u23 23) u26 26) u87 87) u90 90) u102 102)
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have good : Claims4 f s18531 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5428 u23 23) u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1130,(R (R (R Z7604 u30 30) u64 64) u128 128),Z1130,Z1130⟩,(R u107 (R u76 Z2277 76) 107),Z3328⟩,⟨⟨(R u65 Z239 65),(R (R Z5623 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1518,(R u113 Z2556 113),Z3716⟩,⟨⟨(R u76 Z489 76),Z6719,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1850,(R Z2784 u102 102),(R (R Z4824 u23 23) u87 87)⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z7201 u64 64) u128 128),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,Z2068,(R Z2998 u90 90),Z5282⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5516 u23 23) u26 26) u87 87) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1214,(R (R Z7687 u64 64) u128 128),Z1214,Z1214⟩,(R u109 Z2326 109),Z3464⟩,⟨⟨Z309,(R (R Z5650 u26 26) u90 90),Z309,Z309⟩,(R u27 Z1584 27),(R u113 Z2617 113),Z3773⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R (R Z6828 u64 64) u128 128),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,Z1884,Z2840,Z4897⟩,⟨⟨Z1018,(R Z7345 u16 16),Z1018,Z1018⟩,(R u109 (R u107 Z2129 107) 109),(R u92 Z3082 92),Z5311⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5556 u23 23) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1241,(R (R Z7811 u64 64) u128 128),Z1241,Z1241⟩,(R (R Z2457 u16 16) u46 46),Z3524⟩,⟨⟨Z360,Z5807,Z360,Z360⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),Z2678,Z3861⟩,⟨⟨Z724,Z6934,Z724,Z724⟩,(R (R u38 Z1967 38) u46 46),Z2876,Z5219⟩,⟨⟨Z1034,(R (R Z7410 u64 64) u128 128),Z1034,Z1034⟩,(R u43 Z2214 43),(R u109 Z3147 109),(R (R Z5346 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5599 u26 26) u90 90),(R u76 Z176 76),(R u76 Z176 76)⟩,(R u27 Z1371 27),(R u113 Z2515 113),Z3653⟩,⟨⟨Z391,Z6332,Z391,Z391⟩,Z1771,Z2734,(R (R Z4771 u26 26) u90 90)⟩,⟨⟨Z813,(R Z6983 u30 30),Z813,Z813⟩,Z2049,Z2946,(R (R Z5242 u26 26) u90 90)⟩,⟨⟨Z1098,(R (R Z7467 u64 64) u128 128),Z1098,Z1098⟩,(R u107 Z2241 107),Z3209,Z5405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5440 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1137,(R (R Z7632 u64 64) u128 128),Z1137,Z1137⟩,(R u45 Z2311 45),Z3388⟩,⟨⟨(R u38 (R u14 Z262 14) 38),(R (R Z5637 u26 26) u90 90),(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,Z1560,Z2575,Z3735⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z6767 u16 16),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,Z1859,Z2795,(R (R Z4829 u26 26) u90 90)⟩,⟨⟨Z990,(R Z7295 u16 16),Z990,Z990⟩,Z2083,(R u43 (R u27 Z3018 27) 43),Z5296⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5520 u23 23) u26 26) u87 87) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1219,(R (R (R Z7704 u30 30) u64 64) u128 128),Z1219,Z1219⟩,(R u109 Z2358 109),Z3489⟩,⟨⟨Z331,Z5742,Z331,Z331⟩,Z1601,Z2646,Z3795⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z6873 u64 64) u128 128),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,Z1888,Z2847,(R (R Z5194 u23 23) u87 87)⟩,⟨⟨Z1022,(R (R Z7365 u16 16) u30 30),Z1022,Z1022⟩,Z2175,(R Z3099 u128 128),(R (R (R (R Z5327 u23 23) u26 26) u87 87) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5568 u23 23) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1245,(R (R Z7845 u64 64) u128 128),Z1245,Z1245⟩,(R Z2482 u128 128),Z3547⟩,⟨⟨Z369,Z5848,Z369,Z369⟩,Z1653,(R u49 Z2688 49),Z3873⟩,⟨⟨Z750,(R (R Z6945 u64 64) u128 128),Z750,Z750⟩,Z2006,Z2885,(R (R Z5226 u23 23) u87 87)⟩,⟨⟨(R (R Z1063 u17 17) u23 23),Z7419,(R (R Z1063 u17 17) u23 23),(R (R Z1063 u17 17) u23 23)⟩,(R u43 Z2223 43),Z3158,(R (R Z5350 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R Z5605 u26 26) u90 90),(R u76 Z187 76),(R u76 Z187 76)⟩,Z1477,(R u49 Z2525 49),Z3675⟩,⟨⟨Z399,(R (R Z6492 u64 64) u128 128),Z399,Z399⟩,(R (R Z1780 u97 97) u102 102),(R u38 Z2750 38),(R (R Z4785 u23 23) u87 87)⟩,⟨⟨Z823,(R Z7004 u30 30),Z823,Z823⟩,(R u38 Z2053 38),Z2960,(R (R Z5246 u26 26) u90 90)⟩,⟨⟨Z1105,(R (R Z7488 u64 64) u128 128),Z1105,Z1105⟩,(R u43 Z2245 43),(R Z3234 u64 64),Z5411⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5477,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1141,(R (R (R Z7659 u30 30) u64 64) u128 128),Z1141,Z1141⟩,(R u109 Z2315 109),Z3451⟩,⟨⟨Z285,(R (R Z5642 u26 26) u90 90),Z285,Z285⟩,(R (R Z1571 u78 78) u90 90),(R u113 Z2602 113),Z3758⟩,⟨⟨(R u107 Z551 107),Z6781,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1870,Z2819,(R (R Z4835 u26 26) u90 90)⟩,⟨⟨Z996,(R (R Z7311 u16 16) u30 30),Z996,Z996⟩,Z2093,(R u107 Z3037 107),Z5301⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5544 u23 23) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1223 u23 23),(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z1223 u23 23),(R Z1223 u23 23)⟩,(R u45 (R u43 Z2393 43) 45),Z3498⟩,⟨⟨(R Z349 u87 87),Z5749,(R Z349 u87 87),(R Z349 u87 87)⟩,(R (R Z1619 u87 87) u91 91),Z2651,Z3818⟩,⟨⟨(R u109 Z659 109),(R Z6917 u16 16),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u45 (R u38 Z1899 38) 45),Z2856,Z5202⟩,⟨⟨(R u92 Z1026 92),(R Z7373 u16 16),(R u92 Z1026 92),(R u92 Z1026 92)⟩,Z2201,(R u45 Z3115 45),(R (R Z5335 u23 23) u87 87)⟩⟩,⟨⟨⟨Z139,(R (R Z5576 u23 23) u87 87),Z139,Z139⟩,(R Z1250 u87 87),(R Z2486 u128 128),Z3614⟩,⟨⟨Z380,Z5860,Z380,Z380⟩,Z1659,(R u113 Z2713 113),Z3878⟩,⟨⟨Z774,Z6960,Z774,Z774⟩,Z2021,(R Z2891 u128 128),(R (R Z5232 u23 23) u87 87)⟩,⟨⟨Z1077,Z7430,Z1077,Z1077⟩,(R u107 Z2228 107),(R (R (R Z3184 u30 30) u46 46) u64 64),Z5377⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5610 u26 26) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1500,(R u49 Z2532 49),Z3683⟩,⟨⟨Z405,(R (R Z6626 u64 64) u128 128),Z405,Z405⟩,(R u43 Z1792 43),Z2764,Z4795⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z7015 u64 64) u128 128),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,(R u38 Z2060 38),Z2983,Z5267⟩,⟨⟨Z1114,(R (R (R Z7538 u30 30) u64 64) u128 128),Z1114,Z1114⟩,(R u107 Z2269 107),Z3255,Z5416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5511 u23 23) u26 26) u87 87) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1145,(R (R Z7672 u64 64) u128 128),Z1145,Z1145⟩,(R u109 Z2321 109),Z3456⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z5646 u26 26) u90 90),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,Z1576,(R u113 Z2612 113),Z3762⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z6801,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1879,(R Z2836 u87 87),Z4856⟩,⟨⟨Z1005,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1005,Z1005⟩,(R Z2097 u102 102),(R Z3073 u64 64),Z5307⟩⟩,⟨⟨⟨Z87,(R (R Z5548 u23 23) u87 87),Z87,Z87⟩,⟨Z1227,(R Z7792 u30 30),Z1227,Z1227⟩,(R u109 (R u107 Z2419 107) 109),Z3506⟩,⟨⟨Z353,Z5784,Z353,Z353⟩,Z1625,Z2671,Z3854⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),(R Z6928 u16 16),(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,(R u38 Z1959 38),Z2869,Z5206⟩,⟨⟨(R u92 Z1030 92),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u92 Z1030 92),(R u92 Z1030 92)⟩,Z2205,(R u109 Z3139 109),(R (R Z5341 u26 26) u90 90)⟩⟩,⟨⟨⟨Z164,(R (R Z5580 u23 23) u87 87),Z164,Z164⟩,Z1254,(R u113 Z2507 113),Z3618⟩,⟨⟨Z384,Z6012,Z384,Z384⟩,(R u92 Z1668 92),(R u113 Z2720 113),Z3884⟩,⟨⟨(R u76 Z809 76),(R Z6973 u30 30),(R u76 Z809 76),(R u76 Z809 76)⟩,Z2043,(R u113 Z2928 113),(R (R Z5237 u26 26) u90 90)⟩,⟨⟨(R Z1093 u81 81),(R Z7456 u30 30),(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R u107 Z2235 107),(R Z3205 u128 128),Z5398⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5615 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1514,(R u113 Z2552 113),Z3708⟩,⟨⟨(R u65 Z446 65),(R (R Z6708 u64 64) u128 128),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u107 Z1819 107),Z2775,(R (R Z4816 u23 23) u87 87)⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z7033 u64 64) u128 128),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,(R u38 Z2064 38),(R Z2994 u90 90),Z5274⟩,⟨⟨Z1126,Z7574,Z1126,Z1126⟩,(R u107 Z2273 107),(R Z3262 u128 128),(R (R Z5424 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5429 u23 23) u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1131,Z7609,Z1131,Z1131⟩,(R u107 (R u76 Z2278 76) 107),Z3353⟩,⟨⟨Z247,(R (R Z5624 u26 26) u90 90),Z247,Z247⟩,Z1547,(R u113 Z2557 113),Z3718⟩,⟨⟨(R u76 Z500 76),(R Z6722 u30 30),(R u76 Z500 76),(R u76 Z500 76)⟩,Z1853,(R Z2785 u102 102),(R (R Z4825 u23 23) u87 87)⟩,⟨⟨(R (R Z986 u81 81) u91 91),(R (R Z7226 u64 64) u128 128),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,Z2069,Z2999,Z5283⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z5517 u23 23) u26 26) u87 87) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1215,(R Z7698 u30 30),Z1215,Z1215⟩,(R u109 Z2327 109),Z3465⟩,⟨⟨Z318,(R (R Z5651 u26 26) u90 90),Z318,Z318⟩,(R u27 Z1585 27),Z2626,Z3774⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,Z1885,Z2841,Z4899⟩,⟨⟨Z1019,(R Z7349 u16 16),Z1019,Z1019⟩,(R u109 (R u107 Z2140 107) 109),(R u92 Z3087 92),Z5312⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5557 u23 23) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1242,(R (R Z7816 u64 64) u128 128),Z1242,Z1242⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3525⟩,⟨⟨Z363,Z5812,Z363,Z363⟩,(R (R (R Z1650 u16 16) u28 28) u64 64),Z2679,Z3863⟩,⟨⟨(R Z746 u16 16),Z6935,(R Z746 u16 16),(R Z746 u16 16)⟩,(R (R u38 Z1969 38) u46 46),Z2878,(R (R (R (R Z5222 u23 23) u26 26) u87 87) u90 90)⟩,⟨⟨(R u92 Z1035 92),Z7411,(R u92 Z1035 92),(R u92 Z1035 92)⟩,(R u43 Z2218 43),(R u109 Z3150 109),(R (R Z5347 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5601 u26 26) u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,(R u92 (R u76 Z1456 76) 92),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3654⟩,⟨⟨Z392,Z6356,Z392,Z392⟩,Z1772,(R u38 Z2737 38),Z4773⟩,⟨⟨(R u76 Z820 76),Z6988,(R u76 Z820 76),(R u76 Z820 76)⟩,(R u38 Z2050 38),Z2947,(R (R Z5243 u26 26) u90 90)⟩,⟨⟨Z1099,(R (R Z7473 u64 64) u128 128),Z1099,Z1099⟩,Z2242,(R Z3210 u128 128),Z5408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5441 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1138,(R Z7654 u30 30),Z1138,Z1138⟩,(R (R u45 Z2312 45) u46 46),Z3395⟩,⟨⟨(R u38 Z263 38),(R (R Z5639 u26 26) u90 90),(R u38 Z263 38),(R u38 Z263 38)⟩,(R (R Z1566 u78 78) u90 90),(R u49 Z2576 49),Z3739⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z6770 u16 16) u30 30),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,Z1864,(R Z2810 u23 23),(R (R Z4831 u26 26) u90 90)⟩,⟨⟨Z992,(R (R Z7298 u16 16) u30 30),Z992,Z992⟩,Z2084,(R u107 Z3028 107),Z5298⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5537 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1220,(R (R Z7726 u64 64) u128 128),Z1220,Z1220⟩,(R u109 Z2361 109),Z3491⟩,⟨⟨Z333,Z5743,Z333,Z333⟩,Z1602,Z2647,Z3799⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z6877 u64 64) u128 128),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,Z1889,Z2850,(R (R Z5195 u26 26) u90 90)⟩,⟨⟨(R u92 Z1023 92),(R (R Z7366 u16 16) u30 30),(R u92 Z1023 92),(R u92 Z1023 92)⟩,(R Z2176 u46 46),Z3105,(R (R Z5329 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5572 u23 23) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1246,(R (R Z7848 u64 64) u128 128),Z1246,Z1246⟩,Z2483,Z3550⟩,⟨⟨Z372,Z5850,Z372,Z372⟩,Z1654,(R u49 Z2694 49),Z3874⟩,⟨⟨Z758,Z6947,Z758,Z758⟩,Z2017,(R Z2887 u128 128),(R (R Z5229 u23 23) u87 87)⟩,⟨⟨(R (R Z1064 u17 17) u23 23),(R (R Z7422 u64 64) u128 128),(R (R Z1064 u17 17) u23 23),(R (R Z1064 u17 17) u23 23)⟩,(R u43 Z2224 43),(R (R Z3179 u46 46) u64 64),(R (R Z5351 u26 26) u90 90)⟩⟩,⟨⟨⟨Z190,(R (R Z5606 u26 26) u90 90),Z190,Z190⟩,(R Z1490 u30 30),(R u49 Z2526 49),Z3677⟩,⟨⟨Z400,(R (R (R Z6597 u30 30) u64 64) u128 128),Z400,Z400⟩,(R (R Z1782 u97 97) u102 102),(R u38 Z2754 38),(R (R Z4786 u26 26) u90 90)⟩,⟨⟨(R (R Z904 u17 17) u26 26),(R Z7005 u30 30),(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,Z2056,Z2973,Z5263⟩,⟨⟨Z1107,(R (R Z7500 u64 64) u128 128),Z1107,Z1107⟩,(R u43 Z2247 43),(R Z3236 u64 64),Z5412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5478,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1142,Z7662,Z1142,Z1142⟩,(R u109 Z2316 109),Z3452⟩,⟨⟨(R Z294 u78 78),(R (R Z5643 u26 26) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1572,(R u113 Z2603 113),Z3759⟩,⟨⟨(R u107 Z556 107),Z6788,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1875,Z2821,(R (R Z4836 u26 26) u90 90)⟩,⟨⟨Z999,(R (R (R Z7319 u16 16) u64 64) u128 128),Z999,Z999⟩,Z2094,(R u107 Z3042 107),Z5302⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5545 u23 23) u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1224 u23 23),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z1224 u23 23),(R Z1224 u23 23)⟩,(R u45 (R u43 Z2394 43) 45),Z3500⟩,⟨⟨(R Z350 u87 87),Z5751,(R Z350 u87 87),(R Z350 u87 87)⟩,(R (R Z1620 u87 87) u91 91),Z2659,Z3825⟩,⟨⟨(R u109 Z660 109),(R Z6919 u16 16),(R u109 Z660 109),(R u109 Z660 109)⟩,(R (R Z1939 u97 97) u102 102),Z2859,Z5203⟩,⟨⟨Z1027,(R (R (R Z7376 u16 16) u64 64) u128 128),Z1027,Z1027⟩,Z2202,(R u45 Z3121 45),(R (R Z5336 u23 23) u87 87)⟩⟩,⟨⟨⟨Z141,(R (R Z5577 u23 23) u87 87),Z141,Z141⟩,(R Z1251 u87 87),(R u49 Z2495 49),Z3615⟩,⟨⟨Z381,Z5972,Z381,Z381⟩,(R u92 Z1662 92),(R u113 Z2714 113),Z3880⟩,⟨⟨Z775,(R Z6962 u30 30),Z775,Z775⟩,Z2032,(R Z2892 u128 128),(R (R Z5233 u23 23) u87 87)⟩,⟨⟨(R (R Z1089 u81 81) u87 87),(R (R Z7433 u64 64) u128 128),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,(R u107 Z2229 107),Z3189,Z5378⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5611 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1501,(R u113 Z2549 113),Z3684⟩,⟨⟨(R u1 Z408 1),(R (R Z6628 u64 64) u128 128),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u43 Z1793 43),Z2769,(R (R Z4799 u23 23) u87 87)⟩,⟨⟨(R (R Z931 u81 81) u90 90),Z7023,(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,(R u38 Z2061 38),Z2984,Z5268⟩,⟨⟨Z1123,(R (R Z7545 u64 64) u128 128),Z1123,Z1123⟩,(R u107 Z2270 107),(R Z3258 u128 128),(R (R (R (R Z5418 u23 23) u26 26) u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z5512 u23 23) u26 26) u87 87) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1146,(R (R Z7677 u64 64) u128 128),Z1146,Z1146⟩,(R u109 Z2323 109),Z3460⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z5647 u26 26) u90 90),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,(R u27 Z1578 27),(R u113 Z2613 113),Z3763⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R (R Z6805 u64 64) u128 128),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,Z1880,(R Z2837 u87 87),Z4858⟩,⟨⟨Z1008,(R Z7338 u16 16),Z1008,Z1008⟩,(R Z2099 u102 102),(R (R Z3075 u28 28) u64 64),Z5308⟩⟩,⟨⟨⟨Z88,(R (R Z5549 u23 23) u87 87),Z88,Z88⟩,⟨Z1238,(R (R (R Z7793 u30 30) u64 64) u128 128),Z1238,Z1238⟩,(R u109 (R u107 Z2420 107) 109),Z3517⟩,⟨⟨Z354,Z5797,Z354,Z354⟩,(R (R (R Z1646 u16 16) u28 28) u30 30),Z2675,Z3858⟩,⟨⟨(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R Z6930 u16 16),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46)⟩,(R u38 Z1962 38),Z2870,(R (R Z5208 u23 23) u87 87)⟩,⟨⟨Z1031,(R (R (R Z7397 u16 16) u64 64) u128 128),Z1031,Z1031⟩,Z2206,(R u109 Z3141 109),(R (R Z5342 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5582 u23 23) u87 87),(R Z166 u12 12),(R Z166 u12 12)⟩,(R (R (R Z1301 u81 81) u90 90) u91 91),(R u113 Z2508 113),Z3619⟩,⟨⟨Z386,(R (R Z6230 u64 64) u128 128),Z386,Z386⟩,(R Z1675 u128 128),(R u113 Z2725 113),Z3885⟩,⟨⟨(R u76 Z810 76),Z6977,(R u76 Z810 76),(R u76 Z810 76)⟩,Z2044,(R u113 Z2934 113),(R (R Z5238 u26 26) u90 90)⟩,⟨⟨(R (R Z1094 u81 81) u87 87),(R Z7457 u30 30),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,(R u107 Z2238 107),(R Z3206 u128 128),Z5399⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5616 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1515,(R u113 Z2553 113),Z3710⟩,⟨⟨Z459,(R (R Z6710 u64 64) u128 128),Z459,Z459⟩,(R u107 Z1828 107),Z2778,(R (R Z4820 u23 23) u87 87)⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R (R Z7036 u64 64) u128 128),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,(R u38 Z2065 38),(R Z2995 u90 90),Z5275⟩,⟨⟨Z1127,(R (R Z7577 u64 64) u128 128),Z1127,Z1127⟩,(R u107 Z2274 107),Z3263,(R (R Z5425 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5432 u26 26) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1133,(R (R Z7611 u64 64) u128 128),Z1133,Z1133⟩,(R u45 Z2309 45),Z3357⟩,⟨⟨(R u38 (R u14 Z256 14) 38),(R (R Z5635 u26 26) u90 90),(R u38 (R u14 Z256 14) 38),(R u38 (R u14 Z256 14) 38)⟩,Z1549,(R u113 Z2558 113),Z3721⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z6726,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,Z1856,(R Z2786 u102 102),(R (R Z4827 u26 26) u90 90)⟩,⟨⟨(R (R (R Z988 u81 81) u87 87) u91 91),(R (R Z7237 u64 64) u128 128),(R (R (R Z988 u81 81) u87 87) u91 91),(R (R (R Z988 u81 81) u87 87) u91 91)⟩,Z2080,(R u43 Z3005 43),Z5292⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5518 u23 23) u26 26) u87 87) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1217,(R Z7700 u30 30),Z1217,Z1217⟩,(R u109 Z2328 109),Z3467⟩,⟨⟨(R Z323 u23 23),(R (R Z5652 u26 26) u90 90),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1588,Z2628,Z3793⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R (R Z6862 u64 64) u128 128),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,Z1886,Z2843,Z4900⟩,⟨⟨(R u92 Z1020 92),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u92 Z1020 92),(R u92 Z1020 92)⟩,(R u109 (R u107 Z2141 107) 109),(R u92 Z3093 92),(R (R Z5313 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5566 u23 23) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1243,Z7819,Z1243,Z1243⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3545⟩,⟨⟨Z365,Z5840,Z365,Z365⟩,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z2680,Z3866⟩,⟨⟨(R Z747 u16 16),(R Z6937 u30 30),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1996,Z2879,(R (R Z5224 u23 23) u87 87)⟩,⟨⟨Z1038,Z7412,Z1038,Z1038⟩,(R u43 Z2221 43),(R u109 Z3151 109),(R (R Z5348 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5603 u26 26) u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,(R u92 (R u76 Z1458 76) 92),Z2522,Z3671⟩,⟨⟨Z394,Z6384,Z394,Z394⟩,Z1777,(R u38 Z2748 38),Z4782⟩,⟨⟨(R u76 Z821 76),(R Z7001 u30 30),(R u76 Z821 76),(R u76 Z821 76)⟩,(R u38 Z2051 38),Z2949,(R (R Z5244 u26 26) u90 90)⟩,⟨⟨Z1101,(R (R Z7482 u64 64) u128 128),Z1101,Z1101⟩,(R u43 Z2243 43),Z3211,Z5409⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5442 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1139,(R Z7655 u30 30),Z1139,Z1139⟩,(R u109 Z2313 109),Z3397⟩,⟨⟨(R u38 (R u14 Z267 14) 38),(R (R Z5640 u26 26) u90 90),(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,(R (R Z1568 u78 78) u90 90),(R u49 Z2579 49),Z3741⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,Z1866,Z2815,(R (R Z4833 u26 26) u90 90)⟩,⟨⟨Z993,(R (R (R Z7306 u16 16) u64 64) u128 128),Z993,Z993⟩,Z2085,(R u107 Z3031 107),Z5299⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5539 u23 23) u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1221,(R Z7772 u30 30),Z1221,Z1221⟩,(R (R Z2381 u78 78) u102 102),Z3495⟩,⟨⟨Z335,Z5744,Z335,Z335⟩,Z1608,Z2648,Z3800⟩,⟨⟨(R u45 Z634 45),(R (R Z6883 u64 64) u128 128),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1890,Z2852,Z5197⟩,⟨⟨(R u92 Z1024 92),(R (R Z7368 u16 16) u30 30),(R u92 Z1024 92),(R u92 Z1024 92)⟩,(R Z2177 u46 46),(R u45 Z3108 45),(R (R Z5330 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5573 u23 23) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1247,(R (R Z7851 u64 64) u128 128),Z1247,Z1247⟩,(R Z2484 u128 128),Z3596⟩,⟨⟨(R Z377 u16 16),Z5856,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u92 Z1656 92),(R u113 Z2708 113),Z3875⟩,⟨⟨Z772,Z6954,Z772,Z772⟩,Z2018,(R Z2888 u128 128),(R (R Z5230 u23 23) u87 87)⟩,⟨⟨(R (R Z1065 u17 17) u23 23),(R Z7425 u30 30),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,(R u43 Z2225 43),(R (R (R Z3181 u30 30) u46 46) u64 64),Z5370⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5607 u26 26) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1493,(R u49 Z2528 49),Z3680⟩,⟨⟨Z403,(R (R (R Z6598 u30 30) u64 64) u128 128),Z403,Z403⟩,Z1784,Z2756,Z4789⟩,⟨⟨(R Z906 u17 17),(R Z7007 u30 30),(R Z906 u17 17),(R Z906 u17 17)⟩,Z2057,Z2975,Z5264⟩,⟨⟨Z1108,Z7507,Z1108,Z1108⟩,(R u43 Z2248 43),Z3237,Z5413⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5503,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1143,Z7664,Z1143,Z1143⟩,(R u109 Z2317 109),Z3454⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z5644 u26 26) u90 90),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,(R u27 Z1573 27),(R u113 Z2604 113),Z3760⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R (R Z6792 u64 64) u128 128),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1876,Z2834,(R (R Z4837 u26 26) u90 90)⟩,⟨⟨Z1001,(R Z7320 u16 16),Z1001,Z1001⟩,Z2095,(R Z3047 u91 91),Z5305⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5546 u23 23) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1225 u23 23),(R Z7787 u30 30),(R Z1225 u23 23),(R Z1225 u23 23)⟩,(R u45 (R u43 Z2395 43) 45),Z3501⟩,⟨⟨(R Z351 u87 87),Z5770,(R Z351 u87 87),(R Z351 u87 87)⟩,(R Z1621 u91 91),Z2665,Z3829⟩,⟨⟨(R u109 Z663 109),(R Z6920 u16 16),(R u109 Z663 109),(R u109 Z663 109)⟩,(R u38 Z1955 38),(R Z2862 u64 64),Z5204⟩,⟨⟨Z1028,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1028,Z1028⟩,Z2203,(R u109 Z3134 109),(R (R Z5337 u23 23) u87 87)⟩⟩,⟨⟨⟨Z160,(R (R Z5578 u23 23) u87 87),Z160,Z160⟩,(R Z1252 u87 87),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3616⟩,⟨⟨Z382,Z5976,Z382,Z382⟩,(R u92 Z1663 92),(R u113 Z2718 113),Z3881⟩,⟨⟨Z776,Z6967,Z776,Z776⟩,Z2038,(R u113 Z2921 113),(R (R Z5234 u23 23) u87 87)⟩,⟨⟨(R (R Z1090 u81 81) u87 87),Z7440,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,(R u107 Z2230 107),Z3201,Z5386⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5613 u26 26) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1503,(R u113 Z2550 113),Z3688⟩,⟨⟨(R u65 Z437 65),(R (R Z6650 u64 64) u128 128),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u107 Z1815 107),Z2771,Z4809⟩,⟨⟨(R Z932 u81 81),(R (R Z7030 u64 64) u128 128),(R Z932 u81 81),(R Z932 u81 81)⟩,(R u38 Z2062 38),Z2986,Z5271⟩,⟨⟨Z1124,(R (R Z7560 u64 64) u128 128),Z1124,Z1124⟩,(R u107 Z2271 107),(R Z3260 u128 128),(R (R Z5421 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5514 u23 23) u26 26) u87 87) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1147,(R (R Z7681 u64 64) u128 128),Z1147,Z1147⟩,(R u109 Z2324 109),Z3462⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z5648 u26 26) u90 90),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,(R u27 Z1579 27),(R u113 Z2614 113),Z3764⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z6820 u30 30),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1881,(R Z2838 u87 87),Z4864⟩,⟨⟨Z1016,(R Z7339 u16 16),Z1016,Z1016⟩,(R Z2101 u102 102),(R (R Z3077 u28 28) u64 64),Z5309⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5550 u23 23) u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1239,(R (R (R Z7795 u30 30) u64 64) u128 128),Z1239,Z1239⟩,(R u109 (R u107 Z2421 107) 109),Z3519⟩,⟨⟨Z356,Z5798,Z356,Z356⟩,(R (R (R Z1647 u28 28) u30 30) u64 64),Z2676,Z3859⟩,⟨⟨(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46),(R (R (R Z6931 u16 16) u64 64) u128 128),(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46)⟩,(R (R u38 Z1964 38) u46 46),Z2872,(R (R Z5209 u26 26) u90 90)⟩,⟨⟨(R u92 Z1032 92),Z7399,(R u92 Z1032 92),(R u92 Z1032 92)⟩,(R u43 Z2212 43),(R u109 Z3143 109),(R (R Z5343 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z5584 u23 23) u87 87),(R Z167 u12 12),(R Z167 u12 12)⟩,(R (R (R Z1302 u81 81) u90 90) u91 91),(R u113 Z2511 113),Z3620⟩,⟨⟨Z388,Z6296,Z388,Z388⟩,Z1731,(R u113 Z2726 113),Z3886⟩,⟨⟨Z811,Z6978,Z811,Z811⟩,Z2046,(R u113 Z2937 113),(R (R Z5240 u26 26) u90 90)⟩,⟨⟨Z1095,(R (R (R Z7460 u30 30) u64 64) u128 128),Z1095,Z1095⟩,(R u107 Z2239 107),(R Z3207 u128 128),Z5400⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5621 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1516,(R u113 Z2554 113),Z3712⟩,⟨⟨(R u14 Z466 14),(R (R Z6712 u64 64) u128 128),(R u14 Z466 14),(R u14 Z466 14)⟩,(R Z1833 u97 97),(R Z2781 u102 102),(R (R Z4821 u23 23) u87 87)⟩,⟨⟨(R (R (R Z983 u81 81) u87 87) u91 91),(R (R (R Z7144 u30 30) u64 64) u128 128),(R (R (R Z983 u81 81) u87 87) u91 91),(R (R (R Z983 u81 81) u87 87) u91 91)⟩,Z2066,(R Z2996 u90 90),Z5279⟩,⟨⟨Z1128,Z7584,Z1128,Z1128⟩,(R u107 (R u76 Z2275 76) 107),Z3322,(R (R Z5426 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5438 u26 26) u90 90),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1135,(R (R Z7617 u64 64) u128 128),Z1135,Z1135⟩,(R u45 Z2310 45),Z3382⟩,⟨⟨(R u14 Z261 14),(R (R Z5636 u26 26) u90 90),(R u14 Z261 14),(R u14 Z261 14)⟩,Z1554,Z2574,Z3733⟩,⟨⟨Z512,(R (R Z6763 u64 64) u128 128),Z512,Z512⟩,Z1858,Z2787,(R (R Z4828 u26 26) u90 90)⟩,⟨⟨Z989,(R Z7294 u16 16),Z989,Z989⟩,Z2082,(R u43 (R u27 Z3009 27) 43),Z5295⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5519 u23 23) u26 26) u87 87) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1218,(R Z7701 u30 30),Z1218,Z1218⟩,(R u109 Z2356 109),Z3488⟩,⟨⟨Z328,Z5722,Z328,Z328⟩,(R u27 Z1591 27),Z2645,Z3794⟩,⟨⟨(R u76 Z613 76),(R (R Z6868 u64 64) u128 128),(R u76 Z613 76),(R u76 Z613 76)⟩,Z1887,Z2844,Z4901⟩,⟨⟨Z1021,(R (R Z7362 u16 16) u30 30),Z1021,Z1021⟩,Z2155,(R u92 Z3098 92),Z5324⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5567 u23 23) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1244,(R (R Z7836 u64 64) u128 128),Z1244,Z1244⟩,Z2479,Z3546⟩,⟨⟨Z366,Z5843,Z366,Z366⟩,(R u92 Z1652 92),(R u49 Z2682 49),Z3868⟩,⟨⟨(R Z748 u16 16),Z6942,(R Z748 u16 16),(R Z748 u16 16)⟩,Z2000,Z2882,(R (R Z5225 u23 23) u87 87)⟩,⟨⟨Z1042,(R Z7414 u30 30),Z1042,Z1042⟩,(R u43 Z2222 43),Z3153,(R (R Z5349 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5604 u26 26) u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,(R u92 (R u76 Z1459 76) 92),(R u49 Z2523 49),Z3672⟩,⟨⟨Z395,Z6476,Z395,Z395⟩,(R (R Z1779 u97 97) u102 102),Z2749,Z4783⟩,⟨⟨(R u76 Z822 76),(R Z7003 u30 30),(R u76 Z822 76),(R u76 Z822 76)⟩,(R u38 Z2052 38),Z2958,(R (R Z5245 u26 26) u90 90)⟩,⟨⟨Z1102,(R (R Z7485 u64 64) u128 128),Z1102,Z1102⟩,(R u43 Z2244 43),(R Z3232 u64 64),Z5410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5461,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1140,(R Z7656 u30 30),Z1140,Z1140⟩,(R u109 Z2314 109),Z3399⟩,⟨⟨Z276,(R (R Z5641 u26 26) u90 90),Z276,Z276⟩,(R (R Z1570 u78 78) u90 90),(R u49 Z2588 49),Z3756⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z6779,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,Z1869,Z2818,(R (R Z4834 u26 26) u90 90)⟩,⟨⟨Z995,(R Z7308 u16 16),Z995,Z995⟩,Z2092,(R u107 Z3033 107),Z5300⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5541 u23 23) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1222 u23 23),(R (R (R Z7775 u30 30) u64 64) u128 128),(R Z1222 u23 23),(R Z1222 u23 23)⟩,(R u45 (R u43 Z2383 43) 45),Z3496⟩,⟨⟨(R Z347 u87 87),Z5746,(R Z347 u87 87),(R Z347 u87 87)⟩,Z1614,Z2650,Z3811⟩,⟨⟨(R u109 Z657 109),(R Z6901 u16 16),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u45 (R u38 Z1892 38) 45),Z2853,Z5199⟩,⟨⟨Z1025,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z1025,Z1025⟩,(R Z2178 u46 46),(R u45 Z3111 45),(R (R Z5333 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5575 u23 23) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1248 u87 87),(R Z2485 u128 128),Z3613⟩,⟨⟨(R Z379 u16 16),Z5857,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u92 Z1657 92),(R u113 Z2712 113),Z3877⟩,⟨⟨Z773,Z6959,Z773,Z773⟩,Z2020,(R Z2890 u128 128),(R (R Z5231 u23 23) u87 87)⟩,⟨⟨Z1076,Z7429,Z1076,Z1076⟩,(R u107 Z2226 107),(R (R (R Z3182 u30 30) u46 46) u64 64),Z5372⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5608 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1494,(R u49 Z2529 49),Z3682⟩,⟨⟨Z404,(R (R (R Z6600 u30 30) u64 64) u128 128),Z404,Z404⟩,(R u43 Z1789 43),Z2762,Z4790⟩,⟨⟨Z928,(R (R (R Z7008 u30 30) u64 64) u128 128),Z928,Z928⟩,Z2058,Z2978,Z5265⟩,⟨⟨Z1111,(R (R Z7511 u64 64) u128 128),Z1111,Z1111⟩,(R u43 Z2250 43),Z3250,Z5415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5510 u23 23) u26 26) u87 87) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1144,(R (R Z7666 u64 64) u128 128),Z1144,Z1144⟩,(R u109 Z2320 109),Z3455⟩,⟨⟨(R Z296 u102 102),(R (R Z5645 u26 26) u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,Z1575,(R u113 Z2605 113),Z3761⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z6794,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,Z1877,(R Z2835 u87 87),Z4854⟩,⟨⟨Z1002,(R Z7328 u16 16),Z1002,Z1002⟩,(R Z2096 u102 102),Z3052,Z5306⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5547 u23 23) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1226 u23 23),(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z1226 u23 23),(R Z1226 u23 23)⟩,(R u109 (R u107 Z2409 107) 109),Z3505⟩,⟨⟨(R Z352 u87 87),Z5779,(R Z352 u87 87),(R Z352 u87 87)⟩,(R (R Z1624 u87 87) u91 91),Z2666,Z3830⟩,⟨⟨(R u109 Z664 109),(R (R Z6923 u16 16) u30 30),(R u109 Z664 109),(R u109 Z664 109)⟩,(R u38 Z1956 38),Z2867,Z5205⟩,⟨⟨(R u92 Z1029 92),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u92 Z1029 92),(R u92 Z1029 92)⟩,Z2204,(R u109 Z3137 109),(R (R Z5339 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5579 u23 23) u87 87),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1253,(R u113 Z2506 113),Z3617⟩,⟨⟨Z383,Z5984,Z383,Z383⟩,Z1665,(R u113 Z2719 113),Z3882⟩,⟨⟨(R u76 Z808 76),(R (R Z6970 u64 64) u128 128),(R u76 Z808 76),(R u76 Z808 76)⟩,Z2041,(R u113 Z2924 113),(R (R Z5236 u26 26) u90 90)⟩,⟨⟨(R (R Z1091 u81 81) u87 87),(R Z7453 u30 30),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,(R u107 Z2233 107),Z3202,Z5388⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5614 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1513,(R u113 Z2551 113),Z3707⟩,⟨⟨(R u65 Z440 65),(R (R Z6700 u64 64) u128 128),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u107 Z1818 107),Z2773,(R (R (R (R Z4813 u23 23) u26 26) u87 87) u90 90)⟩,⟨⟨(R (R Z933 u81 81) u90 90),Z7032,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,(R u38 Z2063 38),Z2989,Z5273⟩,⟨⟨Z1125,(R Z7569 u30 30),Z1125,Z1125⟩,(R u107 (R u76 Z2272 76) 107),(R Z3261 u128 128),(R (R Z5422 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5515 u23 23) u26 26) u87 87) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1201,(R (R Z7684 u64 64) u128 128),Z1201,Z1201⟩,(R u109 Z2325 109),Z3463⟩,⟨⟨Z300,(R (R Z5649 u26 26) u90 90),Z300,Z300⟩,Z1582,(R u113 Z2616 113),Z3769⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z6824,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,Z1882,(R Z2839 u87 87),Z4873⟩,⟨⟨(R u92 Z1017 92),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u92 Z1017 92),(R u92 Z1017 92)⟩,(R u45 (R u43 Z2103 43) 45),(R (R Z3078 u28 28) u64 64),Z5310⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5554 u23 23) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1240,(R (R (R Z7796 u30 30) u64 64) u128 128),Z1240,Z1240⟩,Z2435,Z3521⟩,⟨⟨Z359,Z5801,Z359,Z359⟩,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z2677,Z3860⟩,⟨⟨(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),Z6933,(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46)⟩,(R (R u38 Z1965 38) u46 46),Z2873,Z5216⟩,⟨⟨(R u92 Z1033 92),Z7406,(R u92 Z1033 92),(R u92 Z1033 92)⟩,(R u43 Z2213 43),(R u109 Z3145 109),(R (R Z5345 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5586 u23 23) u87 87),(R u76 Z172 76),(R u76 Z172 76)⟩,(R (R (R Z1304 u81 81) u90 90) u91 91),(R u113 Z2512 113),Z3652⟩,⟨⟨Z389,Z6304,Z389,Z389⟩,(R u38 Z1742 38),Z2731,(R (R Z4770 u23 23) u87 87)⟩,⟨⟨Z812,(R (R Z6981 u64 64) u128 128),Z812,Z812⟩,Z2047,Z2942,(R (R Z5241 u26 26) u90 90)⟩,⟨⟨Z1096,Z7465,Z1096,Z1096⟩,(R u107 Z2240 107),(R Z3208 u128 128),Z5404⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5622 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1517,(R u113 Z2555 113),Z3713⟩,⟨⟨(R u14 Z477 14),Z6717,(R u14 Z477 14),(R u14 Z477 14)⟩,Z1837,(R Z2783 u102 102),(R (R Z4822 u23 23) u87 87)⟩,⟨⟨(R (R (R Z984 u81 81) u87 87) u91 91),(R Z7184 u16 16),(R (R (R Z984 u81 81) u87 87) u91 91),(R (R (R Z984 u81 81) u87 87) u91 91)⟩,Z2067,(R Z2997 u90 90),Z5281⟩,⟨⟨Z1129,(R Z7601 u30 30),Z1129,Z1129⟩,(R u107 Z2276 107),Z3325,(R (R Z5427 u23 23) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18531 ok18531)
