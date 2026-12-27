import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s24874 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864780748853870616) (lf 57349) (lf 57349)) (node (lf 128104984289417) (lf 116559507521576) (lf 128104984289417) (lf 128104984289417)) (node (lf 15906463941) (lf 101166478606348) (lf 15906463941) (lf 15906463941)) (node (lf 62129856946225) (lf 6936777509209513541680) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 92919001325701) (lf 109964249989192) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819193999) (lf 116561118134336) (lf 12819193999) (lf 12819193999)) (node (lf 102762089264516544363790356) (lf 93468420816916) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13872496543863466164312) (lf 9002947964452679057476) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 114361021636744) (lf 7600959357463881646096) (lf 114361021636744) (lf 114361021636744)) (node (lf 101717107957927) (lf 14966784012) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321749) (lf 114361021104176) (lf 6510321749) (lf 6510321749)) (lf 3162383)) (node (node (lf 10551960982613777367054) (lf 8855392002071987912728) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9445602264933595545776) (lf 828753600028393480) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16577798375) (lf 6936777502612443775012) (lf 16577798375) (lf 16577798375)) (lf 3490135))) (node (node (node (lf 1597587) (lf 11543085091) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 9371873823335123632168) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405666967695) (lf 17181376524) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419347177) (lf 9003056039848619868208) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11476787339) (lf 7084234350616960499728) (lf 11476787339) (lf 11476787339)) (node (lf 35737416572945) (lf 131955623329876) (lf 35737416572945) (lf 35737416572945)) (node (lf 103367511432038938879508502) (lf 9002803822876323872788) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1711434936395464764)) (node (node (lf 1237015) (lf 7600770210677578252312) (lf 1237015) (lf 1237015)) (node (lf 864792845495894168) (lf 122607895887910) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1585320401457315920) (lf 15839199340) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195173)) (node (node (lf 3020234789) (lf 9371720695450234617886) (lf 3020234789) (lf 3020234789)) (node (lf 117111478853765) (lf 7231970428395444469768) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608430249) (lf 8560172045895129923620) (lf 128108608430249) (lf 128108608430249)) (lf 3195245))) (node (node (node (lf 13221666949) (lf 1144021519950659638) (lf 13221666949) (lf 13221666949)) (node (lf 33538124849165) (lf 11543707692) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843385361) (lf 140753461166092) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662515) (lf 9003056040948131495986) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956871) (lf 9371657637358869921808) (lf 9731956871) (lf 9731956871)) (node (lf 106114751766697) (lf 8855365002464456196160) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510288981) (lf 93469494558756) (lf 6510288981) (lf 6510288981)) (lf 9445881521099734106334)) (node (node (lf 1261056275853262868) (lf 774702706844860440) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 69823350956063) (lf 140753864646772) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892515) (lf 129757942218856) (lf 1892515) (lf 1892515)) (lf 3227955)) (node (node (lf 12282306727) (lf 8265006123018195828766) (lf 12282306727) (lf 12282306727)) (node (lf 57729796874309) (lf 9932275724) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 140749837746214) (lf 15906726059) (lf 15906726059)) (lf 3506553))) (node (node (node (lf 22541666230281) (lf 1335416) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062946280693907620) (lf 116560447045686) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16175079633) (lf 8781388847497343172622) (lf 16175079633) (lf 16175079633)) (node (lf 134706416615636) (lf 140753059119208) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 44531361898505) (lf 819734305072136208) (lf 44531361898505) (lf 44531361898505)) (node (lf 133052920774802) (lf 8855446071655795523656) (lf 133052920774802) (lf 133052920774802)) (node (lf 1008925627771322520) (lf 127554489745446) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3227907)) (node (node (lf 2080595987) (lf 139648178307096) (lf 2080595987) (lf 2080595987)) (node (lf 1441187619047702576) (lf 104462731952136) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6778560549) (lf 1153012775078117412) (lf 6778560549) (lf 6778560549)) (lf 3342661)) (node (node (lf 57727649128457) (lf 954849990474891294) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595131529) (lf 15838576652) (lf 128106595131529) (lf 128106595131529)) (node (lf 13503584177088541573222) (lf 1062950678538584106) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3539327)))) (node (node (node (node (lf 1106053) (lf 10603487262) (lf 1106053) (lf 1106053)) (node (lf 8560081976655523119240) (lf 139649252048936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15839396042) (lf 1062942977795899404) (lf 15839396042) (lf 15839396042)) (node (lf 62129454063665) (lf 1044936280431722544) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 110512261243017) (lf 1008922877850550356) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040583335) (lf 139650862661696) (lf 16040583335) (lf 16040583335)) (node (lf 134704470204565) (lf 103364025614356) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693419988264484952) (lf 8781713156148537688168) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12013707411) (lf 927820696129224720) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 14966620196) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 134152230699056) (lf 778319) (lf 778319)) (lf 3490065)) (node (node (lf 999903581552459918) (lf 9372026936926361485336) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620096901296) (lf 828755799051681800) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040911015) (lf 936849888569327652) (lf 16040911015) (lf 16040911015)) (lf 3440993))) (node (node (node (lf 1409359877) (lf 94568939716652) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898341) (lf 8855446054063609479208) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092566125297806) (lf 1062952873400696844) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419347121) (lf 1153052358302613552) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 909820593553129611) (lf 8855121781696298680336) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 11216124826914660876304) (lf 15033368672) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 2023641) (lf 9002812830075578630164) (lf 2023641) (lf 2023641)) (lf 2089087)) (node (node (lf 10268893331) (lf 9371657641756916432920) (lf 10268893331) (lf 10268893331)) (node (lf 864792845495894168) (lf 140752455073840) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 140752589668560) (lf 107764756545596) (lf 140752589668560) (lf 140752589668560)) (lf 3162407)) (node (node (lf 88255274378863047984037892) (lf 9371765731446508404766) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 1153025967338799112) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1080992019110461640) (lf 8781695104366632828964) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375473))) (node (node (node (lf 2617319431) (lf 13423370312) (lf 2617319431) (lf 2617319431)) (node (lf 90673421238059478307602444) (lf 900814491527741484) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448521) (lf 90169483231246) (lf 14027448521) (lf 14027448521)) (node (lf 9224480056519836713138) (lf 1098981675520393276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892722831) (lf 7822176171160722800656) (lf 13892722831) (lf 13892722831)) (node (lf 132504104607917) (lf 954868682172563520) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510288969) (lf 103365099356196) (lf 6510288969) (lf 6510288969)) (lf 9408965512754617893054)) (node (node (lf 101715094462613) (lf 7600878297068635340824) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691372703) (lf 846751500762972168) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990851) (lf 130857722298476) (lf 1990851) (lf 1990851)) (lf 3244351)) (node (node (lf 12282290311) (lf 7600959365160463040542) (lf 12282290311) (lf 12282290311)) (node (lf 99135754527527676485877828) (lf 1062930883167813644) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9224444023324234301610) (lf 8781695105466144456742) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375485))) (node (node (node (lf 79791760605864921497911300) (lf 17047249022) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879669927) (lf 139650191573046) (lf 11879669927) (lf 11879669927)) (node (lf 123709085524113) (lf 1153018271159943182) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147507) (lf 140753461772398) (lf 8121147507) (lf 8121147507))) (node (node (lf 44533509398541) (lf 113259361976336) (lf 44533509398541) (lf 44533509398541)) (node (lf 3422855189) (lf 9371900865823608832078) (lf 3422855189) (lf 3422855189)) (node (lf 680011) (lf 97867943788586) (lf 680011) (lf 680011)) (lf 3482023)) (node (node (lf 1269899) (lf 8855301930079440338968) (lf 1269899) (lf 1269899)) (node (lf 175926223011888) (lf 129751499767816) (lf 175926223011888) (lf 175926223011888)) (node (lf 15638241445) (lf 7674611236765148987428) (lf 15638241445) (lf 15638241445)) (lf 3359055)) (node (node (lf 128104447402149) (lf 9372026940224896368670) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 765702099425329164) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175194343) (lf 8560136020396645777450) (lf 16175194343) (lf 16175194343)) (lf 878307490117713936)))) (node (node (node (node (lf 1597573) (lf 864780749256523806) (lf 1597573) (lf 1597573)) (node (lf 1342130966025822242) (lf 8855301938875533361192) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 100949364644900102929465414) (lf 1062946276330831884) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312604388730732592) (lf 7674692308155511570480) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7379454317793297612932) (lf 1080987068958376032) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176731369638) (lf 131954818023496) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 9002984002601856041108) (lf 6567779561946705330196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007731) (lf 1153055660864077932) (lf 1007731) (lf 1007731))) (node (node (lf 5704458261) (lf 1080943083460100112) (lf 5704458261) (lf 5704458261)) (node (lf 9076653869361651925158) (lf 13154017348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 114361155321906) (lf 1827023) (lf 1827023)) (lf 3490073)) (node (node (lf 319523) (lf 7379454321087469649950) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 6936768480020026228744) (lf 1663171) (lf 1663171)) (node (lf 66528037642313) (lf 140749837729828) (lf 66528037642313) (lf 66528037642313)) (lf 3539297))) (node (node (node (lf 2483134469) (lf 13087719478) (lf 2483134469) (lf 2483134469)) (node (lf 59927477723179) (lf 819749698234925100) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750412361) (lf 140750239547404) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419117745) (lf 1044936280565940274) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1206988890464952330) (lf 6346391609265000529936) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 11879686289) (lf 17046683768) (lf 11879686289) (lf 11879686289)) (node (lf 1728663) (lf 1062950677062189076) (lf 1728663) (lf 1728663)) (lf 14093884494345342271550)) (node (node (lf 10671546515) (lf 7822176175558769311768) (lf 10671546515) (lf 10671546515)) (node (lf 532541) (lf 129757338861676) (lf 532541) (lf 532541)) (node (lf 1892581) (lf 134153036005436) (lf 1892581) (lf 1892581)) (lf 3162411)) (node (node (lf 1026915284316102818) (lf 116558836432926) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15503794375) (lf 8781695088973470040072) (lf 15503794375) (lf 15503794375)) (node (lf 1080992019110232232) (lf 1153055656032239652) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3482023))) (node (node (node (lf 11208302727) (lf 14228676692) (lf 11208302727) (lf 11208302727)) (node (lf 103915460059301) (lf 9371873825534146887724) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085573321) (lf 107761669537806) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121131093) (lf 1098986073566904388) (lf 8121131093) (lf 8121131093))) (node (node (lf 13892706439) (lf 7379472327789397770256) (lf 13892706439) (lf 13892706439)) (node (lf 132503030800529) (lf 9371954901322555981888) (lf 132503030800529) (lf 132503030800529)) (node (lf 5973286937) (lf 130852890460196) (lf 5973286937) (lf 5973286937)) (lf 141303419248833)) (node (node (lf 119309428007061) (lf 9371765728147973521432) (lf 119309428007061) (lf 119309428007061)) (node (lf 140200686117023) (lf 1152999579059339272) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876069) (lf 17181818990) (lf 1876069) (lf 1876069)) (lf 3440961)) (node (node (lf 22542605918217) (lf 900806794946347038) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 11408850956) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175177963) (lf 828759099868315690) (lf 16175177963) (lf 16175177963)) (lf 3473789))) (node (node (node (lf 92918464454791) (lf 1008913531800387648) (lf 92918464454791) (lf 92918464454791)) (node (lf 12819243175) (lf 9371846809433940754486) (lf 12819243175) (lf 12819243175)) (node (lf 696403) (lf 8560136005003482988558) (lf 696403) (lf 696403)) (node (lf 8523800679) (lf 1153029269363392572) (lf 8523800679) (lf 8523800679))) (node (node (lf 114908697059465) (lf 9664659472) (lf 114908697059465) (lf 114908697059465)) (node (lf 7852236837) (lf 9371954912317672259668) (lf 7852236837) (lf 7852236837)) (node (lf 2056415) (lf 127554758180906) (lf 2056415) (lf 2056415)) (lf 3227913)) (node (node (lf 12617728148) (lf 7822320290746845429784) (lf 12617728148) (lf 12617728148)) (node (lf 106115691389105) (lf 6125057697579801018376) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443547845) (lf 1153014974101405732) (lf 16443547845) (lf 16443547845)) (lf 3244369)) (node (node (lf 101716705222821) (lf 100066832859176) (lf 101716705222821) (lf 101716705222821)) (node (lf 8560262142083443753096) (lf 936838887815544844) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 17114718443) (lf 8560226092389193351210) (lf 17114718443) (lf 17114718443)) (lf 79172890812432)))) (node (node (node (node (lf 1597575) (lf 11275624488) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 8265042157312772997160) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644899552838074382) (lf 140749434142732) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192107185) (lf 1153025970023153712) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1006739467) (lf 6198790635077291409424) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 123159127523406) (lf 1450033) (lf 1450033)) (node (lf 778263) (lf 1153011674492731412) (lf 778263) (lf 778263)) (lf 139654823035114)) (node (node (lf 14295441557) (lf 6346391613663047041048) (lf 14295441557) (lf 14295441557)) (node (lf 106115288719529) (lf 122607895871524) (lf 106115288719529) (lf 106115288719529)) (node (lf 12986944728738600517712) (lf 12752191550) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473695)) (node (node (lf 1368227) (lf 9371702681051725103134) (lf 1368227) (lf 1368227)) (node (lf 11953940565910645915652) (lf 1044936277747367944) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807751488355205487820872) (lf 8707709969688055742500) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3211625))) (node (node (node (lf 10000343173) (lf 954870335600754742) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416805) (lf 113261241024556) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750412305) (lf 1099005860212703244) (lf 53331750412305) (lf 53331750412305)) (node (lf 9445818463007429755056) (lf 9002857882564526833714) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 43432789811215) (lf 7600770206279531741200) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686377) (lf 8855337980866691924032) (lf 16174686377) (lf 16174686377)) (node (lf 1630359) (lf 1153025968144105492) (lf 1630359) (lf 1630359)) (lf 141304358985919)) (node (node (lf 12282159239) (lf 94568200896536) (lf 12282159239) (lf 12282159239)) (node (lf 12886450348) (lf 17181696184) (lf 12886450348) (lf 12886450348)) (node (lf 1876131) (lf 134153572876356) (lf 1876131) (lf 1876131)) (lf 3326251)) (node (node (lf 10846928731713944436742) (lf 139648580960286) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8486430125394151096454) (lf 9529573388) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960491) (lf 8560081975002093977638) (lf 7449960491) (lf 7449960491)) (lf 3408249))) (node (node (node (lf 13355835527) (lf 15033983072) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577765) (lf 1144008871808794668) (lf 130304007577765) (lf 130304007577765)) (node (lf 132505178595473) (lf 134149948997646) (lf 132505178595473) (lf 132505178595473)) (node (lf 958549) (lf 140751448506448) (lf 958549) (lf 958549))) (node (node (lf 9346855575561) (lf 9371720687753653223440) (lf 9346855575561) (lf 9346855575561)) (node (lf 133602945163411) (lf 9371873840927309676616) (lf 133602945163411) (lf 133602945163411)) (node (lf 14564368537) (lf 96768163708966) (lf 14564368537) (lf 14564368537)) (lf 1157564758318907584)) (node (node (lf 972878684850667668) (lf 116558433779736) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 17114325151) (lf 93467615510536) (lf 17114325151) (lf 17114325151)) (node (lf 7852630117) (lf 6936723459416915230756) (lf 7852630117) (lf 7852630117)) (lf 3178821)) (node (node (lf 57727112241161) (lf 8855364983772758523934) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 12616957964) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676909) (lf 1153018273038991402) (lf 15906676909) (lf 15906676909)) (lf 3408255))) (node (node (node (lf 110512261111943) (lf 1144019869408149568) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040468623) (lf 954863184614424630) (lf 16040468623) (lf 16040468623)) (node (lf 1728659) (lf 9002947934765865107470) (lf 1728659) (lf 1728659)) (node (lf 17114783975) (lf 1153049060572987452) (lf 17114783975) (lf 17114783975))) (node (node (lf 114358941237384) (lf 8265006115321614434320) (lf 114358941237384) (lf 114358941237384)) (node (lf 1499191) (lf 1728524) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 97868346441776) (lf 2056395) (lf 2056395)) (lf 3195149)) (node (node (lf 1302559) (lf 8855364980474223640600) (lf 1302559) (lf 1302559)) (node (lf 141300197728441) (lf 8560027915313891016712) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449944167) (lf 8707655926492527198244) (lf 7449944167) (lf 7449944167)) (lf 3473749)) (node (node (lf 128105521160357) (lf 819747499211669544) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663115) (lf 140748494503948) (lf 1663115) (lf 1663115)) (node (lf 9372026984762366017742) (lf 9003074050948594499626) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 819744752580083736))))) (node (node (node (node (node (lf 90117) (lf 1008913529116033048) (lf 90117) (lf 90117)) (node (lf 128105521160329) (lf 123156577386536) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906513093) (lf 846770192460890124) (lf 15906513093) (lf 15906513093)) (node (lf 62129856913457) (lf 9002812845468741419056) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 92919001391241) (lf 1144024264971190307) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040583339) (lf 123158187999296) (lf 16040583339) (lf 16040583339)) (node (lf 102762974726248130400632852) (lf 96766955749396) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988264583272) (lf 1153055658179723332) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3422724115) (lf 7822320286348798918672) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091751) (lf 116011093688332) (lf 105015777091751) (lf 105015777091751)) (node (lf 794717) (lf 127555160834096) (lf 794717) (lf 794717)) (lf 3375377)) (node (node (lf 86441664369572064459407374) (lf 954846691940007960) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1153027620231151800) (lf 8560036922513145774088) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257863) (lf 9002812838871671652388) (lf 15638257863) (lf 15638257863)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 11544059948) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350187) (lf 8265096200508301541416) (lf 33538393350187) (lf 33538393350187)) (node (lf 131405532684431) (lf 882808885621522444) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057856721) (lf 1153049059767681072) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13624270987) (lf 7379382255796850196496) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446953) (lf 14228062292) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777875) (lf 1153018271562596372) (lf 1777875) (lf 1777875)) (lf 1711434935858593852)) (node (node (lf 2080579607) (lf 7822131139562495524888) (lf 2080579607) (lf 2080579607)) (node (lf 105565532897448) (lf 140752454991910) (lf 105565532897448) (lf 105565532897448)) (node (lf 1153045214564909264) (lf 15973417070) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3227941)) (node (node (lf 2751766533) (lf 100066161770526) (lf 2751766533) (lf 2751766533)) (node (lf 15369674949) (lf 7674692286165279014920) (lf 15369674949) (lf 15369674949)) (node (lf 132506789388457) (lf 8781532974780047196196) (lf 132506789388457) (lf 132506789388457)) (lf 3342701))) (node (node (node (lf 13221798021) (lf 12886237248) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723173) (lf 139649520484396) (lf 59927477723173) (lf 59927477723173)) (node (lf 62128917192721) (lf 140753863868428) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846348531) (lf 1153055656971763762) (lf 16846348531) (lf 16846348531))) (node (node (lf 113809185431687) (lf 7084306408210998558736) (lf 113809185431687) (lf 113809185431687)) (node (lf 97318390276241) (lf 927847084408291392) (lf 97318390276241) (lf 97318390276241)) (node (lf 5973385289) (lf 96768029491236) (lf 5973385289) (lf 5973385289)) (lf 9445881521099733975230)) (node (node (lf 10330573011789929414664) (lf 9371720692151699734552) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216672799) (lf 140753864745076) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990891) (lf 130857453863016) (lf 1990891) (lf 1990891)) (lf 3424565)) (node (node (lf 11342766215) (lf 8855301933377975222302) (lf 11342766215) (lf 11342766215)) (node (lf 44535120437257) (lf 738671705165299724) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 7231970444888118886438) (lf 16040943787) (lf 16040943787)) (lf 3539321))) (node (node (node (lf 40133852274697) (lf 983107) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062952877965025450) (lf 123157516910646) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 15101206673) (lf 6936723447322287325198) (lf 15101206673) (lf 15101206673)) (node (lf 134706416615636) (lf 1071986466035187820) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 44533509398543) (lf 9371765723749927010320) (lf 44533509398543) (lf 44533509398543)) (node (lf 4094058533) (lf 1080973869785677896) (lf 4094058533) (lf 4094058533)) (node (lf 761931) (lf 129753513033766) (lf 761931) (lf 761931)) (lf 3252619)) (node (node (lf 2080595979) (lf 7379562404179991855128) (lf 2080595979) (lf 2080595979)) (node (lf 175926223028284) (lf 107761266884616) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906709733) (lf 6494019616045590200356) (lf 15906709733) (lf 15906709733)) (lf 3424585)) (node (node (lf 97318121824421) (lf 9371900839435329765406) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668971721) (lf 15972810764) (lf 128107668971721) (lf 128107668971721)) (node (lf 13503521126143666995278) (lf 1098979475557613610) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 878288798419763216)))) (node (node (node (node (lf 1138821) (lf 10940039198) (lf 1138821) (lf 1138821)) (node (lf 8560118005452542083208) (lf 7379562412976084877352) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15839346884) (lf 140748897206284) (lf 15839346884) (lf 15839346884)) (node (lf 13577312605488510992464) (lf 1062950678941237296) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6198790635083801870468) (lf 116556286296099) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040386703) (lf 113263120072776) (lf 16040386703) (lf 16040386703)) (node (lf 1098997070630109380) (lf 129752305074196) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1693419988130267224) (lf 9003074085033454960744) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12013723795) (lf 9371873810140984098832) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 14161362986) (lf 105015642841239) (lf 105015642841239)) (node (lf 1040479) (lf 17181311024) (lf 1040479) (lf 1040479)) (lf 3375385)) (node (node (lf 999903581552427150) (lf 1143997876692516888) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 565315) (lf 6936741458422261956616) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 1044936279626416164) (lf 16577781927) (lf 16577781927)) (lf 3473761))) (node (node (node (lf 2483101701) (lf 107213927415852) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 9372026945722454507560) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125265038) (lf 1071960072789655564) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057660081) (lf 1153055656837546032) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9887652990688889487364) (lf 684626316250775568) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11216124835161333628944) (lf 139653010145376) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1777815) (lf 1153019371074240532) (lf 1777815) (lf 1777815)) (lf 14093884496544902529118)) (node (node (lf 10671562903) (lf 92369177608216) (lf 10671562903) (lf 10671562903)) (node (lf 105565532782744) (lf 116010826219570) (lf 105565532782744) (lf 105565532782744)) (node (lf 1153045214564909264) (lf 114361826410556) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3211559)) (node (node (lf 95119098552453) (lf 105563719991326) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 8560226073697495678984) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461608) (lf 9003056033251550101540) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408241))) (node (node (node (lf 2617368583) (lf 13825761358) (lf 2617368583) (lf 2617368583)) (node (lf 97318390292645) (lf 7822347323339725979692) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206735) (lf 96766553096206) (lf 15101206735) (lf 15101206735)) (node (lf 2007157) (lf 140750106329148) (lf 2007157) (lf 2007157))) (node (node (lf 10671480971) (lf 756683910288834576) (lf 10671480971) (lf 10671480971)) (node (lf 132503030833297) (lf 9371900858127027437632) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120967257) (lf 114360215797796) (lf 8120967257) (lf 8120967257)) (lf 141304358904033)) (node (node (lf 101715094462601) (lf 7822239225953552613400) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200686117047) (lf 1098953083653816328) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990819) (lf 134156257230956) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 8486322021408760414342) (lf 7822320294045380313118) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135164195684672269221896) (lf 140747420631052) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1941613) (lf 1153049059096592422) (lf 1941613) (lf 1941613)) (lf 3391869))) (node (node (node (lf 79791760605869320014209030) (lf 900825489529700416) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12819243179) (lf 864791192066850870) (lf 12819243179) (lf 12819243179)) (node (lf 132505178546321) (lf 1044936278150021134) (lf 132505178546321) (lf 132505178546321)) (node (lf 8523817079) (lf 140753864425588) (lf 8523817079) (lf 8523817079))) (node (node (lf 44533509398537) (lf 116557896908816) (lf 44533509398537) (lf 44533509398537)) (node (lf 7852154917) (lf 1080977168320561230) (lf 7852154917) (lf 7852154917)) (node (lf 1007691) (lf 12349423658) (lf 1007691) (lf 1007691)) (lf 3514795)) (node (node (lf 10671579275) (lf 864774699392434200) (lf 10671579275) (lf 10671579275)) (node (lf 106115691421881) (lf 130851011411976) (lf 106115691421881) (lf 106115691421881)) (node (lf 16443613413) (lf 8560054952304818077732) (lf 16443613413) (lf 16443613413)) (lf 3440975)) (node (node (lf 101716168335497) (lf 1144001175227400222) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560226109437932765320) (lf 792723697592205324) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203907735759) (lf 8707709972986590625834) (lf 140203907735759) (lf 140203907735759)) (lf 900827137522073616)))) (node (node (node (node (lf 1138823) (lf 900827138461597726) (lf 1138823) (lf 1138823)) (node (lf 10994736873683535806474) (lf 864783495485456424) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100948774286038799349235726) (lf 1098975073886666764) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192107241) (lf 8707709976285125509168) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7379454317793767399558) (lf 123158389522528) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1071953479747289230) (lf 13422755912) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1098995421161226388) (lf 828752501322055700) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1007723) (lf 1153055660998295662) (lf 1007723) (lf 1007723))) (node (node (lf 10268876947) (lf 9372026932528314974224) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925142) (lf 14966882372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2089183) (lf 134152364916786) (lf 2089183) (lf 2089183)) (lf 3522841)) (node (node (lf 352291) (lf 8264898036627138740254) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 8560081958509419560968) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 7010609514903689986084) (lf 66528037642281) (lf 66528037642281)) (lf 3162467))) (node (node (node (lf 4630618117) (lf 864791194952532022) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964941) (lf 9371765739143089799212) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434569) (lf 140750642249740) (lf 62127843434569) (lf 62127843434569)) (node (lf 9445818464107210014896) (lf 1062950679075455026) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1206988890263601156) (lf 86871082516496) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16174686381) (lf 7600959383852160712768) (lf 16174686381) (lf 16174686381)) (node (lf 1827015) (lf 1098979474081218580) (lf 1827015) (lf 1827015)) (lf 115457101795695841518534718)) (node (node (lf 12282159251) (lf 8264898033328603856920) (lf 12282159251) (lf 12282159251)) (node (lf 4362575917) (lf 134152767570003) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 17181409340) (lf 1925349) (lf 1925349)) (lf 3195179)) (node (node (lf 8412490009117514285188) (lf 123155906297886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512007) (lf 1153051256106614792) (lf 13490512007) (lf 13490512007)) (node (lf 1080992018976014504) (lf 6567806593440074252326) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3506545))) (node (node (node (lf 13355786375) (lf 15033172003) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125925) (lf 954857687056285740) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178595529) (lf 114358739402766) (lf 132505178595529) (lf 132505178595529)) (node (lf 991349) (lf 140750643200068) (lf 991349) (lf 991349))) (node (node (lf 13892837519) (lf 7600833256674315042832) (lf 13892837519) (lf 13892837519)) (node (lf 132504104607889) (lf 1080969471739166784) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120901657) (lf 134151425392676) (lf 8120901657) (lf 8120901657)) (lf 141304291786976)) (node (node (lf 119309428007049) (lf 105563317338136) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819292319) (lf 1153002877594271752) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 17181868148) (lf 7315726437) (lf 7315726437)) (lf 3506497)) (node (node (lf 57727112241189) (lf 9371846796239801221150) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514274869385) (lf 11811553292) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726061) (lf 6936768498711723900970) (lf 15906726061) (lf 15906726061)) (lf 3506557))) (node (node (node (lf 110510650499207) (lf 1080969474624847936) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879637135) (lf 927841586850152502) (lf 11879637135) (lf 11879637135)) (node (lf 1745107) (lf 1153024868229808142) (lf 1745107) (lf 1745107)) (node (lf 8523800631) (lf 8560226102284798001212) (lf 8523800631) (lf 8523800631))) (node (node (lf 114910844559503) (lf 139647641436176) (lf 114910844559503) (lf 114910844559503)) (node (lf 7852236821) (lf 1080980466855444564) (lf 7852236821) (lf 7852236821)) (node (lf 1826971) (lf 129753781469226) (lf 1826971) (lf 1826971)) (lf 3293449)) (node (node (lf 1540250) (lf 8855337958876459368472) (lf 1540250) (lf 1540250)) (node (lf 141300197744825) (lf 6493992579054663139336) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547813) (lf 828759099465662500) (lf 16443547813) (lf 16443547813)) (lf 3375445)) (node (node (lf 97318121808009) (lf 7379517376979811090472) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663051) (lf 1044925280483049484) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 8781695107665167712298) (lf 17114718439) (lf 17114718439)) (lf 107212048367632)))) (node (node (node (node (lf 1204363) (lf 900827139132686376) (lf 1204363) (lf 1204363)) (node (lf 15771984011) (lf 900812292504485928) (lf 15771984011) (lf 15771984011)) (node (lf 114912858300559) (lf 103366441533452) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419363561) (lf 9002893910262034235440) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2885787659) (lf 6346364587667236257808) (lf 2885787659) (lf 2885787659)) (node (lf 62125695672361) (lf 131955220676686) (lf 62125695672361) (lf 62125695672361)) (node (lf 974919) (lf 828755799856988180) (lf 974919) (lf 974919)) (lf 7852630077)) (node (node (lf 117108257235077) (lf 86871619387416) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288719513) (lf 950362886474530852) (lf 106115288719513) (lf 106115288719513)) (node (lf 12986944728738600517712) (lf 13154844740) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490079)) (node (node (lf 1400995) (lf 94568603549726) (lf 1400995) (lf 1400995)) (node (lf 14295834821) (lf 1062950676256882696) (lf 14295834821) (lf 14295834821)) (node (lf 108807456308923179341512744) (lf 9002857874867945439268) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3309929))) (node (node (node (lf 11074084997) (lf 1008913531129298998) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350157) (lf 116559775957036) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843434513) (lf 140753058463756) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990771) (lf 1153024870645727282) (lf 1990771) (lf 1990771))) (node (node (lf 9961593097067841052678) (lf 8264852992934283558928) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12953460881) (lf 900825486644019264) (lf 12953460881) (lf 12953460881)) (node (lf 2023575) (lf 1153035863748902932) (lf 2023575) (lf 2023575)) (lf 141304358953199)) (node (node (lf 1253401) (lf 7379472332187444281368) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 140752455237700) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 17181474884) (lf 1925351) (lf 1925351)) (lf 3391789)) (node (node (lf 10847144912192706764834) (lf 7379562407478526738462) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1646665) (lf 846754799297871884) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 1153018272770555942) (lf 16040960235) (lf 16040960235)) (lf 3424633))) (node (node (node (lf 13356032135) (lf 16107462768) (lf 13356032135) (lf 13356032135)) (node (lf 130304812916909) (lf 105565330604086) (lf 130304812916909) (lf 130304812916909)) (node (lf 15101206729) (lf 17181032462) (lf 15101206729) (lf 15101206729)) (node (lf 134706416615636) (lf 1062977067757174888) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 26939175854093) (lf 100065222246416) (lf 26939175854093) (lf 26939175854093)) (node (lf 100067571941522) (lf 8265096218100487585864) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101272265) (lf 12349390886) (lf 15101272265) (lf 15101272265)) (lf 1157564758318907584)) (node (node (lf 972878684850667656) (lf 123155503644696) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1144019871287656606) (lf 96766150443016) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7315693637) (lf 7674593222366639472676) (lf 7315693637) (lf 7315693637)) (lf 3195205)) (node (node (lf 26940786647049) (lf 927828392710619166) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 13153894412) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080994218402152620) (lf 828760199379959850) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3441023))) (node (node (node (lf 84122371432581) (lf 1008916278633300040) (lf 84122371432581) (lf 84122371432581)) (node (lf 12819194023) (lf 9371900852629469298742) (lf 12819194023) (lf 12819194023)) (node (lf 1744981) (lf 8707908115977032499214) (lf 1744981) (lf 1744981)) (node (lf 17114783927) (lf 1153052359107919932) (lf 17114783927) (lf 17114783927))) (node (node (lf 936845489248256136) (lf 8855301925681393827856) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 34638307680295) (lf 1826828) (lf 34638307680295) (lf 34638307680295)) (node (lf 1663131) (lf 12349472816) (lf 1663131) (lf 1663131)) (lf 3244301)) (node (node (lf 10551960965571011592206) (lf 927825094175735832) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 141300197728433) (lf 8781388844198808289288) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047274535) (lf 9002803831672416895012) (lf 7047274535) (lf 7047274535)) (lf 3490133)) (node (node (lf 128104447385737) (lf 9371765736944066543656) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893197963) (lf 846767993437601804) (lf 13893197963) (lf 13893197963)) (node (lf 1974385) (lf 1153051258388316202) (lf 1974385) (lf 1974385)) (lf 878301993096364056))))) (node (node (node (node (node (lf 90119) (lf 89620399194136) (lf 90119) (lf 90119)) (node (lf 6789194545579406164104) (lf 131952670539816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 129756332376260) (lf 936842186350477324) (lf 129756332376260) (lf 129756332376260)) (node (lf 62129722695729) (lf 1153019372953288752) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 110511187435657) (lf 1144024264971190339) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040419471) (lf 131954281152576) (lf 16040419471) (lf 16040419471)) (node (lf 102762974708232082422267924) (lf 97866467393556) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1693419988264583256) (lf 8707908152260916215888) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10134659219) (lf 900799098364952592) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 17181696012) (lf 105015777091735) (lf 105015777091735)) (node (lf 761941) (lf 129754184122416) (lf 761941) (lf 761941)) (lf 3440913)) (node (node (lf 999886538786652302) (lf 9371954879332323426328) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151792) (lf 8781397851398063046664) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638257831) (lf 1153019372147982372) (lf 15638257831) (lf 15638257831)) (lf 3375457))) (node (node (node (lf 1089541) (lf 11543273516) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 8855392010868080934952) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 936852081955274764) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057856689) (lf 9003074054247129382960) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11476885643) (lf 7600743184681767469072) (lf 11476885643) (lf 11476885643)) (node (lf 62125695639569) (lf 139652204838996) (lf 62125695639569) (lf 62125695639569)) (node (lf 1827033) (lf 828760197903564820) (lf 1827033) (lf 1827033)) (lf 14020074998952721350716)) (node (node (lf 3691192343) (lf 8855148807692109463576) (lf 3691192343) (lf 3691192343)) (node (lf 105565532897432) (lf 140752455024682) (lf 105565532897432) (lf 105565532897432)) (node (lf 123709958062288) (lf 16376070260) (lf 123709958062288) (lf 123709958062288)) (lf 3309861)) (node (node (lf 3020201989) (lf 7084369466302363254814) (lf 3020201989) (lf 3020201989)) (node (lf 14295801989) (lf 8560136001704948105224) (lf 14295801989) (lf 14295801989)) (node (lf 128108474212521) (lf 8560226089090658467876) (lf 128108474212521) (lf 128108474212521)) (lf 3162479))) (node (node (node (lf 882795696851320965) (lf 13087801408) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 59926403915789) (lf 8265042159511796252716) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396716465226540187664) (lf 81373390077966) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577880243) (lf 882808893406216252) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671497359) (lf 7379454313390888255504) (lf 10671497359) (lf 10671497359)) (node (lf 132503030833321) (lf 9371873836529263165504) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120901717) (lf 97867541135396) (lf 8120901717) (lf 8120901717)) (lf 9445881521099197104318)) (node (node (lf 1261056275853262856) (lf 100065759117336) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1432213954964668446) (lf 9126903816) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 1925315) (lf 134155988795496) (lf 1925315) (lf 1925315)) (lf 3359031)) (node (node (lf 15503532199) (lf 864777997927317534) (lf 15503532199) (lf 15503532199)) (node (lf 57729259970569) (lf 792714901499052044) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250155) (lf 1153029267886997542) (lf 16846250155) (lf 16846250155)) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 1597560) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062952877763674276) (lf 131953610063926) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16174948497) (lf 8560036925811680657422) (lf 16174948497) (lf 16174948497)) (node (lf 16443539668) (lf 1099008063799459948) (lf 16443539668) (lf 16443539668))) (node (node (lf 26939175837705) (lf 105562780467216) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094058517) (lf 9372026963314640552008) (lf 4094058517) (lf 4094058517)) (node (lf 1007709) (lf 17181229094) (lf 1007709) (lf 1007709)) (lf 3293443)) (node (node (lf 1302683) (lf 7600923333064909127704) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702576) (lf 114358336749576) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443580645) (lf 828755800930730020) (lf 16443580645) (lf 16443580645)) (lf 3457353)) (node (node (lf 101716168335525) (lf 9371954882630858309662) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035209) (lf 16375513100) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175194347) (lf 140749837778986) (lf 16175194347) (lf 16175194347)) (lf 10939924496)))) (node (node (node (node (lf 1204357) (lf 10603749406) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123400) (lf 7822284270745919422504) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15839396036) (lf 101166881308684) (lf 15839396036) (lf 15839396036)) (node (lf 13577312605488510795824) (lf 1098979475960266800) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7379382255801213173892) (lf 116556286296131) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040583311) (lf 116561655005256) (lf 16040583311) (lf 16040583311)) (node (lf 972894631594852500) (lf 134150351650836) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056315) (lf 1153055660595642472) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 954842293893496848) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322675) (lf 14161412144) (lf 135802505322675) (lf 135802505322675)) (node (lf 778271) (lf 12349489202) (lf 778271) (lf 778271)) (lf 3408153)) (node (node (lf 8191210140077751713934) (lf 92369580261406) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 1153014972222357512) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 1062950678135930916) (lf 15503777959) (lf 15503777959)) (lf 3490145))) (node (node (node (lf 4630585349) (lf 1144008874291871788) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964965) (lf 100067101294636) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092016033906830) (lf 140750105313292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419314385) (lf 846777896961278002) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1206973497100812292) (lf 9371630615761105649680) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11879686313) (lf 16107110512) (lf 11879686313) (lf 11879686313)) (node (lf 1728711) (lf 846777894948012052) (lf 1728711) (lf 1728711)) (lf 14093884496544902398014)) (node (node (lf 10268893319) (lf 7084306412609045069848) (lf 10268893319) (lf 10268893319)) (node (lf 1548349) (lf 122607895986226) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 127555966140476) (lf 876647) (lf 876647)) (lf 3227943)) (node (node (lf 125905692598437) (lf 109961766567966) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302198343) (lf 9002947931467330224136) (lf 5302198343) (lf 5302198343)) (node (lf 8855486620552901755048) (lf 9003074047650059616292) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3441009))) (node (node (node (lf 9597689991) (lf 13826023502) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511147) (lf 8265069181109560524844) (lf 103915728511147) (lf 103915728511147)) (node (lf 16174948559) (lf 12349194254) (lf 16174948559) (lf 16174948559)) (node (lf 8121131123) (lf 140750240546878) (lf 8121131123) (lf 8121131123))) (node (node (lf 13892706443) (lf 9371702673355143708688) (lf 13892706443) (lf 13892706443)) (node (lf 106114751733905) (lf 8855446067257749012544) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510288921) (lf 127554355527716) (lf 6510288921) (lf 6510288921)) (lf 141304358904001)) (node (node (lf 101715094446217) (lf 8264961083723387158552) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575583) (lf 140746615259144) (lf 12953575583) (lf 12953575583)) (node (lf 1597603) (lf 17181802604) (lf 1597603) (lf 1597603)) (lf 3375425)) (node (node (lf 1384489) (lf 8265042151815214858270) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877768) (lf 11006148620) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7584194605) (lf 1153051258119880742) (lf 7584194605) (lf 7584194605)) (lf 3416479))) (node (node (node (lf 79791760605869320014209028) (lf 900827140743299136) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11879669903) (lf 8265042165009354391606) (lf 11879669903) (lf 11879669903)) (node (lf 132506252353681) (lf 140749837549582) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147495) (lf 7674728343549600366652) (lf 8121147495) (lf 8121147495))) (node (node (lf 10035244958226898321416) (lf 123154966773776) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 7852154901) (lf 9372026966613175435342) (lf 7852154901) (lf 7852154901)) (node (lf 614427) (lf 103365502009386) (lf 614427) (lf 614427)) (lf 3547567)) (node (node (lf 12684845205) (lf 9371810764144247308312) (lf 12684845205) (lf 12684845205)) (node (lf 106115691421873) (lf 134149546344456) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906676933) (lf 8707628904894762926116) (lf 15906676933) (lf 15906676933)) (lf 3457359)) (node (node (lf 128105521160359) (lf 94569274638376) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262138234951729288) (lf 101166075904012) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 17114734831) (lf 1153024870108856362) (lf 17114734831) (lf 17114734831)) (lf 1008913528579162128)))) (node (node (node (node (lf 1204359) (lf 1080971123556745246) (lf 1204359) (lf 1204359)) (node (lf 10994736873683535806474) (lf 9371810772940340330536) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100949364644900102929465358) (lf 140749299908620) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419363565) (lf 1153024870511509552) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7379454317793767399556) (lf 131954482544752) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1071961176731369614) (lf 139651399532616) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 974937) (lf 6936714443421567451156) (lf 974937) (lf 974937)) (lf 17114816755)) (node (node (lf 14295408787) (lf 1143993478646005776) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 2097375) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826975) (lf 17181327410) (lf 1826975) (lf 1826975)) (lf 3359007)) (node (node (lf 417827) (lf 8855193846986918133790) (lf 417827) (lf 417827)) (node (lf 11953940559313576148996) (lf 9002803816279254106120) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129453998121) (lf 7674692301558441803812) (lf 62129453998121) (lf 62129453998121)) (lf 3228003))) (node (node (node (lf 4630683653) (lf 900819985864507427) (lf 4630683653) (lf 4630683653)) (node (lf 33538393350181) (lf 105564659515436) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523123217) (lf 1071971067906097164) (lf 44535523123217) (lf 44535523123217)) (node (lf 8892402629997261095088) (lf 1098979476094484530) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1206988890464952324) (lf 7084261372214724771856) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 12953460905) (lf 7822320312737077985344) (lf 12953460905) (lf 12953460905)) (node (lf 1826967) (lf 140749837598740) (lf 1826967) (lf 1826967)) (lf 141304358985975)) (node (node (lf 10671546503) (lf 8855193843688383250456) (lf 10671546503) (lf 10671546503)) (node (lf 499757) (lf 134154580066420) (lf 499757) (lf 499757)) (node (lf 1990885) (lf 17181425726) (lf 1990885) (lf 1990885)) (lf 3244331)) (node (node (lf 1026913085091496068) (lf 131951999451166) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15503843527) (lf 1153052355618258952) (lf 15503843527) (lf 15503843527)) (node (lf 7449976939) (lf 1153014974235623462) (lf 7449976939) (lf 7449976939)) (lf 3252619))) (node (node (node (lf 10134610055) (lf 15033720928) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884139) (lf 1080958476622889004) (lf 130304812884139) (lf 130304812884139)) (node (lf 132506252353743) (lf 127552879132686) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121131093) (lf 1044949475108126800) (lf 8121131093) (lf 8121131093))) (node (node (lf 7600770206283894702214) (lf 8855211853688846254096) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8855301943827363070096) (lf 1144019866925072448) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 15101272277) (lf 17181212708) (lf 15101272277) (lf 15101272277)) (lf 141304291786944)) (node (node (lf 828746454143238280) (lf 109961363914776) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114325175) (lf 90169080578056) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 6494001601647080685604) (lf 7047258181) (lf 7047258181)) (lf 3522881)) (node (node (lf 26940786663433) (lf 7822347315643144585246) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035271) (lf 11945787404) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175177957) (lf 8707655929791062081578) (lf 16175177957) (lf 16175177957)) (lf 3359103))) (node (node (node (lf 92919001325703) (lf 105564055994432) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040468647) (lf 9371873831031705026614) (lf 16040468647) (lf 16040468647)) (node (lf 1728707) (lf 7674728318260832927758) (lf 1728707) (lf 1728707)) (node (lf 17114783987) (lf 1153035866433257532) (lf 17114783987) (lf 17114783987))) (node (node (lf 114910844559497) (lf 7379562399781945344016) (lf 114910844559497) (lf 114910844559497)) (node (lf 7852040213) (lf 9372026969911710318676) (lf 7852040213) (lf 7852040213)) (node (lf 2056403) (lf 134151828045866) (lf 2056403) (lf 2056403)) (lf 3326217)) (node (node (lf 12617728148) (lf 900803496411463704) (lf 12617728148) (lf 12617728148)) (node (lf 141300197744817) (lf 828752500516749320) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369543845) (lf 6936768495413189017636) (lf 15369543845) (lf 15369543845)) (lf 3391829)) (node (node (lf 128104984289445) (lf 7822239234749645635624) (lf 128104984289445) (lf 128104984289445)) (node (lf 1695947) (lf 1062939679260966924) (lf 1695947) (lf 1695947)) (node (lf 16040911055) (lf 9003056036550084984874) (lf 16040911055) (lf 16040911055)) (lf 774708756306296856)))) (node (node (node (node (lf 1335435) (lf 1008898686447255592) (lf 1335435) (lf 1335435)) (node (lf 1053936882281627786) (lf 9371846801737359360040) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405666967751) (lf 129754720993292) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419363537) (lf 1153029268558086192) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2885804043) (lf 6715299469142098378768) (lf 2885804043) (lf 2885804043)) (node (lf 35737416605713) (lf 13825409102) (lf 35737416605713) (lf 35737416605713)) (node (lf 581655) (lf 828759098391920660) (lf 581655) (lf 581655)) (lf 1711434936395595868)) (node (node (lf 14295408773) (lf 7084261376612771282968) (lf 14295408773) (lf 14295408773)) (node (lf 101717107875993) (lf 140751649669156) (lf 101717107875993) (lf 101717107875993)) (node (lf 1585320401457348696) (lf 13960151120) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522847)) (node (node (lf 1466531) (lf 8855211861385427648542) (lf 1466531) (lf 1466531)) (node (lf 15369576645) (lf 1071957875511640072) (lf 15369576645) (lf 15369576645)) (node (lf 132506789404873) (lf 1153024869706203172) (lf 132506789404873) (lf 132506789404873)) (lf 3342697))) (node (node (node (lf 13221568645) (lf 100066497855542) (lf 13221568645) (lf 13221568645)) (node (lf 59927477755949) (lf 123156845821996) (lf 59927477755949) (lf 59927477755949)) (node (lf 62128917192777) (lf 1099008059235991564) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577896691) (lf 1153025970157371442) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956875) (lf 8855148803294062952464) (lf 9731956875) (lf 9731956875)) (node (lf 16174817457) (lf 9371846814931498893376) (lf 16174817457) (lf 16174817457)) (node (lf 9076798002143725928598) (lf 1153055654958497812) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141304358953151)) (node (node (lf 1261021641035644936) (lf 7600833261072361553944) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35738356211743) (lf 1099005866588143720) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990887) (lf 134154378182736) (lf 1990887) (lf 1990887)) (lf 3178801)) (node (node (lf 10847144904496058220550) (lf 7600923336363444011038) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 40136939708425) (lf 1071934784021839884) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 846777896155971622) (lf 16846266603) (lf 16846266603)) (lf 3449251))) (node (node (node (lf 1122313) (lf 16107724912) (lf 1122313) (lf 1122313)) (node (lf 130304812884133) (lf 109963377180726) (lf 130304812884133) (lf 130304812884133)) (node (lf 16174948553) (lf 828752500919402510) (lf 16174948553) (lf 16174948553)) (node (lf 16443654372) (lf 1071984267011932264) (lf 16443654372) (lf 16443654372))) (node (node (lf 44531361898509) (lf 7379517363785671557136) (lf 44531361898509) (lf 44531361898509)) (node (lf 133053122240674) (lf 8855392028460266979400) (lf 133053122240674) (lf 133053122240674)) (node (lf 15101272217) (lf 103365233573926) (lf 15101272217) (lf 15101272217)) (lf 141303352131776)) (node (node (lf 972878684850651272) (lf 131951596797976) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1581121) (lf 12349145096) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 8560036937906308562980) (lf 7315693605) (lf 7315693605)) (lf 3227973)) (node (node (lf 57727649128485) (lf 9371873817837565493278) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455598217) (lf 13959299084) (lf 114912455598217) (lf 114912455598217)) (node (lf 1957999) (lf 6936777505910978658346) (lf 1957999) (lf 1957999)) (lf 3473791))) (node (node (node (lf 92918464454789) (lf 1008916280780783688) (lf 92918464454789) (lf 92918464454789)) (node (lf 11476983951) (lf 109964048269376) (lf 11476983951) (lf 11476983951)) (node (lf 64327135043605) (lf 1153055654555844622) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 1153055657642852412) (lf 16577781943) (lf 16577781943))) (node (node (lf 114361021636750) (lf 864770301345923088) (lf 114361021636750) (lf 114361021636750)) (node (lf 11437512784544503578646) (lf 122606552645644) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056347) (lf 103365904662576) (lf 2056347) (lf 2056347)) (lf 3293453)) (node (node (lf 10551960982613777399830) (lf 9371873814539030609944) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197695665) (lf 1153011673687425032) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449927719) (lf 1153018272636338212) (lf 7449927719) (lf 7449927719)) (lf 3539285)) (node (node (lf 101716705222793) (lf 105564391079976) (lf 101716705222793) (lf 101716705222793)) (node (lf 14027415749) (lf 140748628738060) (lf 14027415749) (lf 14027415749)) (node (lf 62129856946281) (lf 1153055656434892842) (lf 62129856946281) (lf 62129856946281)) (lf 10939990040))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107212585238552) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560118009301034123428) (lf 11275272232) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13960298692) (lf 1044928579017981964) (lf 13960298692) (lf 13960298692)) (node (lf 62129722499121) (lf 846777896827060272) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 110512261177481) (lf 1008922875703066708) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819161231) (lf 12885884992) (lf 12819161231) (lf 12819161231)) (node (lf 134704738771093) (lf 12349243412) (lf 134704738771093) (lf 134704738771093)) (node (lf 13872496543863466164312) (lf 1153055658985029712) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403094675) (lf 9371846788543219826704) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 14966439950) (lf 101717107859607) (lf 101717107859607)) (node (lf 794719) (lf 130853695766576) (lf 794719) (lf 794719)) (lf 3457297)) (node (node (lf 999903581552459926) (lf 1080947481506611224) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231119024) (lf 1153012773199069192) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040911047) (lf 846777896021753892) (lf 16040911047) (lf 16040911047)) (lf 3408225))) (node (node (node (lf 872488965) (lf 1008900885470511148) (lf 872488965) (lf 872488965)) (node (lf 59926672416811) (lf 954855488033030184) (lf 59926672416811) (lf 59926672416811)) (node (lf 8191291231262545068174) (lf 1044938474622779404) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419347153) (lf 1153051258790969392) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13624500363) (lf 7822104113566684741648) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446929) (lf 131956428636256) (lf 62126769446929) (lf 62126769446929)) (node (lf 1777863) (lf 6936777493816350752788) (lf 1777863) (lf 1777863)) (lf 1711431637323710524)) (node (node (lf 3691241495) (lf 711652312061558808) (lf 3691241495) (lf 3691241495)) (node (lf 101717040758936) (lf 122607895969840) (lf 101717040758936) (lf 101717040758936)) (node (lf 140752589668568) (lf 2097336) (lf 140752589668568) (lf 140752589668568)) (lf 3326245)) (node (node (lf 6778363941) (lf 819742001653530654) (lf 6778363941) (lf 6778363941)) (node (lf 15369543813) (lf 1153024867827154952) (lf 15369543813) (lf 15369543813)) (node (lf 132506789159081) (lf 1153035864822644772) (lf 132506789159081) (lf 132506789159081)) (lf 3342703))) (node (node (node (lf 1006706695) (lf 13423108168) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723149) (lf 8855337969871575646252) (lf 59927477723149) (lf 59927477723149)) (node (lf 101553901350691461298454544) (lf 7674512145478718750734) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16846315699) (lf 1044938479991849020) (lf 16846315699) (lf 16846315699))) (node (node (lf 113810124972175) (lf 7600815242275805528080) (lf 113810124972175) (lf 113810124972175)) (node (lf 106114751766673) (lf 8855392024062220468288) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973385241) (lf 12349374500) (lf 5973385241) (lf 5973385241)) (lf 9445881518900173848766)) (node (node (lf 1261056275853246472) (lf 7379517368183718068248) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953575607) (lf 101164196659208) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 17181769832) (lf 1925283) (lf 1925283)) (lf 3506487)) (node (node (lf 100616656707719) (lf 9371810767442782191646) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874249) (lf 101165002031116) (lf 57729796874249) (lf 57729796874249)) (node (lf 15772246187) (lf 8560226090190170095654) (lf 15772246187) (lf 15772246187)) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 17046986878) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062952877965025444) (lf 12214796342) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 132506252353737) (lf 8560054940210190172174) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023543) (lf 140753327554668) (lf 2023543) (lf 2023543))) (node (node (lf 44531361882121) (lf 109960827043856) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852236851) (lf 8855392031758801862734) (lf 7852236851) (lf 7852236851)) (node (lf 761883) (lf 96768432144426) (lf 761883) (lf 761883)) (lf 3350935)) (node (node (lf 1269907) (lf 7822284261949826400280) (lf 1269907) (lf 1269907)) (node (lf 175926223028272) (lf 127552476479496) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241477) (lf 6936741473815424745508) (lf 15638241477) (lf 15638241477)) (lf 3490121)) (node (node (lf 92919941079177) (lf 1080950780041494558) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 2097164) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 140203907735783) (lf 7674692304856976687146) (lf 140203907735783) (lf 140203907735783)) (lf 13087408144)))) (node (node (node (node (lf 1335429) (lf 13087522846) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034107016) (lf 8265006128515753967656) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 61028331806735) (lf 846773490995822604) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577312605488242360368) (lf 140749837828144) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7379454313395251101828) (lf 116561319755860) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 855780697633505422) (lf 123158724870216) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1098997070630109332) (lf 17181081620) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1040507) (lf 1153052362329145452) (lf 1040507) (lf 1040507))) (node (node (lf 1220629) (lf 9371900831738748370960) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 14966718512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843423) (lf 103366038880306) (lf 1843423) (lf 1843423)) (lf 3424537)) (node (node (lf 303139) (lf 7084306415907579953182) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 828759097586614280) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 1098979475154960420) (lf 1908841) (lf 1908841)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 12215148598) (lf 1409392645) (lf 1409392645)) (node (lf 33538124898317) (lf 7600878308063751618604) (lf 33538124898317) (lf 33538124898317)) (node (lf 1712209) (lf 936853181466918924) (lf 1712209) (lf 1712209)) (node (lf 141303419314353) (lf 882806693980307506) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 9887652990688889487364) (lf 6198817656675055681552) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12953460909) (lf 139654083887216) (lf 12953460909) (lf 12953460909)) (node (lf 2023635) (lf 882806691967041556) (lf 2023635) (lf 2023635)) (lf 14093884496544365527102)) (node (node (lf 12282175639) (lf 7379454317788934766616) (lf 12282175639) (lf 12282175639)) (node (lf 4362575917) (lf 140751649783858) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 129754989428796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326247)) (node (node (lf 774711505958748292) (lf 113260301500446) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13893181639) (lf 8707908112678497615880) (lf 13893181639) (lf 13893181639)) (node (lf 1049465172316979368) (lf 1153051257985663012) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457393))) (node (node (node (lf 10134560903) (lf 14228414548) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577771) (lf 927836089292013612) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448465) (lf 103363622961166) (lf 14027448465) (lf 14027448465)) (node (lf 958579) (lf 1044942878038360132) (lf 958579) (lf 958579))) (node (node (lf 10671480967) (lf 94567664025616) (lf 10671480967) (lf 10671480967)) (node (lf 132504104607913) (lf 1008911877701107776) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120901705) (lf 129753378816036) (lf 8120901705) (lf 8120901705)) (lf 141304358772929)) (node (node (lf 119307280490633) (lf 819738703118647320) (lf 119307280490633) (lf 119307280490633)) (node (lf 17114341567) (lf 78074452492296) (lf 17114341567) (lf 17114341567)) (node (lf 8929278100447367282850) (lf 134156391448686) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193)) (node (node (lf 26940786663461) (lf 8855337962174994251806) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485861384) (lf 11140382732) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13429734148749317144620) (lf 1153055656166457382) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3441021))) (node (node (node (lf 84122371432583) (lf 954868685058244672) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040468651) (lf 900819989085880374) (lf 16040468651) (lf 16040468651)) (node (lf 8855446076609906933904) (lf 7231970431693979353102) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121147447) (lf 8560172059089269456956) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035389090457605750792) (lf 131951059927056) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4093943829) (lf 1144027563506466894) (lf 4093943829) (lf 4093943829)) (node (lf 1007643) (lf 107763548586026) (lf 1007643) (lf 1007643)) (lf 3178761)) (node (node (lf 1261716) (lf 7600959361861928157208) (lf 1261716) (lf 1261716)) (node (lf 141300197744829) (lf 17180983304) (lf 141300197744829) (lf 141300197744829)) (node (lf 15906676901) (lf 9002776810074652622884) (lf 15906676901) (lf 15906676901)) (lf 3178833)) (node (node (lf 128104447402121) (lf 774711502937882664) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769480) (lf 846766893925957644) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175194319) (lf 1153029268155433002) (lf 16175194319) (lf 16175194319)) (lf 79172890550288)))) (node (node (node (node (lf 1335431) (lf 107212987891742) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 7822320299542938452008) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929432590) (lf 101167015542796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192107217) (lf 9002866888664269963312) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1138699) (lf 5829855753602429288464) (lf 1138699) (lf 1138699)) (node (lf 1071961176731336846) (lf 116562057658446) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 729111) (lf 9002749779680795328532) (lf 729111) (lf 729111)) (lf 17114816747)) (node (node (lf 10268876933) (lf 6198817661073102192664) (lf 10268876933) (lf 10268876933)) (node (lf 9076653868811560468630) (lf 116010826104868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 12617973820) (lf 1843297) (lf 1843297)) (lf 3440927)) (node (node (lf 1351843) (lf 756691606870229022) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 1153018270757289992) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 8560136017098110894116) (lf 66527500509225) (lf 66527500509225)) (lf 3309923))) (node (node (node (lf 4630814725) (lf 900819985864613942) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 109962706092076) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192783) (lf 1098992666072973324) (lf 62128917192783) (lf 62128917192783)) (node (lf 9445818464106941382832) (lf 140749837844530) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1171471) (lf 7379409277394614468624) (lf 1171471) (lf 1171471)) (node (lf 11879653521) (lf 8265042170506912530496) (lf 11879653521) (lf 11879653521)) (node (lf 2023623) (lf 9002857866071852417044) (lf 2023623) (lf 2023623)) (lf 141304358985967)) (node (node (lf 12282224791) (lf 9371702677753190219800) (lf 12282224791) (lf 12282224791)) (node (lf 12953559213) (lf 134155385372788) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 127556503011396) (lf 1876163) (lf 1876163)) (lf 3309867)) (node (node (lf 1026915284114751620) (lf 10604183582) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893165191) (lf 1153055654153191432) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 828759099599880230) (lf 7315742763) (lf 7315742763)) (lf 3375481))) (node (node (node (lf 11208351879) (lf 15033172035) (lf 11208351879) (lf 11208351879)) (node (lf 103915728511141) (lf 9372026947921477763116) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085573265) (lf 130851414065166) (lf 123709085573265) (lf 123709085573265)) (node (lf 958565) (lf 1098992670636671056) (lf 958565) (lf 958565))) (node (node (lf 1187857) (lf 774698308798349328) (lf 1187857) (lf 1187857)) (node (lf 11289920813158002606098) (lf 7822347338732888768584) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14564368585) (lf 93469628776486) (lf 14564368585) (lf 14564368585)) (lf 141304291655872)) (node (node (lf 972861642219094152) (lf 113259898847256) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200551833759) (lf 91268592222216) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047258149) (lf 828753601907441700) (lf 7047258149) (lf 7047258149)) (lf 3547567)) (node (node (lf 57727649128487) (lf 8265069173412979130398) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912455614601) (lf 1507340) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175177901) (lf 9002803834970951778346) (lf 16175177901) (lf 16175177901)) (lf 3383707))) (node (node (node (lf 110511187370119) (lf 107215269593152) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819243151) (lf 8265096208204882935862) (lf 12819243151) (lf 12819243151)) (node (lf 1990867) (lf 8781587005880947834894) (lf 1990867) (lf 1990867)) (node (lf 16577880247) (lf 9003056046445689634876) (lf 16577880247) (lf 16577880247))) (node (node (lf 96766755192968) (lf 7600923328666862616592) (lf 96766755192968) (lf 96766755192968)) (node (lf 1387172460931350548) (lf 1144046255204139120) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 1728667) (lf 17181261866) (lf 1728667) (lf 1728667)) (lf 3178765)) (node (node (lf 1540244) (lf 9371846792941266337816) (lf 1540244) (lf 1540244)) (node (lf 106115557171377) (lf 6936714436824497684488) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003074085041038983332) (lf 8560081973902582349860) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424597)) (node (node (lf 101716168319113) (lf 8264961092519480180776) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925323) (lf 1098968476816801804) (lf 1925323) (lf 1925323)) (node (lf 17114718415) (lf 1153049059365027882) (lf 17114718415) (lf 17114718415)) (lf 878296495538143256)))) (node (node (node (node (lf 1597579) (lf 1080971124227833896) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 927833890268758056) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 134152767569932) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419363505) (lf 9002947953457562779696) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10403045515) (lf 83572547584016) (lf 10403045515) (lf 10403045515)) (node (lf 62125695672337) (lf 123159530176596) (lf 62125695672337) (lf 62125695672337)) (node (lf 974871) (lf 8707655917696434176020) (lf 974871) (lf 974871)) (lf 1711434936395595836)) (node (node (lf 954846693886673028) (lf 7379409281792660979736) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288604825) (lf 140752454975524) (lf 106115288604825) (lf 106115288604825)) (node (lf 1585320401457348688) (lf 15570763880) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178789)) (node (node (lf 1351717) (lf 774706005379743774) (lf 1351717) (lf 1351717)) (node (lf 13490495621) (lf 140749837500424) (lf 13490495621) (lf 13490495621)) (node (lf 132506789404841) (lf 1153025969217847332) (lf 132506789404841) (lf 132506789404841)) (lf 3178861))) (node (node (node (lf 11074183301) (lf 107214598504502) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416781) (lf 131952938975276) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750363153) (lf 140753326931980) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846332147) (lf 1153035865762168882) (lf 16846332147) (lf 16846332147))) (node (node (lf 113809185431691) (lf 711647914015047696) (lf 113809185431691) (lf 113809185431691)) (node (lf 16174686353) (lf 8265069192104676802624) (lf 16174686353) (lf 16174686353)) (node (lf 1777753) (lf 91270471270436) (lf 1777753) (lf 1777753)) (lf 140204578824383)) (node (node (lf 10330573011789929414664) (lf 8855211858086892765208) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956087) (lf 140753863868499) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892547) (lf 17181573200) (lf 1892547) (lf 1892547)) (lf 3211569)) (node (node (lf 88859811120682653817520134) (lf 7822284265248361283614) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259986953) (lf 140747017928716) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 1044936279760633894) (lf 15906726091) (lf 15906726091)) (lf 3473785))) (node (node (node (lf 22541666164741) (lf 983075) (lf 22541666164741) (lf 22541666164741)) (node (lf 846773498580123812) (lf 113261912113206) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027399313) (lf 8560027918612425900046) (lf 14027399313) (lf 14027399313)) (node (lf 16443654356) (lf 1099005864776204392) (lf 16443654356) (lf 16443654356))) (node (node (lf 26939175854089) (lf 7600878292670588829712) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089971177395601554) (lf 9371900862525073948744) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14564270233) (lf 107763280150566) (lf 14564270233) (lf 14564270233)) (lf 3187075)) (node (node (lf 1269787) (lf 10201530392) (lf 1269787) (lf 1269787)) (node (lf 35738356260913) (lf 103363220307976) (lf 35738356260913) (lf 35738356260913)) (node (lf 7852564517) (lf 8781397866791225835556) (lf 7852564517) (lf 7852564517)) (lf 3293509)) (node (node (lf 57727112224777) (lf 8855392005370522796062) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502109321) (lf 15570108428) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826572574799) (lf 846777896424407082) (lf 69826572574799) (lf 69826572574799)) (lf 3506559))) (node (node (node (lf 110510650499205) (lf 1080973874818842696) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040419495) (lf 113262583201856) (lf 16040419495) (lf 16040419495)) (node (lf 102762974726248130400632900) (lf 90169885884436) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144050111280365750) (lf 1153055657777070142) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 936845489248256136) (lf 9371810759746200797200) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015777091763) (lf 14161477644) (lf 105015777091763) (lf 105015777091763)) (node (lf 1126021966727823514) (lf 107763951239216) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3326221)) (node (node (lf 10551960982613777399822) (lf 8265096191712208519192) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 869299194305118384) (lf 6494001586253917896712) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040927463) (lf 828760198977306660) (lf 16040927463) (lf 16040927463)) (lf 3359063)) (node (node (lf 128105521225897) (lf 109962437656616) (lf 128105521225897) (lf 128105521225897)) (node (lf 15906513099) (lf 792726996127137804) (lf 15906513099) (lf 15906513099)) (node (lf 62129856946257) (lf 828760199782613040) (lf 62129856946257) (lf 62129856946257)) (lf 13087473688))))))
set_option maxRecDepth 524288 in
private def p24874 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f9e3eb874d0f6e1c2c1b3868903c2051279ac50d1e691f2e342831186221f2a7f2cf530e9d3f1e2698fc69eb7142c7ad4fe38b220f327f0c3f509fd3f7e34786531e7d3f762f686dc9f6f3edc3424fdb89963a7432a8f389ecb141c281868f1ec91c5638a87d502fa13bc356469d8a0a1a727eccf250d090c463e687b8861f0c3c25d83108d3b1a3c3358471098a194434e4fd782463d0a7cbcf970d013f5608c812f09b205627e9c4710ca2120a799c17d1e660d9a798cf3106c93f460428eba9f9f143c3688faa8d3b120c3ba877b0f9a1e3c3dc87d90fa61a0435585fd0d393f3675e816e9f973adc3dc4fc980f601bc0114f3f8a0e132c2818f3e9f8f05047928ea09f8b0d3c1bf4fc38ca21a123a2c7d70e893f063ba87cd1f7f1ee43424fbd82ca145409584dd1d36149c1b781728be317c47dc4f4f88e2140474e86551e9d3dbe7b781549f773d8c3db477f8fae1dfc2504fb98cea19e42a743518a263e0c1a884bb0d853ede17981409f6b13bc7af4fb385c6331a3abc5010caa3d223aac7570ea93ec63ee876d8f621db27d7c06302893e1e28683431f0d3eb632986849ecb1ab47b2851c9f5711b42944fa981ca342a7d3c4cf0b221a227d2c50f1f390d260b283488a33132421e85189eeb11cc7ba4fa380c62d927d0c03900de3e7e75e81729f3b04dc1a98e9a9f37018c5ad4f998196008a7cbc49b07993e563478f5e8a4711842914f9380c604fa7c3c68f1f0e3a627c8c4c9087e146a7b9c74d0ea61f5c3c787150f1a3dcc0be471d8eae1c727c7c4630a493e361788d849f171e247c4c7bd0e1d3e1e0ae8f5e9e6b3cd40be4f858e9a1d4c3eb878f0e2a1e340be84e70a393d6619f8f591ec13cc679887d486c31d341b04f838a260d4474d4f818d2e1a542a74f6988ee1a54324471b8e363da41b2448f88e6123a245c39b09153dfe22783f5080d3df62b185da87e70fcc2054f7b826e3a6a7bcc47309153dde3c7878c9eeb04642474ea782120b6a04acea70281024e049800901293dce24b851c9ee317c42f9854e9e970cc47a543498a2a0d2409b81869edf01bc03d8ebc9e87131c2388f429edb3a741b18f6b8f1a3da63c787529e8b3d143ba4f678d1e3a747af8f658f0a3d8e3eb87d49ec3142c339833f0d593d7e285867306861ab27aec4cd0a393d6e3568f598faa1f5c3a683629eaf045c08980229eab0ebc1f74eb59d6a1a827a9c7cd0f953d4626384710a0a04447a14f47898e11c42808f469e9f3ae42414f4782223d1a7a6c77b0f1e1f4c3504f4b8d423ad474e47778f7a1dda7a4c47109823d1e2418eb91d393d163e687d89e87120c0a08f418eea1f343864f3f8d42147475aceb50f953cf605c80ee9e771e3c38d4f398d0a3cde3c6878f0f813cd61b18f338e2a3cc63eb874c9e5f04bc33d83129e5b1a3c3504edd8a1e3b720d4c03703513cae26b848c9e530e6c2464f2789a60512394c0690e521f14377458d8b1a162c25e405b8332163402d4ed18a86151c7684f258f821c463c787109e1315c47844f238aca16aa790c0a509fd3c7e2a185da9e3b0dec19c4ee3833a3b8a109c09d04253c6e2c183e887330e2c1cc4f199de21c7a3afc7830ebd3c5e396871e9e2b15ac32e4f138b02153a788c3b300450e5e1c5847d072d3c3e04c80db01553c362b28efa9e17135c25e4f098912199202dc05b03953c1e30a85da8df31f1c37c4e978ade176a389c1971d2d100620084fe8ddb1bb43894f0589f210223a0c7410f6a1cd20dac1970ad206d2781c56f1e03065c0da4eff80b212f23d1c05b09791e7e2db86df83261b7a398c5730363065c0d846df8136173c3cf86df0e62084a373c6e70f451cb63e287288dc7065c0218575036916fe371872c88470e3c02c84230b0e0ee22dec5bd0b7e13fa77ec7290f8a1cf277dc6410cb93be639587338f8e1cca0dbc197036d3bde77886f69deb0e340218575075106ee0c881ba9de7065c2b481b09de31f143984eef871a008c1fc84089ddb3af40ba46fd8f061bf2775c6fb0ebb1ed43ae4ee9813608cc05941af832e06ba773c197008615d40d947238f6a1c8a772c5c7014e0872771c1091dc319041704edf8dee02ca3cac6e30f2a14ba76ec4d50a493b6e0c9804b03793b663eb87149daf159c2d44ed589f6101a769c19d1da3059c170490d8cb22432767c0490af606f24f7c9ef0b2a2922766c19d1d7a008c084816e84cb16a40fa856304c93b2e2b2865a93cf1eec3de87508ecb0b2c07e46eb93ce26444e88593139d1ba63df87c10dd21bac3b28711079a12740a14ec98f7e3b1e3d887649d8b143c26d84690a49279e4f389970b2226524f3c5950b2e279a2d9c62d0b6316cc29885b09d87143c23984d509792de60eb81cf16f13b06287844b07ea109a756c16503090fc62888eac82d705ac01143eb87e2129c1f54ebf832e15d40db4ebd82ce05a40114ebb89be056a75cc7871d6f1f343ba4eb58f9a1e1a759c3fb08593ac65e681f117a5082e0cb81990415126624f84990d593abe28883af07ea11242134ead875e10aa755c50f08b6148a754c64705c13a9e38a87d70e15057638d878f0fbd05560ae84ab02a93a96052821c9d4715942d44ea189a61a1274fc33d1d313a7628384c10a02147274dc165030d3a66093817c9d2f00fc0db42118326084274ac18f0351) (q (ReplayFast.packedGroup 6 0x413a830c7630f264182854c3f50859429e3378fdaa14b04ac75650a38976056a80dd01b090540ee096903aa14313b40bd509f9ec61da484ec68f0bbe1aac24d8416a137014410350998726192c7bc44b7896e10b284bc357030d3f067e08482a12b118476e413f824602e409f90719f1241c2847c763079940a6088902920db1414088908e879741b41e5509389f2102a848c03d0119423e32c8482a11b0134046508b8d1e421633590848f8b02e43e250898282421e24f8684a10b177c3554f419e8204f2841c3f70a9d420627786ac9f6b3b647b18e999f6a3a6283fc67b06aa1b0a83ec65502223f1a3cbc5b50aa6166c2e787970f3141ee34790798cd61aaa7afcf5f1f7640f283bd0671e4a400283ac0390119418e33d8b7920c541ce37687e0a0e31c5c3b587c49ddf3bbc27f506fa0ce3c9481e47df86861f7c7af506d893a0512835c66b0d5940263259008a0d30fe42035067824a05127b2c66b1ec941962758412a0c73b3c04650618ca23e5e2c88f96a0bf15ac2ed4133827204ca3efc7df1e76060276ac47f021e3b5282ec0c90851416e2f784288903120475b87870a3541662b28ea320af14f432e4fe3875a3f8a82ac16502dd414e0988022a0a319ac827c68f0d5941362558eac9dab0e4c76a466587ea109232fc6650a6a197a825c4c70ca214147dfc4831e863adc24f8fbe877b19bc26384710ca2141481e87b70f721dfc75b83bd08fd412627684129d73140432886e58a363ae424146e18dca1b82823c67b0d850efe1df877ea0533d0409f501183820c527c2cf850d013e4626b8f289e971e4c7a58f730726192c2494f5d9eba051275fc0431d7d3d767c48f5c9f0b126c1e44f738b221a2a7aec7890a413d2e3b187930b220f2424d86889e930fd42134f1d87fe13fa777c3f90045001e00386fa8e4b1c9437e80b49d9f00e401e848c96f304e43e6c053097904ce09980228f8f0104777426584ca16c23e2c50920511ef628190108e0b10d438247bb8a063d2a283c5071f091ed62838f728dd3134437447b18a023d223cfc2330f3d1e9e1798f5c8f4b141c7c841a98ac206a2109c19104251e8612d8f1c8f3b07545bc478f83b23b3a0bfc50d02fd06e60c881b88a43141c29042d7832a0b5a0dec191037908560c98214872b0e2c1ca448588e21212209c5090825120e238848288ff11c423f451f8a0e147a356c50b0d59060e286818282f714340bd41818a1a0602357c50b0d5d1aae28586aa8d67142c35944198a12106220bc509082d10462848410882b142420a44a18f1e1282384c78f0e111d9e3c78766800f1ed400346f18f6a1bc23adc7c70eb51c863e387208f2f1f1c3d047078f621c1a3c9c7bd0f751d0e3de87428e771f3439d474b8e961e9a3c1c74b0f391d863a587608de71e0c379452f8f8a14ba3c0c7c50f491c063e287008a5f1e4c29746e18f2e14ba250c7810941001e3708006a08b15ec0dfc191037d14662838518a087159432e417d8a1a05f228dc5070a35410600d82e08917135c245503f82ca04ac0c346b18a161ac281ec66f1d413a7e2868e9e9f1f143c7c74ea7833a3a9a795c4731e553ab628a8eac9dc306747704eb38a223aca754c19d1d510ea61c683a88c9311dc3244ea583363a920d9c1970365072e0cc81ca8a53143c29445278a1e149a292c50f0a49124e2398492891b11cc246449188e61242213c511084d14ae287852a87730e3c1dc421d83360872214c51108511096288842488571444215442d8a2210b2364c5130d911b0628986c08d8b144c36242e1833a0b8216fc19d05bd0b6e0ce82da85bb067416e418b8a2a062a0c2c5150309061e28a81868d87144c36146c78a261b1a7b4c6751ed13b960cd8ee49d57136c755503b80463d5c0948156a073143c26d84670a4940de28784630a511f5e26d87d6a06b194c3454ed59daa05ba819c03d080d40c60b2902f826e0d4c0c6c51503193e7628a8f9c9d37145474d502d824604440a0502b821e05ba814c17b09da104a813c015023d40961fa8408831314540c450239f761a127bdc51306ae3dea810c53d0b55407e281868f0cd6404280ec66b1fb53d7617a8d868faf143c22d85248f1b1dec3e945238a1e148a387c5071eba1e343c4878f0f7a1f0438787d6a0373f2c34547758eea127c3e6870d02851f5e26980670b2e1f5a28ec5070a39406625c83eea023132c80850178cde1a1280ac3110d41404e0a28f250d1140463e586a0a01f1ee4340500d8a1a048c0be500b9f120512804c10f091d1d8e3de8762a00f3e2c09e50059fe605127ffc4951eb51f5e7ff814481ff031407f47d58fae142c3ea86aca0073cdc3444fab8a1e3eaa382c0650e0940063378688890311c42404f338a1a3cca7ffc49f0d111c167f880ef0ec61ef43824a478b26165c5234ffd875a0f327f3c7bb0f7a1eb238ac3410cd6143409184d31fce1c52372c0070f061b927fdc12302813fe603081449d3314341a18e989fef05547f5c157025e0c8a5c2c6890bbe3fac3df477b8f1e1dea5bdcbb116f6074c5c247698fae1da249dc06100ca24ea0a3c8d100ce226a09ec147092e04f27fac1411fe73e243a8448b88e6122a794c4731e513fc62cb84cf00ca0eb421a83cc9fdf1e447f6c75506d13fae30787af8f621eba69acd3506be34ca7f4c74d06cd) (ReplayFast.packedGroup 6 0x40240a051238cde448a82ac6411e293e6616e86470c8a1b0a09ac13120aa3a6c0b28189023a04d47cc51658cba15c424651638d1e3eee3428fbb0d5545865ad83c519fd457e08e8176a2bb01c406080f682d704c40c58189026a05aa8aacfb90d8d44de05e80c100453efe0b481671e9f01f40388022967f117c08045f19f02115636185f10d890f8e266851c86a33d3c89b831f08aa0f8c8ae83510caa14040888fbe86a344dc8ae8f4f063e11541f1835106322cfc2808655128a19bc34287b70f721f047b18eb71ea63ddc23f851b0726457c4ae86cd12c23e54796891b066a455449c515f886e110c4ab8f7f113d2cfe7a7915d0cbe2cfa330c5430cc1343e335913e9913343c64482e905ca3322687cc851a1e0bbc662515d863e11547a783e3226e0c6432985030a3a1e243c9914b0d093ede28e87890f263e247db515b8cb21ec289bc455226e2aa28acc7270729455e23581009c0308847005155866e45428a9c68506221a9a89bc455063e256c22a8351226e2a7a098c1311d3544de32a9136a2a305940b851378222197c6464c9f846e091464f46f38b3601a4379879a9f8f192c7e3513589f21b12892c125226d414e09a9052a23b03140c44fcf898a133c4b84f438bda18ca59fc6511aa51a1e2c88d4688e3034c0c44455863e0d447a18f4f08aa447426284710cde1954250891b0a1a049c34287b71ec61dfc7ca89610d9e14a47558955075a112c4ab44a1822244d222acf431e9e19bc1a8911d063e11547628fcf0cbe26c44ac8aa1151a143409384d30b22194c34387b70f823d8c7ca8aa50d9e14a459f845709420eb454b445586a2447422a89b0a243059c16d44559e860d4422a83790d9e05c40af8f87154911567558a8d0a4e12fc294842f1e86049c7a7831f12b223ac03190670e163b643b490b1152e11548788aa09e9f2a8c18f83511e9d3f5e1a786c69e9f197c32c8fd712bd3d0e18c8f4f14f20c7c4a7811106a244747a14f4f86323d3c530511d82ca05c41bc911c991332241718c7e9e9f0d4432f8f4e9faf04446464f4f8caa05dc53bc3791aa50d468908351063245444d18319063e44948a88a6107c6043c7a7894d14ee14147eb5151863e44941a8810f0cde454409391290ca63f1c4ac5151a25226c2890d1210d9e4494329914f8cbe354a8a6c34f070904fe1d6813ea25714143288f4d9e9a120a894c66f22513e0e10e82850d2e1b22352c7230df50d4618f91211f0604c408f80410956449418c810f22620cb41bc83510a4e1a341f1912b0d4a140c2828a9e8d4b194c35287d30ef6120c54f87bd229719bc530512b86f20d4427c85cb0815449618c8a67063e043c551913512bd448618f83192256043c18c9121021e19ac8948319224a29828a2d145229a452c6e9824117fd45361108237046a300a8a5c2290456303a8a2d1451aea2fac1178d62a28b45145f4823b1acd45261108239046a37aa8a3c229045a384a8a2c22504462fba813c009204d450e01f91338ae606da898c16502e5006e005801b023d29de32a8a7687c7132c1f1409582460254806413f80c604fa4bfc4e50a39160e0938125124d0f8e26284d312fd0f561f183d5097916062c18581097941ce8398142a25b109c14684249f1b11242034e7d845208d46ec4e3b9cfa44b47c68e3aa25b0b9c1758d9c9cfb36c48968e7ca25f44bc8995111a222146a897d12f05ce44c28a0c05d0b1e082289fc5011f8144ce69891331a2544f6084811e9e87253c7a18a78a04719ac8944f5f8d1e194c7af46ad8ca61a3c81186aca2771a1479b851aa273134c3c98f890d12127c0a0510d80c62db27a1c5050cb244347a191378246269a89ac505221944ce1718cd2a2630bc4662512fa25e343a22ac4550a5144be1758cc8a25b0b8c721512b92be043c5518505221a299a894c4c5224f19442828fc0a24b194c335810f063e2564891c1251f8d448655284c50ca214147e0866f14d1447e2308528a23b149c1b584ab030d446e7a9911a8e671ccc39f511b8d420cb40b8511997722d3c0728c4aa22f110c28f5115867a049c889c50706c51b9e044831d025e3aea1d0c3a1023a3caa2e7c6e70b9d44463ea8784a21f034c757510d824a19647a1510b80160232884cf530d413a5e2e08e96a20f19ec87c51058bda1b12881cfb50f0944062268428a1ff0e4427f50fd8a0619ac28e90fb8f121e4c7d650f98bda1b1a87bc393080d43d6280851a8bd717ac21250f389760632878c0630b2241da83ec66b20f93a663ed8e98a1df19ac34245a58382081a2d0c5a10b4a153a876c65314a53bb60058eeca143018486387c10e22051220ac0b921421052875c1db1c1d1c9e3b087268d0f19bc34350e98ed2104a873c3b9097943967e58680a1c71e4c3445035a06a12843e050e1876e034476050df80b20ee286ec3f90815436e7bb851ca1b318fc32e50d7874a123286ac4d902323ca2869c3a309194346097815aa19f0bc466350cd875e1092865c075219304b40ab50c78b261a2a7c2c7930ec63e12862c08502a9430e2328408a183119431c50bf8976056285ec4fb081142ee2b883a8a1730fd408b8f7f081217541d450b79efe0fd485ac3a90ada1022859c0cb019e008a82dc44d07ea416a858c3ad0f8942be3c9868aa15b01ec0378fcca157020c0aa504f8ce6))) (q (q (ReplayFast.packedGroup 6 0x19721c0c2af070148563378faca427192c7bac4d91ee948467fd8f8b07c5483e7678156a41b0cf453451bfa37e26e2905c33106c63cd43a784ef1ea63d5619886530d41114626d84511ea94826197829d06d1481e08a811d00451f56335834106ce3ccc3a684ef0fa91a262698688a027134c809520583363f32901c59f0b463e02900c5ed06aa0a5a8ffc525094e10aa8fecd79228e37528b7c16902e540ee1c78475097937e629c85410b5245ba6ebc4ab207535be6b78dd7047208846fc4dd79c4a08b46eb50bf8a6614ec2d74feb895242fa5e4c4df010a3fac8624bc589fa05ba1fdc4f71d7a12f42a083b8815305a41fd80a897872f245e18239178947ee15f80fd0c3a0a527e1c167033a0b7c2a48ebc970b13147e1406d89be2dcc08c83dd02ad01ae3358b84800301ac000806c8d071a0c24a868aa3f30d5433d812f063a4042330c5330cc10fc62f783f0a3ef19ec33a82dea3eb136c22885248f970cc432987caa3e7062c8f8c4ab0a491e363c6847ea3df129c29251ed891e123432583930d163b241e4515d856e45728c5c67b2315458e33591629a1f132c6874f518cb23d427c1c0a11f0540a62639028a377134c7fc506f89a641ba83bc4d3218d3dce26990768fbf049c3ef44c989923dca3ddc6590f75466e19f91baa2f308948cd46e58a021b928a3c221228d425e2699000a0cf134c83346a78ae21a9a7b0c68f1ec141b601d91789f9f134c7e7469d826e425a0d4c4c720d9063e0c781a88a17142c34e448189821404240448d89aa123238dc71b02fd47ae28c843d0f161ebc3084f0b88e63c2a3e5c66b0f963cb28f4c05307a60ee26e4c38d0a9214dc6e4435f9a320d7c67d511d82ca44728ccc1652331479e15d8100a3cb0b1c1334b93871a2dcc2a485370cc6478c19b8b92a3c7151429b8c050bb6473e1c6839108ca101a7a6c6591e9944ae260912a9727478c15d80110a6e06dc78091cf063e020c1c4837f02020d3c313813b232e2e4a8f1c54900420b8489751cf802214dc163833704c6099c780831f0106473c1bf51db8b522dc47454d5f9ea63cb25c1c4d51ef12dee5c18b7b03b2077c6af5189871a152429b84d91b9319747bc4d5d88c6101a5c9c38d0a8a14dc1c885db080e10bc19b82c710d205cc27981770a9214fc3698389070a2e4c19d880710061a3c28184cb0cd64442602c38d0722102a5d8c45f080d06ce0f981b2972705448ed4b83976237240e88da896e34624448479d96e22e4c3ce8d5d03b62e0a5f8cbf1180905f624f817ca3c3067c8c182432319477e8ee8de1047237428eec221045a382a8edc475071e0c6c0a4867f097938067008d80a3b3144c23a838f190b19ec6424b7389b22dca8ebc16509fd36e66068c1d044e30026bbc46b01152e4e5b88b931aee07446dc4c85825e12f263fcc8505d631fa353c48907511a7e34f84e50d4d3ae62658eb88bd30d0c51645e58bd217942a751d59426194450651d38752101a3c7c1910f1d4746592822b1609473e14080f6a38b2c9c11f8b308de31bc439a41ef83de47128cec22523394736289850f0c521b628e5c28f0b1217e28e4c5850395471e028804d052546f62898515237a471c8dd8a88a38f46f452d4b21964e2c840e78b188f3f156c3cf51c58b0a470e02881caa38316dc10a50138246404a8dec515237a46fe1a0833f134546f62898a690a26145419e89b88d4b1a9405546fd8dfa02aa399c5b70e6546ee1a189aaa37316dc8cd51b78e421cfc154409d813a08528dac049037d46ce2dc8214a35f012c8d751b185921b4a8d7c57d037946b62e9854ea1eb130487a51ab837a166c3c1872ea353013406a4f199e3208528d3c4dd0a4d46966c78e5f03ba38328d1c033072a3bac05651a180563a528cec09b2339467e0188e94a33b16e4399c2a90e66085237ac7610de9466e04d8214a3330d3488e519789ba3e3a8cac3ad0862104a8c9c4dd02b1464615d837e95c7132c2648ae287c30f842b3803d0751463e26484310a35461e083809f00453eee26485209bcf04640b74d49981e35d41228e129a87164c2c88a189a0f352468386051a853556129917696ff19ac7dd4b73823212325b8cb7303ba075c0f08b7096e72dcc0ef81d316fd291e5238de71c292dce6aa8b729bcf35f41208c14948f291c6ce82371859291e11a823b17f127be4f68a4713de29526cac039012135a66b48d71181609046f64d699ad208bc1148bf89ad3461c6ce4bf197e236541158c2497e308bc1148bf0980b379c60282411ad1460e8c79183180608b45f751838466460a8c7cc291b3208ac6f5518da31a08bc1208d6ca31b30241148bf4a31720bc4188fb8a313224c2c8887c8dcb1304372452b889614aa8c3cc2d045637b28c2cbd104522f328c1c2451acd46061a883269b5b089460b4d6f9ade36b41138d7a97ef2fdc6d6823f1af545fe1758cbca2fb35f45fc823f1b5d170e77285c322f73a9427f4d5583b23552801c4cb0b26400c28e517983e606ba652ce35194a0bd46bf51778ade06c28bac4d50a4d45ce329895ea2e31b1436386791f0145be0cc8197041145b601f8492a24700fc021848ca207440c28e50098f263e248044f2989ae122c794864b021e448a8b5c4d3028143c626990f0a013134c804903ca2d313ac2085167831613ec25c842ca013) (ReplayFast.packedGroup 6 0x1b5425484ab239e4b14329835d2416349419d832506560b44080807d00e207ac76683168d5b0d0435650c99bce136408c8b7302d2059c1d280231f924322981c16f02ee13ec97e52f78736135c788807307d14bc61cd83eaa5db16442e6868306230c4434f52e7a316119427c84fd25fa05ca940c08507d547be2d892809e7718d41f0840c9e73112c8f786649d3f112c292474787462e0a304cd2520b2347a17ec66f024e0bf43a38f771e761822382d0170f6e1f0476c8f770c133a7c273851c882b10541ae86530662482c19d833d1e724bdc382860925da298a382c3bb0dba4b9c6a9859120ae3a8c6a3460986760d74976833b06ba4aa427c860925fa34c432f84f921b20e8c9784609885e119422688ed153202e4304895b23f21c145014f398cce19ec53184cb1e72494a97bc4150ca6482c19d835d25ee17ec36e8d530d86197c86c84f9074615ac20552f7882a194c198920b06760d7497392f725db4bb479f52f786762a3c954845d09f24bdc32f8d3125fb0ce497cc5d708114bde27c848b07364364978c56b08094b9e36e8aa70d861a3479f52bf89d6138c7aa52538a0614728f4c5032277132c89d518b8bda4b02304c123257d10561ae86530662482c19e841509ba182415187d7232e469c292842f2316197c698833923d2236c97c89f0a3d3349418e925325e1462e26e852508962dcc08c8dc91eea0e8c1d2905724be19748c592e71fdb152c8f48fcd025a3b0a151d2d505463fb43e1460989ba1f5c8cb91a70a4a1b2c2258a65152223bc54d91f901721c1450244158ca60cc41ae92f7082a197c6988d2506720cac30492f911d6227c8f6c1112095182623182c31a7a182468444158fae4bf476e84d5085e118c22591ed054e0da43a6874f0ea23b643b48f530f261a2c34f8683210e2a2c2fe8414a3db135444f88e711d2134c7fd8591075a043c8f652f7a5ee4c06365911ea5ef1f5c4ae8a9102463d445508edd085e118c22588ef257e2a6a938c67b24e11826080860925ed4bfe0918f508e0b0a8438252fd8e1a3e243768f530ea21f0c34f83690c0a1a0a97dc4631db9482e198865306c61d443c990872416139c79a5087892e421a97cc2a7055a342297bc2031a894bd620e84bc8f8b126c3e2468b8b22133c3c9868b09363e9a979c5b11a8a49d456e859714494bc66928d3d1a8a0c742d952ef8cd60d043478f5aa5db1a3495452eb89964452974c66f17094b9e26e8157025a19742a58fcca4eb164493a52e58686296a971c59314154b864ff8593152131a660a8b9701b231a296fca03218e2a9a96ec66f22a54b6e1ad8e3d19720ba46cf52d98b7e1bea96bc1c104114b562c98682a5a70a9c1b452d186824142967c3310d3d1e363c6869ea59b13542474f11871e3c42965cf530d3d4b2632888c8a58f172c34f52c58026002c00e801b1f9942660ff832a8d171e4c3b1868b21320f22961c75106cd4b0633d83550d914afe03180b9075a41c479352bd8cf60d5487c528f89a619ac1a0928e9e4b134c0318591028a3c9434144678566119c2d38634a57704447a652b9864a4ade33d83550d8d4ad61108d9ca56745d476e846d0da94ac63478a88a55f1b2c7d552ad8ac616a2394c78f00921ca2955c6510d414aa63618fdd0d911d1633784d30e9a1d443a287931f120bf481e82ed02813f9e3418fe70c154a9e541834115554a9629c92a38a9619728a0c4d30fa61f3c3888793028a450434145738ae6436282bc53120ad4a8672482ef1b1d4a7e29b85490cb919fe29f85490cfe40ea94ec5390a8216a294dc5370a7e16a294cc5810b514a5e29c85410b554a5629c85410332065c2d482069f8313147e05011825e404408981c122af0c54187867705c140460978feb202124c60429156914f24c403288a6a52714cc29d85aaa52300fc78043b7876e008a947c6850f6e3b647b1908120190f961f285b0a51b00fc91f528b869e1b4a944c5330a6a1a62943c10905c13f662698fd90287134c0918142a50b0ecc78552839dca13fa940cd431d1949fe2e0821ca4fb065c0cd825ea4f70b8c6c752798632083a93bcaab0686298a93ac593142d49ce1c4837f06961b4a938c1c9062d49be32f8d249fa713147e9526d86a249a2935c1e5052142be2678591215d49a615a837ea4cf00fc08f52658da20b241c45263855e487a189c4a909560c4a930c63f0d31497e29985430cb9104e05c8412a4bb18fc34c853321b1496e026808aa4b31b3c92bc34b208d49563298d24a4a716444ff4e639c16396c3018e62a4a31a3c557524f9aa2342c3018d469cd3383c73486031cc1493625284fea49715ac2b68492a49313142678adaa48f1314356524587660fba921c1af1c7549061a186aca47f15bc0db523d86761ab291dc42f020148e606480fca46f15cc78046ad8cd61ab291ac3771a4d48ce3888ffa9d3315ac32d47178e2e3a62918cded1bb208d46b8522f876e10b282ec4590bde4172916c335147948ae3298fd9028945968b2848ea4531f0c342522781420a5a912c0d1004548863379220a137426c1075223866e05da229c33723c90fc622983f0a443132c34245e78bce3e0284dd09b0119487e1a3837ea20f0d2c3669106a29b1b348a6521d8ca6486e265851d0f121e4c7c4908897931b9c5e452198f121e4c80b52178ae6)) (q (ReplayFast.packedGroup 6 0x29168a5913a90f71f6c3c986808dcf00f4373887a817f020c05f46e7821e1c3c32984cb00fa291475c86ad1d6e1ee480b8a5b149a1b9c4fe92d51a1e2a149738a88949b10bc53e843d08622a1485c8a7e948b1c3c03e8a8090f700f438786530a06132c03e816f02ee13ec1969303150228643e087d3202e21ec5e48a5a94333ddc3bd851b08fe10bc87b487b8ca6140c265869f150a29f42e5843d0a321644205878907263e12387cb731eea462486483a3254518e62e08ea48bcf119486184070b960e4c3c644c9a0a23d1435640bf85a2040201ec03d017e256a0a1c5051e9902fe01e870f017e0aec32f84c9099625644ae8143021e3ae4356842f087a3adc08089550f72021c98e41438ffe1ff432984cb244605bc0bb8143065a3efc59f85e68993119408080fd009a473c3fe8959062205cc0b7810f09920cdc49c44c98d5a1ddc3e78653066a44ac34789610d9a1a7c715823f18850c4627d90331d7902fe38782bb017d050e329895d12724c7419a85cd062102fe387803d0286045408e80bf0ca6140c3fe87ff12ba18e44aa85190f121e4c264463988be0e6c59f807320d2008a05fc115023a194c232810101fa01348e784650a061ff40118f9f20d20fe405f832d0736430c4ab89550b964b1c8c74143857605dc19692231f22194c0a185e792ba140c49c89550b9a4b1c28c414382de488c8f184650ffa050a17bc4fb02e5060e89b80f682874ca4080804d01f900f638784d3264a194c2f3865f007a043c0a182d3058e0b345538a3d066a173434f87d30f9e1dec3c986ad218e288a0a1c5e70e1e4c9432f803d021e194c0918143154e0bdc51e833702e6059c08f803f0072097c59f80f70502060c8c091908287043c232810100ba00e40a18fd9023e1c34376866b020e3adc7a987c302e61ab4341832d15e2163c34f86cd0b9618e201ec653244605bc0bb91e3065a00f4553887b06ee0dec735487b8ca6478c01e84fb10f6117c59f807300fe10242038ebd073a221e2a385da90f7194c2698a450b9a0bdc34f81110f9e42bc56d47438b221a0a01ec2d309f61194861810101fa101c2e5804d007a1a7c75e87d3110e1dec0d445e7a64a1c3c52685e726561d0c163887b0916117c1cd925f20be103243dc653245a4bb23a1c70f264a293499585e7021e194c3a1833702e613ec9908a1900ba050c37687c30d062dc42c88d4310f63efa50cc70f264a29349958743066e05cc27d93210bce0474329812301ee060c7538a191bf2030442c8ebc9433350c2d883271c62391c72f82e3246e362a0c1c101085e03dc05b833702e613f427d815f24e60c646a186830f6e3b640c1833b070a1b4c33d86c90bba3f9c2e591e50dc6102a3a1c10f147a0bde32984d3066a173434f87d30f9e1c443a1879302860bdc341903d218e01740cf858f0b222cfc536927914314cae2f38aa6a183172c6dc8233047e37422f3c115023a043c3298465239e0b4c08080fd00ba01347ec86670cde19ac42a8a631556008c1a586cd20d21b1c36183a30bcd293638793250ca6488c7c88177065a4cac9768aa6948b29142c886830f721efc7a98ec70d3e172c204840b085e113c1c990c114994bb651e92ed151d4cae0b7922323c61194169810101fa2154078804d265313ec75e83a5080d4c96387850307c61e247c487851db2134c0919211028a043c02e9324a64f0cd4751532582de05dc0af817b016e03dc1bb837b1a4d1c3e03e895300fa1c3c54152bb8a0a4aea991d2a90dad4c0e2329302a643117c98fc39b080d1c3e28183e30f121e4c269812300fa4844087870f1ea22a028a0c2b106711c3e28186531f221a0c53e85910e1e450298ec92b0ca6431a98dc33b065a0dfa98cc62f0db94c5e5319129153d48462819210a283210c42289fd22822a1298acbc525514c4e07e8101017a013401152b39d8a4acc231903702de1b5427d90c3080e175431483a9007a0402988c46502014c3e3289016a61b1f3c34f530b8bba3ce285ad0b5080d4c1e325858f0d053cce19e81271e6548060e09200a60b14dc01152a98cf60d54954514188ca4502977c68d23154b2e23280fca273043c89c52c7a5961e1a962c4610a49493e199829d06c94506168816f1f7e0402860c3ad07913f4e27586a09d47173434f4ae99ee24b024c2c4cb24a51ab62828fd2882b165c341407d8ca61ab420a835d00fa1b5c6938d530cbe04645b98c8f074619743208d1505d23354371831d25890a8615083688d5b10541ae807d0dae194c8a78331082a4bbc356896109a6048c329841500fa0cc497788f31556494c79f87850f121e442778ed91f121d540bd8f2701be0da2356c653082a0d7403e86d71aa6497c82b8d2706560cc497786ad0246261423282d10202080c0fb81eb0c724504963498595d226141cd8087167e07fc1f549859d460adc07e80c90bf22612574c44f08be17e47518985856e493c55746ad930a132c92982b70f0e1e246858f530f261a7c34185cb0b1e1814860898880fb01f420a835d260e197c356897d89ba469c487d3050a491ab63eb835d260e3f3c35686531aa61b542308d3d12fa048c7a8890f15be10d49848ae892fb1f5c4568977086a25f4984c5ef1e714c1e76e9175260b118436a52c58662482c977920c80fb0d7420a92b30cbe118c8cb90371f1e) (ReplayFast.packedGroup 6 0x38d671a927b1c9112c60aa815b022e12c425a812d227511d628a816508e94c0e08b817682bb0d0434786af02ba4032979c6cf22e94bb618d8fd4a5cf00ec0da52df9ae6362c0eb8d569927324c1768d8e831305940c44d49a5be352411a82371851352696f8c110482352296fc243048a08e46074befa5be2fbc5f582471a912fbe11e8beea5bf35e45fa823b1b31439e67d81dd1a3d16362c690e68cc711cc23b8662a56719ec36446b3884e12e40c24419830205fc24e849f09da13bc20c8fb10d654ab62b290570b5d4a8e395875b0729150e006800b04a208742a182e0a52f009c2a983c5072949e6129923ea4e7015402c84bd02a20c928dfcd2719f60dec68b511781ae439455b8441159932b66568cb305e2324a7b0c33f1e623d827f7c2a71fde445a8a5c3312295400606890008dcb1964372451f8a06147a8c0d1810649293652691bea20b0d3c88250e3899e438a850c4d3214141862619060a113134c84443bd824a0ef276fc0331dbd44fe8af8f9ea163131489f45c9886a42c225bc4b70d8d0fde1fb85c8a4930f8c3c38eb70351490e32c8aa2a44b3ed4912522f8bae102a884c43f1f750ede1c783b692ff10e457646b19e6a0d8c27791090e9d05f676c8f630d5e1ac4277817c8a0f0d043a687530a0e3d8c7bb897f093148b61318f0304bd2fbe11f8beea453196499352258f0a147a50bc0210022047a464c8c900c6285a90dc5690e25479624491e4a4231a3c35150c38bee430a906d069240d47be2669114a0030fd49174dc7a002371c55c5001887a4002882c6cd220947ae2669210a3cb417c20547df81721f7a824c7691db202e40c0817f093a41227b5c12303012ba62669252952f19ec1aa8a9715d114867b585209e8b16447a251d389963fea8b5c4ab062d3ede0918fb6a1ff13648b2447588ea43fa8a5c34106c544ee75e84fea25710e455950e5a1ca23d42218ab8a203102c20683f508dd43de6b88daf04662fe2872c43f087a23ea86dc5031e59433634692a8a18f2de404750c38192113c85cc3f50851407e091916a9f6f19ac26585030ca63edc80f50b787ea44027f0c5111fc13f1e26592109ebb10fc0318f5c9e973e44245810f1f8d38c626585911c6210f43c491391e95033606692248f330e543ad8798a15f132c92987890f2648527cbc0631f2d428e2e6829f0c2141962ec82670aea102a81ec6510d013e0e1fa844921993d267c182908bd70fd422685ea9a87350c1304dc7887a3d225d5cbab1b4a07446e35033856e060a80dc59123d540268728482a00310dc559481d8996140432a881c9fcf146c79b92d49fa712a48514f858b26400238bd0090e2d3dbe28081110caa486a7a4c4311581082e94e820a9d473b147514f4580ba0f3277ec42f01f93a8e231817309f642d2353c0410d4d397e1228d049c6310f42904d6f8aea0ea26a1c2850c6906e61548efd0371343e3a5872e997b1b8c1334bc9a1b61d4a570c03f035d2b6e22790b695af2dbc66a81d119c92a5e0ce8199062d29361a0920c8e0b04e493842fd89960cf488a870505ce0bf2522c03f246d209e18186c2903b164c80d41418106040201ec03d028201f44a9403da32e00f23e3c65325a91dce02b81ca8e1f15b42b58f788dcf1b5c6934609a55a158c42345e7856203da0a0c03d028201f497f8f8f09aa1f5c2318ac7156a164432f86530c124bcc6a2820303fe04020a0c03d2602447c2368edd024601f42f3866b09a6050437686532451179e56592b3021e412a1f4c44f1e9105062328141028a043c02e816f020213ec3148408859b11ac1f740f58b22165c508403d807a03d41f4870f0cbe1f1c16690c51fa2043c0979316859b00f407a83e90e1e197c3e3865324922a7c28285e70dce043c35687731d6e1da43dc901725be298c5478aa701060b342c880f7020249cc34080b7085e113c196849b153241947a646e797261c3c32f9223215605dc52688270dce0dec29c81970336151c56d45e78a0a49245c9865305a611940808af10bce020c29c8541032e20742d791a48f8f194c18d831f152e119498b845f021e1b9c1bc81768dcf16c48f78e8d15c2165c51443e980fa2a0c07ac03d0dce1c3c32f865301ea137c042845f167e2a5c16982c7059a43147e88113097204b41f483ef073a4a5c2d587c7108f14ec2ed40f58ca61b9c01e870f0cbe291456b8b93108e3ae4087922302aa2934578882301ea14e40cb819b0a8e119456dc5db1add211e5c98503099610bc5788117216e211c2f3884b909610f42188a9a90972a2c21b8a908bcf0b4c2f38100908f211c218884a8bcf044c7e48fa107f20cb42f34ad78ca6140c265831b152e10bc232851b1d7244ec3c3810f0cde3d4c9118177145a0cb47518a64952f0c7c18d8adb022e05347538101058e0ddc1be9242948b194c373803d0e1e140c2658a4515ae146c3c287870f121da47a98793202e2a3453084151402020c166810101ee113c23280b7152e49cc8ca832d1fa52b5e5c9842f15e2045c5e490b715ae10f42188ae695af2b7421b8ad697932e4c2178af121722a342188a9695e305bc0aa8a4d09f601ec29c91d2948b194c387865f0a060c6c5468a45085e10f456d814d02020b4c5504adb863e0c6c0b7817709f6059c1bc840705b632f472186e305d236c2526cf6f02dd)))) (q (q (ReplayFast.packedGroup 6 0x13d427c8bc507ae01b4205810f07560e4c1e4848511d50f2653e87b70f7e1da476387af1fe20f24308898f0726172c1f984128b173b247f842f18ca60bc452d457589ba1314267886d156a15065b981191fda0e94863815685e329f42ba88e514fe05941d684e91355052e00b819d0a7215040cb854b10d621d4439929d0cba0ee426785910ca62cf47ba8e411b560f5c43782e910661414337900880031f5c8cb814b00021ed421791a70d9e1b2c2258e3905e115d680b87b91d6e05bc08781190d5a2a02178c2f1150913a6284866f024e405c3db87690efe13a420942f185e226aa1fdc6010d3d0bc654382f111ca47e415289fc85e3143432988e514fa29fc52d84cf0b2202e41d6866f024e405c81a87b709d243a20a5ce390002465c0a591a70d9e0a9c17882a711e1052e71c91a70d96027e556807d1369020640a807d1129016635b82908003016435d800080b313748d386cb00b200047f680830112020403a87b50a2605bc2ba8fcd240a066494a814b0896027c1fd86bd051d15d632f85491da6115c6508e031c1a07dc1748d7a88af194c6cc435f9a1233e41758cc2800301648d386cf0d9613743da851308b637e40008165207e04ac0c2816f0d3a1af435c815b022e044c81d8b0d24e63bba000c7b508b6469c365800106be41647ba435f86be197c684435f8ca6490a000d1a70d9601643da845b1bf2112c8cb81cd0d9e137409d8457022e044c08c800101de312c32f8d09228e340c5868bd306be2d6a256c6530cb227821afc027095a35bc67f83c51a9233640f2805705160a1c0e28fd306be03543648339003e06b47c044ad8a2608241078cc300ae0524175858d23ee33e2000c65f121a304c7108b95004e000470d8403075238942ba8d7b048a1c9499c4457a34e01643da844b232e1b3c26e90cb02de027c62580ef11e20bc6459807d11c903be5e980d916b501668d386cf00b20c8c67d4059a34e1b3c26e80ef1fee045c17881af0226065c02c931d1e22025c10f8f030dc606d46818bd316b633fc6828027252e107e77580b280b3469c36784dd01de3fdc08b82f1025e044c02c916f241e3c0429a81731da60d549384059a34e1b3c26e80ef1fee045c1788f010a6204bc08c865f0f6a05b434e841f161a0f5c02c8d0888470f148d1441f81de1ed426e845701ee437c20f42f189ba0bc420fcb0d07ad0bc626e91a70d9e03bc7fb81190cbe1f5c178816d0d3a342409787b5232e0166256867b0a2624345e98b5b01b2312c02c8423083e03542c680a106aa0a42178d1a709ba03bc3678ff70232197c6848cfd05e2330a077c7d701dd0f5e2898c8481df1ed407780f107ae312a0bfc12d0f9903be641810f02ee0cb40b7816502be2f143da91a70d960f9402e842f0d9e340c37583d71896013404f808f08424b0401d8cc301de1b241918fea81df312c19d82870e3605fc66c871903a61c1c07788c287af320c087816f02ce0f5c7f6865f1a1233ec99782ed19f10f5e8d38c83021e2f143da858b02de13dc26e85130d9233ec0a585f70be60f5a2c5c0b70b153fb63da84dd02323dd48b290570c7a112c7f64c8399061aee0a68cfa8b171af433d86bb0b15027e04f816501a94a869508cc2a67b08cc6b148478a62211a950cce704562f4a330c66120bd0f5e1eb84bc8b171b2414b858b23852436486865511d5451e329865915910f5e1eb805307713fb626e8b731b9245947678feca18f04b47e64d998cb2223a6bac6530cb22bca036c12f00da3f5408c90c902360c7486381569acf19ac5c24cad995a45248a38dd2995b35d46cc82271acd1e9e65687a725414cee1788d7ea36b0b9c71a4e2d9b0e0bac7164f1783ea3bca015c02b236a3c5c74a506d84ae41b299cc55d048a467a994c44b0a51447e368911ea1e70abc1c44f6589963d92283c5030682141c1b15081867a482a71cc359207d1ed626e85248a0f1d3428387b51ec6366e24a90809b0704dc74d4cb7869a40fa03bc12d00ee3aea290c4cd0a420d8a481d0f30d910d861a0817d06c123262ea854e86bf0d7c68b42f39a2e321c1798d24914f229c464806700c2240a453c8a712e132a62b383a8813b16dc04e45ff87860e52222c5ff081e1112653c2e905da334a64bd32919a914ee29d85ac992b2adc21a8abe9923004c005808e85c7324471c8ca705e20b8c6544c91992232546cd82ed1b01325617282f31b0532466488c9505ce325a653ce39194e0bac65b4e3985ea0bbc1748e38a5ef03745e9518d9a16316c06d8be6a307460c8c6824704622fa2002c72f0e7206f40028214a30f13447d74073820203f40b9817700fe01cc8c343a188be0e847c8839b20d2045497b9206a66f0cdc8984471869a11c2751c4631d4605cc0bb84fb0082101a751d2fb1d454cd66438ea71a193d060888f4103514cce1a9903ea6630dac192532f85fe0b6a996ccb505d238da995c1d103b636ea994cc8f05d23452992cba7078a39c21d8c3b107d94c8616d8ea70216055a8f4c6530cde47a298ec6e31e0215a41f650e78ca647a237ad0e7198d00062aa83c500021bd41ca5317803e0074009913ea60b132c2c885191e6e1a02907c197260a3c0208dc4d90236483a93dc64105b935262aa92a30f1d147e21c851e97df35245f7449d892e12741e65227a44e087289dc5c50439) (q (ReplayFast.packedGroup 6 0x2ec23cdc2bb0f350e061a783809f8338d499d8e2c9f6705b427f4f939dee47027a6c5450a921a6423a4405871a0e442024f49898e0cc495d4f198682482a586c4dd02562c326c7c68f0f7532ce6528cb305d2363a0fdc1fb25cd3bbe8f091829db713d427884bc80ff01fc0804ec997da30041168c1c9d63095c3984e8b9d76137c80c4e7783ee48da720c5b722f1352e6a58bde9c37130c2c8903c9beb036c5a24c0d981a2fb41108c009baf0cdc932486b824a21aa6d5cff3230d21ae03184d110d605126ccc3ef07d60e7c7884b7996f23b3c0454d49875a10cc2ef916920f133fe031859108823e9c3df87c11d8e1c4424e4cf9821e407a1dfc1250cde425c1df906699d30d6488e4cdb8caa19bc8584cd18636434238bc1230e2d33060638eac8e330cfc7da8fe88833177c38c80b9083132fe262865125b930e6329915297c71f5c51b4bc189a23e4a49dc0b9086a0eb40919071230d1e8e89191328b1b1e8c2c644838a0a120a3cdc347070d1d7e6868fb31a2d1d6633a82dc8c9b36fc0ee8db68907130c241461388be10222ccc4f702e514be01c811e872f0d3409a42df8a7a16ba0e4c307061207220a3c93b028d07ce2b186130bb500d665f81f3006a2f4468d41f3806a0b7c11982271b56087c5e68bdb1d623b9a01ac2df0466089c6d5821f072e00d40f9852f17a63c5c5ef452f9bea330a0f9cdd7006a347c16f82330b96087c78b8c38806b0b7c11982271b56087c01a83c503e62f3429781af00762d12297c1f103ee2d6a13ac4d91ef107ce6eb8035078a0e5c16f822719f641b45ae403585be08cc1138bd305be0e5c0f98cbf0ab60e2c11985b70326172c10f8d99035e41b45f2803f168a2f0401a87590ebe1cb43cd878f179e09d45f185fd0af21664326852e997f0b7c1198dab179907ce16f82331b5632fc0168bcd19a2089c0f98cc099a3089c6748b5a997f0b7c1138dab197e15ec70d8cbf0af6336c6d58cbf0af615e46684cbf85be089c6d58cf91c3633e466d8dab19fe33e46248273197d33fe0e68cff0ab60b7c1138dab1db61e640e6855b0b3617f46a48e1b998633640f28cfa9a93336c668ccbf04ea334266dc1f103c6336a67fc55b254533e664082df044e36ac6608ce903e607f46eb4ce9998607dc67d4cc196aa2d6c0f88b5c99030f140168d48872f172c67c4035806a0e5a5e8c21f1d7d0b7e6d58cc11c8233fc7208dab1982087c16f8f1719e10b7e6d58cc1043e2b8470d8b591b56330410f8ee719de32045e892970eb21cb40d7800d0e6206c467a853519d60bb467482df05f20c0466b81bf809215ec0ec81be9c83172c641cc831871386e6d58cc11c3607dc6754e1b843e380e01d81ae9bf3074c2bd804b235536ae116823919ce172c8f0821f1b5637d61bb83389baf331c6d5c22d19d5366610f87311b32320c0f88d21046633aa6cccc3903e22f5a67cccf917b22f441188be09af707f40a6832a836700ec0d94d6fa50e3b4c0b74d5b9ab633041208cec9ab708bc1158cc89a9733c41178d2c99ff07c46754cf999f233cc1178d2e99f3091c1198cec994332845e882211799328611b8225198132161118bd09907320c11f823319cd320e67982251a0930e65e98be1044e2f420e4c1c90b19127624e91868e8b04943a24873898e4aea3f0c6d50a4d1c76255887282fb0d040be47198e3a1f8438c876d01724272393c727031d2eae030849f092a05125cad07502dd010e021916c8aeb031481844eb868215d220bc3ad086a105a271c4cb0862138c8ca87690eda1e143ee851b09ca41aa271c4cb0cd613ac2719110967b04ac4394b0d8a2a3e7433f48959fe604f225bd135096d21d6225840690e7031475647d582461f52437c50509863d32435cf89258520ce8ba865f1cd520568d380010da91dfe19d81348e131c243a947259f060a34757471b81ea3dd2383cdd702b51bae17b840a87b312f41ec815a8d7706740cc830e84271cb47788edb0a5a084a2d6c1ff0b5910b62168d5b03b22eaa216c19f03be2eaa0c6c35901a61b2427c84fd085a12e40c645758d1e0ccc798906a8a83070490085ed1e911216803851c87e719547e042f19dca17048bd42158ca642220d1c48b08dd01ae21d806a80db0cf4533400180da0bc400091a70d9e03d41988d310f420ce412682571a96087c1f98cf519a62f942db81a304290fce10f8d310f42093412b8d4b19ea334c5f283c98b6e4ce404d8f1885e308043258f75248508061e483f302ca03d47ba84ad040103d626e865f253e046407a854b22c9080626e806d0792469c3da86cb0d9e000422d83f302ca0cc427e820102da0ce41788d45055a1baa100c177022e12142d8929b040112164da8e770b2226b21f9d1a70f6a1b2c3678001232e05bc1e4845b07e5080694e81ff0402056c25883f91bad0fce08c865f1c720fcc16a85b10dd6087c0b982570f4209342568c391b563a2c6fa8031082716dc10ac09b01663bdc10a43f3855a0ce40b943c980fa01b21d5c47705c101b68cb87d700d90bc62d881ff04020552036d1a70d9e01b4543414b8b2a351207ac4dd0a8101b626e91a70d961b3c3da844b029600042ba8a85029610bc178829923f203d40368a7e81eb03d4971406d8cf647e471c91d90ca610bc28986830f721efc75b87af0c22183c2e585dd2582) (ReplayFast.packedGroup 6 0x3faa6edc1af15c23fa25f5c03519e52c465f58b11199e08dc5f04beb9986397c5e94be997d22faa6dcc2251939326e64d8de305da376a60ed23f17e9150e8048543036d2fd66dc8bf49823088411b8c0a97ff40846be4beb98222fac122933c97d72fac1168bfe95fb477c6b282271b1916be8e285af15f92cc69968d90964f08e460e45af964e08e459845818b0216ba818cd73193a0ba46ff50219bb208ac60a50199c4e091460a501797f235f41128d7090d321a46b95015847e363265ace6b196a0bd46c850098a6614d4820821c9de7383c6f28225184107a60f48ef29ba347746e84a79853245f411c8237187d291610b82608ebf15e453c42f380c62642177c4430c210b9e8ba91a7023d0b9617282e720123b8c17742e785e60b9668b8d0d0ebe0b941738c87148a3492177cd17198e0bbc64350099a2e433c69242f3a0120bcc770800d246d402601f92870a6a3c027f4c07b02a93f0636a85289bab0b4c9884b7f89ca2dfa095c12b02ad30465f48d791baa08ac6084fbb8a0a1a3c3358651202a2e12798cf3120a101b603689b69f6318143cf4fada66a331c1758d249f2f3a949414f799d9208cc1228d649edf38346b982eb1bfd3d761bc8d0a879713443b18f8907953d362ad803307291e5e2fe87968adf241c56c80b913a506ce2b782590366100c12c8ef51dce07d41f74b1b845608bc58d472983b2009c39445ab8ad207d42d545f1840217c42fc4f2b8ade09743894f278d2a1a5c7b891548f4f1e9c94384449e2706640cd82909ddb05343ce4ecb8e1e18cc2b3c5670aca3de21d1c3a308153a5e006808e94f316d42f0476183820c5a3a5c6530cb229e239cc03f03690eae23c83aa8e6f1964692452d8a5a45e20ddc57d037516e62dc91b30c0615e439c874b0bc11bf637e87368dff1d8437f80b49cef07e40da452f88e611e40a6852e9c6b11dc2398eca9c2719648764e0b894649321d0c0e10741178e2be91af1a1e178a614c2231851374e7058dd317fe08c46074dd3848e08cc6e94e0b982237541178e129b7343046dc82251bc12fd68608e0a97d32fa411b823f044a35b25f4cbe917ea08846044be9844e08e45f44e2d8ad6198a3b8c47309fd1d766e78e8d03b22eda222c4451c5a38d2222d1b51f8100ae2be802a87430e841e1875d0ee21112650c6771e2530366068ca11ae608946b24ca1846e08ac6e84c5b99424a82355d0871e4d17fe2688f5c806f00dc62d413f89a204fa1d0c55b0bfd007e5d883a0803b007c00e45618ac21aaa04ec227013936fe1298e9683e716ec0f94db785fe0b726c5c63d20851c161aa87049aaf00ec73b463984aa18e26a8c4cf1f2d28662608a189a9f134c7d6401d803a3bb2683c4fb1bcd32661a092e48d5700dc1cc44178d563ec420b4c5b8ac245640c74b8f89ba1b72086c10d1dc12e060d08b751b1607646ab4b11847208fc5e64b0d85d20bb46d849038a4e11ba434cd8d047e2fb2326c64d170236dc0f08dbe8c9b19340ea81d7173119365c781d91c11074e32681d325bd19363268d5683a7073c0e98e0890a345fc64c484d836206bc299800b043921062ae91a09073341c41c86010c06350241ccd050bfa340a418c25122851fa66a88c5b081e34fa343c535204106362fb818c8cff0d642fb80d3096e063435a890288eb00f403e87e8877f043c8e9413f886a04fa100c865077e080423a88690cd619fc3688859099643ec929467f88ea151443483bf10ca213429f885d0da617e42ef8fcd0a9214dc428865b0ca2353a23ac84d10ca0efc10086cf0d9a11d43ff88590cfe213443283bf04021b3c36684750ffe216442e8dc909ae38c4424447590b2217421b84cb0a06146c3c48793201248544184201908a080403e8864877f0efc1008865007a11d21dfc475239e21941df8687021e2174432884d071a152429b8eab10b210dc32e8eb91fee21421dfc3bf10b91a1e23a922323c511d61008179109a007c00c80d50fce02e462d43bf90924a6c343420190ca08043ff84d3077e2164407816508ea1a3441c869d1f9a20c4428866f224e14143288b85021e446c3dc48399e9a203a3b5c8410a1620e2271c65122c5080640783bf10ca21641008b0c89231dac3ed8d48877f203c43284cb109a0e341c784e30ffe0efc588805d0a0614743c48f2b0c963dbc42884d707da12442c791389edf1ffc7b788649e57219426585030a3a1e243c98515071e405c75088310cce04dc785867e9623140c265838d090a043c795867f9ede21421dfc7ff109210c47dd87891f121e4c3c284cb0a120e341df8831026e3dec74d8ead10d20cec7f443bfa0ce425c1df83c51621138e4078865099621341c6812b02ca2dcc81f8ead10a20cec05b85010cfe21248c784e30f1221a43c9869d261e20c233fc80f09be3e7433f500f8f121e4c6b34419887610627fec5df0ce61aaa444c5951ff921fe68682e9198d207e32888889037206c2c88597103d206e43f8593103540262a4802106360d2c1708f2ea00f07e4948467f8a2a04ac81f83590cfd3fde26b8f789fe719446594d5d871a0e446ae4daf9b5e30fc1158dfa9fe304dc0c5454186aa19ec15c85409fdb08945f34fe9816e138a7e9c48d22862e0a7e6c4d51b9132ce3508f53201d32961c68391245d324e6598ca505d6324a5d8c38d0722))) (q (q (ReplayFast.packedGroup 6 0x18a436584510b9e28d44be88f5085b3a146d2842d045a09a46f8497d98be31ec0e8822d18ca09a463348f581c2103c82144518da21b2c3178631170a11442e7c97d2072173a228c1df1892077c66580e1081e0f1c47b845111e92e1615f82b30c6218bc30f86cb0da20cb45c28eb115c23b9c96683eb18ae2e8c5de80e718ed315e46188fd11fe23ac47a866b0d1e130c2828d0e970b0acc30f8c570da21b2c30f86290c5e18c451a8ba3118623f447f8b7b20f619ac13487db0f262e147448da9186b08b46f94b858b2e2e1447a92f111d52e8e07080d91869209e33d882687830f045d1475b8eb61cfa184c30706113bfe2548eca981f303c5a44e738b1206642fb8f4c9cdb17dc100819b1dfd37a608582da974739cc5d183c51cd9303e5c5822b16ed2c6e009910a9617488c0b98039208114ae2958b91181e039c7084b0396162c6c5814d979b2e309c1158de8a0a7356c5ec5043a0b623da627cc4f16bd15f62da857c99230f0c01b4c4f97b2036462747cd809e1f32480c04912012e961ee8c9097432d7c5ec80e71a550f061e08e6f078e2e821e0c3c107862e9277fc28308a90246009800b01211bfe1e286fe8a5714ac8214c25889216a2332d0531d5914ae07580e5184902d63b8865e81631994253852a800702c400180b481ab028402ac0d500aa3bfa257c4af09ea1b02480c02700d1229646388a500ce2402821cb4901d22d927d7c1231f5d41060b3811e80ab015406a45cf9c0e24b2059c09b1dee02ca002c5b70b9e001281ec14d1b293d3614485f086130c2425e441f8af6166c3c18004872b00cc20f83948dff00cc11f86ff1e9940ee10f923ea05b05340bb44238aa6108a263c4c720593f960148f2d1fca452a16ac21f05a939e69928e7885e70bcc48f8065122d0bce03082f2a04b23f455d893b15853b4676884fea043381c4a94ef79dee46ca78fc5351e3d17162e286989fe719ac3478ff299eb33d4684822517c94056543803d1355402e34784c3148228fc33585911fe5400e4b3865112d53fd601a8d2e999308dc6644d879836361c1158dde8e0334bc3808cc89fd73b3c1044fe38e1e16f27e9c68f10e53f2611f8bd69f8b07546b04fa3846e40527aece03035e00fc0aa47a389b23afc3d182749e4b46c41c14ea189b23e8c247448184b61202703ce071186019c47a4e0780c60184505449f99fe127c792460f8e8e420a2c5c5611a35105e3478ab0882b162c20a43cd8b22133c220866b082e12441d6860f0ec6037c1e64de18cd616446f04d0f8ca2165c6594749869a11c40699166884317e4210828e8bc30dcc1ba8e06859b0214166457d8afa06f468785e08d2308945ec43458d261a441a2866d0d061a7c3a485530f2937e6316820e8f53002c3d44d4988821a2a1eac3d50b51183e2c8860e8f530fe485a460f8bbe183c3d487691ec635224f3c36313ce3a826fac3771eb90f2611683c8874300b41d04d5186fa4c62370c34b0dc10076009801c87b3137c1ec4cbf8882354250cc50114311e5e2828cbe8aaf155c6fc442d80ba10b21f9c11107e515e62bc879681df446407780df1be93e8e32090fe9ef310d45b245e3881e178a5a8c0db16a13dc62b392989e4f3afc7e94f0786b21156793845487a70e6c206408f87a6023a76fc46525f13b260918f3483073f240c14b7988e62de275ac4411f4539f67b4884a892b3d6c1b1849f092a3fd22dec5bd0bb539ae14e89409cbf080489b49a78bde199219fc33f0682269a71bc341136d1c061228bd882b704b4037815a81771c0405d46658896199269ac0d32171148e3658522879f16541e744bb8bb246b2240c44b2049063669a8d0a82d710dc240413186b20634098820102d506361ac818d01a612ec0c546c78dba1b1a70aceb524a5212e2fb82011ee10fa64258aa710962a3c42584331531031e06383e88e4f10cc393470988c24be2076c06106d21c240764e098ea2127c8054deb888212443b18dea8d13164c8dd849f0d1137ae26980631fc52f2621989d4967f126c84748c9825a056a370c31b1e5d105e2ef84168ce30b047e24657810a2cfa327c0e519f507be0f781d289cb1744464417d9de23b7a0b1d1bb093e400a0b0c33f099a0d8c7ac84e51791051615382771a1500a609183410d1e452c32786570e9a1d3c3a88f5b1e6a3b640be8f531f121254338816102c63dac90881451ff616d402380290dc137868718490911317f4704458d860e1632393c4d100ce22222b0c7270ac1151e2a385391e0d0b8e0ce819705c5374e5d38d9d03be39e26c6c2331735327664e8e0d05da37fa242c4cd090935e67bc8de11d9208ac6c64d6d9c5636c40ed8bb6995b32b471b42df8a6a0b7a6b1c31f2155323e6a982f5191d32b66c882eb1cd51bce024857b0de52e7e1e2872883df36445cf81ef1c1e073c6e04b9fa1d62e7a614d23118524ad470a4c299cfa088c6be4425871e0e442128200846332b46148231044608f46b642319af208c46b14c29995a452412191fc981349dc4d94c03814203f22f2c5ef04021792324cdd30c92300c1128c28980719246f5823b1811192611e823f044e300a16cc54b0cee008c16c86489ae706bc01d80f695fb2bf46b94d7f9bfe35fc11c8e329ba300d4690416ba16605aa6b9cdd11ae5378e0d0829b1ae50c568ab83150212) (ReplayFast.packedGroup 6 0xa8c1ae80290daa20540b2869d0672178c3b7847b02de1f5c19282710b161c723b7d2a50e4f05940b7811d02611c7676e87d702ca1a742878b8307fa1dc435c8e9b0242236c47888e711d2194c26985098cde164428483ad166640d22c5c10f043e0a9c67d8b5d04ae01847d68cc70d4e162a151c35d005220541ae82a3091b118c8a08100879727847c8848d13a20e4c031844107951c565498f9115450a8e151867f923618c603e895e85470d74138832d06720a8c47884a180fa22ca151c7d7054e0da43a787511d6e3e240d484a105463b7432f84ad221a272a151c2a706d21d443b187930e9e3d4c3a68769043e1f5c217844b0c62194c65f82a3257e353c341869f1392126c2bcc579082118c64ed89d10e4e018c4cb82ad16b5128603e8123230e2a4a138c02904e218c41ae80290daa257419681650d3a2994250867f04022ab442d8aa10ca619bc3bf89e68c6300a404f461f86ba06022f3c92500fa261a2f1c3f508963a7c79c8fc10d6e382a2e7c34108a116d635486d48adf03142f344519fca139c76442d188764122138c35d1029060610f833881ff1eb430840ed80521b52023c3f90e1100a601486d1008e03b4139896a81db00a436886cb008e2b5423080ed1dba2b22076c68f065a21ca023c029008e1b2c36880ed01fe09cc4b640ff88c203fc22889c681ff118497f8edd159500a63658181156209cc023802901fe00a40c080470ade11841388edd02ca40e43478181008e0cb42da8f5905e60b447d28a3085a30b447d28a6e8b6b1a3c0c0832d1eb23e94470456f9156118476e8271207205944c1865f05e619647358d088053060484a868f005113ae7b58ed90e9a452a014c95f00523d244f04029865a1a3c1a08f491d92452c446888b09ce1d3c0148d5e893302e454e41818302011c368846108a3059481c8edd04e20bcc19c442d88da0d9638e852486c32d747d2832481ff11b407f42f38bae10340b780411dea32a46a142d1853a3e6a13bcfbb1361060613980ed008e1b2c03e82770302230213bd03901da1b2c03e89d31252018c7a0909513c509ce23087b481db011c076818188da0402076c32d008e118476e865f0ca634245b68d3d01d63eec47540bb9e32225a023c6cb0da218c407680470f6a3b745648ad50d1e0cb4439896a808f011c31881810175051e33590510fb61e4c6a740bb8c6203b436586d1065a02ec1688ec50a4a3b7401e84bf131e271c4df8147174502ee07680470c521b4413682b9056628d413990391c0e02ea139c2b90c621ed407686cb0da20cb44b6892d0cd61a3c76e9039028e259c8018fcf0a0a32ca076c0470c6218a436586d104e603b40c0c277088d03b63da80b7053209b415c82bf056603b42168a5881db1a3c196818106d21d343a88ed91f120bcc1a08997117e267c195806101da36345c442f39ed63d6c4cb8bab117d0606493834106ca1d3476c8f6309320602139c6d10d960a643178631008e09cc15c82b304ee111c31482bf06c21ed4228807d133224a44d08061081a3b9c17944518f6a1a3c1968f3106820cac1b4874f0ea23d4c1d084eb08a22462275c79308fb19ac6a74451922e248c7938b80888f47c474d4361865a0d82216c40d1dce0cac6bc43619dba0d82023c2b9008d0e8628292aa84e3413429240478c6218bc314861f0d96011c13887b50bf640e48ff852509563ab421683a105662d944f68b6b16d22d3c2da80350bc609a45ab442d85662d945b58b69169e103c5278aef13b600d41a0826b16c10e865b28b6b16ce2d3c207859715b225bc38a89c886c323ac03e8fbb118109c636886cb0c6209c450a868f0f6a24b41968edd10e62832138c6310da21b2c30f862f008e0afc19690391dba315c5b2827116cd0bce1958b75173609145a34271a16e051c55d84351585051e2cb88f4817700d45b440679f76272a023c6310c5e18a430f82990d961b442fd82b308a202ec7588ee707d60afc02389ed088e09c2023cee707d62b843da80470656051a023c32d0f6a019c96688a70a2e149425384ab08563ab402382f318f2311c23e8c7480cf019c030806512e9019e482806711550bce2cb8fbb0add011e1e3804718a2311423e8c58808f011c070856f06c222da0a3ce551cba31ac72d83a11c9d02ee22882b30c6218bc314861f05321b2c05d82bf028e27b4138d0390a4a0bcc2558ead04e2038462a41478f6a40e429284a70856051c216897d01c222942078b7b1d1236a41348c348177114415986310c3e0a6436580bb057e40e4223c9ed065a111c179c7b50a4a129c255842b1d5a09c41798c530172287c2758a20888f0f1c4628a1d14361ed47b084eb13e63e9417942719196233427588ae8177114415986310c5e187c14c86cb03be0afc05d83c7088e2dec630827101c240e44688905120e13ac8f988b681771b440ef863101763622223c6d105660afc0ef84510c620a6436585fb0a2e0f1c81c804718ba02ee3da832a808f011c070840f11a22414483844709d602ec3b74451856618c431786cb0da20cb42288eb115c23b9c96683eb057e315c5c285cf142628545068a0b099e2e8e2828ff28b9f019455a8abd0b9e2aea5c2cb8523aa282c1e383c51d012e1603288f5956a2af47dd8aba88a30afc22845cf8a0a13147f94451970a0acc36886310c5e)) (q (ReplayFast.packedGroup 6 0x9de13980ed04ee3b142368edd05e509de24686cb04ee4254552448d805212343b2d0390bc50fce08881a90eea0fca246c6cb04ee00a402e848d00fa3d044c5448d93d647b44944277891a09dc2368edd01da3b14179c33905961d942eb90bd05e51ba60b784fb0622003c85a461d842e02a22dac0ed0da9123607685b4885b472c14a42778d5203b436a8273085a09dc014832d12be1a3c71b805d091910b601485e301da1aa4374427784ee137435480ed121d09de0768277007a10b43548029065a1b5423685251dba12fc25690ef0f723d4c8b1869f0bba172c15f8f3a84ef10b433586a901da00a419686d52072024c19c82c50d1e09dc26a8ecf1dba3d6c046908d0c3a0cec028829684ef1a3c3358f5b068209da3a1c04f00a63b0a216c6a901da10b413986d4885b1aa407686d50d5210b407680290bc61ba681c86d48d03307460645e382ca178c00c8b948bc705945ca8b1b0012005c02686648a13134c33583f30caa2dfa246cfff06c638247ad420588763cf2076c0ed0da21b3c1969251091a081497d8d750a123b1497d8fcf15420e843e9877b0d01142657b89871fa62bca102c48d01da1b3c3689251066e0de41bd8029065a178c102850915ea21cc4c442058a1e08122f1c6d11559123607686cf0da22abc38d86d101da0cb424685099f762a82246c6d1155a03b607683370d9e0cb424685090bc63b1497d8fcf0ca6290c2e6869f0fa61f3c3bd87930dd21a0623186808dd31d0c56f46818a0a3b5435645e38a120cdc368837906f600a42878205091a03b419b86cf06f20dec52186530cbe23cc14f8e0c8a13123407683370da21b3c014805d065a1ed4217871b0ca6197c52185e30b9a3b14041869f0a120f9493a8d448bc71ed4217848d01da0cdc367802900ba0cb43298a430b9a1a7c3eb87d10f5e14244758adf0b22428a284c7cf20c22a52246c0ed0d9e2ac2102c4d51e4e1f5c10240ed865a0cdc07692fb0a1212347628fcf0bc619ac1bd846301fa1ba432993270f9e1e4c3408d4f0b2225c2374c0c90241178e335868f17c6384c2c88cb30a0a28ea284c48d0a1203b2223c18901e2111a284cd5d25f60dec014832d08c63e3c07e84bf009a1424551458d807244f2284c68f02863f4c0878805062205ba246d19701db0cdc368837906f60dbc014832d01da12347dd87d70a1e142432f85e312b112361b7837b06f21b44076833700520cb4368850f0fae1234551850989aa3c9c102448d9fa6257a076c337065a03b426e868f0fae3a7c38d81210cbe23ac246829f0ca63422246cbe3079a292a076c337065a03b21fec29f121903b63da842f207e03b438d8aa281db137474f850501da173490888f1136e2a743e480b9213d03b6282847b01d9081676784730126023484d804f1ee10486282868f098a0e847f987c90b223d8c8428a8a81db294c8058be281ab1a3c1e64055942600f44c74029805208142464029840a04840148a85040a048447280550242081407680011ef60c943748edd09aa37240b2850f0ede1f5c5c183fd0ee21ae406a8801026901560768001040a0484014805515a625a447d89c323da2b1c26a8509157224ec74f8ac08acf30dc5d680e51c3d12068a3849f23da2ad206aca7d150e0166329849e80ab048410288e502420814076800109020cac19c82ad0fae0004192867b0a1e03bc2b3847309aa3a7c2c6805501aa05a4051835500b213fa2b3d1470cbe2db45f280e51a111206090820501da000419c848111ca1f5c102802902420ce420b85670f420ab413c85b11c0e2e6c5cc85fd173912064b588a10ca61f5c20b896309022594156841512591cde6538d1305ea3312327c27d0f39077e5ad8d0303be330a2b7cfd3137d159e5ae8bd701b2313220bcb5d0c9e2f5a138c27115110fee2398fe281db08140764271993215ba102c02906f60de43678205066e143c13884731e4e0fec3298d2524be497482f8f9715fa28fa1fdc02906f60de43678205155909c6014837b06f21b3c102865f1aea3492102c337082e081479392fb08e61cdc287832d0ace0fec3bf86531a4a497c92e905f1f2e2bf413888d88eff250c6f1893687f70cdc39b841725f608142b3832d0cd61dfc26986531a9e178c8b187b924be415c79185dd1ea6417c73183fb1111178e269866b0ca6353c70691630bc61ee23bfc3370e6e105c97d8f270ace11cc287925524be497482f8f9715fa24e22b3c32d0efe257a102cf271dba1354239850f040a159c107477f84e223c22b3c5671706197492f925d20b23c7c7cb83bb17ea2f8a20bc65f24aa1cdc196895f082e21cc551473782aa046438ec65f24aa1cdc551450989a614247c887c1021e48ca374d14724dd142624593070a1109c68df827116b9178e7a983fa8b0b11042c880630dd23e9a1edc5cd0f2d0816107820507b6161476b458b88c60402138c29f04e115be8cd89a48a13116c97842a3933601f4520427180c62f8a090c2a302420d742b7833882430a8c0b2827106ba00a436a88150d3a0c943eb816f0242197c284873712b1142632f810f0a1223ac478912911b514261ae83390e6e162a090c2a302ca0d7401486d50d3a20540b785e30fae0c94138850f1dba04743b78b8307fa1dc435c8e9b02421c743bf895f12aa45cc4ab84cf0a111dfe3fc81308e3b) (ReplayFast.packedGroup 6 0x46023e8c64f01ed1f1622f80728f5b257c8f589b689c70cdc2718761823205da271c31f066e1d8400091a722de0dcc1be84e324464c0c6ae927d0f43044c0c144e38cbe138c4788a0714ce2ab492189b70f5a2ac2271c65f0f42236c4f88a690ca629945308593054a138c71085dd0bbe16c47c18a5e8f43194c3d0898d116626d44dc89b10b260a942718e210bba177c2d88f83135d1e8632987a1140223ac5508aa50f5b0a941a18e168ec30c7c19b87ad0ec20b1c911930324fa043c089814d245a03dc08080a1085e1f1443281828f8b3ae48f48a608f5b0cdc5548a63153e1e868948797821e05da3b0c65f063e1d844788a07155a490c1528d5306fa34223b0c31f215e236c4f88a650a06110c3b042e3a54a0b8a3bfc77f06320c7c4a6477f92660c6c4fb4597839a165a0efcf8b24a5076e0ef81db16aa078466647758efe1dd49958fc489c7131427147959c322ea40728c308eff1dd45be81cf170d1dd65cb932b1af91d960308f408ec3132c3298fe683bb3cdc34141db83be07740ed8b668ebb35b42b4875c8e9302f410b91fa8b2f165c9704163936a26dc0b1898c8e8f005474b46f38cde386a2f0c5e11c950f3e03283ce8dd310e45604675895219d48b246b592be42bc4a246ab9e9627fa344c5ed1ce502ce11280b2830f0af40c345e186de1782166c4df059919e601486dc8c1f00a40b8460983b21bca2f3c31d20210b660148cfc83a3152416c402b83a200aa2dac747034515e60698201216515be8a2927f17dd14a62f7874888d743142328af080ff11ac15f807f2625142603e8ab0897320944108794891b2564328895e88db087c62d927f16210fce1bd8c5a879729e480c917c86d32ffc608901686cb302c1228d7080ff11ac03f41858a0638520a2c145030a0802063ccc10972031a156c357207d09de67b837b19cd00d601a8d4c830f17b41a78f130d9a17b41a790f91dfe11520c2c5f7256d04865a88b4c8163197c4868d52805300a48d38029206e00a475580b1223e0cdc29491750896197c0c2890d024222ac45188a9030e226a090c029065a23c48ba890d11d6048443988330d1a49648c041878b22173474686091d2104864758187024223ca0c3cfd312250616058911f005245d419b8365005245d432f8d531c260a7c6fa8d26816302c444f80b1091a23ac8f688f0816302c44a980b112be00a475580b1030a0a9c1968368830b02c4014852908c225720a2c35508a902c60a280b100523aac0c28063030e123432f9147176e024c58d91a918fa0ce415683f31885061e0149328830b00a47558a7c828b00a429384d508da02c40a280630cbe451c5db41458052149c2558165030e1354294844b01620f2c7558abb15662ad413b8359157902c60588145030a0f2a246c02922e90616196811100c60614091806309a240149694185805245d42f3411180c6134408840b1865a0f2c0148eab028a4b4c3a887930e9a1da476c818501620ce410f848d02462a4c5458d4f08761f12246d2d30ea23e243c9874f1ea61d343b489d113924afc3448d4f0ca610ec24d869f0af21a0a0c2c14507960a9c0148eab065a4b4c3a88793030a2a543ea8a92830b274c23e89d0828b0f2c0148527095605940c38145030902c601480b0890331f41f9c0db1c5509c65268270879700a429484610a4e13541b2cd75229d09de2ef8508816317dc058411188824b4c67f8591167e1d42076d091080d00a601480ed022209dc000895285e7014c76042778b6a00a408880ed0d9611843da896b12da42541798966805300a408880ed202a00a46748029022203b419692fb04ee00f42468ad484ef00a423192fb01da044419683650ade271a014c27702760444076802900ba143c36a83f3079613547678dc90fae0234846801700a61d0c76086670d6a19e433a9165204a043c0b68fd90ee2192c30743cb822203b4014805d090223f41e588ea89030fcc091811101da00a402e848120522b22240c02900ba03b408882770d561f5c24046ab9e822b1a1f9c029027611b413b811101da270c4e288b50ca61f5c24f89ba8797134c28283f284ef00a409d87650d960444076805d065a425413b848d079615ba246cfd315910f2e09184d30cd648aa179c32d1f7509de56592ff138d04460768277102a0f2c08882f30daa00a43748ec51f1e118c6ae92fb088e12a4255865f003600e48138d951d9a2b6c35583250ec2260c4ba897b0cb212323b0cec5007a194c48f848d12411ba640a895c8d570d543b0448d8866395a1e5c0ed05e60f2c0888ec5005201742318d5d25f6111c32f810f00722b6c2468f411545179e7a089e0891b3b1401e8653209634f45e489ca888f05bc37484fb001242d2179c11119d20bca1e5c11104ee00a402e83cb1e824bec57943cb865a00a413b811101da0f2c02e803d1e824bec4ef43cb80ba0594223833b06c61d447c4902b0279044608888f100fa123445981118222179c15382f300020cb43eb895f06d3194c1b487510f261a0c2c889548223179c246802900ba0cb496987510f263e2409e810f02221aac1e58123230e1c52355c6530d55179e179800104ee12342f382f3000209dc246802900ba143c7a087d7155a01f4329906f13be299423984d520c51dbe3a1808c891b0bcc000802908db1f5c2f142f38b6a))))) (q (q (q (ReplayFast.packedGroup 6 0xb1c01f812d86fe4a2c1c4412597621f12090c38d1efe080207ac4d90dc6448c91b827480eb1e4c974406b9f121e4c10a405d80ba0cdc164405da66e0174533814700ba01ac03a803f04be0cdc0bb810f064e26a44718a71024624ec5e08a750e1a112c75b8edd0d5a29ea03ac7d7028d01ae01f81471bae0174532833722de03d441f883d129e01ac26e81250242046403b80750cbe29bc4fc85b10e96052a092d193025a0b8a07ac14700ba00fc6eb8a65024a097c19b8177021e03d428581dd022e04744a541dd866e0abc93e868f02e6059c3eb803f1bae29948b781dd0ff6251c01183cd21c225220eec33702ee043c3eb803f1bae299426e871b0ed60d0a07ac14700ba097c4a880f507090496470889d00021ed43eb844b11c623746f088de80bb4cdc02e41219eae0b8a02ec1470582077419b817302be0484367805d15623e1c4db405d866e05dc0878125007e134c20c82af06fe105c19d805d20e6413a20cc33702ee043c33787d702421b3c01f8dd7104a27a42c289d285c7183c1718ebc83bb051c12f841912be00fc19b8177089e043c0b9815f055e0dfc19d84c908a620140ee44539f0e248a227c98b100a24a220cc337028e1f5c01f806b09ba3a7c10082af068705dc08c865f02e6059c16d84fb06850e1626e8e9f04020cdc0b9816705b605dc08c806b09f61f5c01f82af0687419493e83a91d7a1bac03a8f0308890c9e26982af247a0dfa160c03f028e375c19b82c1064e0d0c33982af06fe0cec82787db0f26353c4784343922a20944604327866e0d0c0a342c1866e051c0bb810f0fae00fc12f88f3055e0dfc19d904f0fb23adc44f871b121a23ac24184c91209097e19b834283bb05dc08c891a824300fc87940df98d2048406f80e5177d051e99b814682eb113c0ba41478582051c20c895f224a0c9a0a3d33703ba0e14229825f13ca30240a3425f83ba0e14160825e88a70774160895a83bb42bc1c2833708a600fc0ee445386763d94534444f8bae42f220cc2af066e0b041c2803f07121b4c1f4c1730bae32940bb927d0dd6409c0208ebc85830cdc01f838105820e241c286d307bb00fc19b806b05820f740b985d7194a49f475e86eb04ce01dc77a43dd866e1d821c2c03f066e19c41c0c337007e0b9203cc079248901d603a88c8868700fc3678380859300fc93141dd9e4a0dfa039c87b20a101ae19b9302807f4cdc01f831900d500fe01f806b06a201cc0ee8163136507764d190af136d01ce039806b06a20c7c01f833703ba058c12fc95b1556298c7af8aa883bb1e5c8f586b482c71b448ba4073866e00fc164914c80d700fc16483370bae32f4375403fa66e01ac0398319140e058c035807306320c6c0ee8337058e488c97d8ec524fa05cc50b90270b623af481e803f01ee193c12f41dd955a0c6c4af81dd1dba45d41be837325e613542878319063623c403082a516b6024c5bc8ecf07ba022c02891f50cfa496c7fb829724be17e20eec8f10eca2a8a0b1c06b00e60c6c20c922280d707740359223058e01cc18c831b02c507760ee9223021e01cc18c8343140647ac4c64343866e01ac1638343089e0774911810f0b2e194c3418385154e47ac4da438580d601cc3df87af066e05cc27e84fb24460b1c18c90652522114c2e58347070a1b4c95990c30bba0fa4305444fa4fa007a1a1c06b00e60c6c9119027142e0b1c19b927d0b320c640b98b0b0f8a13cc75e810109c216c401f844f03bf07243ce41dd80d6488c163807306320c6c0ee8163a5f63b14813903d0b1501ae0ef816300e60c641a192f31dba1354269848d00d626345028a090ca6048c335849f0d5501ae269847d136a26e42c982a500d6222223ec12323761bb43e1865325aa11f4557448d91de23cc32991630bbe3a7c474434383be01cc18c8343136222cc3b2898c868712341a191ed140112368f68aa08687048c32990a111d6243483b8fcb0351077e0b1807306320c6c0ef84d5113e24ac32987d71d3e255420a895683bf058c039831906360cdc4ac892b12ba123496a87d70f7205dc4aa8eb7021e120a0b1c07303ba0cdc18c816313660c6419b816302460d0a0b1c4d309c6140c45981df02c5138e3cb91ea83bb01cc18d895b00e60c6c18c84cb1256257492985930ca607721a1c8ed0ca62a9c8508a0280e7138c3fc80730686488c97d8419821e1eb4554434380e6299c03987f909c61c544af858325e623c455689b715620d0c7da84190e162a748c391f515251c56271807312be160c3fc832788f62aa447887ad021e17fc38a40738ff2138c19b8801058e488c98b92fb24fa043c08a832700e6268c2718801058e0cdc3fc931725f649f49118115064e043c039894523d620ec8ae913e80e7457c03988210cde26cc40790e71e9e48ea410c6530cde47ac7ec885900ba40ca039c95b12ba19bc32990e70a061ffc982842f00e62552400c7f909c62004532882125e6251446d8a690cd61f5c67f8a5c904320044d184e3100229944a287f914c638c48f58a5d021e3e42400c7f91002208441992f30cde353c3db8f631dba26d44dc908b1113112c4d74833a5e620962699241155e23cc3eb90f115292086271891b0ff24bcc271880592c21f5c92084cf12a9200685788010ff223b45538653093e3ca4547480189c642bc4ad47f989c6) (q (ReplayFast.packedGroup 6 0x1961058339127205641058065099a494c3c38eb7035228ec23987890f263d4c3c28ed9065a03fc1a48a431482266c289834b1a9e194c091866d0cd2061434f868309de1a34349855302f6495c95984b906f2170c39a91bf013a33aa157c4cd24a61e443aa83630f121e4c3c38f530a06353c3298f55215e0d12151c10701ed082e07f8a43054638e410542a5899648644c242a382b2082c0328a41054628d40bb92ed021e1d5c51d420b9272056403284cd041628d4152834b24a61e243c99107147e0abc467919114820c643e389ec855f082c51a81590692266c520812300ca13340ac820b146a0a9492987891f120d2c8dd82af13d90a9607f8a428417056415282ef119e082c3c487911f121d5407f8a4300ca13340918ff913da150451f833125a50bbe152835d007a2902152c15901fe290c7bd899a84172ba40324159948201948578a2c81ff056407f8a3b054a0464177820b12810bbe03284cb21f90a9607f8a3b00ca1a3c1528f750f463a843258c89065a3cfc52042a582b2019449c8fb7148105660ac899a8417019408791ea82b30a9410580ff1476056449c420b84160a9607f8a3b104605942388201072d082e51a8a4100ca133428187ca82bb194c3de415986720c5207fc0ff146a363c03241258982140428e87891f12131a07fc0ff02ba019426085010a3a1e243c98d67149103fe092820b063604bc26f80ff02b1082e032901d0415049615282ef147e0b4c0ae8823146e0494498832d1fa624e2177c2a500ca28b451f88cf1ece266c177852914710bbe032843900ca1404260851b201e2902152ca2d00ca0a9446791991ece266a152c68f00ca130428084431ece146c4cd878502ca3d8c2388ffd14710576032850102ba14643c38f53054a0cb41c042a585de27b415280650a02130423d8a2d24da0d34881899a85df0a940ae8a2d00ca140428c87890f2613047c28a40854b0d244cd815d06c2019428085190f161ebc3c48f890ec610f42fd83bb0982145c467838513da0a942ca83cf05de0e4c2e59100870b019426082c91f5e24e21c0c65921b50d861c080650a02057428c87851ec60e145188f9506c10e1603285170d5205742fd86d30702082c18d879a87030194280815d0a321e243c9866b1c3505760ae866b1fb601921b0d199133d05760ae820b80ca1404924894082bb28fc1c0820b02ba0eec23d831b06c220ac1c24381947e082c1c08b93077611ec1c2c829038d0e065c9806508f61d5c087846a841705740328501119e1e9421f92250f0a1e1c3c48f631ea61e4c10582bd14821a3c828931b0741082e18d8d671461071e2328dd50f5201bc7ab844680eb01d43c4415d996e266a07fc065021e456a032ca3d148201941c0810f204628f40ae8a3501fe071c88f8a56838f28f452080650702043c3568eb70f721de476386510416071c0ae8a3517c603fc22086f3197e386c5198943093613747a28cd087030d0c51e43618bd2491a105ca3d17c6130c26784d114761c6c4a041c7947a057451a8be301fe447c19388d911ae2354335868f00ca386c3db87931ec6124483c930b11a5057651e81c702ba0c9c46b415d82ba28f40e3820b04e62502105c3610702082c0918dab22950e065f18a3c82bb28f45f18361038e0d7451e88151282295407f820b1f8210bc0ae844b149d05761a0868f0bbe0eb4357815d0fba13b43b6841086c3071c4cf83371479082e0e380ff14b1071e07f8a43038e28f20efc4dd258a20520e3c0650a0a13143e541639db23daa07fca3d01fe28d4151802902ca3dec0b8810f148201948948a2c81ff28f497986cf0cbe384c6a94065866e019451d40d5a5a24a3c3ed864b1f1233e4966406580ca13545f191751dba10bc23192c51d3e235445888d300fa28d434586cf09222362032c71b17c603549798939146a1354032859108820444153849f1a921a6c07f406589aa28d403180d50776019406b81630a4626720b1c0290bc60cc45af40d580ca266c06a81c7147e058c03183bb01ae178c1b041c7a12a24fa06ac06509aa17ec06a89190fc21fdc3fa839681ab135474f82010bf645d436a80650686043c06a8deb105a0e5c4d040d594a219ac2c2406589aa01f451a92f317c6019438d8e9f038e164406a806312763dcc51740d59286035449e41c780fa28d438d806502c64bcc26a893f14ae1c5c532406580fa28d45f183bb1e4e3b740b184d50a4e035c287847325da3a7c0e389ed012616cc4f7806517320df40ef41c780fa28d418c92ed17c60eec7938edd02c613542938dc901ae00a428784731d3e0d0c08a811d02e60bdc0b483810b6a071c00b90750415071e18c80230266071c94c915706ea426a1c0d25f23c90d0e0148176866f00a4898432780523a8a18ac11922a10c3e8e88b1e84870c3c121824117c10c3e5e68247199d0b8e7f68cf685930d1c2f342c785d6331a160d17719050abe18c9268846b2f4c5ec823517990a7e1f9905284bf356c8c29052842b0a7c80d41dd99aa35341228be680bb25fc489403f866e00fc02e82c703ba0e0417b927d22ba4174100913f07d107761c083dd007d052e22c9238828f04bc18a830e807f0cdc01f41078192397a01fc147007e017491182c724fa35740b984fb09fa052c08392fb023e00e42c5414b89ba3e84258414780ba) (ReplayFast.packedGroup 6 0x2f41bc82d303061dd40a68082830709f496541298a6214cc10e8013039502f601f805b00c20b4c032802106f20da2030c03f05a60734032884d0581016e16981cd007e016c426812080b7016c169803f148e019202dc2d306950086169803d0042055407b81170226041a010c011039a00fc030805b017a0b347ae803d05a601948e190c90a7a415c01082dd042902f600881cd007a0b4c8e48009002600540c140618022018426f84d9007a071a030c03f039a3d7416981d3164200f44988061002242fc169803f00ca03f48f380bd00f6060c10e847902522fa42b1858086c309ec0e9434b807e01948a28bef0b82189c601821c862700a436c429f9b8e2adc55f8433159907ce36c8b3083d3321c69282f5198d068e43f8c86833700a428986d9167102b68728097a22e23e201bcd91006e394a019cb17166a0bac5954019807e0b8c00c8f7d0b820dbc032832d053e07cc0f44019803200fc032803307e60b8a019c03f1e3e35bc00c827700ca3cac90b8cf51936066c1a54019807e17042ed856d0aa2417c31c8dbf05c60dbc13b884700ca0d7401486d30a2649fc77290090026025c0509069003211ec3878771094e0c4c35b8eb3244e068c0e580d7039a3dbc1b1823706c20aac1b88033015a3bac1cc43719b42180c6d143618e7e1be405680331a35006601f85c10bb649fc171863902de40241b780290da6417c6df8277108e019401e801b1e5e0d8400c8f6f06c608dc66983fd1ae90d8e5f68c1f05d6305a1b0d27f0026144c2e081cb244e1adc1788f6f162e08dc57f42e3807e3c7c78a82e2869b13fc7f085130bf10c3e58f8b05046e2ca2171c03f05c609dc78f806506d218e41b0816e85c709dc6df803f00ca0b8c6854277807e09dc15a917684ef00fc78f82771d320dec6569287196909de01f8f1f04ee492c1a685db1d7e1704115427786f600fc78f80651e5609dc187848706c34a1c656430f8e1e0fec2ed85c1061d09de795863904570dec14c803f00ca2f9c66a822b04ed0d3678a849283370bb40cd434b9b722f1a0f4cf1703d20a421a4c3ab1da1090e121870086733f2467d431585da34920ccc03f03310bee6588e3305da3992132d27b1969098e64f8bc2848b4714580423984720914712823704710986279816e84b308dc5934239987a08e460942159ede35fc7d18c1f05d62fb20cdcdad1bfd066615a884c80c318b40f7403d833208540308339033600f2125c50309961f2a110c26100c9066e0cd81970bae0acc130403d86620884281885b1fde1f9401e882f04961ff459e880b067a049c7b6809d2426213a125d1ef02c2202c6748866807b0884198885b0a063fbc3f280610aea4a94430803d101508c60978316833b335468a82eb1aa500f60cb819d007a1f94897832d1fdd088642a8029042b152c0cb8539033a1974897419980c2210a045cb0d10a10186030808b06de0dec01f819b033208542a38290842b0184045837906f600fc032819b032e2bf2045c08b007e01940cd819706d1022e91a8061807e0194045833500c2066c0cb803f04174514032408b807e01942a5819b032e0674105823101160dcc78a8444811700fc0458064841700fc032837501170cd401f80650336065c6ce8ded185208841b885e080c3082c01f8065032e003c0cc801705760ad43f288190342364c6ac82fb105e1aec18d87fd011601845bb420b8336067401f8065032e37746c0820b03420ad440c420b832e06747004201805245420d4c7511f121d347b18ed9201a366c7fd415997ae346c690879f19d504868bb820a810700448564081848235aa010c011007e071c42340198022358c0418113022e40ca008c5370a7e04846e484d702b216a4131838d04023dfc8c4801100320234255824b035200847568d471a762dbc1e2886d00fa204a010c24b108a08540ac8263071a08047bf824b03520044010854d1a1615e404082a708ea1f8a10ac54900420854170929f180a098c12d82591c75098e0908fcd049608041c786dd0bd61b5a125c24b007e04841c680110a8a14fc29b801916e637247e683491006135c43e91e302b21fb404685db0b522dc40318bae849704841c68b730ffe04840d4838d04961e2494f8493049f043c035424b930a06a210ac201071a0e442a2853704c506a6090838d253e124c0878fcd1126140c6e484d7110212ac5b98807040247ac242881700c633043f94121835205642a28537180a176c2e58121042a08041c683911efe0c5422b824b111e21dc50c87d3259d092e2a485370cb614fc2d482150dba3a34621881b039a21741c68e830aaa087c2c8886d0fd60e5401b82a7013636c4715824b1bf90486602821502421fb4438815911220a9c449881f0a9214dc32d86dd1c56151429f85db049e096c18a826516e23a3210ac2150692224c40f803f0a9214dc32d82010a8a14fc0ac85db080a11248ed4349807e01942e681591121085601f91e3007e151429b81590bb601941008405089208542e6885c842b21744328503109208543f343458902310a158c2b100c90c56100838d07223e32177c02902e5098e6028407089a176a105c64904c601920d4c201071a0e4443a4159840211342f7842481ff33b43488cfc80cb019407f8a3502b20c6c976865f1c26349207fc35d0672082a04ec33d0d61))) (q (q (ReplayFast.packedGroup 6 0x147424b91090e9e3d4c3a68ed9065a3dd432586a109de05ec05b83f0882b105428442a1865a0a8220ac32d0a0e0e8e0148470824f01f455141258c62114420a832d024e0cec283812506ba060401e802900fa2ac436e846b154619ec16983a30d85114620a802912b611449058aa888a30d7401481231ea22a7c04e8a6306764a9c0c0803d00521b7495482d3074713e416183a2882b10541ae802908ea4a9c2284475882a11d41a0850888a300a41968aab10a6215c228895a88eb049c318441580521054238c07d1551105630f846b00fa257c091812523d62a8c087918b09f21a548b284d7152617fc20a88f088d7027403e8a66824f0cb4266812322250276196846b25d602748f7895e813b0cb423592eb067a3db4551833d024e3cd4273809c88d700a4233d08115510fc65568a9307e22a7204ecf750c960272232c35b052d11662828f2c85970b2c0804457836205ba22ad25f0439114e08e90d6889f192c7ba84ac889b154c2bd81d90b35112606280fc888f15541e28608888b3a7432c92c680431aa42228aa7004220544c084d50fc11116550844525da111c7ba864b0d1e43545718184888f0cc45424445888a00fc19a8fdf130d11164b4824b130d087e10f854280b7087c02d4077843e01da032c61d00c9109610f856e88331d24032417582ea019220acedf00c900fe01f80648823087c4234047808e0192202c21f1e3d0c46188806487fb087c2de43fb8e1201921fcc21f20110fce522806487d3087c90d43e1843e3e5a178c21f05e10f7610f8f7c87b7087c93f43cf843e2b821e6c21f1e2d0f2e10f8730875b087c33043a1843e44ea1cbc21f20bd0e462338064871f087c8bb438d843e450a1c4c21f0e250e1610f8ee68703087c77243478ba6019212ec25d00c906ae0d58064836f087c0db425b84b6019212bc25700c90c6610f8ea484ab0954032425384a60192128c25100c9086610c8064849b09340324217842e0192165c2cb00c90b16162806485670acc03242c98bae019210ec21f0439099e13380648587176403241ad835a019213cc21f0bb5088e161806480432a9c19388ef154e008419b89b480430b2455380210a4a1ed455684db094e3b7411191ed15b9088e0918edd064e018c49d822315da41f457342239dba00fc032802907ea3ce4760912d050a09e4936809316b62d7c1118b5885932a9c01087b512b900865538aad07020084217802908960b244c4871b15ea194457683ad099e10542748a2b14ca0d1c93642c98686043c34784cf007e01940148653066a21bc9208a6505921c6c4bc8415126a0ad418c921e85932604573841505922892010caa708b625cc572871b00422b721c0caa70702116c5484381954e24ec2258a9a86eb00fc03283351a650dce00c8371867234821b7c34f05a5008601f802100c908f65e9823d17c10d9601f806518b62bec57c82f086c700fc588806486c33a9c93d81e8819b07a477081a280230044066407f802201fa0c3c011030d0d2e0089170863f0044332431b80223c1a188c01109750b8e00884e485a7004422a42cd80223282160c0110e0d0a6e0088a9684eb00447df423980220c42116c0112405082e00892068267004409941cb802244fa09ac0110269071e00885a0836300447ab41af80223ee20c1c0111f0105760088ebc828f00442a740238022008a096c011007a197c244920c82530b4c090c37704ed01ee6d790f7045a0d9203bc177251a3afc37540618cd61a3c19a815c80430cd47dd400180020c7c0304001807a02f40008021007e01940308a270cbe0cd432c8a771a61000603b8021027600fc032803d017a01ec030831b13ea29943a584c5066a48a42828fbb0fa61f3c4fd8f770ef61e4c000847f0d061dfc1c9858f0b2243d44f9842f250101ee8cb802100ee00f405e807b024200fc0328a23066a0f6a090ca29144a00047de84c5145649044ca407b80ee0084502803f00f6019205ec011219101ee265866f066a17342818c3880ef00f400882d3219202f2030c01100c2045c01e807b1f3e0044030803d023201dc0e3807b05760dfc1c4815b09ba4a2a03dc2bb002201ec0098061007a045c3d0407b80220aec030803d1eae04641fc807b017b24c40e3407b80c2045c08c803f00ca0064309840b1dea0ea43538be920120852030c011007a432401f8d631eba197c0f440218576008202dc539110d008601f805b039a02f48bb8021063601841bc807b00ca0da42e086390bb605bc0948eec817b016c0308379007e01941e5802100b60c6c030803f06f201ec0e680651dce1cc46b98e03036209d429887730eba35d414d8b971b760764711407b839a01ea030c021039a018403dc6570b6101860e6803f00c24c0c0d7406180c2016c81687d080c3073401f81210415016e0109197025a004402d836f007a073401f8ddb0042019486482e317d23b94140840b01ee0f841b0405b802200f40e6803f1bb600840148065070e006402d81d321922fa4772827d0816184c07b807b075204a480486e10da5016e0108019070e073401f8ddb007e01945f48ee50812184c2d9402185a6008418d8347070e0184316805a810708e45fb4061807e008418d81cd05a63d7437a405b80420c6c169803f068e051c032810101fa01ec13e8680804300f4010805b00c2) (ReplayFast.packedGroup 6 0xa8c0cd831108ee004423783ed09663ecc34a92610115004608b81132002004405481b0833700f401483b108de0ed400890a88293097412d8255016a015c1d1803f00520b2436e865f0339041602b803f064a032402b825d04b600fc14740b580ae00fc082832b04b609740648105016a1e7402b80450292054401f82c905860d1c00f81070626100c01e8323038e0c442fc84770cee066a0e3c03f0bea0ec448185750425071658f85611675066e28892f4820f0ffc01e8513109617cc0c184771f6502d602b804502a2007c1a382c3059200f401f82890b120c4405a84770a2210741848322820b032400f8057008a0d1c16182c904ba096c01e8029007e4b5c10482890b120a2c1888477020a05440a486dd03161a242f88511083a12f4322863d0335041602b803f06490326164803f05860d1c02280570cf2032400f825504b604140e2810707463a9a0e2c6791c5a362c82b8f2303da0a440e381490389071e1928305038b2c541ea4107859200fc33c825d033904162bf8c250bf1032601e8513028a3a9c1918325023205440a4865f1cfa3da425781c72531007e00f8d3f059200fc33c40b58cf217c202bc01f1a3a0b240228347003e097401f83ff016a0c4c0648057195903261898e2d1dc6032205ac3ff008a0b241a382c304ba00fc33c816d007a05141698ea7195a144c18d86bf0169032659c80c880af05b41d592870c8e015c1898b391e3a396202bc3ab0a263c7468e4045859200fc33c834705860b2412a825d04b600f417483ff008a325c77d8cb500ae14f423b8647020a44841a641058602051417f842080af0b0c01f825d0592011464b8efb007a212c082404585860b2412e803f008a019432e863d0c7e1b040bd404585d20ffc201825504ba096c01f81c50a7a11dc32386410c8a1b0465a83a3076e0a4414a810700ae1dcc0f5804507be3f0c27f43df807e46f21dbc35b0a2a475a0e2c2c304aa097412d803d007e0c4432e8cb5074636dc0e2829085d30b0c00f825d1b4e32ec17a82e91d0e3bec71f43a386020bfc14841c5838a0c8a190c27125b50c6e01e81af21b21b0214fc0391aee3652147d2d7065508e604d85b88427263404e89fc83df19ec18b419b84ba00fc045c313033501960458d8500ca390a0cdc27106b639fc6cf82eb1c79041e73f8d9f05ea32e2082c31301a3323c66a40cb999634441758d3c81932cc465692611f65031e852832480cb0bd4655405d9a022f7406d8c52806f0594063401f81920174032809d003e00dc2178029007e0b2455384410876032c14f8f831399032e69a83208193017400f80ad805223b202ec0ad00ba110c21c82c9153501760568065013a10bc12d80c9086e0172064c01f059223ba063d0a5019e032c22b40ad806e10bc69a8065013a007c01b82c91f06031a032c03f005200dc00f82c9015a01947c1831b0dd223ea032caa71f060c6a00fc01f00ca031601f809780522a0a032c01f085e096c014809d089226ca00fc2c904b610bc22485cb00ca03f44da803f0192084c01e832d013a007c2228ac680cb096c217803f086e03f40648065013a29fa032c437085e035c02e403783de00dc2f7803f012e0c4c2fa842f04ba096c01e83f50622101c91c80c521ca0274032816f02ca031e0638443087e273a063c8b7087a22f2032c3f5008242d408a801100ca0edc21340c588ee0fd401e8eaf0e4a4c7c1cf828b01a200440ae8fe10c86191c31f8cad02de041408983172301025e01f842f006e00a40f785ef065a17742e580c515a24ac404b89c1254e1abc3ec8f530d3e194c5674097818e443c04b40c587ea021c06981650d65021e04e8029136501764d7844911d100de0f785bb059217e429e8699059207bc0438029154e16ec2fc85890bba095412d85cb007e01741468037018a10e447d891304962442062cac115da092c575405d80522a9c196828f06763bf492885030d461f247b186af00b9021e0f785bb059217e4014803f0db210bc12e825b018a0a3407e828d0a7a021c1a982dd214a415c9988cac818b07bc014803f006e0c6c1d18443086e2424125890a810f00a418d809d053e110c21b88b8806f0b2412a81ef0b76096c21685f90b12161c2bf8029007e1b64217825d007a03140608213020e128c252803707d60e7c0ae8400806f137c1dd803f010e0f7c19581d3006d041e060803d07ce0fbc1cf8087010a041c1958479033608e420041ef807e17b433c81ee87e300a44c9809d141d0e8e0148321087623b2190c02915310c6e18d8abf087623e218dc443086e23da14fc3a308760a820f7c2c30bda17dc01f81ef150a00a4541843714fd07be01f85f70bda00f418d821305a60a340a2842f04b602744da829f074610ec15081ef01f602140438320853f10dc4d7421380520a7c04e8213154e273c21889d8842700a410983a308662732109c43d086e27220f7c5bb04aa097412d803d184237941618d910062383c0a282d30d1207bc1468dc118da084c37b8f0e874700a44eb809d157d0a8601488bb013a23e20bdc0290db6325a092c11921fd027620a83a3024a0d7401e802900fa027405e846b154643343dd409d82f601f420a8125013a47e4533417b82f601f4503417b80fa23c41d1807d0a06049419682a11fde1d4c7bb8e9d0a3e2a8c28187531eee)) (q (ReplayFast.packedGroup 6 0x227a0f9c02903e508061928b3081bb037412f82b305720802102c3291a2d051669d8d4716de320467240dd803e03720a1c3290325037612f82b30286037412f82b3057a17ec137826d04d20b1c14e86250c560b046998145040a0afc14a83bb04822ee45e78557179909061208266857f0afc15e87e911ed0b1e12f82b30c52090a06ec2b304be0a7431482c70c56186415f82b905820cbc6168d9d1cf639d463980dd0342103c46342c784da35a2160c2f708510a7612f82430565064e0c98d86852b325421f912a851f0d241f0406180c223fa118c32304620caa13bc061118109ce01486d684cf0374624425f85660af40c0425d80c2233212ac06d150d094e173816705dd08d61378fd6845f0e0c0eb837e84531ec447541eb8f9a0572030c8f100c202b412588e480c300fc056806111e1070e239847924cd06562a980058af60012039c5b70c0a01ca0c9c1c3045e07aa0c8c191032606546d9416397ca2f341758bd481ff058c07f422783ae316c01f41c38386306a10fc5c104f108166668bdf048234b2100c3cf02ed075e15a837d06f60b92040cd97010208bc0eb41eb9aca30041208dde83af08a45f941d182ba05ca0e1cc0104522fb20d4c4fd02eb097c178824281030204603416382c608ec642416399ce08bc5e941439dde356c11a86291ad104fe1d584bc827b22541b3412d805a111a071c1810021035632385c48177087c12840b997d20882046c397002101e610e803e800b089c002407383ae107a033cbef04cd011e19885ce803f007c88f8047064e2392023c327003e09dc230806706661a3c02382011dba4b1408788eb097e050a023c067003e01cc13b83330fe21fbc02385cf117d01ce033801f04ee11841978fbb1dba23aa033d301003e09dc23089150666019c1008edd021e23ac32886ad0eee1f3c12a4067803e4c0448a807d1181011e1938273223e011c00f9301115a22ac19b80ba808f11843da801f064e228200fc33726124c0423080290f6a035415c8047017201cc00f903903d60a741998e1100f210d403389d280f327747dd89d4803f11843da80d509aa01e401e801e80f3118405c87b5123602e403c8063135901e602380b908c201cc32984d309aa114c98087b501ae00a403c868521de199c4e9876f1ef2277203cc7c10f861c443aa813d2412094a039c0b908c21ed488f804701aa0ae406b891d137a204407184d508a6007c4dd8063086a2d9458d91a9011a070c3a186532602271c33584d31022118483789a50cee19f41718079052e18d419d858f00e501e62699301138e17748b1401f8b4e01e400f40e388c21ed402380b9223e24748f689be817340e4023911f0172038c78c812d127629fa096c047223e02e478c8a7c81c711843da804701723c6488f89528173011c03e930108c21ed488f804701aa2b1443c896d12762af426d85a700f2007c8f68aca803f0e6c00f8f90808f11843da80d50572447c9808029008e27144f5868f0172249c0ba810f066238dc24a4047a602011c55840b9853a0ccc16c404788c21ed488f80290d1e02e40b18ac30352011c2308029066a34aa023c4610f6a447c4b5802902ea043c023813e81731a3c23087b5223e04b40d4833f017225ec3ef894e817313ac07180b90e3229ca0d4cac30fbe29aa096c68f08c21ed406a911f0052058c561896b086a2aec26d85a700f2011c19a88731592122c0968f90808f11843da80d509b6169c03c803d057200a4164804702ea039c1c882051e0a3c241ce81d10bc9058e0b18175021e0d044af81a92295058e24c8341249e1d340b1895e827f04fc55d4253821e05d20f5c2c901ce0b1477a826681ab118496284db09aa035477a825b01cf0b2420640d5866e447c193802904ba4b1426d84a7134e094c147809309aa11843d4842505320a5431483db0c4a2fc460790211ba607ac06a83c701ce309a14ac40907023bba147d2c509aa12a488f80290bda1b2c95e86c106521a5432f87a684ef00a417b83fa84bb0b24159826684b70e141c7840c84ab23ac22c88f284a70ccc53f89ab11ca29f449d8952841f2f94104cd3d01d2342202ec05d04122ee40748c4a8413038c97b42058356099a0f6d2d7064a083a0f5ca1d1322286c3ea892e81ab230c44c88af1196233406a92c9251d071e0e38235047633220e3c23519fa090466141c587b6094a0cdc4a922d505fe5f38d4d047e342a0a8c151071a05ba0a8cbd1079613ec0a88639242e101420386270c2e06040bf926b070d05fe1b58ef282a3497c18c8c82829b2cdc1758b1882930af413b41459a562f741208cca81db0eec06b813b07ea112c75a80ed009a0bca08fc2050e063b643b485c882270534080410781ca02aa05ac0b5115d04163528e9481931cdc63f8c8c816b027446140a987562cbc58e82eb1681022e1d5803280af34941638d0c808b045c0d8817f0581007e834820a8023097401e803f05920b0c1a3804500ae007c20183ff002200e40a6852f0116047c23d8679064a0cac0a281cd038a3ecc34c92610c8e0672045c2c9007e19e40228057002214bc0a6801f07fe0d1c161825d007e022c08392b8811704240ce9261162a3eca008c01f080604145b98057008a04140a880b50192007c1ff8403068e0b2412a825d04b600f4014803f0292044c08b80372642) (ReplayFast.packedGroup 6 0x124822872b0df202ba03fcd0d062a321a02fcd0517c203945b4404587020a3a019c00d1a4d005e01e858d029e0112006c029001a01fc041805f012202cc05f86d70dba18b408081fb002e324c02a865e802f017c0418011012201fc01486dd0c5a04040fd80fd034a013436b80bf01660304006803d0416197c00b859d0b3e365200bcf69002e324c01e81830066051a05fc0b300fe00f4014832b064a1b5c36e822d255102ce048805f00fe00a405986d70dba18b405f8113262a0c8a059c0c9012202cc01e80bd00be01fc0068b8f0cbe18b405f8101036a053c64940c9812202cc01e808300be00440ad815d02de06c406481fb07e50326048805f00fe00a4080862d0db902ce08b8fe88123032403f80290106024436e862d001a02cc0d18f0901cd02ce03f80290106032436e861b00be07ec1288cfb17ae2d746918ceb004e02ca064c091005201fc36b80c121b20324065d2a906490326048865f005201fc36e862d015b341c97e409180fe0cb404880c901963dd406680ad11d6042c47240cb8192003403f809101960caa066c00d00fe00a436e862d019a069c0b1805f03f6159c5a580eb1825033603f80290dae00347bd8323019707e40b140c980fe00a404886dd0c5a1b5c02f800d019603a40a080cd0412069c0648f7b03f20c8a066c0cb001a01fc0668090828303a403f832d015a24344758f4711ca227c085c09d1eda0cec81f88b281d3032c006807f01223dd4066c32b03f20322065c07f0182024404180290dae1b740068f6902da004402f90070442042c316835f019a03a406540cd81220304803816d021e01fc01480830dba18b436b80cd020e1a74150410b8a2600f47ba832b0b3e08b40a385c70ee1041e4868228819b0c8c19281cd0406169c7ba8117195224341314091818201fc006803d005203347b486dd0122041c0a3859f0e72015a083c07f0052020c36e861b0a26017c008800d0d2e00cc12883f6812301fc01486dd001a03347b480c1007a02440c1810b028d02460068083192602441288c9b00220bec2fd859f0dc6041a085c083001a324c128807f00521b7430d801107ed041e3cf81068067004401982210b8e3eca066c07f04e5030600685690aca03040148d5100ad03062b28569001a015c060816d021e159403f80290dae1b7431685a306460cac34e8f750226069c1078144818315942b4800d0191017e03f805e8107060403fc00d007e0de40eb807f010602e410a85af01820e042b28e3521b23eca041c07f03ae0de401f800d02a20fa4066400d9e1a003401f837903ae01fc08580bb07020eac0418141250e191c1228fb2828307bc434410b801a01fc0eb8c83007d00360c0800c80bf00a498c400d84e63c3402f8f75001a042c0d3903f06ae3a9c1b081fb02a9042e08580290dba18b498c8f0d041d042e006805f04e600a436e861b0216050413b8fd105be0b749438bc5231509de0a0800d00be09cc01486dd0c36042c1d5851304ee0a1c32283d905bd0a1e1d5851305ba0b8433d83d90e8d09de75d815505be4a1a0a0c05f00521b743169319028209cc02f8e39029b239404e88b2801b3c3402f8f7500521b74316814d06460b6c2d3800d1952039a131cd391a7a2db46488cd2829b00a436e861b04e60bfc0a68695250e2f120d3c44f013a451a02fc0290dba186c139803d00be0cac19282ff045a053202fcf0d04e600a498c86dd0c5a186c0d3805f020207ec0f4405f8bf607a40fd80bb082e33ec5ae8d2319d62f5c12c889f00be02ca0d3c1a71d4d096620b8cfb1a4633ac8ce8bd6834f042475492c08217042c6f481a71d524aca0f7c2f504c507762ac802a839700441958ceb17ae348468d809b02fa47020d3c30b1bd1053636492b30eb1041e7288caf05da38ba07bc027020d033617d8091047e3272060c1dd206102460d38bc680ff0de43108018802f053459640158aa6181401683c50f321132004d15d1f5600fc19586e708e6002400b82b1002a0a8c28985ed257a471c16d821900fe1f3436084fd178a05cc243825100ad01fe2548ecb035d0156158805501824b2a02ac5ed0bf600f415880d7007e07bc1928055023a0454105807f0546085c0488cfb17ae348c67581cd2339015601f81ef064a00f40e585ed19d20ac40b78675178a059c0ae86c904b2015401d80cc80ab0cec19682b1007e0b2c07b842f0c5a0a1c32683f100aa0274290891684b309d40d58df9059507be957803d007e0d54954841904162f120eec25910d1069e60f82ed182d069605080b8830f39b43604133826607ba0a2c2290541036e07b80ef00c3018404e8276811b0a7406d832b064a07040468f090cbe00a408e8187242e355c73b863f23161b5c0a2418781b6038c0c341a182660c5a0c3c0db00520a74192832b039a023406e865f08f63c2401e80b916223b8c10b820b0e0a1b5c15c40db811a03742fd865f08e611ec784925f007e061c0a89261007e0d74588846d18b60d9405082f1160e2c3c06d8b09161e2c4c0d381a1034a0aac3ad8398811b497c04681dd007e0ddc0a88b1083bb497c046829d1e12197c01486dd0656047415981dd039a1b7423d82b99a76158466a42b3864a070436e8d571cee051214ec65f1e122dca14ac0dd05a9094e014825302ed099e06a84fe83a34c0c0e84241a43a)))) (q (q (q (ReplayFast.packedGroup 6 0x437410e4057801606041b6826d04de0e0401e8001046a1b141a584b70952097c15d83a121ba10241ce8902808b002c1bb81990116000402b8b3901aa011202bc00b06ee066402b400b830202b405180a70c7205bc04683db001649e41c08001061e039c0ce40ad81460f6c053863902de02341b58001007a0b4c1fc800b24f20672053c0a3007a000400c85d506de029c05183db001649e42e080d524c2015a053c0a300320f6c00592790b82000488280a71c5a0c3c02840a781460f6c00592790b820004045830f07c1028e588838117a2102a050c00102fd024e0008cad1d4e32d2044c03f007a00040448325023213640958f75017a19d486990d90d861b0414680df0299022601f803d00020c9408c84d9025602f4138835b0f2a0182041c011007a0004128828304f60a0410b80890c66047418f835b01060004046808f85fe0672044c01100020a0c319828104f6094403f835b01120bfc0bd40898022000431980838b4a074c73480ea80ff00048528353266209940f9407785fe0192028c21d24c20e04790400d83be00a42cc800d007e143c0bb8173071206a2006c029001a01dc01f400d80a214d4014800c80a301442b58029225d0146027807f22ea00a42cc865f0aee007c028407f874e094a028c04f22ea3aac01f80290a1e16c41a8822f00a23bba03cc0011a9901ce0088001011a037411086331e860a14852832080bf0004190405d8002349a02acc3f0c0a30ea029c04f0db901462998079014a029c27f834f2511013e0eb803f000203fc000803f03ae01340e3817302d20712026c04d1a5e341411d8be0809b0134123823c809b33f411f8bd8802705cc27e84f309ee0bc2006ced302e5000602681d7007e0de41b9804d06f2075c01f8001009e3cac1b84001800201340eb836280030134113800d03ae0de436686270ba218e40098001007e0e0410e840702de002c0508f09023242d4745808900a201744864051841e469412e4013809a089c31c85d10c4e1b341bc81d7007e00341c0821d080e05bc009800b0142006c1cd80fd172a426c07781db04b9013e026837903ae00fc02780190c2a17ec0288151071e40ec03f81cd007602ec12c405183d241540d1404f809a0de40eb803f1622054403f80bb1ba101360c0804f04a20134059800d00521b7436b85ed0d5233ec5eb8d1f19d608e4691404d809e01340298029030206b402886d721b2032a028c04f0302094402681ab035a00440fb81e500a202cc029800d00aa01cc1dd805f010645843028093011e337a049c605011e33bc5ed8b631c823be43c7408f878a2d143cf8b588107340c6788bdf1a6e026c0be8e4080e7013c0c08251009a07dc0f281cd016600340398d0319e22f7c6708b6701ca3904378890080e7013c0c08251009a07dc0f280b30aa6020c5ad8b5900e62d5a041c553009e0604128804d03ca0734059808319b2335c5e78605013603943994083809a0734014878f0af61cbc3c181170b35017e059805300520ea424786dd0dae0c942f683550746066a02accf317c2017c6458d41005e020a028c02900a2042475493231d4d014601486dd00a2023402788311e5617ec784815880a3013c795804d016601540f28d2100a20ce41284051809a013c02a8f2b0166320c0d6804d009e079c0f281cd0166023c01e81c100a2024c68c82711cfa0962049c04d009e079c0f281cd01660a2412c40558302013c02981c31e560134059808f001a00a412886790dae144c2f68291052618d41aa86b9064a3ecc10680a3083603c48d44051816600f400680290bf620e473e86d8809f013c08781810022013400680290dba1b5c02880551a423eb46638d1f0d5217ec0e68f091a36063c2f6871f1a461e043af4055801a02cc02685a500a3014c19280290dae0d540c080110166013c11080290dae014c19286dd009a00340288115023a00f410b918b03823aa40994051807a006c0f681c100721634099404f80a600a40898bc50dba1b5c8c58324809b014c04780e904e602cc00681810022046c0269027018217b431a832b053e33ec68f8b5d03c2084a026c18100a609cc014804d00aa1b72026c0e9007a060400880b3001a014c0668221042e082c05682730a2602d4027804d0126014494286bd052d02d6029808f016600340ed80b50656105a066c0110dc6094419580cc823700a408bc5fb0db903a60c080e904a21b8c02981ca81d303a4089c1a303d2042e086816e81d7265404e8a1081d3014c19540e78756099a066ccfb1a3e34845eb8ceb1f62346a064c13f062d030654280bf813a26d2059c0dd0cf1023e04780531f3a0c92047c0290dae1c7401e872680a700a436b8e3900a6023c04340ad80523f7436b408f80a602b401486d700ea00a4196808f015f02744db40ad80ea02744db8097854a268a03ac64b1eea069a029c03d00521b5c03a8053228e025c01486d7065a2a1c047d0cd1e7d014e097847302322dcc7ea84d9017a0f5c08d831d02ae014c047407580521b5c36e800d015a11ec32c865f030201d42f680ae815b00a45418a811eea192c54380b3085e02b2059c5030996146c3c487932442296a03ac02900ea2a0a057c011085e18d416283231a4901d687a8a8700ea296a048c1651bcd020e6908be101360cac19281cd03ee079417c8b6919c6) (ReplayFast.packedGroup 6 0x1146198015187500d6019805d0302017c02b8011001200040f28323242e0be4180863b006a302c61f8bcb183216dc08182d70e82084201ac05d00be079419180330302015c1818307000215cc4139237004a095c0028061006a0a2c0c580da80c30044002800900022e342098bb2806b00cc02e818100be015c0f29237004a1b8c12b8011001200040308b251bf637646f7804501ca00d2030c09b0826389c7478ef70075015e12b805680bf00cc0008d530216325a02bc011000a00240008dfd176e38ac62180431d21014600480011bc900ce02e8005001200040c080110066095c5b78cf71a9a2f9c685804381363e4c01dc09b01ed00de60a91b91c4d00ce0c080110c960014004800101a2335467b819d1a9a3a9c5f3830115ae0f22001c08905f200cc00140358dfe37da019d2d9037d00ae04d80270dfa46e2014c04306a100661678018804300240008035007d0016002801b80022f9a00bc00900020da400d40058012001400b803f0022088402e8d7b0012005c0088005044201740fe8021007e00f4195865f02a611cc8b28ecf02de098431e81ea8043002400b8011000a088401f800100ba35ec068401780020014004836901ba0004002800900f6038c000800500120da400b807b004207f400c402182420a5200bc0210022000400b8d4c80430014004800106d201ec09480e2803700441104017800a00242e580b9000201ec1584005802e000483681fb0076002c00880051e0215446858d4d1a8e16dc30286de802f00240008cf6800b41b40fb8004801740ec0504005801200047078de5044a00441108e6703f6398430280050dc61e7c72940059cce154c30281cd03ce00146e04009802e002481f801b001600fc028401b802e360c004c02b0012008405f801b0ca602ba00dc00b04a200441268001003500860148017001600440008033001200ac01480370c96197c23d809d065a017c02b802113d1015e196802b013a00dc325805f0cbe140c005803f007a015c05e8fef00c1017e26681850d1e26e202bc09d123500de043802a806719ec36190d90ae2424a00dc01b1d2100a6015809d005226cc015809d002e002c128803f000200cc19280931c9a192c04b806c806700ac04e800b007e01d404b80ae8057015c01b80330056005c0058011007e00041968503150e296c265865300be1a843e98f770a32146c53e842f07a5017e34690472561015e004800b007e2a1201bc00900160944008824d007e000432f91471d222a1400dcdb10aba310c71586050c02181c7468e931d0e0a1463e83450132006c0e683e51ad900ce00580c48057002c01f8029150600ac09d82f90012002c008824d007e000419280331cce383c7308605150900ae17c800b007e00ac4a980170016094401f803d000240fc54081191eea3a845b9805f0ae20b4a015c2f9002e002c128803f000211ec015903f0cbe451c73f807304aa3e6466d810f00c900ae005803f12a5005e015800b04a2093401f80010cbe02a401b805700ee2ce46568f9d061a085c1408355002e036a03bc00b04a200ac32f80370002023a02bc00100ee32d201bc02b0cbe0024005803f04a209340008093006e01946db827b0a6a191c3228283030e0a0403f8464806f002c12880011d4e0672015c00b007e0004141802b256e00dc08c8051864a017201bc00b007e094400086750d821a5416e90ff040100ae005803f049a020c1408009006600ac06d820306561a1c092402b807a00dc1a99330803700c4082400980a2015c7ba801b0bf6002c1288011049a00fc000832b064a07340e082f9010a00ac14182851fe2002c01f80011eea0c9495e832b0116002c10b824d007e00f400080db001209d4105816e8117002c126803f00024634030402b839a17ec31982030056389c6be8b971b760774714402b80562e1c6e68d6117fa210407291b68057022c0dd872d0e7a0aa40158b7d01ca2fe2015c55f0055022e6208bb5009203940dc402b805606ec5a6872b0e42467a042ce91188636c46e7808d26720a1438f8e930e5a06ea02bc0510036002c1288011049a00fc000805701160be405480a31c563a446d8855d010a0a1413e86331d26373c01581cf176e080c10940858002002c62182511b6200c40088e910aba2d0c1268e2b257a00fc63e83450132018405586fb0e46467c0e68d6d039e0cac0a980851b9e052c0e440a3a28e0274256408d98fa38ac1a28dcf009606e2045c01b00ae014400582190022093401f803d00020c8c19281a700e63d0c11685ed0d82168c0d7407380020d6c1388e7e80af002c01f816500ae40bc06340578a2a002c10c8011049a00fc01e800100520a0414280cf04fa034c81f863306560c942d185a70b3e0b3409b84e107720322028c65f00160044126800100a218cc13f82830036023410b8251007e015c085803d0336459431e82311fd6068202bc00b04a200fc93d80730649014600d808d0aca3bec000800b04a2325a022c65f1b160cac956832316e604bc1e88f0a803700cc00d800b04a20044126803f000218cc142827f03a6081c0c482128037002c008824d00020a0c01986328017002c00d818106ee052200dc18100ae0114005837705760ad4045866308aa0e04052821b21ba10240b7805109121a9c5d284b51d76006a045c5330ae2)) (q (ReplayFast.packedGroup 6 0x2406e8327019900be01f8035005e00ac2b6800904f2100c1cd83a500960adc018404b836e02ba018c037070a02fc01883c7010100fe0078403014100d6015803e805f00ac2b6802f1dea100c10f8037001200c405783c7082202042d680b8805f100c2b6802b006a087c017403589ea13c427e83fc805f00ac0148009006a03f40174035873e05a40b3840500b63c44029832709b603c40d98d9903fe0eb4053402f97a2028c200402b81ba0026026802b001200bc01a8001007f15b410f4035807e00bc23180cc805f002401f802f015603ec1428636805f0024313802f000100262e083dd006a00dc01f845f0012169c12d4035805e170401a83dc807f003c01f804d014a02ac06680b505b100fe052804b00c2013c11b8225002201d401f8dbf0157100c31186270155031e22d803681571174055803680ff014400383c500fd02d6072805e81070224096808a809f012c11f8060806b00d4041400187d6000401b400f81de23c400780ef009e23c2058c07309fa03fa04cc3af006d003e476801f001e005c8ba80b0801f026400788ec81330cdc075400f8a2e003a027c5170132003e00780ff066213f4027801b23f2140c08782408133145c063406782320082007c09906b2019c00781350042043c083409991660bf446d40678fca236c09882fd1165013e033864b013223ac7ba80d3009d026632a8067813203dc03380b50cbe03d408c8ea1034502d605a80998206034c04c410381de4ccc25040eb81d623c403e80ee81d703ac08183371165040e03e88f08067136c01b40258066009205dc033017502d601980b481ff00cc95440fd8066473207bc033064503c6019829481df00cc47240eb806622d2074c03314fd039e0198a8081c700cc54340df8066296a06dc03312a503560198a8281a700cc19540d180661b6a067c0331355032e019835a819300cc54440b380662a12047c0330dad00be0478bd1005e032423b8647016601ca064cbd11ade00ba059c4f30165023e5e88f090036043404740658662196403240918fae00da041c0ab0c4e000201bc083152601f404180371525020e0198a7c806f26b401b8a8f010600dc048824b110622140648976812340fc19d8a8f1eca2a52041c037010602441568a8f14ba429c5464083806e020c7bd80ca819b00cc36e802881971aa45368947106e20d4064c331055d020e01982f9064a0cc40274037866e26b201ac6210c46020c01a83c3006d031e01986d7018b0cc401440c189fa01ca05fc5330a75000600083c0809b000402640bb8002050a05cc001032502d600082048103000404040b3800205d2057c001181d02b60008d4a8157000473c40a980020bda053c0010f4d0296000852a8147000458140a180022e8204ec001189d026e0008ff48133000417240978002356a049c0010dd5023e0008c88811b00045fd408b8002309a044c0011845021e0008c6e810b00047224083800239c203fc0011a5101ee0008e6e80f300046e14077800230aa03ac00116ed01ce000817280db0004723406780023922032c0011a6101860008b4880bf00045ec405d8002318a02bc00119b901560008dbc80a300045af404f8002345a025c001172101160008c70808700045dd403f80022e2a01dc001183500de0008e74806b00045d34033809e00041ba40138002004a012c84b004900c60008bf0805f0004897402b800203fa014c0011a65009e00081d0804b06bc3634021800205da00ec0010319006e00081708033012c2be4017809e1b5200ac6510a0a1e32008c0011a5d002e0009130801300040338621148d001e0008d2c800b00041214003803a00060048003000a000c01f800106ee054400340018002002c01080028017000c01f8019071d000600d8003007e000402882251c1d001e050800b00520e3a002c22b002d000e0008be7000600cc00080051e12354a002c0010066354c0008d3b00020024071801100f6001c2ad8005072a026c67b40058002000c00480e3002201ec14e8005004e005c00383c5082637dc84c8de4800b000400480e3002201ec0028b7d00620182008c00500022dbc000818104ae3ea40c08007001200040158cf6800f038c03c4003800a002400081810022017c12b803500aa000c5d98dfb1c4e373401d81d500921bec37b85bf1de214b40de400380aa00d4019805d0302017c02b82570012000400186e3246e485c01780250c82001c0728015164636d46e280450136108c6e540158302017c12b803500aa00cc02e80030dc600bc02b9237004a485c3208007001200040218015164a0112003c009032200046ec8ca31c3a36ec702809b1dd20e2c0248103000d000e12b8009000207e4001802f004e01946ec80371dd10196004800101ca00546da8dcb1b8a026c2114015801200040218def002a37da021c027082500be0028009000200ba001c00500120004001802f971a2d4c01784128007095c00080031a1500de00080091bb2004437b8ef1006d000e0fc80090002000c0218df68007039402b80090002154c3028003008636d2001c0270356095c00286090776000c85d4055806a060402f825700220174002800900022d346058c3f182a2ff40ea806503f201540ca8c3a80cb060402f8257000230540028b4d006a2ff40088c3f160a00cc02e80570dc6) (ReplayFast.packedGroup 5 0x4005867e8003003400c800b007a001c01389b1006e00044db8021021e3ae4217800f01ba010c025881d131900de01e8036804f009c010810f007a001c0068019024e1ec43ab9242804f00f401b80010042043c01b800701ce02a4006801900e6009c01d842f0dc900ee85e8049080e0b2401d8393009605ac0744037806e009a020c33100160064020804d123605844db8809101a0aba026c041003247bc975895e8083019c00c800b007e130488a90a7136d00fe0058127136100e65e280fe8033002c4d9847101a90026153833d0e3221ac1b3874d1db20b447b580b700122aac54c85f7013242a2004c33d054e0d9c3a68ed91ed602dc16887451e66057c435817905f240ac09e80e101b2031c61780cb153a17dc04c842a800b002419e8019000a00d60878020800b001404a815f05dd001625f84d1000a149200cc01908ce002600c800b13660be409d802101520024008c0451dba1494204840700660b0c020803480130bbc0b480210016202c02583330012173401c801102ba0f6c01f838f0175006628b801880030cd4000404b8016027c059400f8202003a024c0f9001d0116231800e8087088c007403f80e2003a01dc0c3001d00de037800e802b131400a403587760ea2018c39b006d00be1cf8036805b0e7401b402b876600da014c5090191009633f80da8033014c0624013864e003a004c3330001001e05e800e800b00dc234800e80030014009805f0002025a002c005000300bc0048001000e00fa000c009000203c40f8803a800f10bc0048299033e001c2e5800104921cec3d5805100620234024802f011200b406b80f3008600640458083078a076403486ef0e5a46bc3064019801207d41c74001801201440188019079a00bc0048001004a03c40f8805500da3204042402581ae03cc0438045173e017200cc051006203640078019004a013402b80d90e5202b2012c3cd001100660038009056e3552003c051006200bc01280090022026c0158035005201fc003808900f201ec02780d70e51001e00c80d70096001c5cf80568097022c640808c803303c4137826d009601dc021808b011a17f400c404b84da003c02580d91902017201ac02f004a000404d800900b600dc234803480b70094026404f801e03641368086809b00bc03f404b801e03641368044804b0024012862f0051009600481f501e200bc01281f50b6216ac23484db1e35009604d800903ea09ac2b4819700521a1c0689293004900c600482690062026a01fc3cd000100c600481e3071d00be02f802f001200c401ac00f04da0272017c02f002208cc5f54019839a006435480d08063))) (q (q (ReplayFast.packedGroup 4 0x45d412580188023002c2fd80170002038c06780c90042043c28580e722ea3f1c00c40078016033a001c02900160004009880b136e00c400882a7002a009c001801b09f6059c011859100c6110430880070f65008e01980c7080e00ac0178022804f000408783310ca601ac9864015936e006401b80208023002c00989b7006200a40088019006e00e2008c0450152008476e8407002226c41c983330029004e01485fb00fa009c00982a70059009e029802700e500b600081230122018c0164031806200d201bc00109a6494c1278788806b173406080a90042004407f4031800200a42e5800b012601f4010810f209626c40188331022100b608f80ed153900ae016867b0a2604e40158edb097a11dc14d40298016033c0148019006a038c00080371dba011402c80c6806f043c07180e70d5a1df4376810f203e000201ac02906860062014c00101c6134c00580cf0bf6145c28180530a3a1e247c4800d0036009e27e907e801b0efc00040078e221d9c24e40018002001c0068018800f001c0004025805226e2003c0670cbe001c032803f000f019c073803522b500064af80db000e0064281824b12c226143c38f5301b6001c02089450002012c9778f54801f007c025400181b60004003801880030cc42818fef0001001e19b80248003) (ReplayFast.packedGroup 3 0x26003800314ce0024003800314ce003600f80408013000402580050082145c00480008007003400c801f0005003600785170161000e00780030095001e00380e3001e0044001804b003e006400689848023005400c80e301be0cdc0678091003e012c28680010cde16448789013008a0ef476e80e6801f002c0088017001e0094025808f002600647b2833b01ba0072007c011001d005e008804b003e038c064800109a643f400c40158a06038c000800b019e0f8c006c7891f1200340104013936e217c4318047000100462fd80170002002c008801310c6217c4db80471561004e005807d1372008408790231362)) (q (ReplayFast.packedGroup 1 0x1f40044001800e00040068003000900060018001000b002c4d14001809600040038009000a43c4003809100810026001800714ce01040048337136d) (ReplayFast.packedGroup 0 0x70002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24874 : (runProg 6 (evenMask 217) (s24874,get4 s24874 0) p24874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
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
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h62 h64 h70 h78 h80 h87 h90 h93 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24874 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4082,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1034,(R (R Z5367 u29 29) u93 93),Z1034,Z1034⟩,⟨(R u102 Z1975 102),(R (R Z6961 u28 28) u70 70),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2844,Z7634,Z2844,Z2844⟩⟩,⟨⟨Z181,(R Z4612 u124 124),Z181,Z181⟩,⟨(R u87 Z1188 87),(R (R Z5711 u29 29) u93 93),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2177,(R (R Z7175 u16 16) u80 80),Z2177,Z2177⟩,⟨(R Z3073 u64 64),Z7821,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4869,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1388,(R (R Z6064 u28 28) u70 70),Z1388,Z1388⟩,⟨(R u45 Z2330 45),(R (R Z7337 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3382⟩,⟨⟨(R Z749 u16 16),Z5043,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1673,(R Z6796 u28 28),Z1673,Z1673⟩,⟨(R u113 Z2603 113),Z7435,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4325 u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1096,Z5402,Z1096,Z1096⟩,⟨Z2032,(R (R (R Z7000 u28 28) u64 64) u70 70),Z2032,Z2032⟩,⟨Z2877,Z7680,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z232 65),Z4741,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1218,(R (R Z5739 u29 29) u93 93),Z1218,Z1218⟩,⟨(R u43 Z2225 43),Z7236,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R u62 Z3181 62) u64 64)⟩,⟨⟨Z512,Z4930,Z512,Z512⟩,⟨(R Z1460 u90 90),(R Z6364 u28 28),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7358 u16 16) u28 28) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3489⟩,⟨⟨(R u26 Z894 26),Z5221,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1772,Z6849,Z1772,Z1772⟩,⟨Z2664,Z7469,Z2664,Z2664⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4512,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1112,(R (R (R Z5461 u29 29) u93 93) u124 124),Z1112,Z1112⟩,⟨Z2068,(R (R Z7035 u64 64) u70 70),Z2068,Z2068⟩,⟨(R u113 Z2928 113),Z7725,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u87 Z332 87),Z4783,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1238,Z5770,Z1238,Z1238⟩,⟨(R u43 Z2243 43),(R (R Z7294 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3258⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4963 u124 124),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1582,(R Z6710 u64 64),Z1582,Z1582⟩,⟨(R u113 Z2514 113),(R (R Z7388 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3557⟩,⟨⟨(R u87 Z967 87),Z5272,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1849,(R (R (R Z6901 u16 16) u70 70) u80 80),Z1849,Z1849⟩,⟨(R u113 Z2714 113),(R (R Z7530 u28 28) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3863⟩⟩,⟨⟨⟨Z158,(R (R (R Z4542 u29 29) u93 93) u124 124),Z158,Z158⟩,⟨(R Z1144 u70 70),(R (R Z5657 u29 29) u93 93),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R u102 Z2089 102),Z7079,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7762 u28 28) u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z360,(R Z4846 u124 124),Z360,Z360⟩,⟨(R (R Z1305 u90 90) u93 93),Z5807,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R Z2294 u124 124),(R (R Z7315 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3321⟩,⟨⟨(R u45 Z631 45),(R (R Z5011 u29 29) u93 93),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z6771 u16 16) u80 80),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2532 49),(R Z7410 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3641⟩,⟨⟨Z1008,(R Z5300 u124 124),Z1008,Z1008⟩,⟨Z1879,(R (R (R Z6928 u16 16) u70 70) u80 80),Z1879,Z1879⟩,⟨(R Z2809 u23 23),(R Z7593 u28 28),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4209 u29 29) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1038,(R (R Z5372 u29 29) u93 93),Z1038,Z1038⟩,⟨(R (R u102 (R Z1993 u70 70) 102) u110 110),(R Z6967 u70 70),(R (R u102 (R Z1993 u70 70) 102) u110 110),(R (R u102 (R Z1993 u70 70) 102) u110 110)⟩,⟨Z2859,(R Z7647 u28 28),Z2859,Z2859⟩⟩,⟨⟨Z187,Z4676,Z187,Z187⟩,⟨(R u87 Z1192 87),(R (R Z5716 u29 29) u93 93),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2201,(R (R Z7179 u16 16) u80 80),Z2201,Z2201⟩,⟨(R (R Z3077 u28 28) u64 64),Z7843,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4886 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,(R (R Z6236 u16 16) u80 80),Z1395,Z1395⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7341 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3397⟩,⟨⟨(R Z774 u80 80),Z5053,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1677 u80 80),(R Z6808 u28 28),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2614 113),(R Z7447 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4358 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1100,Z5408,Z1100,Z1100⟩,⟨Z2046,(R Z7005 u70 70),Z2046,Z2046⟩,⟨Z2881,(R Z7686 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R Z244 u70 70),Z4747,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1224 u23 23),(R (R (R Z5744 u29 29) u93 93) u124 124),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u107 Z2229 107),Z7246,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3211⟩,⟨⟨(R u107 Z542 107),Z4936,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1464 u124 124),(R Z6492 u64 64),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R Z7363 u16 16) u80 80),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3498⟩,⟨⟨Z906,Z5257,Z906,Z906⟩,⟨Z1781,(R Z6862 u64 64),Z1781,Z1781⟩,⟨(R Z2675 u124 124),Z7480,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4520 u29 29) u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1121,(R Z5478 u124 124),Z1121,Z1121⟩,⟨(R u102 Z2076 102),(R (R Z7053 u16 16) u80 80),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2942,(R Z7739 u28 28),Z2942,Z2942⟩⟩,⟨⟨(R u87 Z336 87),Z4793,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1242,(R Z5776 u124 124),Z1242,Z1242⟩,⟨(R u43 Z2247 43),(R (R Z7298 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3263⟩,⟨⟨Z594,Z4995,Z594,Z594⟩,⟨Z1604,(R Z6722 u70 70),Z1604,Z1604⟩,⟨(R u113 Z2518 113),(R (R Z7392 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3609⟩,⟨⟨(R u87 Z979 87),Z5278,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1858,(R Z6913 u70 70),Z1858,Z1858⟩,⟨Z2731,Z7558,Z2731,Z2731⟩,Z3873⟩⟩,⟨⟨⟨Z164,(R (R Z4552 u29 29) u93 93),Z164,Z164⟩,⟨(R u87 Z1175 87),(R (R Z5662 u29 29) u93 93),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2093,(R Z7117 u64 64),Z2093,Z2093⟩,⟨(R u43 Z3002 43),(R (R Z7767 u28 28) u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z369,(R (R Z4852 u29 29) u93 93),Z369,Z369⟩,⟨(R u26 Z1315 26),Z5842,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 Z2306 45),(R (R Z7321 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3335⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5017,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R Z6775 u16 16) u80 80),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2552 113),Z7417,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3680⟩,⟨⟨Z1019,Z5309,Z1019,Z1019⟩,⟨Z1885,(R Z6933 u70 70),Z1885,Z1885⟩,⟨(R u87 Z2820 87),Z7600,(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4214,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1064 u23 23) u29 29),Z5378,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2017,(R Z6978 u70 70),Z2017,Z2017⟩,⟨(R Z2866 u64 64),Z7654,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z191,Z4696,Z191,Z191⟩,⟨(R u87 Z1196 87),(R (R Z5721 u29 29) u93 93),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2205,Z7191,Z2205,Z2205⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7851 u64 64),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4898 u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1408,(R (R Z6265 u16 16) u80 80),Z1408,Z1408⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7347 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3437⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5199,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6820,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2645,(R (R Z7452 u28 28) u64 64),Z2645,Z2645⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4472 u29 29) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1104,(R Z5451 u124 124),Z1104,Z1104⟩,⟨Z2054,(R (R Z7015 u64 64) u70 70),Z2054,Z2054⟩,⟨Z2886,(R Z7692 u28 28),Z2886,Z2886⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4769,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u87 Z1230 87),(R (R (R Z5751 u29 29) u93 93) u124 124),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u107 Z2234 107),(R Z7253 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u107 Z551 107),Z4946,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z6556 u28 28),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u113 Z2506 113),(R (R Z7368 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3517⟩,⟨⟨(R Z931 u90 90),(R (R Z5262 u29 29) u93 93),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u107 Z1818 107),Z6875,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2679 u124 124),(R Z7488 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4532 u29 29) u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1126,Z5493,Z1126,Z1126⟩,⟨Z2080,(R (R Z7061 u16 16) u80 80),Z2080,Z2080⟩,⟨(R u62 Z2958 62),(R Z7752 u28 28),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u87 Z345 87),Z4804,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1246,Z5782,Z1246,Z1246⟩,⟨(R u43 Z2251 43),(R (R Z7304 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3310⟩,⟨⟨Z607,Z5001,Z607,Z607⟩,⟨Z1608,(R Z6747 u64 64),Z1608,Z1608⟩,⟨Z2522,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2522,Z2522⟩,Z3616⟩,⟨⟨Z992,(R Z5282 u124 124),Z992,Z992⟩,⟨Z1866,(R (R (R Z6919 u16 16) u70 70) u80 80),Z1866,Z1866⟩,⟨(R u102 Z2763 102),(R Z7568 u28 28),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3877⟩⟩,⟨⟨⟨Z173,Z4572,Z173,Z173⟩,⟨(R u87 Z1179 87),Z5679,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7140,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3016 43),(R Z7781 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z386,(R (R (R Z4856 u29 29) u93 93) u124 124),Z386,Z386⟩,⟨(R u26 Z1325 26),Z5856,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 Z2320 109),(R (R Z7327 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3353⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z5023,(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1656,Z6779,Z1656,Z1656⟩,⟨(R u113 Z2556 113),(R Z7422 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3691⟩,⟨⟨Z1026,(R (R Z5352 u29 29) u93 93),Z1026,Z1026⟩,⟨Z1889,(R Z6940 u70 70),Z1889,Z1889⟩,⟨(R u87 Z2828 87),Z7618,(R u87 Z2828 87),(R u87 Z2828 87)⟩,(R Z4039 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4270 u29 29) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1072 87),Z5385,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2022,(R (R Z6991 u64 64) u70 70),Z2022,Z2022⟩,⟨Z2870,(R Z7666 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z195 1),Z4735,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1201,(R (R Z5733 u29 29) u93 93),Z1201,Z1201⟩,⟨(R u43 Z2221 43),(R Z7201 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R (R Z3153 u93 93) u126 126)⟩,⟨⟨(R u78 Z498 78),Z4922,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1444,(R Z6312 u28 28),Z1444,Z1444⟩,⟨(R Z2456 u64 64),(R (R (R Z7354 u16 16) u28 28) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3464⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5207,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1756 u38 38),(R Z6843 u28 28),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2649,Z7457,Z2649,Z2649⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4492,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,(R (R Z5457 u29 29) u93 93),Z1108,Z1108⟩,⟨Z2058,(R Z7029 u70 70),Z2058,Z2058⟩,⟨Z2892,Z7703,Z2892,Z2892⟩⟩,⟨⟨Z309,Z4777,Z309,Z309⟩,⟨(R u87 Z1234 87),Z5757,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2239 107),(R Z7271 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3241⟩,⟨⟨(R u107 Z558 107),(R (R Z4955 u29 29) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R Z6568 u28 28) u64 64),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u113 Z2510 113),(R (R Z7381 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3525⟩,⟨⟨(R Z957 u23 23),(R (R Z5267 u29 29) u93 93),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1833,(R (R (R Z6885 u16 16) u70 70) u80 80),Z1833,Z1833⟩,⟨(R u49 Z2694 49),Z7507,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4536 u29 29) u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1134,(R Z5507 u124 124),Z1134,Z1134⟩,⟨Z2085,(R (R Z7066 u16 16) u80 80),Z2085,Z2085⟩,⟨(R u62 (R u26 Z2965 26) 62),(R (R Z7758 u28 28) u64 64),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨Z354,Z4812,Z354,Z354⟩,⟨Z1296,Z5801,Z1296,Z1296⟩,⟨(R u107 Z2272 107),(R (R Z7308 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3314 u126 126)⟩,⟨⟨(R Z614 u80 80),(R (R Z5006 u29 29) u93 93),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u87 Z1618 87),(R (R Z6766 u16 16) u80 80),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2527 49),Z7402,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3632⟩,⟨⟨Z999,Z5294,Z999,Z999⟩,⟨Z1873,(R (R (R Z6923 u16 16) u70 70) u80 80),Z1873,Z1873⟩,⟨(R u102 Z2779 102),(R Z7577 u64 64),(R u102 Z2779 102),(R u102 Z2779 102)⟩,Z3882⟩⟩,⟨⟨⟨Z177,Z4586,Z177,Z177⟩,⟨(R u87 Z1184 87),(R Z5695 u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7161,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3042 107),(R Z7790 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4863,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1360,(R (R (R Z6038 u16 16) u70 70) u80 80),Z1360,Z1360⟩,⟨(R u109 Z2325 109),(R (R Z7332 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3373⟩,⟨⟨Z724,Z5038,Z724,Z724⟩,⟨Z1664,Z6788,Z1664,Z1664⟩,⟨(R u49 Z2576 49),Z7430,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3712⟩,⟨⟨Z1030,(R Z5360 u124 124),Z1030,Z1030⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R Z6945 u64 64) u70 70),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2834,Z7628,Z2834,Z2834⟩,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4104,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1035,(R (R Z5368 u29 29) u93 93),Z1035,Z1035⟩,⟨(R u102 Z1981 102),(R Z6962 u70 70),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2847,Z7641,Z2847,Z2847⟩⟩,⟨⟨Z184,Z4617,Z184,Z184⟩,⟨(R u87 Z1189 87),(R (R Z5712 u29 29) u93 93),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2178,(R (R Z7176 u16 16) u80 80),Z2178,Z2178⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7832 u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4870,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1391,(R Z6066 u70 70),Z1391,Z1391⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7338 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3392⟩,⟨⟨Z750,(R Z5044 u124 124),Z750,Z750⟩,⟨(R Z1674 u80 80),Z6801,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2604 113),Z7442,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4326 u29 29) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1097,Z5403,Z1097,Z1097⟩,⟨Z2041,(R Z7002 u70 70),Z2041,Z2041⟩,⟨Z2878,(R Z7681 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z233 65),Z4742,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1219,(R (R (R Z5740 u29 29) u93 93) u124 124),Z1219,Z1219⟩,⟨(R u107 Z2226 107),(R Z7237 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R u62 Z3182 62) u64 64)⟩,⟨⟨(R u43 Z519 43),Z4931,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z6400 u64 64),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R Z2482 u110 110),(R (R (R Z7359 u16 16) u28 28) u80 80),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3491⟩,⟨⟨(R u26 Z897 26),(R (R Z5247 u29 29) u93 93),(R u26 Z897 26),(R u26 Z897 26)⟩,⟨(R u102 Z1774 102),Z6850,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2667,Z7471,Z2667,Z2667⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4514 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1113,(R (R Z5463 u29 29) u93 93),Z1113,Z1113⟩,⟨Z2069,(R (R Z7036 u64 64) u70 70),Z2069,Z2069⟩,⟨(R u113 Z2930 113),(R Z7732 u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z333,Z4789,Z333,Z333⟩,⟨Z1239,(R Z5771 u124 124),Z1239,Z1239⟩,⟨(R u43 Z2244 43),(R (R Z7295 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3260⟩,⟨⟨(R Z589 u28 28),Z4965,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1591,(R Z6712 u64 64),Z1591,Z1591⟩,⟨(R u113 Z2515 113),(R (R Z7389 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3566⟩,⟨⟨(R u87 Z968 87),Z5273,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1850,(R Z6902 u70 70),Z1850,Z1850⟩,⟨(R u113 Z2720 113),Z7532,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3864⟩⟩,⟨⟨⟨Z159,(R (R (R Z4543 u29 29) u93 93) u124 124),Z159,Z159⟩,⟨(R Z1145 u70 70),(R (R Z5658 u29 29) u93 93),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u102 Z2090 102),Z7086,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7763 u28 28),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z363,Z4848,Z363,Z363⟩,⟨(R u26 Z1312 26),(R Z5811 u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u45 Z2299 45),(R (R Z7316 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3322⟩,⟨⟨(R u45 Z633 45),Z5012,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z6772 u16 16) u80 80),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2549 113),Z7411,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3654⟩,⟨⟨Z1016,Z5302,Z1016,Z1016⟩,⟨Z1880,(R (R (R Z6929 u16 16) u70 70) u80 80),Z1880,Z1880⟩,⟨(R Z2810 u23 23),(R Z7595 u28 28),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4210 u29 29) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1039,Z5373,Z1039,Z1039⟩,⟨(R (R u102 (R Z1994 u70 70) 102) u110 110),(R (R Z6970 u64 64) u70 70),(R (R u102 (R Z1994 u70 70) 102) u110 110),(R (R u102 (R Z1994 u70 70) 102) u110 110)⟩,⟨(R Z2861 u64 64),(R Z7648 u28 28),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z188,(R Z4681 u124 124),Z188,Z188⟩,⟨(R u87 Z1193 87),(R (R Z5718 u29 29) u93 93),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2202 u110 110),(R (R Z7184 u16 16) u80 80),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7844,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4888,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1398,(R (R Z6242 u16 16) u80 80),Z1398,Z1398⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3432⟩,⟨⟨(R Z775 u80 80),(R Z5055 u124 124),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6809,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2616 113),(R Z7448 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4360 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1101,Z5414,Z1101,Z1101⟩,⟨Z2047,(R Z7006 u70 70),Z2047,Z2047⟩,⟨Z2882,(R Z7687 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R Z268 u14 14),(R Z4748 u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1226 u23 23),(R (R Z5746 u29 29) u93 93),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2230 107),(R Z7247 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u107 Z545 107),(R (R Z4941 u29 29) u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z6494 u28 28),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R Z2486 u80 80),(R (R Z7364 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3500⟩,⟨⟨Z921,(R (R Z5258 u29 29) u93 93),Z921,Z921⟩,⟨Z1784,Z6869,Z1784,Z1784⟩,⟨(R Z2676 u124 124),Z7481,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4526 u29 29) u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1122,Z5488,Z1122,Z1122⟩,⟨(R u102 Z2077 102),(R (R Z7056 u16 16) u80 80),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2946,(R (R Z7740 u28 28) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u87 Z340 87),(R Z4796 u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1243,Z5778,Z1243,Z1243⟩,⟨(R u43 Z2248 43),(R (R Z7301 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3298⟩,⟨⟨Z599,Z4996,Z599,Z599⟩,⟨Z1605,(R Z6729 u70 70),Z1605,Z1605⟩,⟨(R u113 Z2519 113),(R (R Z7393 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3613⟩,⟨⟨Z986,Z5279,Z986,Z986⟩,⟨Z1859,(R (R Z6916 u64 64) u70 70),Z1859,Z1859⟩,⟨Z2734,(R Z7560 u64 64),Z2734,Z2734⟩,Z3874⟩⟩,⟨⟨⟨Z166,Z4554,Z166,Z166⟩,⟨(R u87 Z1176 87),(R Z5669 u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2094,(R Z7132 u28 28),Z2094,Z2094⟩,⟨(R u43 Z3005 43),(R (R Z7768 u28 28) u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z372,(R (R Z4853 u29 29) u93 93),Z372,Z372⟩,⟨(R u26 Z1316 26),(R Z5847 u124 124),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 Z2309 45),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3337⟩,⟨⟨(R u109 Z659 109),(R Z5018 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1652,(R (R Z6776 u16 16) u80 80),Z1652,Z1652⟩,⟨(R u113 Z2553 113),Z7418,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3683⟩,⟨⟨Z1023,(R Z5311 u124 124),Z1023,Z1023⟩,⟨Z1886,(R Z6934 u70 70),Z1886,Z1886⟩,⟨Z2821,Z7601,Z2821,Z2821⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4220,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1065 u23 23),(R Z5379 u124 124),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2018,(R Z6980 u70 70),Z2018,Z2018⟩,⟨Z2867,Z7656,Z2867,Z2867⟩⟩,⟨⟨Z192,(R Z4700 u124 124),Z192,Z192⟩,⟨(R u87 Z1197 87),(R (R (R Z5722 u29 29) u93 93) u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2206 u110 110),(R Z7192 u28 28),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7852 u64 64),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R u78 Z486 78),Z4900,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1409,(R (R Z6268 u16 16) u80 80),Z1409,Z1409⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7351 u16 16) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3439⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5203,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1731,Z6824,Z1731,Z1731⟩,⟨Z2646,Z7453,Z2646,Z2646⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4474,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,Z5453,Z1105,Z1105⟩,⟨Z2055,(R (R Z7021 u64 64) u70 70),Z2055,Z2055⟩,⟨Z2888,(R Z7693 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R (R Z4773 u29 29) u93 93),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u87 Z1231 87),Z5754,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u107 Z2235 107),(R Z7255 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3237⟩,⟨⟨(R u107 Z554 107),Z4947,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u62 Z1534 62),(R Z6561 u28 28),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u113 Z2507 113),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3519⟩,⟨⟨Z932,(R (R Z5263 u29 29) u93 93),Z932,Z932⟩,⟨(R u107 Z1819 107),(R Z6880 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2680 u124 124),Z7490,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4533 u29 29) u93 93),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1128,(R Z5496 u124 124),Z1128,Z1128⟩,⟨Z2081,(R (R Z7062 u16 16) u80 80),Z2081,Z2081⟩,⟨(R u62 (R u26 Z2959 26) 62),(R (R Z7753 u28 28) u64 64),(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨(R u87 Z346 87),Z4806,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1247,(R Z5783 u124 124),Z1247,Z1247⟩,⟨(R u43 Z2252 43),(R (R Z7305 u16 16) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z611,(R (R Z5002 u29 29) u93 93),Z611,Z611⟩,⟨(R u87 Z1615 87),(R Z6763 u64 64),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2523 49),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3618⟩,⟨⟨Z993,Z5284,Z993,Z993⟩,⟨Z1867,(R (R (R Z6920 u16 16) u70 70) u80 80),Z1867,Z1867⟩,⟨(R u102 Z2770 102),Z7569,(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3878⟩⟩,⟨⟨⟨Z174,Z4574,Z174,Z174⟩,⟨(R u87 Z1180 87),(R Z5690 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7144 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3018 43),Z7782,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z389,(R (R Z4858 u29 29) u93 93),Z389,Z389⟩,⟨(R u26 Z1326 26),(R Z5857 u124 124),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 Z2321 109),(R (R Z7328 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3357⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),Z5025,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨Z1658,Z6781,Z1658,Z1658⟩,⟨(R u113 Z2557 113),(R Z7424 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3707⟩,⟨⟨Z1027,Z5354,Z1027,Z1027⟩,⟨Z1890,(R Z6941 u70 70),Z1890,Z1890⟩,⟨(R u87 Z2831 87),Z7624,(R u87 Z2831 87),(R u87 Z2831 87)⟩,(R Z4040 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4280,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1084 87),(R Z5387 u124 124),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2026,(R (R Z6992 u28 28) u70 70),Z2026,Z2026⟩,⟨Z2871,Z7671,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z200 1),Z4736,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1214,(R (R Z5734 u29 29) u93 93),Z1214,Z1214⟩,⟨(R u43 Z2222 43),(R Z7217 u28 28),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u62 Z3176 62)⟩,⟨⟨Z500,(R (R Z4926 u29 29) u93 93),Z500,Z500⟩,⟨Z1445,Z6314,Z1445,Z1445⟩,⟨(R Z2457 u16 16),(R (R (R Z7355 u16 16) u28 28) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5211 u29 29) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1768 102),(R Z6844 u28 28),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2651,Z7459,Z2651,Z2651⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4496,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1109,(R (R Z5458 u29 29) u93 93),Z1109,Z1109⟩,⟨Z2059,(R (R Z7030 u64 64) u70 70),Z2059,Z2059⟩,⟨Z2893,(R Z7704 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z325 u23 23),Z4779,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1235 87),(R Z5758 u124 124),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u107 Z2240 107),(R Z7282 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3242⟩,⟨⟨Z565,Z4957,Z565,Z565⟩,⟨Z1572,(R Z6652 u64 64),Z1572,Z1572⟩,⟨(R u113 Z2511 113),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3528⟩,⟨⟨(R Z958 u23 23),Z5268,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1837,(R Z6892 u70 70),Z1837,Z1837⟩,⟨(R u113 Z2708 113),(R Z7511 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4538 u29 29) u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1136,(R (R Z5653 u29 29) u93 93),Z1136,Z1136⟩,⟨(R u102 Z2086 102),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7759 u28 28),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z356,(R (R Z4838 u29 29) u93 93),Z356,Z356⟩,⟨(R (R Z1301 u90 90) u93 93),Z5802,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u107 Z2273 107),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3315 u124 124)⟩,⟨⟨(R Z616 u80 80),(R (R Z5007 u29 29) u93 93),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1621 u93 93),(R (R Z6767 u16 16) u80 80),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2528 49),Z7405,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3633⟩,⟨⟨Z1001,(R Z5295 u124 124),Z1001,Z1001⟩,⟨Z1875,(R (R (R Z6925 u16 16) u70 70) u80 80),Z1875,Z1875⟩,⟨(R Z2782 u126 126),(R Z7578 u28 28),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3883⟩⟩,⟨⟨⟨Z178,Z4602,Z178,Z178⟩,⟨(R u87 Z1185 87),Z5697,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2155,Z7163,Z2155,Z2155⟩,⟨(R u107 Z3044 107),(R Z7795 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z402 u70 70),Z4864,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1371,(R (R (R Z6040 u16 16) u70 70) u80 80),Z1371,Z1371⟩,⟨(R u109 Z2326 109),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3375⟩,⟨⟨(R Z746 u16 16),(R Z5039 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1666,Z6790,Z1666,Z1666⟩,⟨(R u49 Z2579 49),Z7432,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3713⟩,⟨⟨Z1031,Z5362,Z1031,Z1031⟩,⟨(R u109 Z1931 109),(R Z6950 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2840,(R Z7629 u64 64),Z2840,Z2840⟩,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4110 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1036,(R (R Z5369 u29 29) u93 93),Z1036,Z1036⟩,⟨(R (R u102 Z1990 102) u110 110),(R Z6965 u70 70),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2853,(R Z7642 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z185,Z4619,Z185,Z185⟩,⟨(R u87 Z1190 87),(R (R Z5713 u29 29) u93 93),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2179,(R (R Z7177 u16 16) u80 80),Z2179,Z2179⟩,⟨(R (R Z3075 u28 28) u64 64),Z7833,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4873 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,(R (R Z6100 u64 64) u70 70),Z1392,Z1392⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7339 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3394⟩,⟨⟨(R Z772 u80 80),Z5050,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1675 u80 80),Z6803,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2605 113),(R Z7443 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3758⟩⟩,⟨⟨⟨Z35,(R (R Z4327 u29 29) u93 93),Z35,Z35⟩,⟨Z1098,Z5404,Z1098,Z1098⟩,⟨Z2043,(R Z7003 u70 70),Z2043,Z2043⟩,⟨Z2879,Z7683,Z2879,Z2879⟩⟩,⟨⟨(R u65 Z237 65),Z4744,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1220,(R (R Z5742 u29 29) u93 93),Z1220,Z1220⟩,⟨(R u107 Z2227 107),(R Z7238 u28 28),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u62 Z3183 62)⟩,⟨⟨(R u43 Z522 43),Z4933,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z6448 u64 64),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R (R Z7360 u16 16) u28 28) u80 80),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3495⟩,⟨⟨(R u26 Z900 26),Z5248,(R u26 Z900 26),(R u26 Z900 26)⟩,⟨(R u102 Z1775 102),Z6851,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2670,Z7474,Z2670,Z2670⟩,Z3818⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z4516 u29 29) u93 93),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1114,Z5476,Z1114,Z1114⟩,⟨(R Z2072 u38 38),(R (R Z7037 u16 16) u80 80),(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨(R u113 Z2934 113),(R Z7734 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u87 Z334 87),Z4790,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1240,Z5773,Z1240,Z1240⟩,⟨(R u43 Z2245 43),(R (R Z7296 u16 16) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3261⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4991 u29 29) u93 93),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1598 u23 23) u29 29),(R (R (R Z6715 u16 16) u70 70) u80 80),(R (R Z1598 u23 23) u29 29),(R (R Z1598 u23 23) u29 29)⟩,⟨(R u113 Z2516 113),(R (R Z7390 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3572⟩,⟨⟨(R u87 Z969 87),(R Z5274 u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1853,(R Z6905 u70 70),Z1853,Z1853⟩,⟨(R u113 Z2725 113),(R Z7551 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3866⟩⟩,⟨⟨⟨Z160,(R (R (R Z4544 u29 29) u93 93) u124 124),Z160,Z160⟩,⟨(R Z1146 u70 70),(R (R Z5659 u29 29) u93 93),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u102 Z2091 102),Z7090,(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7764 u28 28),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z365,(R (R Z4849 u29 29) u93 93),Z365,Z365⟩,⟨(R u26 Z1313 26),Z5813,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u45 Z2300 45),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3325⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5014,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z6773 u16 16) u80 80),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R Z7413 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3656⟩,⟨⟨Z1017,Z5306,Z1017,Z1017⟩,⟨Z1882,(R (R (R Z6930 u16 16) u70 70) u80 80),Z1882,Z1882⟩,⟨(R u87 Z2817 87),(R (R Z7596 u28 28) u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩,(R (R Z4006 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4211 u29 29) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1040,Z5376,Z1040,Z1040⟩,⟨(R (R u102 (R Z1995 u70 70) 102) u110 110),(R (R Z6972 u28 28) u70 70),(R (R u102 (R Z1995 u70 70) 102) u110 110),(R (R u102 (R Z1995 u70 70) 102) u110 110)⟩,⟨(R Z2864 u64 64),(R Z7650 u28 28),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z189,(R Z4683 u124 124),Z189,Z189⟩,⟨(R u87 Z1194 87),(R (R Z5719 u29 29) u93 93),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2203 u110 110),(R (R Z7186 u16 16) u80 80),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3105,(R Z7848 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z449 65),(R Z4891 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1399,(R (R Z6246 u16 16) u80 80),Z1399,Z1399⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3433⟩,⟨⟨Z776,(R (R Z5197 u29 29) u93 93),Z776,Z776⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6817 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2617 113),(R Z7449 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4366,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1102,(R (R Z5443 u29 29) u93 93),Z1102,Z1102⟩,⟨Z2048,(R (R Z7008 u64 64) u70 70),Z2048,Z2048⟩,⟨Z2883,(R Z7688 u28 28),Z2883,Z2883⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4750,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u87 Z1228 87),(R (R (R Z5747 u29 29) u93 93) u124 124),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u107 Z2232 107),(R Z7248 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u107 Z547 107),Z4942,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1519,(R Z6496 u28 28),Z1519,Z1519⟩,⟨(R u49 Z2495 49),(R (R Z7365 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3501⟩,⟨⟨Z922,(R (R Z5259 u29 29) u93 93),Z922,Z922⟩,⟨(R u43 Z1789 43),Z6872,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2677,Z7484,Z2677,Z2677⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4528 u29 29) u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1123,Z5489,Z1123,Z1123⟩,⟨(R u102 Z2078 102),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R u26 Z2950 26),(R (R Z7747 u28 28) u64 64),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u87 Z342 87),Z4798,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1244,Z5779,Z1244,Z1244⟩,⟨(R u43 Z2249 43),(R (R Z7302 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3299⟩,⟨⟨Z605,Z4997,Z605,Z605⟩,⟨(R u87 Z1606 87),(R (R Z6730 u64 64) u70 70),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2520 113),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3614⟩,⟨⟨Z989,Z5280,Z989,Z989⟩,⟨Z1862,(R (R (R Z6917 u16 16) u70 70) u80 80),Z1862,Z1862⟩,⟨(R u62 Z2749 62),(R Z7563 u64 64),(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z3875⟩⟩,⟨⟨⟨Z167,Z4556,Z167,Z167⟩,⟨(R u87 Z1177 87),Z5675,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2095,(R (R Z7136 u28 28) u64 64),Z2095,Z2095⟩,⟨(R u43 Z3007 43),Z7776,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4854 u29 29) u93 93),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u26 Z1317 26),Z5849,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 Z2310 45),(R (R Z7323 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3339⟩,⟨⟨(R u78 Z703 78),Z5020,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1653,(R (R Z6777 u16 16) u80 80),Z1653,Z1653⟩,⟨(R u113 Z2554 113),Z7419,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3684⟩,⟨⟨Z1024,(R (R Z5316 u29 29) u93 93),Z1024,Z1024⟩,⟨Z1887,(R (R Z6936 u28 28) u70 70),Z1887,Z1887⟩,⟨(R u87 Z2822 87),(R Z7604 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4240,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1067 u29 29),Z5381,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2020,(R (R Z6981 u64 64) u70 70),Z2020,Z2020⟩,⟨Z2868,(R Z7659 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z193,(R Z4712 u124 124),Z193,Z193⟩,⟨(R u87 Z1198 87),(R (R Z5724 u29 29) u93 93),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u43 Z2213 43),Z7193,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u78 Z492 78),(R Z4902 u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1411,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1411,Z1411⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5204,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1754 u38 38),Z6827,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2647,Z7455,Z2647,Z2647⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4477,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1106,(R (R Z5454 u29 29) u93 93),Z1106,Z1106⟩,⟨Z2056,(R Z7024 u70 70),Z2056,Z2056⟩,⟨Z2889,(R Z7695 u28 28),Z2889,Z2889⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),Z4774,(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,⟨(R u87 Z1232 87),Z5755,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2237 107),(R (R Z7256 u28 28) u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3238⟩,⟨⟨(R u107 Z556 107),Z4948,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u62 (R u26 Z1537 26) 62),(R Z6562 u28 28),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u113 Z2508 113),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3521⟩,⟨⟨(R Z933 u90 90),(R (R Z5264 u29 29) u93 93),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u107 Z1827 107),(R Z6882 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2682 49),(R Z7500 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4534 u29 29) u93 93),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1130,(R Z5503 u124 124),Z1130,Z1130⟩,⟨Z2083,(R (R Z7063 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u26 Z2962 26),(R Z7754 u28 28),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z348,Z4809,Z348,Z348⟩,⟨Z1253,(R Z5787 u124 124),Z1253,Z1253⟩,⟨(R u107 Z2269 107),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R Z612 u80 80),(R (R Z5003 u29 29) u93 93),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u87 Z1616 87),(R (R Z6764 u16 16) u80 80),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2525 49),Z7399,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3619⟩,⟨⟨Z995,Z5292,Z995,Z995⟩,⟨Z1869,(R (R (R Z6921 u16 16) u70 70) u80 80),Z1869,Z1869⟩,⟨(R u102 Z2772 102),Z7574,(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3880⟩⟩,⟨⟨⟨Z175,(R Z4578 u124 124),Z175,Z175⟩,⟨(R u87 Z1181 87),Z5692,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7152,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3037 107),(R Z7786 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z398,Z4859,Z398,Z398⟩,⟨(R u26 Z1327 26),Z5859,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 Z2323 109),(R (R Z7330 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3359⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R Z5026 u124 124),(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1660,(R Z6783 u28 28),Z1660,Z1660⟩,⟨(R u113 Z2558 113),Z7425,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3708⟩,⟨⟨Z1028,Z5357,Z1028,Z1028⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z6942 u70 70),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u87 Z2832 87),Z7625,(R u87 Z2832 87),(R u87 Z2832 87)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4294,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1093 u93 93),Z5389,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2028,(R (R Z6997 u28 28) u70 70),Z2028,Z2028⟩,⟨Z2874,(R Z7672 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z206 1),Z4739,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1215,(R (R (R Z5735 u29 29) u93 93) u124 124),Z1215,Z1215⟩,⟨(R u43 Z2223 43),(R Z7228 u28 28),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨(R u78 Z503 78),Z4927,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1447,(R Z6346 u64 64),Z1447,Z1447⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7356 u16 16) u28 28) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3467⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5218,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1769 102),(R Z6845 u28 28),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨Z2660,(R Z7460 u64 64),Z2660,Z2660⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4502 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1110,(R (R Z5459 u29 29) u93 93),Z1110,Z1110⟩,⟨Z2066,(R Z7032 u70 70),Z2066,Z2066⟩,⟨(R u113 Z2921 113),(R Z7711 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u87 Z329 87),Z4780,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1236 87),Z5760,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2241 107),(R Z7292 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3244⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4959,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1578,Z6682,Z1578,Z1578⟩,⟨(R u113 Z2512 113),(R (R Z7386 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3545⟩,⟨⟨(R Z959 u23 23),Z5270,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1841,(R Z6898 u70 70),Z1841,Z1841⟩,⟨(R u113 Z2712 113),(R Z7522 u28 28),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3861⟩⟩,⟨⟨⟨Z141,(R (R Z4540 u29 29) u93 93),Z141,Z141⟩,⟨Z1139,(R (R Z5654 u29 29) u93 93),Z1139,Z1139⟩,⟨(R u102 Z2087 102),(R Z7072 u28 28),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7760 u28 28),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z357,Z4840,Z357,Z357⟩,⟨(R (R Z1302 u90 90) u93 93),Z5803,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u107 Z2275 107),(R (R Z7311 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R Z617 u80 80),(R (R Z5008 u29 29) u93 93),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1625,(R (R (R Z6769 u16 16) u28 28) u80 80),Z1625,Z1625⟩,⟨(R u49 Z2529 49),Z7406,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3635⟩,⟨⟨Z1002,Z5297,Z1002,Z1002⟩,⟨Z1876,(R (R (R Z6926 u16 16) u70 70) u80 80),Z1876,Z1876⟩,⟨Z2787,Z7579,Z2787,Z2787⟩,Z3884⟩⟩,⟨⟨⟨Z179,Z4604,Z179,Z179⟩,⟨(R u87 Z1186 87),(R (R Z5708 u29 29) u93 93),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2175,(R Z7172 u64 64),Z2175,Z2175⟩,⟨(R u107 Z3045 107),(R Z7796 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z4865 u124 124),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R Z1383 u28 28),(R Z6044 u70 70),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2327 109),(R (R Z7334 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3378⟩,⟨⟨(R Z747 u16 16),Z5041,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1669,(R Z6792 u64 64),Z1669,Z1669⟩,⟨(R u49 Z2588 49),(R Z7433 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3715⟩,⟨⟨Z1032,(R (R Z5363 u29 29) u93 93),Z1032,Z1032⟩,⟨(R u102 Z1970 102),(R (R Z6958 u64 64) u70 70),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2841,(R Z7632 u64 64),Z2841,Z2841⟩,(R (R Z4078 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4112 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1037,(R (R (R Z5370 u29 29) u93 93) u124 124),Z1037,Z1037⟩,⟨(R (R u102 (R Z1991 u70 70) 102) u110 110),(R Z6966 u70 70),(R (R u102 (R Z1991 u70 70) 102) u110 110),(R (R u102 (R Z1991 u70 70) 102) u110 110)⟩,⟨Z2856,(R Z7643 u28 28),Z2856,Z2856⟩⟩,⟨⟨Z186,Z4674,Z186,Z186⟩,⟨(R u87 Z1191 87),(R (R (R Z5714 u29 29) u93 93) u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2197,(R (R (R Z7178 u16 16) u28 28) u80 80),Z2197,Z2197⟩,⟨(R Z3076 u28 28),(R Z7842 u64 64),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u65 Z437 65),Z4875,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,(R (R Z6108 u16 16) u80 80),Z1394,Z1394⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7340 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3395⟩,⟨⟨(R Z773 u80 80),(R Z5051 u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1676 u80 80),(R Z6805 u64 64),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2613 113),(R Z7444 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4350,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1099,(R Z5405 u124 124),Z1099,Z1099⟩,⟨Z2044,(R Z7004 u70 70),Z2044,Z2044⟩,⟨Z2880,(R Z7684 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z239 65),Z4745,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1221,(R (R Z5743 u29 29) u93 93),Z1221,Z1221⟩,⟨(R u107 Z2228 107),Z7239,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R u62 Z3184 62) u64 64)⟩,⟨⟨(R u43 Z531 43),(R Z4934 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z6456 u28 28),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3496⟩,⟨⟨(R u26 Z901 26),(R Z5255 u124 124),(R u26 Z901 26),(R u26 Z901 26)⟩,⟨(R u102 Z1776 102),(R Z6855 u64 64),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨Z2673,(R Z7478 u64 64),Z2673,Z2673⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4518 u29 29) u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1115,Z5477,Z1115,Z1115⟩,⟨Z2074,Z7047,Z2074,Z2074⟩,⟨(R u113 Z2937 113),(R Z7736 u28 28),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z335,Z4792,Z335,Z335⟩,⟨Z1241,Z5775,Z1241,Z1241⟩,⟨(R u43 Z2246 43),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3262⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4993,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u87 Z1603 87),(R (R Z6721 u28 28) u70 70),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2517 113),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3578⟩,⟨⟨Z970,Z5276,Z970,Z970⟩,⟨Z1856,(R (R Z6907 u28 28) u70 70),Z1856,Z1856⟩,⟨(R u113 Z2726 113),Z7552,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3868⟩⟩,⟨⟨⟨Z161,(R (R Z4550 u29 29) u93 93),Z161,Z161⟩,⟨(R Z1147 u70 70),(R (R (R Z5660 u29 29) u93 93) u124 124),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2092,Z7102,Z2092,Z2092⟩,⟨Z2999,(R (R Z7765 u28 28) u64 64),Z2999,Z2999⟩⟩,⟨⟨Z366,(R (R Z4850 u29 29) u93 93),Z366,Z366⟩,⟨(R u26 Z1314 26),Z5839,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 Z2301 45),(R (R Z7320 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3328⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5015,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z6774 u16 16) u80 80),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2551 113),Z7414,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3658⟩,⟨⟨Z1018,(R Z5307 u124 124),Z1018,Z1018⟩,⟨Z1884,(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),Z1884,Z1884⟩,⟨Z2818,Z7599,Z2818,Z2818⟩,(R (R Z4008 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4212 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1041,Z5377,Z1041,Z1041⟩,⟨Z2006,(R Z6973 u70 70),Z2006,Z2006⟩,⟨(R Z2865 u64 64),(R (R Z7651 u28 28) u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z190,(R Z4684 u124 124),Z190,Z190⟩,⟨(R u87 Z1195 87),(R (R Z5720 u29 29) u93 93),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z2204 u110 110),(R (R (R Z7187 u16 16) u64 64) u80 80),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7850 u64 64),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z459,Z4893,Z459,Z459⟩,⟨Z1407,(R (R Z6248 u16 16) u80 80),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7344 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3434⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5198,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6819 u28 28),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2628,(R Z7451 u28 28),Z2628,Z2628⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4470 u29 29) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,Z5447,Z1103,Z1103⟩,⟨Z2049,(R Z7010 u70 70),Z2049,Z2049⟩,⟨Z2884,(R Z7690 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R Z270 u38 38),Z4768,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u87 Z1229 87),(R (R Z5749 u29 29) u93 93),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u107 Z2233 107),(R Z7250 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u107 Z548 107),Z4943,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1530 26),(R Z6530 u64 64),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2505 49),(R (R Z7366 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3506⟩,⟨⟨(R Z930 u90 90),(R (R Z5261 u29 29) u93 93),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1815 107),Z6874,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2678 u124 124),(R Z7485 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4530 u29 29) u93 93),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1125,(R Z5491 u124 124),Z1125,Z1125⟩,⟨(R u102 Z2079 102),(R (R Z7059 u16 16) u80 80),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z7749 u28 28),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4802 u29 29) u93 93),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1245,(R Z5780 u124 124),Z1245,Z1245⟩,⟨(R u43 Z2250 43),(R (R Z7303 u16 16) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3300⟩,⟨⟨Z606,(R Z4999 u124 124),Z606,Z606⟩,⟨(R u87 Z1607 87),(R (R Z6732 u16 16) u80 80),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2521 113),(R (R Z7395 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3615⟩,⟨⟨Z990,Z5281,Z990,Z990⟩,⟨Z1863,(R (R (R Z6918 u16 16) u70 70) u80 80),Z1863,Z1863⟩,⟨(R Z2757 u38 38),(R Z7566 u64 64),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3876⟩⟩,⟨⟨⟨Z172,Z4566,Z172,Z172⟩,⟨(R u87 Z1178 87),(R Z5677 u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2100,Z7138,Z2100,Z2100⟩,⟨(R u43 Z3009 43),Z7777,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4855 u29 29) u93 93),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u26 Z1324 26),(R Z5851 u124 124),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u45 Z2311 45),(R (R Z7325 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3351⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),Z5022,(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨Z1655,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1655,Z1655⟩,⟨(R u113 Z2555 113),Z7421,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3689⟩,⟨⟨Z1025,(R Z5324 u124 124),Z1025,Z1025⟩,⟨Z1888,(R Z6937 u70 70),Z1888,Z1888⟩,⟨(R u87 Z2823 87),(R Z7617 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩,(R Z4037 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4244 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1071 87),Z5384,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2021,(R (R Z6982 u28 28) u70 70),Z2021,Z2021⟩,⟨Z2869,Z7665,Z2869,Z2869⟩⟩,⟨⟨Z194,Z4734,Z194,Z194⟩,⟨(R u87 Z1199 87),(R (R Z5732 u29 29) u93 93),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2214 43),Z7200,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u78 Z496 78),Z4921,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1412,(R Z6310 u28 28),Z1412,Z1412⟩,⟨Z2435,(R (R (R Z7353 u16 16) u28 28) u80 80),Z2435,Z2435⟩,Z3463⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5205 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,(R Z6828 u64 64),Z1755,Z1755⟩,⟨Z2648,Z7456,Z2648,Z2648⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4479,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1107,(R (R Z5455 u29 29) u93 93),Z1107,Z1107⟩,⟨Z2057,(R Z7025 u70 70),Z2057,Z2057⟩,⟨Z2891,(R (R Z7696 u28 28) u64 64),Z2891,Z2891⟩⟩,⟨⟨Z300,Z4775,Z300,Z300⟩,⟨(R u87 Z1233 87),Z5756,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u107 Z2238 107),Z7263,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3239⟩,⟨⟨(R u107 Z557 107),Z4951,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u78 Z1559 78),(R Z6564 u28 28),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u113 Z2509 113),(R (R Z7378 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3524⟩,⟨⟨(R Z934 u90 90),(R (R (R Z5265 u29 29) u93 93) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1828 107),(R Z6883 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2688 49),(R Z7502 u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4535 u29 29) u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1132,Z5505,Z1132,Z1132⟩,⟨Z2084,(R (R Z7065 u16 16) u80 80),Z2084,Z2084⟩,⟨(R u62 (R u26 Z2964 26) 62),(R Z7757 u28 28),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨Z353,(R Z4810 u124 124),Z353,Z353⟩,⟨(R Z1280 u29 29),Z5796,(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨(R u107 Z2270 107),(R (R Z7307 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R Z613 u80 80),(R (R Z5005 u29 29) u93 93),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1617,(R (R Z6765 u16 16) u80 80),Z1617,Z1617⟩,⟨(R u49 Z2526 49),(R Z7401 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3620⟩,⟨⟨Z996,Z5293,Z996,Z996⟩,⟨Z1870,(R (R (R (R Z6922 u16 16) u28 28) u70 70) u80 80),Z1870,Z1870⟩,⟨(R u102 Z2776 102),Z7576,(R u102 Z2776 102),(R u102 Z2776 102)⟩,Z3881⟩⟩,⟨⟨⟨Z176,(R Z4580 u124 124),Z176,Z176⟩,⟨(R u87 Z1182 87),Z5693,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7160,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3041 107),Z7789,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4861,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R (R u26 Z1333 26) u28 28),(R Z5870 u124 124),(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u109 Z2324 109),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3372⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),Z5028,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨Z1662,Z6784,Z1662,Z1662⟩,⟨Z2574,Z7429,Z2574,Z2574⟩,Z3710⟩,⟨⟨Z1029,Z5358,Z1029,Z1029⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z6944 u70 70),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u87 Z2833 87),(R Z7626 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4300,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1095,(R Z5400 u124 124),Z1095,Z1095⟩,⟨Z2029,(R (R Z6999 u28 28) u70 70),Z2029,Z2029⟩,⟨Z2875,Z7676,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4740 u29 29) u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1217,(R (R Z5738 u29 29) u93 93),Z1217,Z1217⟩,⟨(R u43 Z2224 43),Z7234,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R u62 Z3180 62) u64 64)⟩,⟨⟨(R Z509 u90 90),Z4928,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1456,(R Z6348 u64 64),Z1456,Z1456⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7357 u16 16) u28 28) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3488⟩,⟨⟨Z883,(R Z5219 u124 124),Z883,Z883⟩,⟨(R u102 Z1770 102),(R (R Z6847 u28 28) u64 64),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨Z2661,(R Z7467 u64 64),Z2661,Z2661⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4504 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1111,(R (R Z5460 u29 29) u93 93),Z1111,Z1111⟩,⟨Z2067,(R (R Z7033 u64 64) u70 70),Z2067,Z2067⟩,⟨(R u113 Z2924 113),(R Z7722 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z330,(R Z4781 u124 124),Z330,Z330⟩,⟨(R u87 Z1237 87),Z5769,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2242,(R (R Z7293 u16 16) u80 80),Z2242,Z2242⟩,Z3252⟩,⟨⟨(R Z587 u16 16),Z4962,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1579,(R Z6709 u64 64),Z1579,Z1579⟩,⟨(R u113 Z2513 113),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3546⟩,⟨⟨Z960,Z5271,Z960,Z960⟩,⟨Z1847,(R (R Z6900 u64 64) u70 70),Z1847,Z1847⟩,⟨(R u113 Z2713 113),(R Z7526 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3862⟩⟩,⟨⟨⟨Z155,(R (R (R Z4541 u29 29) u93 93) u124 124),Z155,Z155⟩,⟨(R Z1142 u70 70),(R (R Z5656 u29 29) u93 93),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u102 Z2088 102),Z7077,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7761 u28 28),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z359,Z4842,Z359,Z359⟩,⟨(R Z1304 u90 90),Z5806,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2277 107),(R (R Z7313 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3318⟩,⟨⟨Z618,(R (R (R Z5009 u29 29) u93 93) u124 124),Z618,Z618⟩,⟨Z1627,(R (R Z6770 u16 16) u80 80),Z1627,Z1627⟩,⟨(R u49 Z2531 49),Z7408,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3639⟩,⟨⟨Z1005,Z5299,Z1005,Z1005⟩,⟨Z1878,(R (R (R Z6927 u16 16) u70 70) u80 80),Z1878,Z1878⟩,⟨Z2795,(R Z7588 u28 28),Z2795,Z2795⟩,Z3885⟩⟩,⟨⟨⟨Z180,Z4608,Z180,Z180⟩,⟨(R u87 Z1187 87),(R (R Z5710 u29 29) u93 93),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2176,(R (R Z7173 u16 16) u80 80),Z2176,Z2176⟩,⟨(R Z3047 u124 124),(R Z7817 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z404 u80 80),Z4867,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1387,(R (R Z6062 u28 28) u70 70),Z1387,Z1387⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z7336 u16 16) u80 80),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3380⟩,⟨⟨(R Z748 u16 16),Z5042,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1672 u80 80),Z6794,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2602 113),(R Z7434 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3716⟩,⟨⟨Z1033,(R (R Z5364 u29 29) u93 93),Z1033,Z1033⟩,⟨(R u102 Z1972 102),(R Z6959 u70 70),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2843,(R Z7633 u28 28),Z2843,Z2843⟩,(R (R Z4080 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24874 ok24874)
