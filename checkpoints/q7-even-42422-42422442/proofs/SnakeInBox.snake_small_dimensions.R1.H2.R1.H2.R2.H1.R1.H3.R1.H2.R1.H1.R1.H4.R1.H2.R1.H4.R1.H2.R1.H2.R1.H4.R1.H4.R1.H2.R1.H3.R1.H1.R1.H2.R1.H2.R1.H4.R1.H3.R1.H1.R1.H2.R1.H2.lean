import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s36939 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408153) (lf 1062950678941237296) (lf 57349)) (node (lf 97318121808009) (lf 1008919579315667022) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412634141899923931268) (lf 8855355989767643299894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 134149546344456) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187370119) (lf 3359055) (lf 8560226102284798001212) (lf 110511187370119)) (node (lf 6936768500368374268044) (lf 7527136356769936703512) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162573) (lf 9372062992111659581512) (lf 59928820162573) (lf 59928820162573)) (node (lf 7181262891) (lf 8707908114877520871436) (lf 7181262891) (lf 7181262891))) (node (node (lf 1204243) (lf 774708756306296856) (lf 1204243) (lf 1204243)) (node (lf 4093943829) (lf 7600959370658021179432) (lf 4093943829) (lf 4093943829)) (node (lf 123709085573321) (lf 950357387842568212) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695729) (lf 12349243412) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 103364428988556) (lf 123158389325870) (lf 103364428988556) (lf 103364428988556)) (node (lf 4362592311) (lf 9371900847131911159852) (lf 4362592311) (lf 4362592311)) (node (lf 5973286937) (lf 14161576004) (lf 5973286937) (lf 5973286937)) (node (lf 1693419988264484952) (lf 6567833615037838524454) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 1335443) (lf 3162407) (lf 8560226095687728234544) (lf 1335443)) (node (lf 3154485291) (lf 1117015863829921888) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 7527172407557188288576) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 828752500785184780) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3375457) (lf 127556100358206) (lf 9597722763)) (node (lf 34637770743823) (lf 8855355973274968883224) (lf 34637770743823) (lf 34637770743823)) (node (lf 1062963875027697860) (lf 8855392031758801862734) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13429734148749317144620) (lf 7674638246268285353998) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10268876933) (lf 1080971123154092056) (lf 10268876933) (lf 10268876933)) (node (lf 135802505339063) (lf 9372026945722454507560) (lf 135802505339063) (lf 135802505339063)) (node (lf 1990867) (lf 1004417077119418404) (lf 1990867) (lf 1990867)) (node (lf 132507057660081) (lf 6567806592340562624548) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1351843) (lf 1008913531129298998) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 918839882200645678) (lf 4228309039) (lf 4228309039)) (node (lf 1007691) (lf 7231754255613330292744) (lf 1007691) (lf 1007691)) (node (lf 1040507) (lf 8560226090190170095654) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13221568645) (lf 3391797) (lf 12349489202) (lf 13221568645)) (node (lf 24741897609229) (lf 9371702677753190219800) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614601) (lf 9150512907644345892928) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642281) (lf 93467883945996) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11610988677) (lf 3178861) (lf 129757942218856) (lf 11610988677)) (node (lf 3288703017) (lf 9372026936926361485336) (lf 3288703017) (lf 3288703017)) (node (lf 113813078204559) (lf 9372026976508780085344) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906676909) (lf 114358739402766) (lf 15906676909) (lf 15906676909))) (node (node (lf 1261021641035644936) (lf 1008898686447255592) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 136902151184567) (lf 8264961094718503436332) (lf 136902151184567) (lf 136902151184567)) (node (lf 729111) (lf 950357389721616432) (lf 729111) (lf 729111)) (node (lf 8121131093) (lf 7674647265562168016932) (lf 8121131093) (lf 8121131093))) (node (node (lf 88859811120685952419553314) (lf 1008911880586788928) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187619047702576) (lf 1080976068271767598) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1827023) (lf 8560036922513145774088) (lf 1827023) (lf 1827023)) (node (lf 1720444884832141422) (lf 97867943788586) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 12617973820) (lf 13355786375)) (node (lf 103915728511147) (lf 927825091356901400) (lf 103915728511147) (lf 103915728511147)) (node (lf 8560262142083443769480) (lf 9150503904843137646664) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899561) (lf 1062950676525318156) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13825597574) (lf 3408249) (lf 13825597574) (lf 13825597574)) (node (lf 131954281685160) (lf 927833887449923624) (lf 131954281685160) (lf 131954281685160)) (node (lf 62128917192783) (lf 950362884863918092) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773485263) (lf 93468420816916) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14563877001) (lf 954870334929666092) (lf 14563877001) (lf 14563877001)) (node (lf 4094058539) (lf 8855337969871575646252) (lf 4094058539) (lf 4094058539)) (node (lf 1827015) (lf 127558315606120) (lf 1827015) (lf 1827015)) (node (lf 8523800631) (lf 103365099356196) (lf 8523800631) (lf 8523800631))) (node (node (lf 57727649128487) (lf 1117002669690388552) (lf 57727649128487) (lf 57727649128487)) (node (lf 1613893) (lf 1144046255204073518) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 7231970428395444469768) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 107763548586026) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3522841) (lf 7674692308155511570480) (lf 1106053)) (node (lf 128104447385737) (lf 1144027565989544014) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302198343) (lf 8855364996966898057270) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 8781289767206029213708) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261243017) (lf 3490127) (lf 127555966140476) (lf 110512261243017)) (node (lf 8707709974640019669132) (lf 9150449835259330035736) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 9150512914241415659596) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 134149814779916) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 819744752580083736) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460931465252) (lf 7822338313941447966760) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 132505178579145) (lf 14966489108) (lf 132505178579145) (lf 132505178579145)) (node (lf 111225344864161882050265136) (lf 103364025614356) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 157234323701774) (lf 139646432821283) (lf 157234323701774) (lf 157234323701774)) (node (lf 35738356211759) (lf 9150666019036560490540) (lf 35738356211759) (lf 35738356211759)) (node (lf 16711885013) (lf 15570985064) (lf 16711885013) (lf 16711885013)) (node (lf 136905641238745) (lf 8707655927592038826022) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 872488965) (lf 3162411) (lf 8707908134668730171440) (lf 872488965)) (node (lf 129204227498123) (lf 1117024662070427760) (lf 129204227498123) (lf 129204227498123)) (node (lf 57730333745221) (lf 8855337980866691924032) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 8707601870102859120652) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403045515) (lf 3490145) (lf 134153170223166) (lf 10403045515)) (node (lf 61027123585063) (lf 8265069170114444247064) (lf 61027123585063) (lf 61027123585063)) (node (lf 1062963875027648652) (lf 9150593980134220103758) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175177963) (lf 855785093800116238) (lf 16175177963) (lf 16175177963))) (node (node (lf 954846693886673028) (lf 1144003925751349272) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642841239) (lf 900814488306303020) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632900) (lf 14966620196) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367919390896) (lf 7674611236765148987428) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1351717) (lf 1116999922186387510) (lf 1351717) (lf 1351717)) (node (lf 140200686117047) (lf 1080969471201902638) (lf 140200686117047) (lf 140200686117047)) (node (lf 1826971) (lf 7674485120582419595272) (lf 1826971) (lf 1826971)) (node (lf 17114816755) (lf 6567833617236861780010) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11074183301) (lf 3506487) (lf 9002857882564526833714) (lf 11074183301)) (node (lf 59926403964941) (lf 7379472332187444281368) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455598217) (lf 9150539929242110165056) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205487820840) (lf 7010555458514021908492) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1171471) (lf 3342701) (lf 134156257230956) (lf 1171471)) (node (lf 4362477609) (lf 7084324435803647606824) (lf 4362477609) (lf 4362477609)) (node (lf 8191291231262545068174) (lf 1004393985495842824) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574799) (lf 6493992585651732906004) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1261056275853262856) (lf 107213926809644) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 106115288604825) (lf 7379562415175108132908) (lf 106115288604825) (lf 106115288604825)) (node (lf 974919) (lf 1004406082808283184) (lf 974919) (lf 974919)) (node (lf 16712114405) (lf 846777896021753892) (lf 16712114405) (lf 16712114405))) (node (node (lf 127005875314855) (lf 1116998271643877440) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691389105) (lf 1008919572671741998) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401323098192) (lf 8560054936911655288840) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 14093884496544902529086) (lf 12349423658) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 1044949475108126800) (lf 11208417415)) (node (lf 95119232770189) (lf 1116976278525034520) (lf 95119232770189) (lf 95119232770189)) (node (lf 7181279307) (lf 8855365006862502707272) (lf 7181279307) (lf 7181279307)) (node (lf 132506789159081) (lf 7674692288364302270476) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5435940877) (lf 3506553) (lf 5435940877) (lf 5435940877)) (node (lf 7717969971) (lf 1144006672784932904) (lf 7717969971) (lf 7717969971)) (node (lf 62127843418185) (lf 1062972117002059788) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080995317913796814) (lf 8707655917696434176020) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1269907) (lf 1080971124496269356) (lf 1269907) (lf 1269907)) (node (lf 1414197357364871218) (lf 7822338316140471222316) (lf 1414197357364871218) (lf 1414197357364871218)) (node (lf 1630359) (lf 1728696) (lf 1630359) (lf 1630359)) (node (lf 16712130743) (lf 107763145932836) (lf 16712130743) (lf 16712130743))) (node (node (lf 57727112224777) (lf 927853678659469379) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 7600923349557583544374) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 103363220307976) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 127554758180906) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 7674701315354766327856) (lf 1597573)) (node (lf 128105521160329) (lf 1080980469741125716) (lf 128105521160329) (lf 128105521160329)) (node (lf 98531217785703672605851654) (lf 9150539923744552026166) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241445) (lf 6936642381429482881036) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454317793297612932) (lf 3473749) (lf 7674728344649111994430) (lf 7379454317793297612932)) (node (lf 26941189349391) (lf 7822320290746845429784) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724082829) (lf 9150539935839179931724) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846250155) (lf 6936714440123032567822) (lf 16846250155) (lf 16846250155))) (node (node (lf 1677893651) (lf 900827138058944536) (lf 1677893651) (lf 1677893651)) (node (lf 11437512784544503578646) (lf 9371864816135868874792) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1008921229322191048) (lf 1004399484933111844) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507192107241) (lf 129752305074196) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1843393) (lf 878307492667850806) (lf 1843393) (lf 1843393)) (node (lf 69823350956079) (lf 900819985864507438) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101272217) (lf 15973736558) (lf 15101272217) (lf 15101272217)) (node (lf 1121531563521933528) (lf 7010564480006927826982) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 2483134469) (lf 3326251) (lf 129754184122416) (lf 2483134469)) (node (lf 1053936882281627786) (lf 756688303369289752) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135164195684672269221896) (lf 7822338327135587500096) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 6567806579146423091212) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3195235) (lf 127556503011396) (lf 13624500363)) (node (lf 35737416622125) (lf 8265096191712208519192) (lf 35737416622125) (lf 35737416622125)) (node (lf 12322785372643846045710) (lf 9372062995410194464846) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 15906726061) (lf 8707709957593427836942) (lf 15906726061) (lf 15906726061))) (node (node (lf 450583) (lf 878296496611885096) (lf 450583) (lf 450583)) (node (lf 7010591510958326464662) (lf 1008900880973807660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 14966636582) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 828759099465662500) (lf 16577896691) (lf 16577896691))) (node (node (lf 125905692598437) (lf 900825489529700416) (lf 125905692598437) (lf 125905692598437)) (node (lf 17047224511) (lf 927851479636181038) (lf 17047224511) (lf 17047224511)) (node (lf 2056395) (lf 6125057697579801018376) (lf 2056395) (lf 2056395)) (node (lf 16846266557) (lf 7231916403891613597738) (lf 16846266557) (lf 16846266557)))) (node (node (node (lf 1105927) (lf 3473723) (lf 8707718984583891894322) (lf 1105927)) (node (lf 33538393350157) (lf 8264916047727113371672) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107668971721) (lf 9371954901322555981888) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789404841) (lf 9002803818478277361676) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 385039) (lf 3342703) (lf 385039) (lf 385039)) (node (lf 91882494649641645491191848) (lf 7822194198753371848744) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1712209) (lf 14161084424) (lf 1712209) (lf 1712209)) (node (lf 110621361578709332567834670) (lf 7674584206371291693076) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10268893321) (lf 864785697394393132) (lf 10268893321) (lf 10268893321)) (node (lf 864792845495894168) (lf 8265006130714777223212) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1777875) (lf 1062965522348212272) (lf 1777875) (lf 1777875)) (node (lf 1117027414004498644) (lf 1062950678135930916) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1035920284480454790) (lf 918844288233209928) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12953559225) (lf 1008922871206674478) (lf 12953559225) (lf 12953559225)) (node (lf 15101272273) (lf 7674638242969750470664) (lf 15101272273) (lf 15101272273)) (node (lf 1148555360443547838) (lf 8707709972986590625834) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1677795335) (lf 3408201) (lf 15570763880) (lf 1677795335)) (node (lf 103915728511141) (lf 7527091320773662916632) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980235) (lf 8855392028460266979400) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 103363488743436) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3288440841) (lf 3416479) (lf 3288440841) (lf 3288440841)) (node (lf 1089971177395601554) (lf 7527136365566029725736) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7583965261) (lf 950349690858405902) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 7674647256766074994708) (lf 1974385) (lf 1974385))) (node (node (lf 1548443) (lf 107214597963822) (lf 1548443) (lf 1548443)) (node (lf 4362575917) (lf 9371864818334892130348) (lf 4362575917) (lf 4362575917)) (node (lf 6510288981) (lf 1004417078730031164) (lf 6510288981) (lf 6510288981)) (node (lf 17114783927) (lf 8707908128071660404772) (lf 17114783927) (lf 17114783927))) (node (node (lf 92919941079177) (lf 1008918477656555596) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713432342661) (lf 9150449851752004452406) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 8707745983091911983112) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 828760199782613040) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 104465416306736) (lf 1597575)) (node (lf 8560118005452542083208) (lf 1144030864524427348) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15503843527) (lf 9371954895824997842998) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 81373255860236) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 3359067) (lf 8781587032269226901566) (lf 1006739467)) (node (lf 61026184060967) (lf 9371846792941266337816) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323589) (lf 9371954907919625748556) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722712141) (lf 6936723447322287325198) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5704458261) (lf 954870333587488792) (lf 5704458261) (lf 5704458261)) (node (lf 101717107957911) (lf 8855446054063609479208) (lf 101717107957911) (lf 101717107957911)) (node (lf 1080987069898653896) (lf 1004406082002976804) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192074417) (lf 7674593222366639472676) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 303139) (lf 927848737836482614) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 1080963973643681838) (lf 8523341879) (lf 8523341879)) (node (lf 9150593986187708924056) (lf 5460866824533992112136) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 1121531562716496056) (lf 1044936279760633894) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 4630814725) (lf 3506479) (lf 855785096216035378) (lf 4630814725)) (node (lf 33538393350187) (lf 7600815246673852039192) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912455614661) (lf 9371864829330008408128) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 7231889365801174908940) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5167751181) (lf 3211625) (lf 8781713142954398154832) (lf 5167751181)) (node (lf 4362477615) (lf 8855446045267516456984) (lf 4362477615) (lf 4362477615)) (node (lf 131405666967755) (lf 9150666041026793046100) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175177933) (lf 7674728318260832927758) (lf 16175177933) (lf 16175177933))) (node (node (lf 12282159251) (lf 878307491728326696) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 7084369473998944649260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 950373881993625642) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9224480056519836713138) (lf 96768029491236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1026913085091496068) (lf 927847087293972544) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356260913) (lf 1144024264971190318) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510321749) (lf 8560027915313891016712) (lf 6510321749) (lf 6510321749)) (node (lf 16779149500) (lf 6936777505910978658346) (lf 16779149500) (lf 16779149500)))) (node (node (node (lf 2617434119) (lf 3440961) (lf 129754318340146) (lf 2617434119)) (node (lf 59927477723173) (lf 819738698689396760) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443769540) (lf 7600977402648716738632) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803301) (lf 8707664920497642422284) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9597698182) (lf 3482023) (lf 9597698182) (lf 9597698182)) (node (lf 132504104607913) (lf 9371720700947792756776) (lf 132504104607913) (lf 132504104607913)) (node (lf 5436465229) (lf 950356287794053132) (lf 5436465229) (lf 5436465229)) (node (lf 132507192090831) (lf 91269397528596) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12416393365) (lf 918828892922937388) (lf 12416393365) (lf 12416393365)) (node (lf 9150449853405433495704) (lf 7527172396562072010796) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1777815) (lf 950362887414054962) (lf 1777815) (lf 1777815)) (node (lf 8121147495) (lf 7674692301558441803812) (lf 8121147495) (lf 8121147495))) (node (node (lf 26940786663461) (lf 954873085252239432) (lf 26940786663461) (lf 26940786663461)) (node (lf 581699) (lf 1080987063388209198) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 8560090965708674318344) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 104465013653546) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4899282953) (lf 3375437) (lf 104466221613116) (lf 4899282953)) (node (lf 130304812916909) (lf 8855256894083166552088) (lf 130304812916909) (lf 130304812916909)) (node (lf 8634004080183119200394) (lf 9150593976835685220424) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 107761535320076) (lf 1925227) (lf 1925227))) (node (node (lf 1225023080049508360) (lf 3441023) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 7852236851) (lf 8855301938875533361192) (lf 7852236851) (lf 7852236851)) (node (lf 7584096337) (lf 1071972719321268238) (lf 7584096337) (lf 7584096337)) (node (lf 62129856913489) (lf 855785094202769428) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220749) (lf 112163272884270) (lf 1220749) (lf 1220749)) (node (lf 12953559213) (lf 9371873825534146887724) (lf 12953559213) (lf 12953559213)) (node (lf 6510288969) (lf 14161510460) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466164312) (lf 134151425392676) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 128104984289447) (lf 1144026466477916236) (lf 128104984289447) (lf 128104984289447)) (node (lf 117111747289221) (lf 9371846809433940754486) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 114358336749576) (lf 7315726437) (lf 7315726437)) (node (lf 3440913) (lf 97868346441776) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 90117) (lf 3424537) (lf 12349472816) (lf 90117)) (node (lf 128104984289445) (lf 1080977173353726030) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412670170696942895236) (lf 9150503894947532996662) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 6493893502061884063756) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261111943) (lf 3408207) (lf 8707800054874742849596) (lf 110512261111943)) (node (lf 8707709976289488486564) (lf 7600923333064909127704) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 7822347340931912024140) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 127552744914956) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422724115) (lf 878296495538143256) (lf 3422724115) (lf 3422724115)) (node (lf 7852236837) (lf 7822320299542938452008) (lf 7852236837) (lf 7852236837)) (node (lf 132505178595529) (lf 950362885400789012) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722499121) (lf 7010609506107596963860) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 19193315342) (lf 131954482479150) (lf 19193315342) (lf 19193315342)) (node (lf 4362592303) (lf 8855446056262632734764) (lf 4362592303) (lf 4362592303)) (node (lf 8120901657) (lf 1071979320820219984) (lf 8120901657) (lf 8120901657)) (node (lf 1693419988130267224) (lf 828759099599880230) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 1597587) (lf 3211559) (lf 8707800048277673082928) (lf 1597587)) (node (lf 58827026571307) (lf 1117015865977405536) (lf 58827026571307) (lf 58827026571307)) (node (lf 57729259987013) (lf 7600959383852160712768) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 6936714439023520940044) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403029131) (lf 3408225) (lf 8781713133058793504830) (lf 10403029131)) (node (lf 61027123585067) (lf 9150503878454858579992) (lf 61027123585067) (lf 61027123585067)) (node (lf 936861435992506508) (lf 9150539936938691559502) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 110016382146554406048989228) (lf 96766553096206) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14295441557) (lf 1116982327987077144) (lf 14295441557) (lf 14295441557)) (node (lf 101717107859607) (lf 9372062974519473537064) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728659) (lf 1044957720103157796) (lf 1728659) (lf 1728659)) (node (lf 132506789224625) (lf 828755800930730020) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1368227) (lf 1080963977066709046) (lf 1368227) (lf 1368227)) (node (lf 69823216672815) (lf 927847081589604398) (lf 69823216672815) (lf 69823216672815)) (node (lf 1558312547454173258) (lf 76974940848136) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 2089211) (lf 127554489745446) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 7010609522600271380530) (lf 10000375941)) (node (lf 59926403964965) (lf 774702701878804504) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147913) (lf 9371873836529263165504) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 6567833600744187363340) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13758472325) (lf 3195245) (lf 130857453863016) (lf 13758472325)) (node (lf 4362477613) (lf 9372062965723380514840) (lf 4362477613) (lf 4362477613)) (node (lf 131405532717199) (lf 9372063005305799114848) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906480301) (lf 127552879132686) (lf 15906480301) (lf 15906480301))) (node (node (lf 10330573011789929414664) (lf 1008913530189774888) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107875993) (lf 8855256905078282829868) (lf 101717107875993) (lf 101717107875993)) (node (lf 680007) (lf 116010826203184) (lf 680007) (lf 680007)) (node (lf 16712114419) (lf 8707664933691781955620) (lf 16712114419) (lf 16712114419))) (node (node (lf 88859811084653856798556166) (lf 1008913531800387648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926223028272) (lf 1117004865827602478) (lf 175926223028272) (lf 175926223028272)) (node (lf 2089183) (lf 91268592222216) (lf 2089183) (lf 2089183)) (node (lf 1720444884832141374) (lf 846777896424407082) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 10134610055) (lf 3178821) (lf 936853188446388286) (lf 10134610055)) (node (lf 97318390292621) (lf 954846689523777560) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443753096) (lf 9371864833728054919240) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 12349177868) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113259295359110) (lf 3424633) (lf 113259295359110) (lf 113259295359110)) (node (lf 1080969475564863656) (lf 1008898681950552104) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6510223439) (lf 1004406080392364044) (lf 6510223439) (lf 6510223439)) (node (lf 140203773452495) (lf 828759098391920660) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14564139161) (lf 1008900885470511148) (lf 14564139161) (lf 14564139161)) (node (lf 4228276267) (lf 9150485875051465343020) (lf 4228276267) (lf 4228276267)) (node (lf 2023647) (lf 129756533555308) (lf 2023647) (lf 2023647)) (node (lf 16712130803) (lf 8560145024297365651492) (lf 16712130803) (lf 16712130803))) (node (node (lf 57727112241161) (lf 1117002671837872200) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412161093) (lf 1144050653250650158) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 7674692286165279014920) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 8560226092389193351210) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 8707709976285125509168) (lf 1138821)) (node (lf 101716705222793) (lf 1144027568137027662) (lf 101716705222793) (lf 101716705222793)) (node (lf 6912811079) (lf 9371873831031705026614) (lf 6912811079) (lf 6912811079)) (node (lf 15906709733) (lf 78074720927756) (lf 15906709733) (lf 15906709733))) (node (node (lf 756688309476966532) (lf 3539279) (lf 129754989428796) (lf 756688309476966532)) (node (lf 8707709976289488437388) (lf 9371810764144247308312) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 9371873843126332932172) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 7674512145478718750734) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013756563) (lf 878301993096364056) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460931465236) (lf 8265060171711282511912) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 132506252353741) (lf 1004393987374891044) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510795824) (lf 104463537258516) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 157234323701774) (lf 139646432993326) (lf 157234323701774) (lf 157234323701774)) (node (lf 4362592311) (lf 9372026947921477763116) (lf 4362592311) (lf 4362592311)) (node (lf 14564368537) (lf 15571083368) (lf 14564368537) (lf 14564368537)) (node (lf 136905641238713) (lf 96768163708966) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 8781695110963702595632) (lf 2483101701)) (node (lf 94569476931722) (lf 1144046259834699888) (lf 94569476931722) (lf 94569476931722)) (node (lf 57729259970569) (lf 9150485886046581620800) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 90169349013516) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3514795) (lf 8707800059272789360708) (lf 11476787339)) (node (lf 61026049777679) (lf 8855364980474223640600) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 9371954909019137376334) (lf 1695823) (lf 1695823)) (node (lf 132507057873101) (lf 12349194254) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1237015) (lf 1143997876692082712) (lf 1237015) (lf 1237015)) (node (lf 135802505322675) (lf 918828887084220460) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762089264516544363790356) (lf 1004399485067329574) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367650955440) (lf 8707628904894762926116) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3020234789) (lf 1144014369366392867) (lf 3020234789) (lf 3020234789)) (node (lf 12886466742) (lf 1116998268757737518) (lf 12886466742) (lf 12886466742)) (node (lf 1728715) (lf 78074452492296) (lf 1728715) (lf 1728715)) (node (lf 17114816747) (lf 828759099868315690) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221666949) (lf 3522871) (lf 103366038880306) (lf 13221666949)) (node (lf 33538393350181) (lf 7527046284777389129752) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107668906181) (lf 9371900858127027437632) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807456308923179341512744) (lf 7231916387398939181068) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 122891) (lf 3162479) (lf 122891) (lf 122891)) (node (lf 62126769446953) (lf 7379472340983537303592) (lf 62126769446953) (lf 62126769446953)) (node (lf 8781650092566125297806) (lf 1004399483054063624) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574767) (lf 6567779561946705330196) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1261056275853246472) (lf 819749701120606252) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 136902151184553) (lf 7527136367765052981292) (lf 136902151184553) (lf 136902151184553)) (node (lf 581655) (lf 950363986791481392) (lf 581655) (lf 581655)) (node (lf 16712114389) (lf 855785095276511268) (lf 16712114389) (lf 16712114389))) (node (node (lf 127005875298439) (lf 1116999922857476160) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953575609) (lf 1080977167783411758) (lf 12953575609) (lf 12953575609)) (node (lf 193520556802136) (lf 93467615510536) (lf 193520556802136) (lf 193520556802136)) (node (lf 140204578824383) (lf 7010609518202224869418) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 1062963873617641552) (lf 13356032135)) (node (lf 130303739125925) (lf 1143997876691910680) (lf 130303739125925) (lf 130303739125925)) (node (lf 5167996939) (lf 9150512912042392404040) (lf 5167996939) (lf 5167996939)) (node (lf 136904835670185) (lf 8560136003903971360780) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3288457225) (lf 3539321) (lf 3288457225) (lf 3288457225)) (node (lf 133602945163411) (lf 8264961092519480180776) (lf 133602945163411) (lf 133602945163411)) (node (lf 5436448841) (lf 1071972719187050508) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788374734) (lf 96766955749396) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1269899) (lf 1116987276527599660) (lf 1269899) (lf 1269899)) (node (lf 1414197357364871210) (lf 8265060173910305767468) (lf 1414197357364871210) (lf 1414197357364871210)) (node (lf 2023575) (lf 1827000) (lf 2023575) (lf 2023575)) (node (lf 17114783987) (lf 8560226089090658467876) (lf 17114783987) (lf 17114783987))) (node (node (lf 57727649128457) (lf 927853686511222860) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115943859833552900) (lf 7822284278442500816950) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 7231979435594699227144) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 129753781469226) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 8560145030894435418160) (lf 1138823)) (node (lf 6789194545579406164104) (lf 1080980471888609364) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13893181639) (lf 9371900852629469298742) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 7010429357724455305228) (lf 16443613413) (lf 16443613413))) (node (node (lf 900812294652502150) (lf 3539285) (lf 8560172060188781084734) (lf 900812294652502150)) (node (lf 61026184060971) (lf 8265042148516679974936) (lf 61026184060971) (lf 61026184060971)) (node (lf 130305886871749) (lf 9371900864724097204300) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 7010501416418004992014) (lf 15772246187) (lf 15772246187))) (node (node (lf 46730922074131) (lf 918823944382414872) (lf 46730922074131) (lf 46730922074131)) (node (lf 11437512784544503480342) (lf 8855364989270316662824) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1080978823360118984) (lf 950357388916310052) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192107217) (lf 134150351650836) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15101075609) (lf 900827140072210486) (lf 15101075609) (lf 15101075609)) (node (lf 8523358271) (lf 918834384642424878) (lf 8523358271) (lf 8523358271)) (node (lf 16711885001) (lf 16376291444) (lf 16711885001) (lf 16711885001)) (node (lf 1121531563521933496) (lf 8560090982201348735014) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 130853695766576) (lf 4630618117)) (node (lf 128654337392778) (lf 7084306412609045069848) (lf 128654337392778) (lf 128654337392778)) (node (lf 99135754527523827993837576) (lf 8265060184905422045248) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040911015) (lf 828755799320117260) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 8707908152260916215888) (lf 7453250302387237781643)) (node (lf 3288719405) (lf 8855392002071987912728) (lf 3288719405) (lf 3288719405)) (node (lf 12322920481182758551566) (lf 8855446078252865290324) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 130307900154029) (lf 103363622961166) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10268893331) (lf 92369915854888) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651925158) (lf 1080958476085477420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098997070630109380) (lf 950356289807319082) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16443662515) (lf 6936768495413189017636) (lf 16443662515) (lf 16443662515))) (node (node (lf 774711505958748292) (lf 900827140743299136) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 139650863194294) (lf 1008916274136809518) (lf 139650863194294) (lf 139650863194294)) (node (lf 1663131) (lf 6493992579054663139336) (lf 1663131) (lf 1663131)) (node (lf 16443613373) (lf 8707655929791062081578) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 1006706695) (lf 3506491) (lf 104465550524466) (lf 1006706695)) (node (lf 59927477755949) (lf 8855211858086892765208) (lf 59927477755949) (lf 59927477755949)) (node (lf 119311039013001) (lf 9150666030031676768320) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835915977) (lf 96766418878476) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 647183) (lf 3375473) (lf 647183) (lf 647183)) (node (lf 106114751766697) (lf 8264916056523206393896) (lf 106114751766697) (lf 106114751766697)) (node (lf 44535523156041) (lf 14966390792) (lf 44535523156041) (lf 44535523156041)) (node (lf 110620845065368920025317422) (lf 9002749779680795328532) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12416393367) (lf 864785690951942188) (lf 12416393367) (lf 12416393367)) (node (lf 1116998273120780456) (lf 8855301941074556616748) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827033) (lf 1062972119417978928) (lf 1827033) (lf 1827033)) (node (lf 2023543) (lf 1098979475154960420) (lf 2023543) (lf 2023543))) (node (node (lf 8486322021408760414342) (lf 927851485340483656) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953526449) (lf 1080980466318344238) (lf 12953526449) (lf 12953526449)) (node (lf 123709958062288) (lf 8560081958509419560968) (lf 123709958062288) (lf 123709958062288)) (node (lf 1148555359906676926) (lf 9002857878166480322602) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1677795333) (lf 3424585) (lf 15839199340) (lf 1677795333)) (node (lf 97318390243469) (lf 7600878297068635340824) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772278987) (lf 9150539933640156676168) (lf 15772278987) (lf 15772278987)) (node (lf 9150634525732254580904) (lf 8707718963693170966540) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5435924489) (lf 3359103) (lf 5435924489) (lf 5435924489)) (node (lf 133052920774802) (lf 7600923341861002149928) (lf 133052920774802) (lf 133052920774802)) (node (lf 62128917192777) (lf 950357387439915022) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 9002812830075578630164) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403094669) (lf 105564055535662) (lf 10403094669) (lf 10403094669)) (node (lf 499757) (lf 7822347323339725979692) (lf 499757) (lf 499757)) (node (lf 5973385289) (lf 1062965523153518652) (lf 5973385289) (lf 5973385289)) (node (lf 16577781943) (lf 127554355527716) (lf 16577781943) (lf 16577781943))) (node (node (lf 128104447402149) (lf 1008918479804039244) (lf 128104447402149) (lf 128104447402149)) (node (lf 125908377215173) (lf 9371810780636921724982) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 107761266884616) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 7010564485504485965872) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 8560172052492199690288) (lf 1204363)) (node (lf 8560118009301034123400) (lf 1144030866671910996) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893165191) (lf 9150666024534118629430) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 6272631652368769122316) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885787659) (lf 3391835) (lf 114361960628286) (lf 2885787659)) (node (lf 34637770743847) (lf 7600977376260437671960) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912724033677) (lf 9150666036628746534988) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722662989) (lf 6936741461720796839950) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10268876947) (lf 1008895936929988632) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669491) (lf 9150593959243499175976) (lf 135802102669491) (lf 135802102669491)) (node (lf 696403) (lf 950363985986175012) (lf 696403) (lf 696403)) (node (lf 132507191877809) (lf 8560036937906308562980) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 319523) (lf 954863187500105782) (lf 319523) (lf 319523)) (node (lf 516143) (lf 1116992771199516718) (lf 516143) (lf 516143)) (node (lf 761931) (lf 6493884492663606050824) (lf 761931) (lf 761931)) (node (lf 1121530463204868280) (lf 12349390886) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 9463472261) (lf 3309873) (lf 936849889508851762) (lf 9463472261)) (node (lf 26941055131661) (lf 7822176175558769311768) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147973) (lf 7822347334334842257472) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 7674611223571009454092) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270128132100) (lf 3228009) (lf 129756331606096) (lf 9887797121270128132100)) (node (lf 62126769446959) (lf 9150593950447406153752) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912858300559) (lf 9372026969911710318676) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177901) (lf 107761669537806) (lf 16175177901) (lf 16175177901))) (node (node (lf 12282159239) (lf 900827139132686376) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 7379517379178834346028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729171) (lf 1004417077522071594) (lf 729171) (lf 729171)) (node (lf 2007157) (lf 828760198977306660) (lf 2007157) (lf 2007157))) (node (node (lf 1026915284114751620) (lf 927848738507571264) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187619047702576) (lf 927853678659469358) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321741) (lf 90169080578056) (lf 6510321741) (lf 6510321741)) (node (lf 137455329968316) (lf 7010564482205951082538) (lf 137455329968316) (lf 137455329968316)))) (node (node (node (lf 9597689991) (lf 3473729) (lf 134152364916786) (lf 9597689991)) (node (lf 59926403915789) (lf 864774695634190360) (lf 59926403915789) (lf 59926403915789)) (node (lf 7969930299079227113608) (lf 7822338331533634011208) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388489) (lf 97865930522636) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 113259295359110) (lf 3506545) (lf 113259295359110) (lf 113259295359110)) (node (lf 105564995944616) (lf 864783491727212584) (lf 105564995944616) (lf 105564995944616)) (node (lf 53331750412361) (lf 1004399483322499084) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735783) (lf 6494019607249497178132) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 101715094446217) (lf 918841537910636588) (lf 101715094446217) (lf 101715094446217)) (node (lf 1116998273120665752) (lf 7600959372857044434988) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1728711) (lf 950363986925699122) (lf 1728711) (lf 1728711)) (node (lf 8121147447) (lf 8560136017098110894116) (lf 8121147447) (lf 8121147447))) (node (node (lf 22542605918217) (lf 1008916280780783688) (lf 22542605918217) (lf 22542605918217)) (node (lf 1614019) (lf 1117015860944044078) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 97865662087176) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 7674728333653995716650) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926082057) (lf 3391821) (lf 7674728343549600366652) (lf 40134926082057)) (node (lf 130304007577741) (lf 9150404799263056248856) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 9371954905720602493000) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 8707800028486463782924) (lf 7449976939) (lf 7449976939))) (node (node (lf 1225023082331226124) (lf 3473791) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 3422855189) (lf 9150449844055423057960) (lf 3422855189) (lf 3422855189)) (node (lf 114912858317001) (lf 14161133582) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913457) (lf 936849887495585812) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1548437) (lf 113262784528430) (lf 1548437) (lf 1548437)) (node (lf 1581245) (lf 8265096202707324796972) (lf 1581245) (lf 1581245)) (node (lf 8120967257) (lf 14966816828) (lf 8120967257) (lf 8120967257)) (node (lf 1693419988264583272) (lf 6567806593440074252326) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 128105521160359) (lf 1144026468625399884) (lf 128105521160359) (lf 128105521160359)) (node (lf 125908377182341) (lf 7600977392753112088630) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852597349) (lf 8707908112678497615880) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 846777896827060272) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 90119) (lf 3473689) (lf 7010609521500759752752) (lf 90119)) (node (lf 101716168319113) (lf 1117005968225271886) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670172895966150788) (lf 9371864823832450269238) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 7010402336126691033100) (lf 7315693605) (lf 7315693605))) (node (node (lf 92919001325701) (lf 3440975) (lf 114361826410556) (lf 92919001325701)) (node (lf 8707655931444491223180) (lf 7822284261949826400280) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344237589254090412032012) (lf 8265069198701746569292) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 129751768203276) (lf 16846266603) (lf 16846266603))) (node (node (lf 10134659219) (lf 89620398587928) (lf 10134659219) (lf 10134659219)) (node (lf 7852236821) (lf 8855337967672552390696) (lf 7852236821) (lf 7852236821)) (node (lf 132506252353743) (lf 950363984912433172) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129454063665) (lf 7674692292762348781588) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 19193643030) (lf 136350381572142) (lf 19193643030) (lf 19193643030)) (node (lf 532543) (lf 9150593961442522431532) (lf 532543) (lf 532543)) (node (lf 15101272277) (lf 14161674320) (lf 15101272277) (lf 15101272277)) (node (lf 136905775554745) (lf 7010555472807673069606) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 8781587024572645507120) (lf 7158066364012550996100)) (node (lf 3154468875) (lf 1144037461594194016) (lf 3154468875) (lf 3154468875)) (node (lf 57729796874309) (lf 7822320312737077985344) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 7010501415318493364236) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 3440993) (lf 129755123646526) (lf 11476770955)) (node (lf 61026049810447) (lf 9371864807339775852568) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062963875027697804) (lf 9371900865823608832078) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13429720636300764741676) (lf 7010564466812788293646) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117108257235077) (lf 1116999920173121560) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669479) (lf 819749693805674540) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 1062972118612672548) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587536) (lf 6936741473815424745508) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1400995) (lf 1080971125167358006) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 954868679756480558) (lf 8523341879) (lf 8523341879)) (node (lf 1827019) (lf 6493893499862860808200) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 130853024677926) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074117765) (lf 3408183) (lf 7674692309255023198258) (lf 11074117765)) (node (lf 33538124898317) (lf 6715389545532692463640) (lf 33538124898317) (lf 33538124898317)) (node (lf 119311039013061) (lf 8265096213702441074752) (lf 119311039013061) (lf 119311039013061)) (node (lf 66527500509225) (lf 828759097855049740) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13758734477) (lf 3244397) (lf 134155988795496) (lf 13758734477)) (node (lf 62126769446957) (lf 774711497971826728) (lf 62126769446957) (lf 62126769446957)) (node (lf 131405532684431) (lf 9372063014101892137072) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855504637150434525356) (lf 129751902421006) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1261056275853262868) (lf 1144021519011135528) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 136901614297257) (lf 9150404810258172526636) (lf 136901614297257) (lf 136901614297257)) (node (lf 974931) (lf 122607895969840) (lf 974931) (lf 974931)) (node (lf 136905641320661) (lf 9002812838871671652388) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 88859811120682653817520134) (lf 1080969474624847936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223011888) (lf 1144026463994478638) (lf 175926223011888) (lf 175926223011888)) (node (lf 1843297) (lf 7231889363602151653384) (lf 1843297) (lf 1843297)) (node (lf 1720444884832075838) (lf 855785095679164458) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 12752191550) (lf 11208351879)) (node (lf 130304007577771) (lf 1008889885857529880) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663051) (lf 7822347338732888768584) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 7010609501709550452748) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1006739465) (lf 3449251) (lf 1006739465) (lf 1006739465)) (node (lf 1466419) (lf 1080956277062221864) (lf 1466419) (lf 1466419)) (node (lf 7583965263) (lf 950363984375562252) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762366017742) (lf 6936768486617095995412) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 119309428007049) (lf 1008913530458210348) (lf 119309428007049) (lf 119309428007049)) (node (lf 8254808107) (lf 9371846803936382615596) (lf 8254808107) (lf 8254808107)) (node (lf 1826967) (lf 129757338861676) (lf 1826967) (lf 1826967)) (node (lf 17114800375) (lf 8707718976887310499876) (lf 17114800375) (lf 17114800375))) (node (node (lf 26940786647049) (lf 927853678659469347) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734143692805) (lf 7379562420672666271798) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925351) (lf 8560136001704948105224) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 8707800044979138199594) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 9002857881465015205936) (lf 1204357)) (node (lf 128105521225897) (lf 1008922875703066708) (lf 128105521225897) (lf 128105521225897)) (node (lf 6912860231) (lf 8265096208204882935862) (lf 6912860231) (lf 6912860231)) (node (lf 16443580645) (lf 6272559594774731063308) (lf 16443580645) (lf 16443580645))) (node (node (lf 900803497552822404) (lf 3375445) (lf 130854501072956) (lf 900803497552822404)) (node (lf 26941189349415) (lf 7527172385566955733016) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082885) (lf 8265096220299510841420) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 81373390077966) (lf 16040943819) (lf 16040943819))) (node (node (lf 7748434236364146507923) (lf 864780748853870616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460260261908) (lf 8855355982071061905448) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 132506252353737) (lf 1004396186398179364) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488242360368) (lf 114359142055956) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1581209) (lf 139651063988270) (lf 1581209) (lf 1581209)) (node (lf 69823350956087) (lf 9372062976718496792620) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272265) (lf 15839420524) (lf 15101272265) (lf 15101272265)) (node (lf 136905641107641) (lf 828760199111524390) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 127555160834096) (lf 4630585349)) (node (lf 128654404575394) (lf 1144050657881211000) (lf 128654404575394) (lf 128654404575394)) (node (lf 57729796874249) (lf 9371846814931498893376) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 91268860657676) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3539297) (lf 114362363281476) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 9150512885654113337368) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028331806735) (lf 9150666037728258162766) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057873069) (lf 7010609502809062080526) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 204823) (lf 1144021517937393688) (lf 204823) (lf 204823)) (node (lf 135801968418983) (lf 927836086473179180) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632852) (lf 122607895887910) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085497268139327664) (lf 93469494558756) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 88255274378863047984037892) (lf 1144014369366499382) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139650863194294) (lf 1144019866924613678) (lf 139650863194294) (lf 139650863194294)) (node (lf 2056403) (lf 6493920521460625080328) (lf 2056403) (lf 2056403)) (node (lf 16846332141) (lf 6936768498711723900970) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 7231979458684443410482) (lf 13221798021)) (node (lf 26941055082509) (lf 7600833261072361553944) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502109321) (lf 8855446067257749012544) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803303) (lf 7674638245168773726220) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5301723147) (lf 3211631) (lf 5301723147) (lf 5301723147)) (node (lf 7583703081) (lf 7527046293573482151976) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125265038) (lf 122607895642120) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856700463) (lf 828752501322055700) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10268893333) (lf 878301994438541356) (lf 10268893333) (lf 10268893333)) (node (lf 136902151184537) (lf 7600923344060025405484) (lf 136902151184537) (lf 136902151184537)) (node (lf 974871) (lf 1004407182319927344) (lf 974871) (lf 974871)) (node (lf 136905641205973) (lf 936849888569327652) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 819747502366670982) (lf 1144019869408149568) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12953575601) (lf 1117005965339246638) (lf 12953575601) (lf 12953575601)) (node (lf 193520556802128) (lf 6567833598545164107784) (lf 193520556802128) (lf 193520556802128)) (node (lf 140204310388927) (lf 7231970447087142141994) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 1098992670636671056) (lf 7305658333200028598407)) (node (lf 130304812884139) (lf 7084369463003828371480) (lf 130304812884139) (lf 130304812884139)) (node (lf 13893214411) (lf 9371873840927309676616) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063176) (lf 8707709956493916209164) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5435940873) (lf 3187075) (lf 5435940873) (lf 5435940873)) (node (lf 100067571941522) (lf 9371765736944066543656) (lf 100067571941522) (lf 100067571941522)) (node (lf 62128917192781) (lf 14161117196) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788341966) (lf 828760197903564820) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1269909) (lf 1116999921515298860) (lf 1269909) (lf 1269909)) (node (lf 1548349) (lf 8855355984270085161004) (lf 1548349) (lf 1548349)) (node (lf 9076798002143725928598) (lf 1004407183125233724) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577880247) (lf 8707800041680603316260) (lf 16577880247) (lf 16577880247))) (node (node (lf 97318121824421) (lf 954875282128011340) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111747322053) (lf 8265006136212335362102) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 8560145008904202862600) (lf 1990891) (lf 1990891)) (node (lf 3391755) (lf 130853293113386) (lf 3391755) (lf 3391755))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 8707718983484380266544) (lf 1204359)) (node (lf 8560118009301034123428) (lf 1117009266760155220) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15503794375) (lf 8855446061760190873654) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 7231790286609372577804) (lf 15906676933) (lf 15906676933))) (node (node (lf 900812294652502148) (lf 3359063) (lf 107764890763326) (lf 900812294652502148)) (node (lf 34637904994343) (lf 8855337958876459368472) (lf 34637904994343) (lf 34637904994343)) (node (lf 112713566560397) (lf 8855446073854818779212) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 8707601871202370748430) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5704425491) (lf 918841536568459288) (lf 5704425491) (lf 5704425491)) (node (lf 105015777091763) (lf 9371873823335123632168) (lf 105015777091763) (lf 105015777091763)) (node (lf 1080987069898670284) (lf 122607895871524) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192107185) (lf 6494001601647080685604) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 15033958552) (lf 918834390481076278) (lf 15033958552) (lf 15033958552)) (node (lf 4228309039) (lf 954863182198259758) (lf 4228309039) (lf 4228309039)) (node (lf 14564270233) (lf 16376389748) (lf 14564270233) (lf 14564270233)) (node (lf 1121531563521802424) (lf 9002812839971183280166) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 2483200005) (lf 3408175) (lf 134152230699056) (lf 2483200005)) (node (lf 1417261) (lf 7379454317788934766616) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 8855355995265201438784) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 6936741460621285212172) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3309923) (lf 8781695128555888640080) (lf 1155085)) (node (lf 3288719401) (lf 9150539907251877609496) (lf 3288719401) (lf 3288719401)) (node (lf 12322920481182758518798) (lf 9150593983432754987092) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16175177957) (lf 8560145012202737745934) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268893319) (lf 819747502097350696) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651925142) (lf 1116987273641312300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 972894631594852500) (lf 1004399485335765034) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16577880243) (lf 8560081973902582349860) (lf 16577880243) (lf 16577880243))) (node (node (lf 1026915284316102818) (lf 918839888039215168) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 17047216310) (lf 1080973869248479278) (lf 17047216310) (lf 17047216310)) (node (lf 2056347) (lf 6936714436824497684488) (lf 2056347) (lf 2056347)) (node (lf 16779215084) (lf 9002803834970951778346) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 8707800049377184710706) (lf 2617319431)) (node (lf 59926672416781) (lf 9150359763266782461976) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035209) (lf 9372026958916594040896) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915945) (lf 6936777489418304241676) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5301985295) (lf 3441009) (lf 5301985295) (lf 5301985295)) (node (lf 132503030833321) (lf 8855211866882985787432) (lf 132503030833321) (lf 132503030833321)) (node (lf 53331750412365) (lf 1004392886252634124) (lf 53331750412365) (lf 53331750412365)) (node (lf 110621361574202983892762670) (lf 90169885884436) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 101715094462601) (lf 878307491996762156) (lf 101715094462601) (lf 101715094462601)) (node (lf 1116998273120780440) (lf 9150449846254446313516) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1777863) (lf 14161412144) (lf 1777863) (lf 1777863)) (node (lf 8121147507) (lf 12349374500) (lf 8121147507) (lf 8121147507))) (node (node (lf 1035927981061849222) (lf 927851487487967304) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 869299194305118384) (lf 1117009263874179118) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 843877) (lf 8707655911099364409352) (lf 843877) (lf 843877)) (node (lf 1148553160883421374) (lf 103365502009386) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 2751668233) (lf 3457353) (lf 16376070260) (lf 2751668233)) (node (lf 130304007577765) (lf 7822239225953552613400) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893197963) (lf 9371900862525073948744) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579047833768) (lf 9002866868873060663308) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5436219405) (lf 3383707) (lf 5436219405) (lf 5436219405)) (node (lf 4094058533) (lf 7822284270745919422504) (lf 4094058533) (lf 4094058533)) (node (lf 6510223433) (lf 950362884998135822) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946257) (lf 97866467393556) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12684845205) (lf 107215269134382) (lf 12684845205) (lf 12684845205)) (node (lf 4362575917) (lf 8265069181109560524844) (lf 4362575917) (lf 4362575917)) (node (lf 8120901717) (lf 1062972120223285308) (lf 8120901717) (lf 8120901717)) (node (lf 9372063017957968363702) (lf 129753378816036) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 101716705222823) (lf 1080976073842098252) (lf 101716705222823) (lf 101716705222823)) (node (lf 117111478853765) (lf 8855337975369133785142) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 8560226073697495678984) (lf 1990819) (lf 1990819)) (node (lf 3326221) (lf 8560090987698906873904) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335435) (lf 3309861) (lf 8707746005082144538672) (lf 1335435)) (node (lf 8560118009301034107016) (lf 1080987066810892384) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15503777927) (lf 9372026953419035902006) (lf 15503777927) (lf 15503777927)) (node (lf 15369543845) (lf 6493992581253686394892) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885804043) (lf 3539291) (lf 8707908142365311565886) (lf 2885804043)) (node (lf 25841409253391) (lf 7822338305145354944536) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323533) (lf 9372026965513663807564) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722466349) (lf 8707628892800135020558) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108257235091) (lf 1008913529116033048) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091751) (lf 9371954888128416448552) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745107) (lf 1004407181514620964) (lf 1745107) (lf 1745107)) (node (lf 132507057856721) (lf 91270471270436) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 352291) (lf 954870335600754742) (lf 352291) (lf 352291)) (node (lf 8523341871) (lf 1144014369366392878) (lf 8523341871) (lf 8523341871)) (node (lf 1007709) (lf 6936606350433440595976) (lf 1007709) (lf 1007709)) (node (lf 2056315) (lf 7010609516003201613862) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000343173) (lf 3326257) (lf 1062950679075455026) (lf 10000343173)) (node (lf 59926672416811) (lf 8264898033328603856920) (lf 59926672416811) (lf 59926672416811)) (node (lf 110514274869385) (lf 8265069192104676802624) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642341) (lf 8707628891700623392780) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11610988683) (lf 3309929) (lf 134154378182736) (lf 11610988683)) (node (lf 7583703087) (lf 9371954879332323426328) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967751) (lf 9372062998708729348180) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057627309) (lf 8560226076996030562318) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 819738705199775878) (lf 927848736896958504) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106115288719529) (lf 7527091331768779194412) (lf 106115288719529) (lf 106115288719529)) (node (lf 729159) (lf 14161362986) (lf 729159) (lf 729159)) (node (lf 66528306159701) (lf 6936777502612443775012) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 30239724216359) (lf 954868685058244672) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702576) (lf 954875276826345518) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820749) (lf 6494001586253917896712) (lf 6241820749) (lf 6241820749)) (node (lf 16376496316) (lf 8560090984400371990570) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 1062952878501363772) (lf 10134560903)) (node (lf 59927477723149) (lf 900803493190025240) (lf 59927477723149) (lf 59927477723149)) (node (lf 8560226109437932765320) (lf 8265060189303468556360) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388457) (lf 846777894411141132) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 113259295359110) (lf 3252619) (lf 113259295359110) (lf 113259295359110)) (node (lf 131953275011240) (lf 900812289283047464) (lf 131953275011240) (lf 131953275011240)) (node (lf 62127843434569) (lf 116010825908236) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192058063) (lf 6936741465019331723284) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 119309428007061) (lf 927848737165393964) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228358195) (lf 7822320301741961707564) (lf 4228358195) (lf 4228358195)) (node (lf 2023635) (lf 14161428530) (lf 2023635) (lf 2023635)) (node (lf 8523800691) (lf 8707709969688055742500) (lf 8523800691) (lf 8523800691))) (node (node (lf 57727112241189) (lf 1080973872671359048) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630403) (lf 1144037459110920238) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 846777894142705672) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 8560172049193664806954) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760605869319544422404) (lf 3457357) (lf 8560172059089269456956) (lf 79791760605869319544422404)) (node (lf 103915460010125) (lf 9371765728147973521432) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 9150666034429723279432) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 8781587004781436207116) (lf 7315742763) (lf 7315742763))) (node (node (lf 1225023082331226120) (lf 3506559) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 7852154917) (lf 9371810772940340330536) (lf 7852154917) (lf 7852154917)) (node (lf 123709085573325) (lf 14966439950) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856716849) (lf 1062950677062189076) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1548429) (lf 116561319460910) (lf 1548429) (lf 1548429)) (node (lf 1548461) (lf 8855392013067104190508) (lf 1548461) (lf 1548461)) (node (lf 6510288921) (lf 1044957721847988286) (lf 6510288921) (lf 6510288921)) (node (lf 1693419988264583256) (lf 6936741474914936373286) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 128104447402121) (lf 954876381639639118) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670172896167502018) (lf 7822338321638029361206) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 127552476479496) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 855785096081817648) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490073) (lf 7231970450385677025328) (lf 77978150488493595035746308)) (node (lf 128105521160357) (lf 1117005970372755534) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630279) (lf 7822347328837284118582) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 7674485122781442850828) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370117) (lf 3457359) (lf 8707908141265799938108) (lf 110511187370117)) (node (lf 8707709976289488486540) (lf 8855301930079440338968) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827885064449117683724) (lf 8855365009061525962828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 130851279847436) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 107212584632344) (lf 12013707411) (lf 12013707411)) (node (lf 7852040213) (lf 9371846801737359360040) (lf 7852040213) (lf 7852040213)) (node (lf 123709085556937) (lf 14161182740) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510992464) (lf 9002857866071852417044) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 19193643022) (lf 136352529055790) (lf 19193643022) (lf 19193643022)) (node (lf 8523358271) (lf 9371954890327439704108) (lf 8523358271) (lf 8523358271)) (node (lf 14564368585) (lf 14966980688) (lf 14564368585) (lf 14564368585)) (node (lf 136905775456441) (lf 8560081975002093977638) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1089541) (lf 3326247) (lf 114361021104176) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 1144037463741677664) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 8265042170506912530496) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 8560027917512914272268) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 3473761) (lf 130854635290686) (lf 13624254603)) (node (lf 34637770711055) (lf 7822347312344609701912) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062962225558880396) (lf 8855446074954330406990) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13429734148748914294828) (lf 97866064740366) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 14295408773) (lf 1143997876691820568) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841255) (lf 864785690750468140) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 14161313828) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587504) (lf 7010528450110397169700) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1466531) (lf 1116992774085738550) (lf 1466531) (lf 1466531)) (node (lf 8523341871) (lf 1008911876090232878) (lf 8523341871) (lf 8523341871)) (node (lf 2056415) (lf 7010402333927667777544) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 134151559610406) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 8560136024794692288562) (lf 13221601413)) (node (lf 59927477723179) (lf 7084324427007554584600) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035269) (lf 8855392024062220468288) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487820872) (lf 6936768482219049484300) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 918828891447050372) (lf 3309933) (lf 130857722298476) (lf 918828891447050372)) (node (lf 7583703085) (lf 6715389554328785485864) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297862) (lf 1004392885984198664) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 130851414065166) (lf 1957999) (lf 1957999))) (node (node (lf 10330573011789929414664) (lf 94568939110444) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 136901614297241) (lf 9371765739143089799212) (lf 136901614297241) (lf 136901614297241)) (node (lf 679959) (lf 950362887279837232) (lf 679959) (lf 679959)) (node (lf 16443662549) (lf 97867541135396) (lf 16443662549) (lf 16443662549))) (node (node (lf 100616656707719) (lf 1080971125838446656) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575613) (lf 954876376337989678) (lf 12953575613) (lf 12953575613)) (node (lf 1585320401323098192) (lf 7674611221371986198536) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1720444884563640382) (lf 1062950678538584106) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 13154844740) (lf 13355835527)) (node (lf 103915460059301) (lf 1080947480969199640) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302231115) (lf 8265069196502723313736) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803241) (lf 7231970430594467725324) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3288457229) (lf 3473785) (lf 3288457229) (lf 3288457229)) (node (lf 450611) (lf 1116985074618056744) (lf 450611) (lf 450611)) (node (lf 53331750395977) (lf 1004407179904008204) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788374758) (lf 8560081965106489327636) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7969822186296669536392) (lf 1080958479508570156) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1414164371881738282) (lf 7600977387255553949740) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 2023623) (lf 130856850489454) (lf 2023623) (lf 2023623)) (node (lf 16712130791) (lf 104464611000356) (lf 16712130791) (lf 16712130791))) (node (node (lf 57727649128485) (lf 927853684363739212) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681079912863791333380) (lf 7527136373262611120182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 8781496930589865377800) (lf 1990887) (lf 1990887)) (node (lf 3514795) (lf 114360618450986) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 103365904662576) (lf 1335429)) (node (lf 128104984289417) (lf 1008922877850550356) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302181895) (lf 8855392018564662329398) (lf 5302181895) (lf 5302181895)) (node (lf 15638241477) (lf 6493920523659648335884) (lf 15638241477) (lf 15638241477))) (node (node (lf 900812293645844612) (lf 3391829) (lf 134153036005436) (lf 900812293645844612)) (node (lf 34637904994347) (lf 7600959361861928157208) (lf 34637904994347) (lf 34637904994347)) (node (lf 130306155323595) (lf 8855392030659290234956) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 6272631653468280750094) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220629) (lf 878307490654584856) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 9150503887250951602216) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906966728) (lf 950356289404665892) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312604388730732592) (lf 127553281785876) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1843353) (lf 864791194952532022) (lf 1843353) (lf 1843353)) (node (lf 4362592303) (lf 864791188308672558) (lf 4362592303) (lf 4362592303)) (node (lf 16711950553) (lf 15839518828) (lf 16711950553) (lf 16711950553)) (node (lf 136904835801273) (lf 6936777503711955402790) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1409392645) (lf 3309867) (lf 8781713125362212110384) (lf 1409392645)) (node (lf 1053936882281627786) (lf 6346436649659320827928) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485877828) (lf 7600977398250670227520) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 6494019602851450667020) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476885643) (lf 3162467) (lf 8707908145663846449220) (lf 11476885643)) (node (lf 1450033) (lf 9371873814539030609944) (lf 1450033) (lf 1450033)) (node (lf 12322920481182758551622) (lf 9372026966613175435342) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 15906726093) (lf 7231970431693979353102) (lf 15906726093) (lf 15906726093))) (node (node (lf 3691192343) (lf 774711505823563816) (lf 3691192343) (lf 3691192343)) (node (lf 105015642742935) (lf 954857684640055340) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771141) (lf 1044957720237375526) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852679219) (lf 6567833613938326896676) (lf 7852679219) (lf 7852679219))) (node (node (lf 95119098552453) (lf 1144021519950659638) (lf 95119098552453) (lf 95119098552453)) (node (lf 139650863194294) (lf 918844280247222318) (lf 139650863194294) (lf 139650863194294)) (node (lf 1728667) (lf 81372987424776) (lf 1728667) (lf 1728667)) (node (lf 16846332093) (lf 7010555475006696325162) (lf 16846332093) (lf 16846332093)))) (node (node (node (lf 7231862348606289805445) (lf 3391803) (lf 8560145031993947045938) (lf 7231862348606289805445)) (node (lf 59926672416805) (lf 7822194189957278826520) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595131529) (lf 9150593972437638709312) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 8707655913298387664908) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5301723143) (lf 3244399) (lf 5301723143) (lf 5301723143)) (node (lf 7583834161) (lf 7600833269868454576168) (lf 7583834161) (lf 7583834161)) (node (lf 8781650092016033906830) (lf 1071972718918615048) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438094895) (lf 6936714443421567451156) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 84122774184073) (lf 864785690750451747) (lf 84122774184073) (lf 84122774184073)) (node (lf 136901614182553) (lf 7822284272944942678060) (lf 136901614182553) (lf 136901614182553)) (node (lf 12618104419557378146326) (lf 1044957720908464176) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16443547861) (lf 1044936279626416164) (lf 16443547861) (lf 16443547861))) (node (node (lf 1035927981128999074) (lf 1144021520621748288) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 106115557171377) (lf 1144027563506122798) (lf 106115557171377) (lf 106115557171377)) (node (lf 193520556769360) (lf 7010555456314998652936) (lf 193520556769360) (lf 193520556769360)) (node (lf 1148555360443678942) (lf 7674692304856976687146) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1122313) (lf 3375433) (lf 13960151120) (lf 1122313)) (node (lf 130303739125901) (lf 7379517368183718068248) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 8265096218100487585864) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579048063144) (lf 9002857861673805905932) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5436219407) (lf 3219847) (lf 5436219407) (lf 5436219407)) (node (lf 133053122240674) (lf 7379562412976084877352) (lf 133053122240674) (lf 133053122240674)) (node (lf 6510223437) (lf 14966423564) (lf 6510223437) (lf 6510223437)) (node (lf 1144045712696983758) (lf 6936777493816350752788) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1269901) (lf 100066497314862) (lf 1269901) (lf 1269901)) (node (lf 532541) (lf 9150503889449974857772) (lf 532541) (lf 532541)) (node (lf 1777753) (lf 950373883201585212) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 114360215797796) (lf 17114783975) (lf 17114783975))) (node (node (lf 101716168335525) (lf 954875284275494988) (lf 101716168335525) (lf 101716168335525)) (node (lf 125907840344261) (lf 8855301946572114755638) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 104462731952136) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 134151828045866) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 8781505959779352690736) (lf 1335431)) (node (lf 8560081976655523119240) (lf 1117009268907638868) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13490512007) (lf 9150593966940080570422) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 8707529812508821061644) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 3424599) (lf 8560226103384309628990) (lf 1138699)) (node (lf 26941189316623) (lf 9150485864056349065240) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886871693) (lf 9150593979034708475980) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 90169483231246) (lf 1941613) (lf 1941613))) (node (node (lf 1677893637) (lf 927848735823216664) (lf 1677893637) (lf 1677893637)) (node (lf 101717107957927) (lf 9371900844932887904296) (lf 101717107957927) (lf 101717107957927)) (node (lf 1080987069898670280) (lf 950362886474530852) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192074449) (lf 828753601907441700) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1335331) (lf 918841538581725238) (lf 1335331) (lf 1335331)) (node (lf 516151) (lf 1008906378532012078) (lf 516151) (lf 516151)) (node (lf 16711884953) (lf 5239505895649074839560) (lf 16711884953) (lf 16711884953)) (node (lf 9187586568371679461560) (lf 97867675353126) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 4630683653) (lf 3457327) (lf 846777896961278002) (lf 4630683653)) (node (lf 26941055131685) (lf 7527028270378879615000) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485861384) (lf 9150503900445091135552) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 7010528436916257636364) (lf 15503777959) (lf 15503777959))) (node (node (lf 5167489035) (lf 3178857) (lf 127557308317776) (lf 5167489035)) (node (lf 62125695688745) (lf 9371900836136794882072) (lf 62125695688745) (lf 62125695688745)) (node (lf 12322920480632667160590) (lf 9371954912317672259668) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507057823917) (lf 104463134605326) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12282175639) (lf 878301994170105896) (lf 12282175639) (lf 12282175639)) (node (lf 9076626847213796245654) (lf 1144008871808188460) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098997070630109332) (lf 1004406082405629994) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16846315699) (lf 8707655926492527198244) (lf 16846315699) (lf 16846315699))) (node (node (lf 8412490009117514285188) (lf 918841539252813888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 1117002666804314158) (lf 1581121) (lf 1581121)) (node (lf 1126021966727823514) (lf 7010501413119470108680) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 16779215036) (lf 96768432144426) (lf 16779215036) (lf 16779215036)))) (node (node (node (lf 2617368583) (lf 3375425) (lf 114361155321906) (lf 2617368583)) (node (lf 33538124849165) (lf 9371720692151699734552) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107668906121) (lf 9372062987713613070400) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108608430249) (lf 7010564465713276665868) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5301985295) (lf 3457393) (lf 5301985295) (lf 5301985295)) (node (lf 132504104607917) (lf 9150359772062875484200) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843434573) (lf 792710505801580556) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735787) (lf 6567788569145960087572) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268876937) (lf 900814494413422636) (lf 10268876937) (lf 10268876937)) (node (lf 1116994424628641944) (lf 9371810775139363586092) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 2023641) (lf 14966718512) (lf 2023641) (lf 2023641)) (node (lf 8523817079) (lf 7010609514903689986084) (lf 8523817079) (lf 8523817079))) (node (node (lf 1384489) (lf 954873083104755784) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 1144030862041055278) (lf 565315) (lf 565315)) (node (lf 876647) (lf 96766150443016) (lf 876647) (lf 876647)) (node (lf 9408965512754617893054) (lf 8707718980185845383210) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4899151881) (lf 3539273) (lf 8707718990081450033212) (lf 4899151881)) (node (lf 103915728511117) (lf 8264961083723387158552) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772246155) (lf 8855446071655795523656) (lf 15772246155) (lf 15772246155)) (node (lf 9150666052578913616040) (lf 104463000387596) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5436219401) (lf 3408255) (lf 5436219401) (lf 5436219401)) (node (lf 4094058517) (lf 8265006128515753967656) (lf 4094058517) (lf 4094058517)) (node (lf 7583965257) (lf 1004417075643023374) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946225) (lf 846777894948012052) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12684845197) (lf 109964249595950) (lf 12684845197) (lf 12684845197)) (node (lf 12953559213) (lf 9150512896649229615148) (lf 12953559213) (lf 12953559213)) (node (lf 5973385241) (lf 12617146428) (lf 5973385241) (lf 5973385241)) (node (lf 2039929) (lf 130852890460196) (lf 2039929) (lf 2039929))) (node (node (lf 97318121824393) (lf 1117004870861127756) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377247941) (lf 9150485880549023481910) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 8707800026287440527368) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 8707664940288851722288) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597579) (lf 3326245) (lf 107763951239216) (lf 1597579)) (node (lf 1400875) (lf 1080987068958376032) (lf 1400875) (lf 1400875)) (node (lf 8486430125394151096454) (lf 9372062982216054931510) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 6567779557548658819084) (lf 1892455) (lf 1892455))) (node (node (lf 9814001136676590682123) (lf 3318163) (lf 8781695118660283990078) (lf 9814001136676590682123)) (node (lf 61026049810471) (lf 8265060162915189489688) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 9372062994310682837068) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429734148749317144652) (lf 7010555459613533536270) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 14295408787) (lf 1080953530968047640) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091735) (lf 9150666016837537234984) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728707) (lf 950373881590972452) (lf 1728707) (lf 1728707)) (node (lf 132507057856689) (lf 6494019616045590200356) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 417827) (lf 1008906383028650038) (lf 417827) (lf 417827)) (node (lf 1040447) (lf 900825483422728238) (lf 1040447) (lf 1040447)) (node (lf 680011) (lf 7010393326728413020168) (lf 680011) (lf 680011)) (node (lf 8523833459) (lf 103365233573926) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 11074084997) (lf 3375413) (lf 1098979476094484530) (lf 11074084997)) (node (lf 33538124898341) (lf 9150341748868272947224) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107132035271) (lf 8855365002464456196160) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 9002776796880513089548) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13758472331) (lf 3342697) (lf 8781713156148537688168) (lf 13758472331)) (node (lf 35737416605737) (lf 9150666008041444212760) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405666967695) (lf 9150666047623862812768) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906676941) (lf 8781587005880947834894) (lf 15906676941) (lf 15906676941))) (node (node (lf 1253401) (lf 954870334661230632) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 7822239236948668891180) (lf 106115288719513) (lf 106115288719513)) (node (lf 974937) (lf 14966669354) (lf 974937) (lf 974937)) (node (lf 7852679253) (lf 7010564478907416199204) (lf 7852679253) (lf 7852679253))) (node (node (lf 56628540203047) (lf 954870336271843392) (lf 56628540203047) (lf 56628540203047)) (node (lf 175926223028284) (lf 1008918473160097838) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843423) (lf 6567788562548890320904) (lf 1843423) (lf 1843423)) (node (lf 2089087) (lf 8707664936990316838954) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 1098981675520393276) (lf 11208302727)) (node (lf 97318390292645) (lf 918817891967942680) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262138234951729288) (lf 8855355999663247949896) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899593) (lf 936849886958714892) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13825597578) (lf 3375481) (lf 13825597578) (lf 13825597578)) (node (lf 131954281685164) (lf 918826688060964904) (lf 131954281685164) (lf 131954281685164)) (node (lf 5436465225) (lf 122607895674892) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735759) (lf 8707628896098669903892) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12416393353) (lf 954857689941966892) (lf 12416393353) (lf 12416393353)) (node (lf 4228358187) (lf 8265042159511796252716) (lf 4228358187) (lf 4228358187)) (node (lf 1728663) (lf 14966734898) (lf 1728663) (lf 1728663)) (node (lf 7986896951) (lf 9002857874867945439268) (lf 7986896951) (lf 7986896951))) (node (node (lf 26940786663433) (lf 1080973874818842696) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663171) (lf 1117024657037197358) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 12349145096) (lf 1990885) (lf 1990885)) (node (lf 3252619) (lf 8707746001783609655338) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92919001325703) (lf 3490125) (lf 107764756545596) (lf 92919001325703)) (node (lf 130303739076749) (lf 7379562404179991855128) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 9372026963314640552008) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 114358605185036) (lf 7449960491) (lf 7449960491))) (node (node (lf 1225023082331209736) (lf 3539327) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 7852154901) (lf 7527172394363048755240) (lf 7852154901) (lf 7852154901)) (node (lf 132505178595533) (lf 950349691261059092) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129722695761) (lf 1098979474081218580) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12684796045) (lf 123156241842222) (lf 12684796045) (lf 12684796045)) (node (lf 1564735) (lf 9150539918246993887276) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 1062972120357503038) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543863466164312) (lf 93469628776486) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 101716705222821) (lf 954876383787122766) (lf 101716705222821) (lf 101716705222821)) (node (lf 7822338331541218279556) (lf 8265060179407863906358) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 129751499767816) (lf 7047258149) (lf 7047258149)) (node (lf 3375385) (lf 1044936280431722544) (lf 3375385) (lf 3375385)))))))
set_option maxRecDepth 524288 in
private def p36939 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b4c86e88a9115621744978ad524b30b3c1e15257a4662b643b285c30e961e8c56887d106fe48c292ac51b24a70464296493185760f0a497d23315b224bc498924d8eca170c3a187490f464932928c18507362b12927c7a30fa149363e7924b8dae1b6c2fb52498d961f12923c571248b146c0968119030a47fc296524191ea228291fc5cb114248f647a880b11e64802919c74b15a249045179233247e1cec4978749036a063c5699209247a490e1808f54a4831d2c568920f15920e4c91852038aee146c901523fa41e2b241c9874b15a248c45178347158e1d2c568873b241e2b241c99231145e48cc3b08131247a063c569920921ba0bdc456831110972184425523da41e2b241c9874b15a2063c569923ba1ba48e61df9237915248d6455885ca46716e40c78ad2a46315dc0968119245f05143ff922d91ea48ae4058184a41f0634517874b15a20644569873b241d48a62c986650f31489e450922591ea23ca911c6b90f7148863b0838d0f85487e45090dca43b1d841d287c2a43715f42e552198f8623cc47a8857077d485e090811b004948562098460a427437445488ab070a21741df5211825a482c40588f50ffe04642bb8144a41f15dc903c51b0b72481a906d1150a59482e1c28184a40f0464903430b85ce0c2a438c88f11e221c2904c51b0ae2481e296911521b9481647888f6a40714b40a28801911e23c44005201a21e06128ffc88f11e220328fec6270f9d47ee3b285c30c9a17dc3d586d70f9d47e606980fca3ef1d0c3a485f6a3eb22ac40951f38efa47c645488ab11d147be1df91ed901647ae47a8856835b00e40d651e98b0e14d28f3c3ed0a6947962c18148a38302948aa51218c6e18d42b648dd834618dc890435383460d4c192856d0c6e47021a9c1a3039e0d4c3b388dca28317b42f89140a3c717c42f2805f03a1478647491df9156201a8eec60b0cdd476e3078ce70ce5476630586c4a3af14c43a842318d1202941378230a3ab02bc2db51d38c4e08628e8c5930ad9473e344822ca39b15ac0b348c9834e23228e5c67f054a027411351c98c5a07e48c451c780c615b28e2c5550aae44b28e1c09d053a089a193c1a7064e073a8e0c06b03a146fe055822ea37b002406c51bb834e1ccc1784869913e21a28dcc821102d46de0d385df05e146d624b85b6a367105423051b1892a16da8d7c67d0d4946b61e482e0a357105c01251a9813602ea8d3c3d70a4e0fa28d2c5870ad9468e3888670a24301ac0e948dd8c6e15b23cdc04b22411e4e3c985570f3522ee46e88baa3431f2c373519f91ea237a8cec82d0fbe453a3ecc7d9000d1f763ee8006a3371a442db519991ba2312202c3db093e10128cbc3d70c0e149c1f550cd83424332249c4930b6d20260a487e98fd220228cac5b1094906e60d086110371464e30b9191834206e28c7c3db08094636035856ca3170684022827d0365462603281d0a30f186c8c2c1a10369455e0d09156a2a306848a848c9820e458a353c6a70fcb1f94464482191da2082412c1a1009a18740dc47db90421f6c46086a08fbf1f7c41251838d0a1a1c2db518187be16da8bfc13b067120ae41188ef105545c60f681a122fe06dc2ed85dd22e145fe004800b03a21794117517d8d1208ba0ddc1a1001606ea8bdc1a1037545e641487eea2ef0f6c026861d080145d61ed804d0c3a100a8b9c1a10c2206d2414c8ed105145c60e88013045d45be88b8180a2db02ec46387f3913e1fca8b5c5870a6d45a63f8916791ba219a8b2c015003603628b1c73305e5458604d82490175457e0d081b2a2bb0684026861d036d456e462881b91ba206a8acc693016208c28abc61b0e660bcc00681ba91671f7c45985d8a2ab1a3c1175153905223b4460515185da0bbc00685df0375453e0ce8057053a070a8a6c7f7229723d4405514981a22ea2070c6150f69037e06f801301c1451e3998750a28b0c541aa5143834e45060b482f2a27f015431181c2a27b2b5c3218b62a27719b4101860b051144e60b580b10b6d44de2a98551015202b42db51358d060f7c24b85f70dc611e2899c0ab0d1208ca898c6830ddd44be1e188e311ca2162896c5bf0ba21f3c2d884c68cef236443a46758cee176c33a512b859e0ae45335129857a0acc5a951278b7e14742c2856c9b7307840ec8db8a24b16fc27e846d0991339e225843b0ad933966728ce70ad9448e348822e88c74474372445d88c6155422e512187b614c430c8404a23f068430e81baa23b1a3434585b6a23711cc2db868b099d44662ca8166a22f05a40b58024a22b228c889c8f1111d44462338484911306840d182188fcf1f9c444510f8a9a1f0a886c5c1082611b427d84c8a217104c2df8501099144262df85070ba5441e23684a0a20b1cdc17946ed8d1e08ca375c6ed0bca1baa881c1492203202c47a87fea1ff1dc41d850fd8f42061c87dc7c321f3204c45588fca1ef1dcc2fb50f5815e08c2879c67d0d4143c6310867f0da543be306866ca1db0dbc1df50eb8d5e1afc2fb50e98d621b042fb50e785ce0c420a3c119028d43962b3855721c7022422f50e18b061df286fc38b21b143762b885b90b95436e2dd84ef0b9943660988184a1af16ec2778484a1ab13e4869c57d0b9d43462dd84ef219f15f42e340a38146029c2db50cd809206ea865c1990359) (ReplayFast.packedGroup 6 0x4d0642b83c0a67f1e9c3d285f6a67b16d43dd487391ca21ca99cc6b526714cee98f8148a6731aa42fb53378f02237c479c8f511e61f0a99ad1f10f0148163d0921c909f48144275333873e48fe91f93318a8214fc87d532f8ed20d1c3cc532da59e2d3a896c6df22594cae3668b26a65315ec3d0839f247d4c9e3ad87808a57146c29553258a6649ac1f986c4a6474b941e2517d8e82480a405d17d10154c861e1885710b223d4472880b11c6061498fc54d0f014c763419286a637057c6e953198c8219145b0531787c642c246ac70f11c6239446a52ef89a24aac282850b262e2d245a68b4b10de034c204846711ea4bba98bd2ab0a0a2d2496f8b4ca62b10245a6531381a62d32988c589259d4c3e38886c4a61b1e64315856ca6171d943ca530987c610ba983c06f059a03f2982d2fb21b22d5c1bf92d0a6070e9c5935301a21a2d323f0c007113e1f828aac1a522a94bfe0968144a563147495852fd80ea052297dc3a521b14a8626884e309de2d349508b4aa5f3034459352f78ea61d6c2b6813716714bd61d090d890c319dc40247fd90c21ff2979c35901264bac6eb52f1a4fa1fe2977c88109614bb647a8880a5d701d403c8a48a2fb23d4469414b834a45f20a0c14b0a820502974c79124de47ea973c50909514b960a292e3a4fa2162967c51d259d49ae28e926aa5c314748f352df8c8a15fc03c840909be10d296ec8ad10be0f1296dc8d911ad4b662ac856b0f294b5e35c87b4a5ab1d9c3268790a5a70fcc29952d18b861d943e852cf8e9614da564c857078520de46c883686b30d640c88ac8a4570e1456cc12d23dd2b5e15c80d115a749a41e04ac5873e43ea199c583066524be95c877c86b32b241ac892f15b228be1d492c4925f2b4c4978ad70af62b243ab818d145e04b45628813874e0344915818911ea204c45088ab0b9623f42ce87c2a59b1cec3de52cb88da16da960c7a125814b1e08e802495932b241c292c6a59311942db52b5a56a1df2953c57b254d4b1e56292c381a2061c961880a866705148f0877c86630cc42b58332a5374a6c3bc50fba1f60612962c771249f170c92752c391ea215c87652c18eae0e1c90c52bf830a47b68f683c2a57b12fc06f52bb959e0f0295cd11311c145ae28e916aa56f0c441b48845254723c442752778a360f8c2944ac791ea210a1acc359125e2b5c563875b06f606440c68ad3145e15ec098927715b21e8c3db873b21c24a8c95b5277925e2b5c563875b06b20634517819115a615ec09883a5256e438439d837b0f6e1e7493b52b791be238c47488f511ca22ac40588a5100e06242e780ed0291483628d85b921ba1d04906519f8efa467c42152afa44a237a44ac8f5112a153a943c76b0ede17da1acd2af125e063c1ac9286a55f4abc56952b5860a0512959c51d02464ac62c58536a55f2b24563892f15ae0e2c2bd813123d60efc1b6875b21be483c4058ad911ea1e8c46f87b7255b1cec3be52a991c616ec47292a8a55716fc286858d0ba54aa645285ca90bf218442f52a7a1ba22a445588e90e821df2443c8d9110d4a9603b8148a50f4a1c56452a387422b12950c6df082611b4263529f8eb6439a931c57f24c318fc3c05249874e49222e3c57909e6171a919c5c503292b56316867095a314749304acd81460092565c077086924be56a892f0f2618ec931819115a60634517857d025a2b3456387690f2a16242c9923315a22b2c04988a500ee13d44728e0110e6200c21b852702852b369318191159a2b4a94ec7a50f6d4a6e2a48434a5331da43ca52978a16174a949c659252617da94ac07702854a4e35487a70f694a462bc928f89ea172292bc85710ba23d4455880b1152495c0c2528da4364a2e0969289915a061440ac86110294a1e56282db0572400a56ad26303222b4c1a08ac7159b2b3456c83a515a94a161818f46a507203c940c311108f2394423527f914a49f64728802a4f71d9c3b185f695ab2b3456c8ad524ef487447e88ab10264362931cac9159a2b641c9836f24a30efc3d0923d10ad483e3d090df21f248728f7d1ef030947ae916885695ab24bc2ce90d92482498a567d1eb11e52b364978765241e2b3493b87950aaa165c2c4858f0b2628bc5688ad3159616e456790cf114223d4405812d24a12b3e2e184d109e6136c56a8acf08da1b7c2635275825e0e5c939520fa41e2b243b2892f03222b4c2dd8ac524ee1e543c9856f0b2e49d451792798b92228447a812d073648aa93bd20f15921d942e183cb249d49d627684e715aa19945655241a482202a939c57d245d49c63d587a90bed49be29087a90e7148d64099235078149b628e8536a4d70fb42995263a1ba172c568856f0afa1474931526990ba47d40c352678a3a14ca932c8ab1151498e5179261824614da92fc6830e22476292ec10705d9496e8808144812b04b490540938126002404a52338b2e16242c78593145e2b445698acb0b7213d4867520f8f46483a8fdc65923f5483e9198a2f025a1d942e1892f0fa20dfc90751a38c4e182c8d152338eca170c49785970f461f443ca837f068e2b1c098920fa4b6483c40588f510ae48cc1dd520fa41e062292dc36d0f6d495e2a085caa4670ae4562492fa4662b643d1892ea41f0344562492fa4662b643b285c30fa20dfc3a58ad124ae28bc9078ac9031e)) (q (ReplayFast.packedGroup 6 0x173a9bbc87310f618fc21785490f014dd636f93738f461f3a9b8d35b0f9d4dbe23384aea6db1d0429651cfa39e2d3a982d30525f61e8c5ab536b80961002992c46d09910e8e36583a30f8d4b3e0a188010a55123e24785b6a52f1d2c933527986fe49ba923d2cf0285482693e8146a39f046452351c38826116289fc4c9169944ee01e80410a6944d609d912980c215b288dc139004943f689d86749b73147499248f58b72491a478c0a7226923be2be927891db16e490448e58b82446a471c045223d23661cf90fc91a30c1494b41ad8c1206b2465c1a3239d230e0d291ce917f066c8e148b583be36e2458c2b9225122be0f1913e8387066c0e141c183360702113c19d044d0f9e1eb83e687d30f5c1f443eb87ae0faa296c51b0a5914a628d852890db23bc43647dd91de1f72432c8ef10c920664778818913f23bc461487d91b221f23fdc8d90ff5153e472854e90f7239447147e391e21f8a04fc8f1013d2156478887a908323c442047ed91ea1fb2426c8f5109920ce47a883288232154208489d90aa234244dc855117d21ae42a886a8fd7227c3f545d991da17623ecc8ed0fb1226647688ca8bb322bc2ec4897916a1762436c8b10bb1168e44e85a28fdb22642d147e39136168a2a7c8970a9d10464368410813f1fb404f40078fc6001a9b4c75726cf1e84562534f8c4607160cd81c4a65f006c17952f38e66042418c82f0a4d7161c93550e18eb64382184c5c306114bbe2cb932ea4bb069c92e51e98a3a47a28cbc037232d472e0ce91caa37f06948df5189834646228e0c1a5238144ce0d29132a28f186c8a35163834e458a891c1a5224544160d391048ddb069437643fd87b60ff2201c3db08051ce62908738a1eb069487a410d8a4604320dbc1a1036d074e0d181d283ab068c0ea422b834a08aa2e9c5bf0ba507460d181d0839f068c0e741cd8346073229cc51d0a7114d628e853488f30f7c23c43ff87b60ffa200c3db080113262e084c8883f0f7420f4233834a08ca116c1a5045908be0d2822e8997170426544c78b82131a266c5c10999133e2e084ce8faf170c3eb47cf8b861f3a3e9c5c30fa50bce0d382f285e3069c17842ed834e0bb2177c1a705dd1f462e187d08fab170c3ea526f8f464b428e4c76b24dd08c60d28230a2e3068c8e45159834a4562884c25f22e122062c6910880f7220403d512d8b7e449423680c9098e062436f930316ad2206523835911022d5497992ab012601d49558b490b7e04b4977934f0ba637e43a987570aaa137c5ab912d16994bce4408b550b7e291c1ac8b530c820b8c03a82cd25e6375c816858d08aa174a9b1c12d029122062df8a4706b2163c9b188752556174c5a58b4909a2141403a8581169a04b4204846701a612c444088f526cb1ffc0a4536396a6163c2df8a4706b20b8c03a82cd25e6174c6eb8501169a034c751805b01164d8600580daa5271e543c992d50ec64a4a9afc69707c202d424192e716954d5e3a58794a6a70e6c59352d386fe4d22950c1710b6d49fe08c8144a19f170c95041b3882a15b203dcb5100f606ca447c8a311e2223c28d85290e761e42421c015025120fe2be814924fe433a401d33f25ae100203dd2d3148e0d6441f8b4900f64b3c2be81411086200a996c46d09494b4e2c48b4f148e479e8f38358901320244565273825a49ca967c10f02324cb2954c59324a719943c851fd8a3616e4929483f8b26291c2be835923ce2d3c3a592cf24d6043c5a585bb107e172a8f3d0dd023220fa834c7a30f6d06ce1ad81b28b334abc3be44338076022a0d9cb510366154c2ab84330b32291c1ac8b4916aa19149a9906923ce2d5a834c95112aa1e8c3e786df26b62d343da84db0e221c4c83451e78c8a15f43ab878111c6210e47288a509ea173a219cb5516a2161c5a785b926ae291a0d9ca4716a206cc219483f914a239440181b580ea05020d9c35916aa25449ac8b4f0efe06d40d98b530c8241c47aa866f0c5a3e6c0ec82e320051dfe28e874f25a50c263b791fc83674d645a783590afa25441848b570eae14dc093811f02f606cc830883f1eaa1e9417a82f3208114de3ab851d23ce1dfc29b483f8f6e488c3bfc73b16964aa43be43098a3a35ac2be895112aa1e8c9af87cf0fa61d4c3b8837f167204bc9b0836d253e0b9c42188f502f620fc46f87ff0a6e052439d830903d21dfa9b0c7a30f6e1ee43a79354a6bf1e8c28e895112aa4d6c29b935d82f61eda9adc74f0e8e492a8bec11922f94d662dc9357823214ce3a0812d240510ce1ac8a4716aa2d445a486450a6610cc5a7453396922d5452383590a6643729aac6a9250d4d4e5aa83591692191433a9070a6a31704209856ca677138c5a65297860e3d228ccd2a3101922ae221856c91530b343864867a332219a43fc8ab10fd21d62df9296900f184433845339152229445588e511d2200c99d44338a3a01ec2c193510a9a15240a48805100e2364455887511d210cc3c183e10e7614ca99dc58300f6191499d53518a3a160c322934f0f02152c47388e911b222ac43a8807086605041f0810f0a694d3e2c1807b0c8a05248f08780a69b13f4250534b8f221ed431d86970e114d26096818491af170c42c885b11ca236447188d70f021c343a986c70f9d4d1e93e8148a68b2b3c1e15343821e49b2990c5412641) (q (ReplayFast.packedGroup 6 0x37465a58b4f16a613e403d85950b7215c46e89401275a501298fcb5116a613e42b885b90b9222b43fe88a125da452c03d930126564f2498f532b89f62d34a04932aa63f2d445a984f916aa15c42dc85c9114e4b6c452887b11424bb48a5931f274f4ca45ab531f80f6165498f8b4d082611b423084c70c761b1c9d3531f8f46170c980807b0b2a25444aa92c90c764c7aa02c45b27eb0f849f3531fa63e060a964c45d08c20fc4203855b082e445c96484b08f2f2d445a984f90ae216e42e488a725b622b43fe88a322262284976914b00f616549fa94050a2a4c1459c81370ed20d1c9a885ad0f2e446422a92ee8f2f043c0bd852d0e761e5c3dd93ef8d2e4fbaa02cb5309f215c42dc85c91142452c97688ad0ffa4fd45a588a310aa01eca0380892809501e5a984f91ba250049d69406a80301ec2ca80c901a603945a684130992116c23283e121ad4fd65a984f900f64c04a008b5727ea50345a684fb2792501aa06c6c9281712d4a04c54b0305501e5a9807b0b2a1184335940586b20b8c1669026a80349bc9fcc37f030d4fd62038413169a1b2425a53ef8c7619ac38782cd06b14f26044930706b14f061cb929ea6c71a0c362534787c21cec933532ba65612d2981c077278124be497852c9077043c41d5247873e4d22523c0470801225693e93d0881b140c9db407b948e10345a4858100ee01ec44a923316a214145a680d310ef04b49a393d09077160439d853907c24f24218440f8b62129a206c07b112a14340ca436583921dcc31c40cf80820232066c0f901fe033c06680d505a21f8441d407b80f62d3c52393ef16aa160c9238b4b112a06542e884d1025a027c5a68501169201dc9b187ff22964be40c1409f825a160c23380d30306203c408887b24fa221c0a284b1021e1524956926c80f7491c5a58a4727de2d542c18895032a2d4c268812d10ee22549239303148e04b43a98b4b0b7a146c9f78b550b062d4c268807b03ae254c4a7846701a6060c406880f10221f8c93e88470a9e221c3ce87a1081a103c2598b570d8e1b343b887d316720dfc9d983130622051403981c302060d9441187dd016e027a981d2471696291c9f78b550b0622540ca8b5309a204b49fa8877969a14045a4807707c618fc21b886f10ee452c3f493b316724c0c0c253f5969616f428d846701a6060c40687e30f3a1e849fd8b56a7df491c44a81950ba24fd45a793110e9605ec93393ef0f6d4fd6523812d248e2d2c0ca85bd27f22d241f193f50ea61da43b28b39272a2d5a9faca4700ee15dc09688950ba213449fa863b086e21dc3f49362a7f3491c5a585bd148e04b444a81950ba22d4c268807b0a0219ac5a693f508ce034c3b4876516722d5c1d286c927f1491e44a819516a61344523850709fa2d245a680770b0210249238b550c7e5002923c895032a141c5a484fd169a291c2c080770ba204b406993d124fa491aa01c05b0119500621a886f22964ffe09693fd81a6060a9fdc7d10f9e0dfc36393f9831212cc9fbc88710214fd652387910e764fce08c9202a7e34cfc2db53ef8f4e1ef430a86c4a7db127406353eb8afa04649b653e9a2264f9e3a08528a74f4e9c38652cf8c7610d28e7c145164f15343be4895832a2c9c9ef8b4f112a2d2c2de92ab16920f8c523807727462d542c1812d239e4b3a745c041007612a244ac195164e4f7c5a7851b0ba6155452392ab169201dc9d18b550b0604b47458b570eae22549b153e58b621294250804708053a2e5238195164e4f7c5a785d327ca155c3d192f924461f3c0bd86df01be046474553e5a7be4aac5a484eb09be2d2c5a686b908da12942508047080618640be87bca25b20040a047c18b421f02593cb53164e44b40ca53e38146031a896cb4b09e244b29f0d14b25f544b652385d30b1a2d2403b912c964f2d4c9f08b4909ee2c9a9f0c88103294c0606480d326014f7e2c285d2a7bb17dc9edc4730db2131a98ac67b0bf2192c351889f117144b65a58b490ba637e42c28b4f07c64eac85648958ffe452c44a912d26294f663ab87c0a43b487495790e0a64f4ecc8f09326a7af00f404653d5839218e2438c8710a514ed605f93b4a7a702ac8aa53d1901e060a9e7d3b323c243829e6c577028d4f2e0968146a793152c0a453c7a6221d2c0bd87bca78b152c21853c38076031c009808ca78315f431f8437086a152c2a481430a4e1de29dfc6970e154ef63d093bb8eae1f0a9a1c73b26854ee688e84c308f14ede20984c8a75b101c20993aca76b11c425153b3825e05229d8c40909614ebe324886d11714eb69c98b4ca75701041ff53a98c7e4a6a593cb2705be22c481353a7857a2c9a6e8cb2705be22c46e8511b8e76495209dc13b22354e968fa8188a747163c2e953a1a29622842e55115a22a14a29cfc7b10b6d4e7691385ca90fb21f4448536d8b724db29cdc52b2226228c2e453998fce236a9cbc61908014ae695c8528a72b1e841cb90faa727119c25853918bfe432a9b6c5c91146444c9b6538f8b924454296538da23a1ba29c5c7a30fa54e263f08896a6070dfc98192c516ad4e1e3078400a2ff071c8bf5381a7021de29bfc73b21c14dde43d937726fe0f8439d8538a70b04b493f5383a706052288fc04d223d4e0e93e937ca7031524217537f8c7e1e0a9bec8a50b9d4dee8a593799142) (ReplayFast.packedGroup 6 0x25b4870894b129a4c741bf818901a22c924b6ca2f12da25ac5a2931d06fe436298ecac506f61e8c3dc8613249e4c743e951e78e762b163d1837b0f6d0f469a983d1275a479c5288b87025a4f24562873b27d62d0419e834106b24dbc5c253eba7924e529f3c6130ea12b163db879d15894f263ab8761170a0d045a051e7a3ce1cec9e48a4f1702435445088a5025a452c93e814925f601d459f833d06b14f2686e88a1114a452c43d920714ae4bec522833d06820d649828a54a763228c8899254a3cf479c5278b8121aa4cce450914b248d479e1e885b923ce295c3db879d2665479e9d8833d23cd4ec62dc84f926aa0d641a590dd114a49f408c93eb028a04bc5a253ad87a20f2c9a987a3249e1f4c3b7876b275a25944b187b90f6e184c34185f6a75b0f2c92787530f4649bc51783d10f6e1cec9d68a4f167e2dfc86a91f121c14eb62dc90dd11462294889887b0a5a1df408c8a54a74f01d441f537d81a2290a9b7c075260a23a48ef8148a6bf19ac3cc535580ea04b441f5353a6a6293c2be8b7aa6a715dc2b88a50a64b21ac40f52f9a03e149c77552f78dc61b842fb51118c2a10025a6c7cf0fa21b1c1bf8b4d09692d5e20f856c96ab034c9d8487d8a5221f42454b518b7a444443e8528969b222c40a81869697153c47c408787c2129a03dc087031e01ea5a4d14b030d2ce630c83fc92ab22c40688ea292a32054475488fa4ca172a29bc6b90d6a1002043c07b010e162c28e8b5102464c4429a926d16aa186439d857b12a20d6429b8b4909ea173c45088a5229621ec439888f25ee2d241f0807b010e048c59c858b02ce01bc04284310802101c2048b4d09fe4be229bc08700f6048c29b495196a2021c03d812326222d542bd858b24da1cec29a83e10a6e2d2427a8645264914de5a8808726222d542bd807b0b1649b439d8b3912a22554970853716962d5c2dd87a326b6172c3e788a50ea621ec3be52f78aca15a497b533b948e060297bd2f70ef92ce603d808702462ce2447c07b0686223c3be4b538826131a59cc07b010e2d4c2c58b51262214d49368b5507c21cec2bd8b39169213cc31f93259f2e4df259ccb5116a6021c9888b550af601ec2c5926d0e764b845a584ed0b761724452887b260a0d64044877d0eb62ce41a1813722314c163208782a51f49b429a873b07c24e027cbc87b10e64e0272fc07f026a1e5a5a7c6df0f9d254e35a9354929f011c1ff477981a6061a066c5970cce0d3c3cc40879cbe021c5a48b51169e16e42b880cd021e1de45aa894f0a5a444c451928e929f1d045a74779821e2d245a785b90ae21de439d87490a5a444c45185c909b6139c5a68b4b0d72441c02584028ef301ec2cb92d512a2255408d812125260d3c0ad834706b2457c59c82ed05ce376c7a381db039e3e5a1f2c4030c2a1292066ce5f0de2021c5a48b51169e16e42b88953129e437445088a3114a22b48a592ed222621ec43987fd09ea4c145aa932507c20f941f18b4b0d72441c5a692df08121d0429680d3022a060c258854d08ca1de4253842b016a0332992cb4f16a215c42dc80871692397c86e88a12296228c88988a510e613d498293e716a94c1603d8597264a4c141f083e316961ae48838b4d081210d4037807906b2199c1a787970ad61e62883c4ff220d4c1621b930500f2199c1ac53258c764c1298fd24d0f694c1603d92ef260a2ce294dc0790c8a4a6a980c7650f314be62a5840903062d340649324a59349042e4513f8f46433e3b287cea0d715542b481669cbf2d445a7808716922d4c27985710b721724450914b25f2397a80dc6610bed397e9a98186911f1d6c59c47978b2e0d3c0b340f98c3a463a043c79716a22d3c447895112aa01ec0438081222e01bc2dc857102ae057c8678b5525922d2c27785c91142228c456914b25da444c3fe901b263e03e40c087410a5241b472f935f0f6641aa07cc0b5018e03e405380a1227d4b2635c850926024b242718b4d221a11b425280bf01b14b262dc85710b92228c45691130ffa03e405a93f50951433e03d895112aa1994977879324522ce43a18749249a15742b18767267e2d5c2db85f7074a11cc23b8b4d01b6034c1d78ea8911f2d3c867866900f616542dc857112a225544478b4b0a124c04230845d0ac2104c20a83ef169a4cfc27185c92592221c453532b89aa4dba867cb4f219e2d2c447c4ef0ae216e42e488a125da452c447931f8a062d34989c467260f034c8edd4090961223e27785710b72172445092ed2036228c03d859508b6223c1f093e916a944fe069913ea19f2d3c284888f260216e45aa91db219e4e9a8edcb550a121ae403d85950b7215c42e488a111464bb4889940500f616544a889550ad2159c203855b0ac2104c20a8b4d0962119425083ef23b64cfc964488f80f616542dc85710cca223c23085c908264cea80dc41326264eb2447c07b0b2a1994230845d0ace0f844474dd1872e43623cbcb5116a62d3c27c85b90ae201ec2e488ad114e1ff496d879716aa4c7c5a58dd10a2a4c1c0378089089211541ac82e3059a190480d80ff09061c3a983c41316a22d4c27c8b550ae216e42e488a510f6228c03d859527d20f8422f863b0e821e0a6e8cb4f263e2d445a98b5509f215c42dc85c9115a1ff4451911310aa2284976807b1ba202241ac92f9260d)))) (q (q (ReplayFast.packedGroup 6 0x514a186c30d07322102a2ecc17198650ce173813128650c2ea1e945d0efa237c912830b0f42519a185cc19072e0c2aa33c39f0f8551962bd945ca8c750fc939943ca8c304b4917545f8096463a957d2810ec24a7e1868cc2a503514c60b511ba55e1e02497c92f223649cc53a511b925e49cc55b92050262446c47c492f8af624ba90ec59d0b95210609882e7061a1d843d09280861b49d4561430ba8ba32dc09882e7253e2114420911306160c34a2d8b870352487406286c3051551762ba85831561516e2de852c887f114421f856ca8b318ac314856ca8af16e4296430b86e60c2aa2acab50afa32d2a25d4490f721ef43d2861b0ea14876a258c99153e1e8490e544ba896305aa29d27314f54df6306937ca8a3067411b81aca50b08fc1258fb6a0b7416ca2892852095514617c82fd1ec1416e7bc905b211d24be3a0892ea89f1ae435d80c691e723cc2e454498c2e09fc8bd54359562160c6069449025e50d2a26c5c3076924be2dc892ea89750f43be88df158e4894a24892f0b3a16f43e18c98a8932ac4606812f253d511e0978144a88b1d042de892ea8870f8c29554418eae1d6c60951f18efa47c42e4543f8eae1d6c53e543d8eae1d6c60c543b8b0621ec93e87810a9a0512a1cc59d21f5416e17a905aa5034a043e1484b909623faa1bc399253d50d642491df028950ce902876107324a0694088f8a863104c2818460a85f13e42e6542d871604c48f7542b87ea049c8f454298aaa174aa13c0931b4525a64b48458a84b1f94351542389aa23ba9f2d2ab0a161ae49f29222a8431ae4883541f8ca21f243638726a83b0d043b4922891e723cc450541ba4824822a0cc6b9094150562c9866508b1504e15e839b2031503e005808ca5330d0494c53f58d961f1a9f5c2bd0d961c329bec60b0f794b3615e80fc971b1764431414780f606440a34961a7ee12d20a3c14700f625845178b8d259a29445c3935317094b3651792cd149e295c52a85b926514b3651792cd17022dfc9a9c12d26d14b36966896d248d4b364b68a2f26920e6c59b4b8d92c228bc9a983410ed24b345c18a5116f62e1c914812d171a2d7a966c9610ed20d0451792cd149e294c52b85b924522924948839f1142452c9be8186a59b25843b48341145e4d4c9668b8116fa04b49148b5d00ee440c92352cd86f64fac1a08769245216e451793f522962284904929109de2d945ac839f0d724b3447a53f5825a0d043b49229145e505427a8077107d4fae2dc8769068228bc5c59247073e452c450929116c2164c3ca873b11e925869a9896127ea29440968b8716f64d4c92393eb101d4fd69fa8a4f148a4eb452b53f5a7ea2cfc5c083a5281b1d84096924705ce4a0a9fac12d21ba22949f5d27d24fd4f2e39d887b21c14ec6052822ea75b43749cad3e111414c0e27f84ca8867017c21952458e3e1e4a5b4c4ef09ea2d624b0c37b26a61e8c4b08a4f14a2294c52292231ba2292c8a584ef114248224b0c96116d22d045c2812d072e3744407911b908e4a7a5b4c7a306f6446c5be922316d22cbc2dd84ef11dd446e4b08ac506f61e8c3dc86130e764d4c3a885f50be64c741bf85b9248925a6020918e92c32b141bd87a30f72184c39d93530eca49bc3a187cf07961a0c4b489612606446c48089032496294a981c9651706258c926496192c2257c9268b7ca23716e4981911a92d3164c914879912ce25a49ca5355867a0b641ea533380f203f2993c3a726a94c0e27a84e316c21b7c5ad52098b7217228fec6df098d25b692090dc828f01ec0c8814687a343e43e3414780f64d4c1e8814714a22dec5af896d00f62d045178b87025a2e3603b92472412203a4b6c07712da4c9c5c24b3b8cc2195499f496d825a25b48fe8b8692db1d949f5414787a201ec0a38a2f281a01ec1e88147145e4d4c4b68b8109f24ccc2e7496d80f60f440a3935321ba229493e896d00ee4f2a4b6c8a1229628bca0a4147a6a6051c5248a4f148a13cc2dc93ad0b91051e0a3896d1676503c86a4b3ba1ba2284452914b171a21ec439927d26062cea4b6cac50e7625b45bf8b5d167e01dc9e7496d92da437288dd3b10b91051e88d90d51142452c9fa88a524fa04b459d8077028d2cee59d92fb16c9446e562911b24de1e34a0983cd27922cbaa0bc2bd01a203f2a0ad24716c9504e86e88a1229616e427c8dd111de2c92981c4f926054c9e31f9326a6ab03440c4511b89f2435445088a32296444c88d8dd1167d446e3b285b926aa446c3ca535586964d541ac5411872e22848a590d8a7d7493c1e593eaa81f22848a593f512db229443d88a122962b1439d896c971b2e345a252078736061a1e8c07b240e0f445288b87248e1e848fa88fd24922cc29cac65323ed47f63b0939487a301ec90383d126a647f4a06ca4f14ae50262dc9407873e1e8491f53ef808a45ea8fed3ef21aa22848a591fd248e2e02a02c7570ef947f686a88a3222647f29f7c07b06f61cec27c90d5114e4b6c9f7940517022dfc3ab812d10262cbaa02d0d5114a4e1693e9384a803195c33185f6a7eb2e0497d8b3e971b452c97d8b8ca7df1e4c9f787bca40f0f449a9920712ca258c98e93eb879a2cc49e4c2bd2005481e5179207149e291486e93ad91424eb45215207a3ce28bc9038b3f21aa228459793ada2964bd24b6ca2f025a) (q (ReplayFast.packedGroup 6 0x69c4ca837b249e159c2ab87a324de28bc3db873b2992387c4b5894b12ce18fc4ab888108be43944b1806f120215ec9e7493386f626540d281a7034224cc6df94dd1e7924ce51789351266069c4ca905292670e544994dbf9e42003c0d181a7002e07746df8f8f01163e340ad8ed69e4306940d38dbda08e413c1af8fbc9b67185430c87bc9b6336cc0f381e103d636c26d9cdb303d207746de4f159e423e4c8074db39e2a36ca7c9cf3904ae394a790cf211ec209347384f21849609447154ed786023b5a72ac6bf0f7137661ac9319227a2e226dfcdd903d207746df4dd99f26076c6ec4e1f9c3e39547dc82571c61395611f82411ca9387e7908f3d048a387aa70d4e11e5a390412b8fd4a9c3532c122823f1c55532ea658f60a97f5384a5f8e350486388aa5fc249297d53867368f5d04823f42a6fd4df048a095c79554df9c7a08fc71454dd9e7e0d7c7905051a0a20d7c7df54db8492420a8eec71123b9536605480d8a9af1e8c3dc54d5944618fc4ed486190c22042a69c49d0a2953460ab808aa987005c00c9286a97b185c0db4fd986c23f62a0dca1f13b61374500538f8ae24e3a75ac37b05b20c2c1ea4cb58ffa22b24d3c571283526561bd924f0aba155c3d1926f0b864f9c4ca81a529a24c724cac5c3145e49bc3d1924f0aae15741bd94bd27ce534498e801d002e1f4c3dc86830ede1d4ca6186bb0d860b9c4d389a3132a13c465a82d301b225bc8ee893501a20e6c3208eb4996b26540d0801d050206340b78191121216dc4cf8583025a11e425c85bb196a4212a68c3df07b6533e2db94c782da14d2a61c2e7129552f692787a30fa60dec11a855d0f72155c93793e701c252f434194a9298e5324a6794c31faa1e8c3e9837b0f721a0c0d2822f003e4c72a67c23506ba0d84a6782571fe638daa67c2351fe63c9aa66c4fd0ba5532e73882411fa953261bd87a30f7249bc9f3924f0aba155c2e1849f236a05cc29a54c78d0608d42e186c50e2a3fcc9f19470a98b4df433754c3846a0d8c7328249048241dca5e8f56a98308847ea54bf84b63c921abc30b06ad52f63418617295245ea070c74f01c2499aa5dc2fd1e2552e679c8e2b04aa3dd2a5bcfd9296b406411b823d04763d9c852929f1ced3fce347822c9e2b078c78a4f918402457a7c0c2e7182d3d0e7c08f430486090472c4f439e86092470f4f819f7e3c8412d8e30851f3e44147829b1f013e467f9828d1f2152ce30b90cca96340fc77683071e7552bea578e1f046e390aa57c24104763cbaa56ce311f52093479054ab8c2e4612a54c00f00224a1aa53c4ef09f22a82a52d2ad0f71528e25994a18b361722a4fc37b0f7952763e987d50ede49c2a18c6692861526e2dd85c8a9331444a4bc72d097e1c9aa4ac049009a14d2a1cc1310eb615ec1d29439272b4e542e554638f724ab43db534390f649f49a14861a5b61c2a2cfc811110e167c40744378b0618fc03b814910c210da2cfc0d30812153c2cf84b0a897160c0a253438b064d0c870544987c210da9a1d3430289510687487b8a86f0bbc39b87350fa14b862c392e0a6e3161c23052b5821a0092957c043008e14d2956c7a312a64dc2953d2870fa94a7e0229448a503028406e4b8d8912122c2348b8d07d125b62ef82ee91e7192c420c89b103d14ce3d088f2869325b486c430b908214cc1a4819128ca0c2c94087410b720464296911311c2224c3f491cea5030f2c1858349108214cc1a5833d28a650fc95352058bda1d42185c3cb0615212e098884a86170cf4420834903220c2c1a59280909748144259436a503514c94f9465255e4ab494052af91be452ca408a75248e304a94fc753249e5102940c37b24071edc2da87a503020bbc82d8045289532d62e588a510f649f495a484186960d2419e8841156a30440978a15142e0b9c6e88397101e211c1888761197a0f2c98e48418a660644185834b06920cf44208a7b05ce04c41cb83cb1ba2514c4078ac3108e1d841884841823232d44d389a9250221041bf931c996b04bc08c85b90ae20dec1e59203028a514c3ff929f255e2b1c78182f9062114ce0c8834b06920cf42998c17157632d408c857728c5524e99283e6a9230e5c09893c1274a2122299c19106920cf4299948fa90229da299c349032251941a5833d025a523c08c81450ffe452c9a4837f28a614caa47d4811819523636187b8a9171b0c2535489897e1452a43c4670965521639d8332a9071aec3dc5481a78251e6a3c8dd0a8ff32943668bd6a78304c49e0547d8bda1b12a3dc16908f216daa3cd1f5109125864b0818a90fb16f41f1887ca8c70e5c92dc13124b64362a1ace89206a09347bc5133845651c2497c81b0fe10c36140913305150c2e1a4810f06960cf41bd83d307960644a298533061a518c497830d0a6650d43a0830aa8ef1aec14545338a664a7c4208c16a53f0e6494f4533872e0e7c6098a7d183216e42995471a8e251e4a3b8fad04ae38baa3cc237049a092c71a5477847e09047235471a8e23ccc70e82451e3d51c6a388e1b04a23c92a3ac237049e092c7e85473847e090c8055471847608e4711546f820a04f2a36c5e70ea13ed68068e51048a3ed2421c009108551ae02494698c3645eaa33c00b003604a2a29c37b27cf2b143d1924f0f721cc49f3430da8ba0c34420cc1f073e) (ReplayFast.packedGroup 6 0x232aab5c265118555a68a59348a73715c42dc939aaacf161429a477f8b0e1dfaab2c7a1070e4eea429c36910a64a8c8fa88f72a95171e2e384f3114e4b6c38755638ede1dac938924b0fa5469628e91a4895f136c20484aeaac316dc9dcc0ad2771557e030843d083d4b3603b92ccaabb147c1ee85970eca15b2aadc397073625c2aacc57d0aee283a9a6c3db07be4d32aabc58524cd55561a685972615554e85990210dee42d29b6c57b26d955463ab8532aa9f1b9c26754d5840206da78dc0d9099d374e492863f1221370636686c9131936c6a6a8a1e916b36c46e988b51e3607946e0554d87b60f742ca845eaa970e7c90055498a9a0612aa3c1a9297e0964a6f554589d621f2aa1d5411f8e093c7d55541846e090c800553f928e0a0aa9ec59507b60f7433490e2aa77170c28f83dd20371dc480d5539873e1de2a9bc4ff283127562689415283254dc26a84e713a954de4f584db13a150661ed83df28310a562c58294aa6b0f6c1ef86b9094d3e1e7228e61047a38ca6e9cdb11ba63cd40ed8f86a82b0f6c1ee9414a51b080c6bf51c38b2e147c1ee8769203704dc2b649a7934e06126bac2650d89352609e856c9a6f45ec16991909a6b140c8e14d198a62100a5bac65520351a2e313868b0bed2cb606980d116592d7e2e085bf1a322dd426f8b5e9a33138c27a8b5a9a2316749464d0d9a22346469b824b1a19346611c8d189a233524688823f1a69354e0048013018d34966ba8d25049609646a94d259a22094c6924405808e18542025533986613ac61355319a5235ec1258d569adb34746b6824b1a99549e69d823f1ae1547669f823f1af5534e2e085bf29a533a62e085bf1b0e363ca698cee99c708ac116800b2a4d3356a8e8ce319aa0964674552f9b1e35ec12c8d28915f066c457552d87862b3c3e3552b834a08bc2f780249a3308dc68c4d759aea35241278d18aa5316eca0354bd808a52f2a93c5dd036d5496052822a9aff184402281b699cb34742b085630aca154c6bf8ce49acb34fc1208cee9a8b351412a8d64aa4718b40e74cdbaa46336c671824b19a9548ea918d1104a23462a91c24d04ae3522a90c611041200fc0db551783fa545aa8ed51d04b6095c6ba551f8bca1b12a8ecd1904ba34926bfc25b1afd546e107872305c5546622a808e9a5b170c1cf89ce9a2b351469681d91a29545e316805f03a534ae33e82269a17454c8e54ccb8c66073a664c0650399331e6638d2b1996076c6884cc7999207640ef8cc6999333240f28d0aaa2b17040698bcaaa27034c5d155118cf61a8aa87c393074a2e3aa86c4ad21e133366b08d151a8a075c0ec81e51a5a353c666550b80be0742a84c05f0399353e02f8d2f8c5a0742691cd4f1a46342c0f38d2e9a4707840ec8d229a9f34446a781dd1a552c562d3948295c317042e18ae1162a2ba2a64c0d129912c562e085c316292b8636586c915c12c862e085c316422b943678b12962b1b3458a55078af2309258ac6cb162954160e880190bed540e2e1839f175954061d88334a9ff0154a7154fd8bba08caa7dc1f729f3017c31981d0a9ef0a8404e8226a9eb170c1d854f380aa0712a78c5c101bd53be2e085c30dd553b640b8821038153ae33f8226a9d31beca73c6210c95539602b82ab29c718940e154cf81561bb2904c57124111f0e2a487c2a99317040698ae0a98f2bdc57984d515e151be0e193e78c964f3e44d8826a63b016c06d53198c664622987c06501c535866b08d4503ce345294bc39b20754a262cb8798a27b164c2cb8090829f053ca3750e58056432a828c68904ca46fa827c605209a456c35148f38c4217fc479904d8062432a823c44922ed17562ea85d70d45410e04d828d044d40f681e8eed06023cea81ec2f705ea3b3281dc0d309c64dec0c34fbd8d9e1f127ddc40909b612c27c9c6cd09c212ca7a6c56b0f9e1f44319832f03a93bee77d8f4d05f640ea790cf2118be136c6434f8f9ea20bec81e4f8d82120ca41784f3f89da3cfa7bdc4d709ba317279fc4e109e63162790c4d509ce31a276bc589252d3ad636e8419098d387e36384ce90fb15cc43e4dbf8c16184c3c84dbd8af2173a4cac7a12491261629e854b251217224b7c0c50301259e2bf863f1f2d252e7238f3304b6402a4a3c22d0466029414549358082183c227840092671a2430b826b0d890e5616b86e6852b048c29a419786f649bc9f385c3032e4c741ef924f0aba1e8c2db83db0aae531a147d2db114d065e4ca837b0f46069c0d081a5032e0a3c14a8e1f128d0a56007801d018e127c3dc428f932a49bc1ca828f052a26121cac37b249e1dbc93782d305ae53144994295932a28bc147948112dd0a3e0d281a3034e0a3c7dd8f7b052a3ea20cbc37b249e1dbc3d187d324de24d40cb91dd0f71065e49a81a506f6069c2f881a1032e178c4ca924f0ede1e8c3e9926f03ae259c4a58e1f072a3cfc82690431cae00e430481ad103a21a46de895909064c3c8284dbd88f6488c1f38957884219b24a5c00f003a53240634947834e26548298395945e252c1ca8946926b06941bd81a7132a24cc4ab8967126a36f24b3c1a503420dec927855705a60a041ea830b02f214d24abc5f1003a0dec927855d0aae1e8c3e985c324461b7c75a8479299d24d62f885e306f61e8c49a86c50f7124d649981a50342))) (q (ReplayFast.packedGroup 6 0x573605280c6a8a748bca2955cb858206ac799522f8af6043c86888a524fa4bfa63dcc7b022e1214917837b145e26844cf8469288a3032ae4c61b232148be8e7810f025a160c91751cf873e473a08bd481022d4a2e8b5928aab8f3f547db824b1e595716407927d2a1d570e8b584010a714ab683c83cb20c111a62348ac4a5370a0c8f3c7a7128d23ae7c88f60822f045c4758c7b94ee28bc55e875711b2034453248eb822e12143bb88eb1342267c1bd8c7b158a1e8c3dc8b970d521aec9568b41045a0d5c1b991e698f723ac9a98c1891d728bc9a9837b144e2894a1f95c3170e2c5435d87bd0f721cec3a785b5267e06043b980bd018204ec4758c7b082a4692475c12d0b0613ac03b81490ffe20143f4914b0cee23ac9a4929b06fe4d5458e55c386e6418419e83d3163a0b0480755bf8b82104c8d255a789d6102446a559f873641e2a1fd445196d4e5632285bd07c64ae28f3c2211f85071e0e38024a39f0e6c5ee4117822e480c2bd85bb0b961d6c2bd85bb114222948e7887b23ce1df2901d41121a1473e8a5939525ea29aa41fc3011edd045e2428117107e473ca1f85bb0af6139c2e488a1229654a4901543f8b7628bc9948a98a39f29bc7cb8a750af616ec8e78ac514fa50fcad351cf86f6242c8e74f978af616ec7cb483f890a20fc86888a524fa04b408b857b029228bc03b90d1114a49f4450914b0b7613bcadf87572b46567aadfc37b2b7d52961cd9348907f045c86888a1229604b42dd84ef107e29cc9b4807717f129ce9698196822f045c539916b294a514aadec8a1229656eaa52c73b0af6434445088a5229621ec93e877d0eae0dec51785bb09de56fa539c11714e6514e2dd857b0b9622848a59407240728bcadd4a73a1a222848a58117248e04b42dd84ef22fa28bcade41178b7629cc8b591e907b6045c1bd91cf92124ca453e84698f46529208bd16b23d20f84096873b0b7615ec2e588a524fa21ec45188551142452c923934903060dfc0cb89ab135a473c0a4877d0ef6044408b87590eaa11a2539c57b0b76480c484890b06f64ca453e9453222a0dfc81d8a72ab830b5c1ea52038eee0decae0873b240557062dd857b0b96229443d88a1229657049a4837f0736065c5ce55c18af65012addd5bb073629aaad3c5bb2b4e29baadfc12d2a1e4b4c9aa88ef15d14ef61cf93bcab7b2adc4778bd6ab77568453555b5a10a3f9c12390baa22b1b7c3d187cf12a61ee27cbc741222912162428c4d2b6a56ecae08f970e7656fcade4f978af616ec61484e70b92229409b847b222a311c7cb8294ab8356d42428c4d2b7604dc2bd85bb0b2a570428e8ad10e76172c45088a5229621ec3be87530a9a4d449fe8c3eab83121462395bf8e821214626857b0b76172c45088a5229621ec3be854d2292060aaded2b3188d56ee5f7857b0b76172c450914b25ea2ea27cbc58b024656141f0913b1f2e059c322834315f156e60698b4cab6f12e428a55b5890a0652ad9c61528bd56c63ad877cab5f0f8c856511589ce0f8c88a85c8ab53132c26784130a314f2e08792fea51745dc29c4485831a12125f0c4ef293512162428be1157216ec55c857b14f250442e54be1a51612169e5812d145e56a451785bb21a222848a5932926920e6c5f0446980a616ec27780cb01ca122c24287e10bf211a444b55ad84420daa9e5cab90b7628bc560857b0b9622848a595a314cd36e62c38db8a5174a2c60a94331ba2330440793cb15894a2e2dd90d11142452c99495ad032e0dfc94555ad9ba23072ad5d48114f156a69b48cc0ab4f139c1cf8532ab4b1cec3dd52778e8249daad1c3a72b4303440c352c186de4b02acfca5d2b3b04b49b3559b8d9a56649cc870aa88b51142a6917caa5b0aec3ab86cb072254b2accc6cd290d565e004800b01b156562c68501242947b6068838f23da0622990c3852642562aac9c2c905860d6246ac46701a6060c9fb84b08f0323543c0559186de48aaac7c37505860f12ac6c39323dd562e1c292bea2fb16f48be486d823e049c012469b8d361a644365345870e4d14ab251e5870a04b49a4910123c9236e1c2837115a521fe27880b90d3a122c387887f11b53ac679b94551f653a763ad875717e53a567588e95047e3a72ac4c22f0bba45eaac3c3dd0a3e15b2a3dc01b0a4651ea95cc5752571561614a858b272e2b42ac1c207088e013aac0d06720e6120c7314e519ca2149c7074fdfab02095411d8fdeab0340741248fb0aaff04cc086557da956461430d87b4a01b419c731847f20dd401e0d381a3066d3b96803900d0a4e3b92abdd0751e02149c8335579882e01b2abbc46108b655d6307918eaae7016c01d808ea0af3f9c82b8361210955c628d85bd0fc521c6438842e8ef71dec29f8782a5734ae43c1519f8eb6467c9e052058bba4812a22c58302325112a21c5bd288554160d19504a09f096c8275453a4de514aa87c58325f949862bc92609aeb0e3c56b4b218d1235d2570cae11641540e1d3950ea9a30e6ca8150438476410a790cf3f1e413dee2708f7aa8e700f4a6843a38ec20e8a9c7c5b9271d515611b9472a7675194a2a44118b064eca1ecc3d9082155762e1955c9a33186468c443383ee10ca8eec62723b93d360348f4c829f01740a74f91807e3e42ab7c0ab045555b62c7930a835b06640d648cb84ca) (q (ReplayFast.packedGroup 6 0x520403b961f17d1589e09685831852520403b8bef2c3f05243b887ff249e4b4e8a592d2a68f1a5c34e87b906fa01ea831c3e309d617448565011825a1ddc9b49445189616149a38c5509e210dc616809f18861404b0f8bad07360af41d890632022425c106835aac3f160c31d812d2b2a01bc0a487ff2296587a9a3d2ab185a174cad38505188510be43d88730f064d1c21754538b061d5c1c99452827702f409d562581a636aab11d14d01f5588636f8505238a174ab0fd61b269158763b887ce8a87119c06984d911aa060c2a187e31019586e1cd8bacac3314042e94437886e47841f0873b2aad47862c180770c7e05248f0877aac2f51146235615846e3d82b09c60b0cd958462339570ac1f583c15d82c51661583e5ec82b11705583606981832c174fdca4356098b660602b03c12d23db0ae48f652838e9e1b043dd525b825a496c86c82f7250543863ad858310ae2164563887b24fa0c4487082ff02895816a408becac071e8ca415599856e065226bc4d701ae062c9fb9598ac031ee43db874721d157fe37695f502d616daafec385073e3142afdc5b5030157e61c2839b174d57de02295c8abcf04ecaf355eda07a3d2481b82fb1ded570e89081d2aa9f17842f4866ca98b17a41ee85ef07be553a15bc18d056d51960508d5ea87f09cc7c84d5f80b60362684cd291a120bec6af42b783220ada9f4c079147521fe163887e81f3013407c53178c7e4c5a484c7130f9d0d5e9f48882865736cc1fe42b786560edc08b946512120c2c1ab8a3d0c82446c55e819707920ada88dc7570f420e7c99b42b7a8ca0c2c1bd8a65147a19043788777056e50fc55e875722362652a1fc7a3205a0c24a624357a6a60cac484877706ae50fa978d2f101f90d5e5178356ab0301248c8490992120f340cb906c92130edc08b89092ba2400aa29c77d2ad2237a484c3b7022e24245178ac50e764f244a88b9692130cac484533b857a2f72806c4550ce924269a9943e86570644195484b808e0602083c10705e50cae1bd832b0e761ef41bd832b0e7611ec4848ac50f6e16d43d2933b021e049c08f884b05e6403299dc53922d6514c99d500da0b60cf48c9490986f60cac39d8909023e1edc3d282f320c20be4820490986561cec23d837b0a7245aca298a47030216d43db484b909650f4096936712123062425cabd109629da195c19106553bf60e681cf00d2448269bc449227610020b9c1730b6d336e34e82c70172393a195ccdb0656043c517948f0b0604b40a287ff229629ca66dc32b024e0edc08b837b201a336c19e8efd1a6e0f2c8544d37919257241e58f672bda41e266dc32b201a0dec0938cdb20ea23243a78d372082418417a8f54a01b4dbcae14cdb86560dec23d8cdb0f7a05e43cd958099b70cac1bd8127076e045c378851d08f6336c36086b102f205b46b590750f3623243a387ad0b6e0f7cafa82810342464487481c90ee60cdc09d84750a2a4032afac0b10465579e20b91a499b70dec093846902f2336caf387a7045a51c2a3ec5df28f9336e28e817902da579ca388cdb2be745642db55ed85ea414aaf5c24b1ee9573e5708d90a48706840d28280a0bb0bd47a943338b0e499a195c3330656122e1e58196890f121c2cd848a86670cac199837b076e045c82e8efd0f721ef42da874f03020f2c852869d2bce490c0609190a0bb0dec19e936f20b9570ea1e94b70f424eec47c887b108e1df49e0858314ed52dea408c18a0bb1ee43d282ef07964174785536f873e0e5c60c4333876e045c195837b06660f2c77e90a91e161d1c82e924322864a7c0c04efd9dfa0e7c55e5243a0f23c2c1808f669dfb04b42c1936f2b9d0cce1958efd06f60cf4169943d0796523c2c1812d0efa0ccc46f88e92296477c0a49243030603ac0728e52a487514c23d80c12b861d1c17791cf20bb41e417b90529dfb514c23d83b7022e1bc4362868907960f4caf391cf296d254687089511ba10cae77e832a9f1b0deca6b4efd86f628bc562874705de57c2195c3b7022e0dec1958f8d20ba1d3c77e87b91e0241842da8181018246449214efd86f60edc08b91852bce1a7477e505d8e8e0dec82e506da39e419282ed0611e0257ac0c091432bdd3e368b5906c865757b419595f2887f06042da87b886570b4c23d837b076e045c28e905d25161d1c1ea90730f72169c37890032be21c0c38082ef1f1a0cac8379071087e14628f3c4730b6d4176169837b0506479c3dc4efd9dfa41741808f50abe757b41db81172bce1a7483955ed86f657b40c085b502d21edc8b195f19e024184af7c2f7208157b61bd95eba53e3c049219060abd318fc85b55e794a24d4c5c355e59ff60bdc7f8421d843a084c31690eea70f111c9c355e381a20af407d506d8de211ec28c84f120d957863448232838f15642ab8337200e071aaefc4170106117aaeec0d30961576e02d808aabb32adc1f18a98abaf417c1808f5282730cc419c813905e5575613195ccaba71864023918e9f1f3e3c77e432986560ca42b655d1857a2992ae7c39f1639526e2a985b6a8a7184c30a853898df15d42bf8c6ea897105c230522f8b0e50c263dc4d52935045ea408116921304c46e89101289511a630b917a822f045c2428c7b245e514c1bd890b121216ec08784ef265229f4234936d14e9514e08b945318f5) (ReplayFast.packedGroup 6 0xe9c5cf56378c7e191457c4af595ea58dc62356638d2e3e1c12482551f55471e03391c6acc34da461c521da43a4eea1f2c3e509454afe1c58131257d597e1b88d74acbb0b941b440fda29a03f2b11d623030d596e2f0802481ff13d407f543b821e50eab2cc2cf0781595e16183c0a5c74b8c1e2565581a6236ab29c0a308f1594603280d8809f0fd489d92af292a013ab27d235030959361c9964b8eae04b4b24cd1121f5591e322877aac8b0fb414a55e787da4b849dad3b52bcd590e167964181a62b4aaf3d42b2bce21b2ad8c75b02620c4442491f521bd237ead888df2296437ab02c6bd018a1292afec89d103d47c62bd91f0a7331d0498b470d8e1a4e6425a55f989ca13dc5474b278a822c9aa24c4bd0ad910be31f857f10f610bc2a49262a8630e1487653c1870a40ea9c9c2c9078513561bf83c2856f13549c940e181c2063c15b48cd86de0ef236ac36d1ae91a6e34c869b119a1b52897c5750b7a14a215bc2b701c244bc39d92b30e822f449c0c36f1ae92fb65f685412b152fb61c28beca5732f6436f8bc890970a54ac28123109549de7298dd701ca3a8a8cfc089286144be98b82b697db562c2a6912e96931dcc0d94ad181a6119c9c04ac78a421db42b648e184d257323fdc2b905922b8a3c1c23527c50ade15b88e10ff63114b0280e102461e0c2ca85c3056e2b1c09b87712c56512457b888515a221ec1be96030ef6190424247fb856e03843c18595158e15d43fd919f17d91fee2ba82b711c203843c18595158e1fecb15810f2bf22e9ca2d80d1169222323fdc0e10b7a15d415b87830b2a2b1c57b8ad106fa580c24284f1059a4c1432088e725721fec96d870f09062e9c06880fa95a301ec0d582c10f4655f416d8f3891c30adc07087830b2a2b1c62895fd11c12b1e39d874115a23112470c7a1277623e443d87570efa15049b34783856e49dc3d18c2709d615fc3c18c450b7a0f8c3a088e10a5218fc4468c4d158e4bb49e08b5517da30f43b88b4e8f070adc61380e108f6162c568873b0f062bdc9909604ac7f03441d38b48a4ef0adc6288c270afe038423d95fd0f42446c9dd864511ee23e457b9113108e4f045f6932124ee3112a24c51d234a4d44203878118794e5689d81668f0713ac2bf80790c8a4e543c18c4511ce0a5433b9448a643162c0919585227658c2165c2cb0c824c82b1ec61507f923862bf88e0ac6304dc1a18166ac5f0df4b01562d8f460eac3e8562b826e02241a19118ab33414c78582fb1ecd51162c58ad126bb1cec98b40e1856e0384acc453781a24d72070c53701c2027c1b793171aea1d0453145378a6e1e8c46b873b262e03829aec0d314c14c5e1c2836f24d34c5c2a091ee91af16149ae926c8a6f027c0708537070a0dbc87692c123de215c557854b25da1e0623380d32c5514de29b80e1013e51149ef82cf0a0249a40688a5c8a6f1614070809f08f610843c085370a26174a29bc09f01c2108446b87a30a6e1cec2bf9317870a0dbc87691ef2c5e216246bc78111ad14de2c2955724da1ed4093853691af0e1487692c110ae58c4557478189d615fc1ab93170f465114167863f11ae0f0c1e2837f06da493c3dc87530d2e1e02a22c35727d70dbc9a3cd7514cd4c5e98b863f059e4c8298bcac110ff4b0c53343578a0a4f7a070c09f27d62a2c3d180e114fe163495593470ba5038604f80e1150a16f42ba93eb15160f8c43f962106ae2a0a43fca8507c610842de87a308f61ddc543863f10fe01ec1be87b70f720cac309963f262d038604f93eb15161e8c9ef80e114fe4aac9a3c501150e2a0c9a3962c81c3027c9f58a8b27be13443d180e11506034c2049481169a1dc453640e18842027c9f58a8b0f4616140708777288a2a1c31f963d06aa41c4b1fc3090cd958f63d1858501c24f7c3b88a5b0f9e034437184bf0cda3b0a1abc35716a94fae04f93eb15065866069875711b14fae04f9619150a146c2de93eb14fe1d5c1cf87a111b24eec06488f7221611943f15619813e16149f5961914fd4fae04f9445150e18fc278875724c6239c96d93eb14b5511623d92ab0a0a29fc9ef84eb150a0f8c856832b129e0df4a228e7ea4ef16f493b530989d24c22934c38524d158ee2c69618ac7316740c390f927754b0e1c992c2a4d349a41e1538183124fdcb1548e18a522244889867711c24e02b1bc6410ef544be897877cac6b1a4c23c5633857203eab18d2ed16a958be43d8b26ac5b034cacd8a5aac5713642584b5589d6119c5aa5629a8ce060218cc3190ad9589e2c2926cac3f1634209850108b546ae1ee91aaac2f0b0c59b560189d603faad3c0771771566e27882bd2b35511605c807aa02351149558c4692d34cfcb0048618e76254204fd591013d201628084130b1a25a4aca409fa0221e8c0968777013e218427888050b1a174c28095a708ce034c9fd877106aa037c75555a7a88a30ea402c4f1025a160ca228c2500ee05245d2880501a21fec9664861ac2e4aac09696272b4e10dea228c24813f1e8c9ef84d1013e58a49a384370a0252045f48771249e1f3c5d1837f0d8e0af44309348886f4f7c26887a30b0a038428e812d0b7e587c21b89b3136252045f28771249e1f3c25e92f706521d1c39c5629ac4e4aac2808c3eac4f589cb10961e813f4f7c2688585013d587e09685831846))))) (q (q (q (ReplayFast.packedGroup 6 0x1dec3a987590eaa18ec31e8ae9067a22249e5837b275245fc27c877f285645ac8f4874707b60f8409c916f039202d42fb95e321ae19e44c5898908d64e229eac10f0e760c1c182916b251614641bd8f58a77f4354452927d1142452c2bd937725fe043c9df526ba5c249ac0879484a6ef15ec31f865d09e62294a1d93769f7727ec86a88a122964d647dd53cba40e2f12574d20715d14efe97093a9a40e2ee29cdc4910b6d4dfe361933d12dd4c4e363870aa4eb16cc0b784a69f77481c9238bd6810f1b0c4b7810f02f2021c9cd4f1b90ca22e2539c2bd01a23a8252cc0d3281527ee0c6857b13f629cca5385cf1142452c1d4cdd1240e065c1d48a5894e727ec539880f229621ec45090d121aa28bc562937f180134ce03b93a8991711b427d8c09094a1b1c9df4c0988da13ec5a94b618a9e37441cd8b9893f706342bd8a2f032e0dfc4fd84f9191527ee3d1837b0f721b0c4618ac50e7628bc0c68d3309a2138c27a8c0908da1e8c1bd87b90d86065c1e683cb06fe2b1439d8a2f031a153c8a588a121ba2d844a889fb2d4e303a604caab12a23022699c19706fe28bc2bd8c8b8b9e22848a5854e91631e8c2e1846d191605c41be85b700f615743e78ff317520b7c45882211a65322e3d189c5138e1ee472a875b0d5e01ec94387cf0fa21b1c1bf8ba901a222c44f2c22113c91d6e23686c3018a1ee43de84a509f61d6a4fcc811106e203488985c1221a104c4fc85292c120f8405f816f236a357c2a8845a96c328bcad549fb976a2d8415982211f5527e623684fb2d4e2d4c5e981470d8e5a924f5c0d309c604b42bd822503063274407914b081a49f44508409241231fc65d93cb25c1172635c846d09fe441c75a84a502fa488c6d9933e881b20448a5888711425284258439593d61e9c2d8837b081a134427784f519162a944fd89f918c63ad478d8b53267e2dc435a937d072a1cb2206c9eb0b623eec06480d114d60dec096840d1ba24d241bf8bc50b764e9c5ce935515d110362bd880f229649f445085c90b76322c20692a518c53eee2bd8fbb154a16ecade85c89f7715ec0968183101e452c93e88a12a1e172490485bb1926322c588887700de01dc9178c6293d70dec91187b90d7627ac26884ef09ea2a945b88c631e373c6c0688bc49e3704b40c1880f102249f441b950f16220b64334872b0d8e2f145a7c39b2d4927ae4f580d1169e37445ce95bb06f6488c096934906fe4d545e285bb274e2ba25a7c37b244615ec8a588a10b9216ec5e249eb93d6060c09695ba93d70dec3dc86a90d6a1edc911857b101e452c93e88a10b9248242dd8c93154a27ec4fc8747025a17dca879481162221dc60282d9067a19440e4968493d315ec11280d309c62a944fd89f9025a060c40788112296528c93e888711421b1ca8785c924122c442cd8c9309623eec2038c630cd21dfca40933f27aa30124f3c5b1094a14243adc5b50b625a0c0c044118ea615ec11280d309c62a944fd89f9025a060c8a5859f1142318c9048c930efe4cfca4087731809084e2bd822501a6138c1bd92230f721edc55289fb13f21aec35a86a9025a060c4078811229649f444388a12a1e17249048b110b36324c16c8fbb0e8e318c2fb942b290221dc602806f067a072410943d98f460f641be807b08221d6c3e786c70dbe2e8c06882b304420e6c4f2c187055a20dc408475b8ace1dc48fe948117d1104661786df2c3a5a8a1ecc7a324465a845a78c2e800f065c1bf8a2f0af6153c8a588a117c2065c3d192230f7228bc1ec8411169e1f3c54d8bbb17f627944f489eb13ce1b1c9ad80d1000e320a2a7cdd12692061c0688a588823065cb0187a324461ee41ec8b4f0f9e037c5dd8b670e2603441598ea087b31aa435a96030f46170c2ae85670f9a52a4a6193e307b2254c00f83df1e3627aa1ecc1a128e22562189c7cf0fa21b1c1bf94a3030d089627185bb0b9222848a592ed262506fe1ef846501a6138c2379481131e17dc3a786192d3e12a4904850911422f949768fba800f04b40c18811106e203c423927d0736146c27a857b0eb610442a79275062601c403980f7022606fc15683d9044a001ab53c3ed25c205e425156a58566088415654a39022452c44388a1294547f623684ff23f9481e0689206ad4752045f356a18f46488c3dc89b7136a254ab04c5290a5a0f84087960909455a36279968c9f4337d47b581db1f4143de09b858b07ee15b43b690f68b8f18fc2e3569fa9222faab4ec4e118455a6e2af813515995a663678ba8ad2f10642b65695a1f2062ab49d36d17d547268e4924aa66f1e8499b56918f46488aab1d5630fa15a3e9b48c54ad1b136c61f44e789ce2e7ab45c615231d5a262428c34ac274d4c62a50ef8612584c87787b4ad0f0f8c558568580de086ab41c4a71a33012c68c568186e20b141e0465d89e6173a109c21b042619748bd567f913a209ab3ec535272e49b2b3dc0e1161559e6aaf856c911f223c42e53378eae4cdab3bc04922bd59d6a408bf8a43b15ec90e404f8b2a0494027521d90ae2174912926524392a360708a8c83bf077ca7f55b190da45aaa16c8ad10be50c246fc57b071650b446f82f92b6159ce02495c8ace30e3c498566f94ba035c547566d8f464b5ab35c64515e11c36366870cacd3222c40a8182accf03242645665985a) (q (ReplayFast.packedGroup 6 0x33bc6c782551aad34962db856d091a557c328872c99d30f6c28e85630ace16dc23790f699cf4ef44e643f7852a0fe41fb80c522f6031403d82950936127c05f817d02de048c2c58ce7022e1e9c11784f52b69339e2b18d25178304dc1a1963103ee0ec419c4b8d8ef641d4215815f1c012bf69de8afc968f04dc1a19500967f1a5c05a8497093a33a46c285b695eb17842f9875093d701fcb18452dac6e1dea109c9ad114a21ec45191131142452c043800713d614b459f8b471316084c3f6c7411111084e8a5857b171a2bd4a2b810f0af6452c5c68af511be0f842dc851b17820df403d82e319ce129c232846d0fda084c579cc3f260a2bca673c7b3295650d25e0c57b030216cc0b58af511be0f8425386bf0d5e1b0c117807b05c64614a384b8dac56043ca2b8888968f1dc42e181372d221ae40bd837d131658ac2848b4305b6129439685ab19cd2cfe29687a3010e001c450914b135a05e40b7817d018a030cb48807b131658ac4f4d15f05c6170c1b989e909f20b1c6a3939b201127a6ae58af88a5b001c04388a1229648944d689eb114a21ec45191130af62ba44fd85b90e8214b446f83e113d2043cb158b3f16871ae497349e98af6001c4509225010e452c4d689eb13f6228c889874111be0f8457488a510f605e40b7817d018a030cb15915f13d216c458b8b3fa77a31549828afc962f1ae428484a093f74ef462549e980f61ddc4f482e30f7239543db9531236a14843a849e9a44a15ec35c85090f761cec4fd851b0b72237c1f09107094211949de89e90fd92ba69de8c2c93f7501462549eb852a0fb44c549e98426310a4d6c007246526ae439887b0b164a3a4c5d207173d26269038ba89113481c5d245c7810244620dfc4f90b9d021ea4088890b8e17140038195037e15ec4c4810f024605b44c584f90b9e22b442f80872ce22e52043c6c306fa021c9c785b12b49262e2bd920d181d2626444837d0b8e4d749bf48898b8e06fc2bd8989111213e4a1685ce931306fc2e385c5000e0654087817902ae048c0bd8159131213e42bd85cf115a217c9b6958f167d26265a18c0f06ea4db46ee80f31cb92226444857b16860dd41e2885d24ca43742e78c0f09ea4b845fa45c78b8a001c0ca81bf0af62fbc27c85cf11462294889898913162fac2dc87410a520f842e3837d0d8649d44b745c78af6001c0df8bef09f2173c45191130b8a0654452898913162fac2dc87410a520f8445392db114248944c7899100f60b1c9de8bf30f4626ac2e39274935715ec5f784f90b9e228445188a513162fac28d85b9135648949de8bf30f46170c03d82c70ed526ae232846d0fc6084c5f4498b852a4acc97083e10e76259c5f24989821e048cb4948df8b7214a22e3c6970d7e1abc38585c7250e1b1c5f287d718120dfc81d8be88ed71dac2db4889859e0b0c5a1476b85be35520dfc1bf11be1daa429d35d2cd91dae42981bf0b8a001c0ca86b90af61ddc4449445131259b4b16873b0ea61dac3a88619095213448f985ce93134c5c3a08c12911305f40629691168e0dc46ba8b9c90a74b040df483b87264874876469986e2595a0dfd481000e06fc3a9962d1d3906fe00386b908f615ec34c883b17e6170c3d1966d2c5a0f642ae876b0ede06fc9509690907723640688b8e8d3305e40be80c52d2201ec5f983af06e64ef41cf87a111f23c0c429887b05fe1df231ec46d09fe129208bc51d23620a52038d207171d001e2e283b7031a01c43788117000e1d5c31e869911b2034452f4699800e1d5c34c881381a2236234cc0710c7a001c0c6857b120a241c1cf85c92076298231ed353000d1046334845880e711b498140078b8a06341db80710de2045c2bd8073000e2a9449689290b922abc94b8a6a872b1704965421389c6034c976914b0b42476a088c3f90a6901ce0c68071000e01cc1ca8213082227a2039c07106f6001c096857b0eee1ae491187bd0b621e944f38179022201ccb3a850925c212846d98750822301c41bd86b90f7a488c4f380c50f4e02fc11780c302f2001c096857b02224b843a7917b00e62d941b981431faa3d841e994548223488c3d285b10d721ef4096857b0eee1d446d984a109a2173c45088a525a649f49aa950f0221050e8309073048e3f22088d359162d001e0c6807106f61e8c56281970f72580c1e688c3032e0dfc2bd903b000d01c60c6857b13f601c40888ac114ce03441d3963f114258e42e54111825a17140c683b700e2045c2bd81110eae204c0a18bc100e649ac5da41438eae04b42bd881326b22f4a088c12d0b8a06341db8071022e27ec2bd8c9d26b232ec0398c7f019627ac65740cb88da13ecb53407389ea01dc9c1407189f201c42bd85cf114248949de40718af613e42e788a1229601c44fd818d2b7501c609689fb0af620ec7dd84f921aa229443d887324fa050c97f810f022201c43ab943910261df439d916b172101c686a88a524fa15ec97f810f025a0524039807109f221ec439814311462154450914b0a4a59d42c3916b25c24d0c39d8c05135626b43be877b0b761d643aa863d0306032c07293890d322e3241dc9fb11123eea0a1c0771a6620ec0a14889825a4da409690d5114a49f4a8788ad0ffa21ec451885511424b4c8a584f90af617149df937702924bfc037807100e6043c08893d50efa) (ReplayFast.packedGroup 6 0x62241dc83b2d1a30a241dc4f32d391fb68fa93488efb04b41d287612c911dee30c84a08ed70e9c7de465b8032007c1ee80d90991196632c87928c9f452c3bc4087825a0622003c57b010e001c4d6877b070a50c442b885910ba47ac8a5887b24ca2c9c86e873b2566061c0688bbc885f43b4038c4f90ed5001e0a18087000e15ec4d680710ee210bc32785bb0b9622848a587ed0af616ec2e588a510f622848a587a30fa20dfc59381848c9f33bc217c1370ee2170c2bd851d2566162c091873b2a7615b4203864f0b76172c45088a522964bb443d842f2c564d44593865b27fa2bca32dc7a30f9e1b1c9ad932b137110be2c592b30b8a14b44c5968907b210ba327c7710c9e2e848a59297114230bc2e7935109ea3082038c007010e15ec03896a28287021c2bd81430cb626b43bd93170e761d049598c928ef716eca1685ca8ed748dc2e7465b9076050a2ccd1ed1789050e04380070af617144d681430b2a166432d85bb0b9633a445088a3114a452c912911310f627ec3a0945b225e043c1f0962b15fa1dec320863b0efa2c9cb4487571a6a1daa2ccc1430b2a15ec28e92b30e7616642dd85cb19d222844528137229621ec3be8b270ea61d5c9a8876ba7fa310a2ccc57b18721d5c2cc93bc8287050c32d95290ed5050e2bd92b30e76050c2dd85cb19d222844529321244a21ec57e877b0c8a2ba20a1c57b028630e461093212cd6446a3b5c76b185934e6833842b20e11dd631787749a670344b194d258b2a54ea038c5bb0b9622848a5807099df30c486e88a12296193a674c57b0b9622848a5940719d1196e61c9409186112be32d84ae99d337445f94b47808a238259fc0e51bdd214e2dd93a1240d1dae7cb8c4a80e33744038464fa40e2e82257c64f0bed0e2e1c583c2828730e4a1c8be6823704d40b34117825a593a043c143000e15ec2e2819510a6021c091942d21ba173c9c08b3e810f214c08d87a3010e17140038195026e1dc42e181430af633a486e85cf022e05c41be84af08da16dc28e8b3f0ed60aec5a344af86da12bc6ba8b3e895f1e8c2e1851d0b1616dc257856c822f15ec67485cf09a2437442985c5000e06540a18117030216cc25286c3288a33ba08bc57b19d2173c86e885302361e8c2e28007032a170c0a1816f018a045c677cb3f09f22d1a674d42d0285214e0a188530235339e1c795a0971b1b0c1444b47acbe2df259fc4f917a526ae1b887069313147c8c04967848a3eda444c12d2b151c1e15883c080e71b7c039411b82861c1c444811b0af6259c4c4411b828626b438388890d72046c4b3d42d21b9046e2bd8967070a50c41b781690236215c92b957f109a1674b2e4989997613e41c285cf207622b4652885f07ee5a045c04967943628641c2903b194a11b427f84a5017e031406180251702106c161966711b5222641d81428eb7055c10d4707828651144d643f786fa1d6a10ec393077d050e003857b028643742e7821d135a0fdcb4886b902fa1c1a10ec57b0286173c86e8007043a26b438386b907ef0f64b2283f68e0f134425484a508da13d410983ed09c6308a10ec57b0286173c86e800702f208721fbc4f9188d0f6627a84f91851087627a821d13f623f48fa8888843b4b84616875711b203445cf421389c630ea0a1c087000e15ec45088a3114a452c9769113135a084c0a1821d07ee05c41ec84f50e0e1fb427a84210af617146738ce907c2237c4b38c468e0f05c40bd87a30ee2170c09b851d0b1626ac2db856d0c7e22c4257c7cf08de18c437443d98f461dc4210813708f615ec35c95352cda1cec3e786c70a5a222446f83e1094e119425783d88a5b1e8c3e786df0db6170c28e858b26b615b400b841e87ef08740a18213135a22848a588a5010e001c2bd969109ea0fdc3f68007114a084c0a1969110f614b42bd8007010e22944d6821302860874b4884f507ee108445392db1146444c450914b0b8a0d0c44485b911be515cb0483e1021e145c0c0846d02d649d434b86c3118601ec16f947108d2002404280d920d6133c36389890c7e1c1a1fbc58b052a048c1fc89ab2a76060431f963702d605a44e283f6843b050c3d185c3042610844d68087000e05e40b7817d017e0314061811709ea08724f4cd6f047e34e210ec07b2d221e8c3bb89e92d221e8c3b885c3026e0d0c80382df167e1eec57a89eb0b6e11b42489469043a3bec0b0807f0e6615b43a885db083d27ae2a8852307ef27ac0124143842610844d688a510f6228c88988a1244a021c003857b0b8a0fdc4fd874111be515cb2383e115fa050c5c68171168e13d46738ce9894e12a4236851699cf1ec43d98d93217a36542474b47a44a27ec3a0964715fa0f842bd86b9220e129c2d585a50b624b5c1a18421026e1ddc6738b4722c61ccc00a87510bb6107c2b681610ef610ac6ef4ce78ea61df25e0cf2d1eea09247154b8d821e0f843bb818102d249d435f8b8d22c61d443b68b46828726b404380071142489410988a510f60fdc4fd87412c8e2bf41a1817d017e031403d84f520de12743dc87a7045e050a1fbc007114248946738213135a2294439887b010e15ec28e92b30b160a5409183f90e760f6c1f0964715fa58c44f5806f07ee45bc88b837d0f5e1ecc03d8ce9178213d44b384310a965a3a5e0d63107b604dc2e48bc11a4a))) (q (ReplayFast.packedGroup 6 0x39565a7838514120fe4419854f114222b48a5885f240e482c095818d1caa44ba781c3ab24dd3956aae87652cda58b49268cbd868e401a5a7ca090a9e06344198cbd114248245a74cbda296481c5d14ca3a49a59b2605c38518e12826638883324f20fe62a7818d10660fe457e8a0924122f3487b8ca4979b1e8499885ce969f43dc61d4a098a9e06341fc8afd10662284456885f1686452c6e8883f18160d1c5058a090b2e1a645bc80c50d860df45a79259195d2d3e94989e724452d0e41f8c4295fb0e7c1c28c4287f3153c0c6883315fa4824781839f070a0e5c62583f917e52bf62a7818d1142452c32792072a720e145d64a59a5da452c52c474585924cca1fcc3470ed20dfc09b8339066a165c28e82952566591409183f90e8a0bcc0b38015011e072457496788a9f20cc06187650b8a065457e87a3145e49bc1bd8ac52446433c1bf83cb079a1ee43a586830a9d2bf60618a738eca1e8c86786c72075285640894a3110e14f425a4a058b9a173c2cd910693bb034c8a592ed0c9e0dfc3ea86c7281520ce00389dd142a1e8c53984d109c613d457e8a07140a31ac35c969125ae59141be817d0e76328c5bb84a5168615c42dc846f07c20fbc94385290f9e22343638c8b179a20cc5a74a7393ba001c5398cbd2412328cb228dbd18d532f600388a12296481c5e64a7398e227740c68007070a0e6c5d54a1593ba29cc00389dd031a28546208cb10f4248fc7dd85b91142328c7cb911a94e7001c0c68a1514e62d82638c64f16c322847814a15873e2852539d14b2a72193c50ac38518ad27764ec80070b8a06540618923124a2ab43d1837b1caa1ee491186af14d22afc94386cd207527662e2813f032a030c4ec87650f4628bc937837b0f6e488c86787b906fe0f2c1e6874b0d8e1a0c81d854f08da1b8c50a8cbd09a213d427c865b13ba47da50ac46d221a13ec32d91f7002e007406c454f8b8a037c37486270f32164c28b8a150a9e452c4509209178e29cc65049f981a22d3a4ecc5c5027e06541db80c30afa001c3d18a2f032e0dec3db837f0f72488c39d86c318e211b465e84d109f22764b538cb916c22f7c2dc80d113f132f609f80c30b8a06540cb837f0afa4dec9a44c71800e04fc06187a30b8a06541bd9223025a065c1bf8c8b0312452c45091b098df16cc9dc4c698ae2515a46fc57111bd301e2bd8c6e97eb15cca214ae9870a534250cc6932be9167e26f859e942b13e427a8c6893b313e427a8c7c881b0e7c06984e3081926163298790881b54e44c2840c830715e40c144078a921f220c1c4f501a64022061c0c3080e285450c818313b22adcade90dc8307030c2038a15143204b44ec8ae921aa22848a5818301a603248869207179d2ba665d90dd1142452c0c180c901a644346574a198b8a06541db94070f420e7c41f85b911423c0c50c89d915662a9c27c837b09f60fdc8428373028d28663f690d511fa1f143638c0913b2328250ac407018617140ca8a1514322a64ade8f969433101c2e281950186285450c812d0afa173c45088a5229649f490395a70291286627c84f518fd2856a199407107e16e44508f97142a2a4453789d78b12275a50ac83f11423e5ca0385b9286604b486a936717ea31c43a983410b124d5a4ecc3ed1dad275e3a59298880f030c2e28195080e228486e89d70a125054574941d13b2150429f857d26ce2ada4ecd0dd0b9e138c4cd943314321724652499b9336172460349d7880e22847cb90dd0b8a06540618a1518ea275c4ec839f1e0617246324407818617140ca914b197a20fc9038dd1080e50745ce4407880e43747cb8c74880f374490388a510e656ec096857d2302060c23684ff019213245dc8b9d0aaa159c20384f500ee0d049678798a303481c096818322ff034c5e74ce981be3b0265ec5c5032a28540614ae98b12142433283ed25c2117422c856700c21e641a59472942b0dec35c874b0f79030e2e280070186460445090dd142a285c65e93b3073e33a478185c91945030e00380c3230222847cb9193019645fc40a88ff23622b0c5568abf073e034c27186c915d146c62be90d50b9e138c656519398fa435454b517fa2fe464a8c0d14b000e481c5f1883fa44a452c3d0954a818717140ca837b000e488c35c87bd13ce05e497080c3229622847cb89e3190227841cf85c91e0631aa061c5c5032a0dec91186b90f7a279c06180c502f2001c8c084f522fe20fc8c9ccb1248e2ab28c0cc81248e2a5a8bfc0d32a72060c0968ac29917034c0688bcc974b1fdc45088d321ba3e5c6238ba5184a13e415e95e3016a322a897d2591795446eb228c6a9e07034c2718f030b9e166c29e818727ee5772883c54120d543de0919310a1af3124b228c2aa0d7034cb3484b2a0771f441bf80d309c60c4c2a0853d12c14026204840c9f7b1af42534fbb872648f27cbc4f51b793c0e27185cd0c9e228277dc0d706253a8608c938e9d3b199c3cc47c7a2964894aa487c69c470a1c8c982809c0f09547114ddd8ece1e626cad2f5248217326b7c023002204a2581c077160533be329879899d343742e784f919712c9e1ef83db094d2bf627c8cac95e7381c0788ea0907f13fc7869085107e0c14a3490bc907f20fc8424ae98f8e15342a4896093f73ef447e80d7274926b6ab487fe9317138406b86cd2946) (q (ReplayFast.packedGroup 6 0x2fbca218c1d072651146078585031e268c4d292c118361d2c3ca88d70f222cec1a85445831e48c453c5443a49e30041d54b99825a47b45cc543b8d1a11e2600c191182a063453c943b06fe4d248a588a121a22764600543ba876065c60e543b831a29e40c88c1513b2300486888a12c7e2e629a8c60f0f213e862c993509e33001c60d499b834e068c19848bf8bfa266a002c6250cfe0a7c0024671904220a48a785d7117d15a62b085550ad2156ca2c820f088619c20d4c1a91e32078c7d041a9835207a47d04fdb872604b45684da99b5210ac75c4dc79fb610ac6e353898d964e24b385439800e0382a1ac3ed094150c68468fd5053e3e7a4f3c0c513cd50beaae89cea8174c4476b8127080126ae1c189aa9153190445453f98a420bca9f4c0e1136d1c3606a870c8b3f167c0c55017986a03846295015ab2601ec160c2c1058e2be2809d013202e1bcc80a5169a2d202ea80dc5c3203544a609a9128815302a406d51d184923c7a5c7c397171d2cce09b83aa966304ccb4d43bb96620eec0c78a4287772cc4096819100f60e14905836f101e452c93e885726420eec59482cf25562cca7aec07723c93cce72a8ff30f9d19be338866f0ed24742792cf2528ea51547d64f259e663d7411e8f24a6f71c649bd510380ea23462bb9103269122c645888d12bad3cee1818f3a85f30be482e53e59e920bf481b53d5840645ca9e5c6d916a5258620484df01a6258234cc6990c1a55520b1c16302a615b29dcc15b27714efe01594f32372432a777c1ff1ddd4ef61388f90a77300f410595da86a70d4c77e53b38c0a096c82653a985321b4a9d2c13706694e863f688fd13294e761bc95c0a73700548b1488f911e0f029c7cdbf0d894e263e38856a63f4c7c9d1538380d607429bfc1fd011d4c7e3d1876512124c7a9bdd1fb0f52433a9bcc52125ed4dde2bd939d2ac918a63db87930f2a18a499f536da1163d841218fd4979b2f3441f88a0820b05640828128a6bb1e8c9b987d30ee20eaa9add28726e51dee28586b90f721ef49f285b10ef54cde89d967ca33b182c3c95049873a4cda7afd19d117d1f563b287d49e8b18b48c44b039e8a01d45814f45a7d22a4279ec67d29ed3c1e23e842707cd3bce11a86c491bb156419188dc86a70c8c1a94eef84e24612455c4571155237646e81d300d215b2767c0130016023a765cecb20923bbc18182f51de53b2e7658ecf1ebe0bfc79e4ecf85ee0c147a24ecb9d963b3c17c8ed29ddf412477782fd1e0d4126183830105f641229acc0130016022a9abd4bf29be09741238e1aa6ab1bdca8853438dea5442999c3252a2d1e3e0b28457012511463c784510ce94cc64138831000b070c0028226a65716342e953218b024a92982c59523560094040845aa25b44b45fa51af848646ba981c31505d94b9e78082fb20813bd69738ef51daa0bdc7a34ef586020bd477a52e79ec23c2417d904aa5a737a4215907ea59f105422f52cd803e004406352cb803a003c06352c988e6133a950c2c9059a2ea2949c6fb0e02431a947c483209d49e641291910c22117a935d0db247f32d407d523d8342596c8c85233a5460d9a913c73305dd487e09883970315487623684ff2c0948362fc8623085a1bfc32551f38bfa22bc8f5c3e723d3219441151db841646c60af808a9c0f02ac119494b9296381a82fc5410a9610d282ed03f20ba417a8c9c131134d3ee6110837305ce3ee28c0d12f244e5592897c57b0b9d19663b387630bee47dc32c511b8dbe44fa883c4c70996106c06c50d78b2e1e5281dc26714120bcc00d9588a01300fc0dc4fbb83ce413214bc057052e070a7a7cf311e9e078478b4ecd9d9a0bfc7a9494b9f76252c125824d1cd9252e7dd8e4f04ae252a7ddc25904b6093c7234e079f76381c70e825d1295381e1298e069f773cdc71482511eb93bde8908b569cab1a441164cbda5da452c9834ca38f461ed25f4d5d915492e9627b92cc92630e2449847d789de4b2497a47c18ee21f5a259c4b5096615243e04a598ee208cc34887ce940b138c52c88a114092d3e2718a15030d2d0e1eb882310ca1f7405b83e6941300340058267045e17b417949fd805217e4241899b88560f9a466c26b08d122c677b8eff06063b3234cc34d251117263b280cc8a9f0b3c96e942e87f31a248df43a9870a15ec8f293491112452c07b937881870e140c34073800e084c03980c3075206347cb90dd07f220fca1988cd21ee17245d243f9985a591462543a9831a3e5c86e90d680e7084c450914b07f21a6403983a9031a374446692070b2e229c96d88b109f225d42a740738eca1b7c03987d501924fe22e4d5370b9123364c78833826e1da465e46999142452c90383a9031a20fc5d6454f8eca1e8c1fb90cf00f61b1c37086e3058e47dc9a543f987520634450914b000e481c5d543a99142452c4ec85c5032a0ea406142139066153c1fc84e309f2084c86e89fd04264374419854f07f2138c27a84f921ee27fc6528ca118ca50cc33292ef1335084e1fc88330a9e138c27a84f904260e14450914b030e03bc456885f1199084e0c68c23187e59143328213243e165c8a58dd117d20d1c9808b4287f3153c41983f914122d3c72a869893fb43dc4ff89fd1946328234cd209070a173c2a0920b2296215c34c87a321ee2dcc361837d0f71) (ReplayFast.packedGroup 6 0x74c0c78a0083a7074c0038a0683a7165c1ed829513fe280c90488a12296074c50592fb1332470c1a38d6a83a706f44dd851f07ba406c86f8998837b06f44ff81d3133228bc50583db2bc6154c9a98a0683a7154ca408a06837b008c2f982f30aa6281c2f480190a4a1d0457a88f513320b9c81f830b127a074c7ca81bd12f523d601185f305e623d24aed4b11dfe0bec7a948f58aa6149457a8a070e82004401185e111ea0c2c19f893d2322245c0948ecb02320de476981ab12b923d62a9852515ea281c3a0837b0f7a41743db929f2bea57ea2a9ca4313fe3bb44cc8341145e282c2a9813725b2245c39d839f11ea4eb22a9ceed133258142a992990e76290c4ff87692b0e28045178a0b073e23d40c68916ac0b290c4ff8eed13321da4ac38a010ae228bc50591c3122e580e08c839f28c1561e2df858f2b0d57d60c68d6ea01308248044eed9dda4eb60c88a009ddb008c2f9830f05e2290c4ff8011275a282c17395f5122e04a408c848b1dd957d69d68a0b148627fcaae812b072e280c4d353ad94864eb44ff4a0393aa13e450155e3852a245aaeec5ad0b4e15b28adc67b0c0a1a848ad90e4a817388471982431cc1498e306866ea34f17ec21591a6a3bf097ca5050ef840a5722821c67d2085439e0738eb2a0bf1b1cad44b2d84ea4f5256ed5c90f21294e7228e21046e38ca518ca53146201dc56e4a5380ea01e452e4a4387b63b5a4b6c96d232125563b090e68577064415d818f00f62554522812d23da2c924aac5c512aa581c1dd4955826223a68f68a428e8b1e8c87742bbabba23a4962837f0f465874517807b0e8a17141dd82bb2c42255415787150f720db41e0885722962cb4061495581be2cb415c8ea28577063c03d85c507760b7c15d960714a50aee0c785c507760aec4aa905f0b1a174c95e8501165a3a8a82fc889149125563d18777084218fc877902c8e8b23a4517818f00f61d14ac88a548e8b1e8cb0e93a3257a4b141bf8a2f031e17141dd874505be2552474c5c50776063c0c88a572c0e01ea473c0770c7e13dc93188e711d219dc8ef905e8e8b4aac0c8807b27463a74268850b0a0a502c3a255a3a1f2568aaeed5dd0b8a4b0c1dd55dd832201ea74ec769068a3a72aecc7690cce0d143cc50e7825e439a74ec58f1d391de641f9340896712cc3bc51b9a3724392aebc73b16a1167e069859ea52b160494a489581a604b444a9320974b04b40688ba503154bc6a4a9468a31b0dfc9624ef7a31a3bda438c57307c6134c2048870a5d713bc4d3525b88aa14626a7c1fd1a9d44b609b88c9066d3e660698183030d3e0e3b3864d0f312d765ae884499970bcc19a4ba5a29a2e923ebc5bb0fad22fe01688be98d30064011813d2b0d2d9e7cc81e71f052d768898c6896b7170c6658efd0b5a433a3a2c3592b264bac3a28a4916b62d74096864f149b15dc9b2474596ce2934069864f0fee1d125b3c12d25e2034c5b38b73023244b2401c15b0f36117a307c5891dae1d2c98892d50f22183c954812710050e961d28761025e1e84173925aa5fb15f409792fcab971d84a3cc13128f20c42ae0c50316a556f60988a44ab7752ac8c387bcab6b01d443b55ad8a164f7aad5c481209d4ade17392b6a8173b5c9e3861528154bc603b92f12641518e3d19462a4b7496c95b55a7a6ba0ec2ad2c6830e2a1b12ad0d10701bd562e24d9386ab13132437755698b6e1e8c231555f8c1e291a9e7c623279d552e310864b116e208414f88aea79f192c9e7914e8fb3067404e80530fb1552644c86d2aa1f162c93354bf8f5e4f8c24894bea7cf078c9f35501802a0bca9f3c623085600b430191f3115e1a749f354f7808a537e11a915ea34f00dc8d354d5846a447a0e2c0550c46078c0e254d18c224fbaa61c235007e457a0aac2351f21017602e8155011551be0ee862300ae51baa5fc1770b6d52a6224854701192b560fc8ad48d3f219c34f54a3841a1e2c1ad51d98e3e4762a50c03f29a952160209110a8e7159c3c8545783fe52aa866c617219a4a2aa2ac421011946be36287a70145050e0a19454a2a718148a991ae8287050c0c78c98a0bf417c99050e1825e4382a2acaa50b3304b42cc544586e256b287dc3930f8d151eac283fe8a8b151c2a290fa8967205447f8811110e034c36484b2a887568c87c9248a21f23dc40687a1221e482a992c80d030d4c6e2c98769068a4d7a974c60907d24c940d6523586f2520a0c4c4f7282e03443fb87f9229621cc82f81889e334c6c7ff4ce7ac7e1fdca0b4c1d8eca4c2c3d1913f0e861e643dc868316e9306e091858b02cd30561c292351ba1167e0988761074a167a607c40909be12d2600c37d05b52fbe3b292e897330ae41e04b3b8a3a4c443a58ed70f6a012c2499110894713f425149ad874e061a4d2cce7229a34ca4d1c9a3134a1d9460d89ad031e001c60a4a798e9e49b24d6cc0117de2e6453c49a5983a30045f78393135a2cec60d89a52812303a4d2d443134a29e259dc007135b30544d18753031e567453c40ff80ee03fa4d1c9a3182a2cec607944314f226b460e87a30fa20dfc78c9311021e49ca4d6c9a3182a2cec607944314f230045f7964d135a306aa21d0f71e312cee4d18c15180216e4a03962d183926b66008bef0726268c60a89a58afa26b497f810f02324c4460749a39802)))) (q (q (ReplayFast.packedGroup 6 0x15fc26d8a07124223562e786e59142452c04a4543830612c406d8543037a02a460393c08153036c0e984b12a9e36c437285c30f462624a0d81bd003202a428b80d31d791b962f785e9143e06f451386e50d92430a2a1c1d3037a288c5148a1709c24824450914b0a86030a06dc183031e036cac8891081b712c406d45539eea3a141208fea81b7063c00c81d3037a007c06d801100320234aa785531242034c6e98ec28aa701dcb1244b18962154c46a493d81a602e4b1145538aa6074c49e818f0b8a252648a80e1124924f644a81bc8a77134c204853a91ab2354258492d81a602e4161962291ab074c4f185c501c2154c4e844b183a612c44f1800713b5150e06a8986896306f425884db003e00642a1851101b6034c7604543896206f426d85790306150c46a85cf115a217cac748d5837a15e494b894890e33f54807823d211512c62588870910b0e0ca22487193e6060c0de84df130224b44d244b183a6288c0de847b09a6144443884b1085623541ed801f0032037475c44b1837a074c511847b0a22134c43883db0022007c00c84b1011a260406e80d51b5112c62698409096215fc1ed888510e610c41f18295141d12c62698467081212c2438c4d308ce15fc2048871086a21bc97684b18962235606a898090e30f6c03b891d052a283c2de874110e112d6045845a8307060c49c81d3139606f406988d5121e12d40c789c2896b034c46a890f0a3e0f742718c71096a0e7c1cb88a5139e2644439901b25be16544d948d58b0656d225ac3db24120a544df4183830612d446a87a3096a170c1ef851f0b6e17144e381d3139606f42f485e1003224f405480e101a626dc76188810cd924f62e2863f136622049f448d58306271c0de88d50d9a25d246ac1bd140a270a25ac9c7037a074c4e589cf0d921e849ec88fb110e23f48fa84e5096a152c1cf80d3031512d64bd84b48307074c4e581bd030658644e7454387b60f7c0628fbc88230f6c1ee84108307060c2a189c28823163428684108a8706f49558553136626dc20484df031e243c29dc12d11a9060e0de853b2a7a26cc3d1840909c6034c0c18b4d243e1dc44c8453b8a76170c008851f0b7626dcb179691283254d4a5f966c8a7706f4271890f11de25d2112c59306964d7a0e9c2250eca170c29d854303a606f4937913f06fe1b1c49e89c3123a28bc4d08c69025e164c4b089da927b24f4112497b81aa25d249eca73037924b605a9534880f034c3d084e5080d08960de81d30a8614ec4968225127a14ec2a1891d0aee580a112c1bd03a6150c29d892d037a14ec1ed8ed7044a2464206c571081908962be81bd09c61e841cf9539025a034c112840713fd10362dc840c925b0f6c00885f30046273c4968a2709c60bcc4bd8ed706f63a84094873b1d961ef43db929f2bf525764ae94b105fa3b323ead54726ad1bbe82e8f3b27c914ee0c6853b0a86074c0de89c3072e31c229dc5970a86074c0de851f07ba1bbc4e18991026e406c8e1942f1a5a1e8429d8073136d1bbe2cb8543037a17bc28f83dd003e17a400c89930faa26bc80d91c30ed2033406d82330dde280c28b89d509c6506a501c0890cd655324eacd8319ee34ec6e082a52a2926be1bf81bd18e226823eac1bd0a8626bc3ea89a0935f0d342f9802313a9264e1a685f30046264c4d789d5826e1da466549af837a007c00c80db2ab6034c754499393aa0d342a181bd06fe280c4d089af0ad648a47cc8992935f2754501854313420dfc0de8011003255744d787a11436023ca0a8509132e14ee2dd846701a64c94112853b0fc5286e7cc89930cca5532501c34d0b2e00442f48019026e1da4a0e9299011e0744896816693ab165c2a181bd0a3e0f744ea8a1f1342139480d8a03144e0dfc25949d5837a275450187d598e228141cf86c70faa26ba501c34d0bde17cc2f485e1026e1da4a82833893ab06f41bf8c708a87063c0e981bd13aa4e8c2688191121e0f6c76b89bf0b7a04b4233854320d61e743d086c7219e273a2a1c12d0a8527560e981bd003e006406d89d5032226da4eac0110032220404689d501a606444d980771b55101e40a88ff1022221c364839f080e12d24eac191121d074e0de83db2b220e144ea8a031436242c76b93a30ed2074c48c84d10256482c1b7880d01a62d8448a85532c8624825b0c4672ae21e743d093fb1259286e0c789d494072754ac8818f061e163c2df8c690eca50cc49649d593aa56440de891d1406286c51383dd0a3e165c80d83b71e05286e49e85458f42119c2de8544940727541c281bd13e6280c50f80d32a6a506405a80c509a2588c161896494072754ac8891d070a280c4d0813106de47ba501c6f10b2e06f42f7851f07ba17a480d91c3068e289c37286c91acd28062cb851f07ba1d9480d962c93ab0e140de8a0313aa286caae812b2416452c5b049d5870a06f45e6940709c227542dc8a0094370e144bd8a0b86de48ea501d591070a06f41ed8a031dae2f3448c892d0ae21d943d18efb120d281e1ed8294940706f427089d5124128061ed8ed7142527fe1ed8ed7042627d44f789d5134d15161c3910f0a8a1f8a4ddc58f10e926663d086c90f8925ee1ed8ed7143524f61ed8ed7141d245e0728de891eb0f6c1ef84a083a71da4ac341bd83a6245c0de95911375154e285941883a7) (q (ReplayFast.packedGroup 6 0x32450182df055e25bc0c080b50ba225f464a8c5d09ee588a4bec0071786318461b84f5134917464ce943918f22f6c6278cbf09d22692033c3cd05be037c2e08627299e1f2c87e80c502de5582031c3cd05be565c06f8db100c617442c7858d0762471437684c30c4e25f487e4063ab2e36c406c806300ce0f3406f85c1130536c6009801d003e02848b74da98fbe23124c6c98d2c3935ae2ac81370ba60652529d2bd14a52ce62db87a30761294e1e695a694070f342da8986931b4af42e9497d82de25f24c3c3ab2c3a0ec24c1c56d130343fc1d5497d8b82441c31385b7223a4682415c67f053e53fc415822692f310944b049779ca2392a4baca5312ea3cc411d8f2292eb09341208faa92e30e4c9c448df87fa2ce49a844d5a5ee44fa0c2c8df130e13544c08095030a196c27f89790b760f7c1ee801f0032036426786df2652263246fc4d5130202540c2865b09fe25e42dd850312ee0f6c1ef83dd003e006476b897d07c625c44ba92911146444c46f873b01b2133c389949e92e302540c2911b131a196c281897709aa26047cb88a1012a0f7c1ee801f003243ec06c8e1e8cdb0254294c5052745135604a81850a0a0f6ca0c8357255625e44be897707c613ac8564185812a13540c2897909fa196a0c2c90709aa260c04a83db0f4619b43b2913f2746163c76b926f2b0e1b1c268850112fa0dfc09589770b7a15cc0c283e3101a204488992db0a521cecab6934b0916359a336c4d5130617a42f08987140625f44b885d30b1a19b24b8c987140625f426a8983012a17a42f085010cdb25dc336863f07c625c2501c0950b82135448387a313120f6c0b6956692e30f6c85849078032007c06c8a0290bf10ac6fb44d59306260426a890712ee1974450914b003e006406c885f1405241e00f801901b2260426a8095140644344bc90db1142452c42fca2f1ba225c226ac981130613e41ed8d6b130e135486a9209120e0a544be44d59ace25d400f801901b222b442f8a0309aa49ba6c1c01f003203626b5c983130213e44ba912f115a217c6b3836f12ea0e141e04d679ace271c15e89749acf0b3c15c89829a5b10ac1f44d25814212fc9874cf78e365222671c39324ad332e1cd93a091bb15ac46e4b8f870a2e3a637c02d23e5302e00383ba979b0e145e6496180722582603c26719c52d9e0558d5e96c300e49744b4f8ee23cca58bc6031e0d1a663b2869894e709347dd4a1b81a62d3a1f5c60907d524fe11e893e940f0c54177478f88e64f2a108c2110f1d196e1ef865a9407531404a49ff8b5631ba4fdc03f21dd27d6139928c93e709fca5e40b1816258d24f5d34d0129278ea9b809493ab1a3caff49d18a3e27aa4e7c2112b0526be06a959a8cb7196c04a465d8af219721f5c03907d526b60fe950a934f1d9c3169288933b13bc9354071859e593c1e0854100e1265e16792be9327081cae449618c12524c0d64951808e101424f93712221253630290ca927f0a4404e8d2a8217042c8b1493785f60bfc7bc490ba5f240d246acf5104aa3882372c8d50dca3d3a46acb671e2d1b960ec81dd1ffd168ea5d8ed48a87529c55c84f1153d12ce30290e487e3129428b83f1094d103673f90bb04b63dba1c5c0d7071e061a0e9c3a713f506f627284b2832736f487d88a081c7164c22f40db81ae26b204ac1d301b6025451481bd0bde007c2f480190dd2038c4c3409581b6074c0de8095032624941bd838b14461034516969113ee261c2dd9422881b15f41ed83df073e491c8a588a118f627dc58b8f9913c5064e1ed81931446138c2a189a9145e28b414a840d142d150e0c98a2307b60e5c09889a7052a285a26bc3972325038e07186cd01ae3b1a208c12d2205036e1c580db012a001c48e83c3825a4da45138ac5145e1cec4a889a08717064404a41838be617843a88ac481b7063404ac4110786036c04a8183037a0e2c06980c3102a23fcab284d7032a349451344d781a6030c40a88ff2aca0e141ed83dd0b1a063c26b8a2b12421dc42c191e5025a5184037810f08b6559c2688507142627d428d85bd08ce168c3ce93fa89af0b3c0708889110224521c5c4110786036c0c181bd071652044d1438b81a6030c8a58857070a038427282cf2d02588c1c580b509ad10460c18c0b03790f0e0de8183181602541e1841103290f0e1e180db012a060c28f83dd0b2a063ca9e901b1286289c16493448787036c04a81830786150c0c7953d1342250c16492be8a8710441ed83df162e25ea1e1c0db030606f42bd83c30a86242c27188d48a87138c2bd84b5a822173a1e1c0db012a060c0de83db052a54f425a83c310ba4994271912e87870e041e19393127d0f0e1c083c30b724ddc16495932c5e251225ac3db052a267449b85b909c61734456885f070a4e4a208c3db00220f7400c858d0822143425a44d787b60f7c4cb948b1299036e0e9818309ae06f406d8a17144615c49e044d783a6135c0c7892489af060c0e98095255628a40de888113ee0e1409684d7130d12c61c2964081b70f6c054c2952b22249204ac18303a606f425880db0a86258404a8a2313c615e450389250dca197204ac543140e060c25880db0a860254054497b81c227ca04ac1bd03a625842bd84e10b9e06f40e98961114222948a5887b012a2444905854d24c125864ef8a29143e) (ReplayFast.packedGroup 6 0x1a64363874309aa286a8e4cf5b18622ef40688a2f29222ff2843d23724b139ae735819118613dc616792dc9eb74e045de4e8193de27b489f911b20ba1b1c6418c5b177a035c26d8a149cd7063c7358a9c9437286c6414e6bac0e2ef251dca3b1469389e7408e6b1eb609747134e6b84b2096c7354e819d023dc412b908693330e7c4cc50bb9bd23d840f49088a07339c484582491fa93f1e8fb87bc9e973be47a582fb20713d4685d8fc7281609047a84989812a17044c44ffba3924d6a7e9c58b02b64cda7e1d4af29593cde35a86b91dae49ec02592a922213cae23494690f79155e2aa85570c71259e71e900f12ce394a71ece3d1faa09447204f25ab8e3c94b0a900e9e4b4a1411c8f389e3f0f741ef84c701293ac67928eb11e3e08e41298f2a9e3f3cdc1238f1e9d633c94a3a82591d613eae052823122461ee27a4c55528e53cc600595c89e47230c72a87b88497092c7a48fc3046e3fea125cf311f56092c7914f31847e08e47984fd18e52189c3964fb58f4a1d1c3db4e3f9f6a38fc737823b1fa538fe12882391c7d3b8eaf28ee29c7b08ec71ac2391ce1294e2d88eb5267d280e5018e351c7a08ec5294e3d9c6a3f441288e3c9c6b094c12a823d1c69459693591648cb3165c7c191f70cb2435a946c03f08d1492e052952aa2cb45947984e1d8b16385a4c6c98d1c393ba601f952128d21e4a70bd11f249527464e8823b04923ba24e8ce0f047a385a0ddc22d045617740dd499d88d227444ce524ba5e2499a8e8c76925b20ce2727c237049a3902717d24b1e7138767278e1d04b6474270ece1d048638ba935d5431e4608f47a85261a5ce3d52929d4590ce53fc67988ee305f63fc2925cfb70482394a91fd03104b6394a90ace2b1e7208ec7964d4384aa350a085cebd0215482e32691f691ab23547985205a0ea47ce78083071ea94796997822ea38b186c9f751b1a2b208b41159205015e071a8d0d073253e398a8b2d5411f55042e08585b6a28f0abc07b80eb15e544de15794b9049e093474250fd873643f2896c4f9247e435288cc4f90e1d444e2da948ca207234c3854b0d89f213bc58650ff8f42510a87ec0d1030e49048974a3b946e0f8c51d45c7826a171a3e5c5b10f96133a87dc4c709921b1c06496950f914176926905ca1eb228486d4e4f931a3cdc7d982411c9d43be43386a49e8f396c7a382411f81437e87a95f2971f0e6c5c74e25a1be43bc79382491c4943be12d82431c6d437e7398f6504823f5a85dd40b0492096c79150b1870a495c1df505d8b261d94929503faaae4dacb13503780b612fc7de500b8de65442800c60300660f9a7ffc6f326293ef605580dc9f770e4c1c78bb89f5b034c6364f998bfe07a4865429f8cfe0a7c1134f958bb6547a7c3c09b03b609044154f5398ee0f8c65947398e861ce27a7c31f0ad93cee3118f5e9e6722c408382f886c741e41b1904a9e2f1ea43d5924b254d0d8e1b18fd49e0f20cc4cf4eff83920ce277bc1371dee0cea776ceed05f13bee20a81629ddb05647654ecd86823b3494c4ed3801a023a766c60d0f312bae1738aea9d8f01240dc4ebd8a464fe275cc2e7206d09b613688c29c530a647144ea988924eaa736c6f70cf6120c351429783c20a5a133c2671fe51b9610a86e506b139460f8950a9c5318940e04e218cfe387c37d8621106222743684e1f852653aa70dc03f040a46c22eac869118e22f42ea864a9bef3c6c3254c5f8a3a148c01f8c5e9ba7081c0dc42978c460a5a6e0c0412d1536f62ff81dd0c46192a6d8c4210125360638b948883bf0a640ef4c6f885631ba6b5c71518c31a0c374403d807a317e0ab812898bb1544a4d4b398c4a5394b3f86d294a708e47364a039406294c71782471c8d294e12e82491f59280e7278fb3048a402a4e8d6631f0e08ec7e3499dacc640024c6c98d049a095411d8f2a931b263471482371c79263611e824f1c3525f60338c388ddf176c2ee86e6898b4534a0b44c389ea13e462f41c78a3a16da031ca5300c5058661380071855018e1e6898112fa4dcc4be8063079a037c36f87cd05c2071c0ca84c302c20d3c94444c38b2a022490a4161879a071c0ca80df12fa13140b0851d0b16406c1d54161879a071c0ca80df12fa1b7c17087cd0f96131426180632b2e17041d58b330686401c37783e50a8e058483746ef814205e40b789d10b6d05864c6899d1b123a0c80d81610ddd267621684251b0237cc0b0901a931b260c63b800718f9260e27884f918b9071e1e680df12fa1b7c17082df0f96130c32d806322ca565c2e093df031e4e8c09485d3226e15446af96510b6e05c41d589830432071c8a382750f69260e98181ff1de925f61e683b08ddf37f407990b6898317042ad84c10b6d019e0a18c9e80c7037c1e6806700c517460bc88b085f30be49f2905c80cf0ec44c0937480c70f3416f837d079a037c031806707560ec42e885b12c3917461d883ab02da17442d6961c8ba3170459c42f985f21bba033d2bd0cb6037c261806302da05e41e682e10406083416f85c107560ec44c094cf1ad61f2c14490070b6e182c9bc4063879a0b84106820f00c615442af85ad02ce06541d5898d0761018e1e680630ba2019c1d845d1879a0b84107819516661e5a033c3cd00c60654170820d041e019c599911880cf019c1e6806306fe))) (q (ReplayFast.packedGroup 6 0x2b8c9b8883323864bbc3fd937b201d2b8e0ca85c90eca27044e18af72c5a4bbc5d3937b056a403a42dd67b1635199664c80e119850f2e5ff80e1182d08960c88225239e4ab2112c191097a216c0c686f1044a446c06f85111d6642141e5866705b24ae439543cb812603b46f442258eca48a4a0e86650b2608941e583d321122d6ca1b900f1f3e412c0f08aea90b7064425e962f264a3c8c0708b6b1fa912f625e8ae3032a323c8a4885b23c14a960969328a3c30e149d0485b90b656449a3485ba27e1d942c787a32482535c9b186c710b649ba8a4d14923c24a9299dc23526360b8a952c3b12b3e2eb28f0c39f274145262c793a30f461d9489f906924821d0c95e8eb3229249bc89f91e101a606144b992f71745216e1bf885a991f12f45718195191e4a94ac8933b157e4cbc561533b81c2019c99d812d2b194cee9978aa0a54b3d4c80b812d2612315c41f839f26ce1ffc0de853f188258ec9528c2aa6130384b304c8f897a2b8c647922b15c6405c9b8930923c24b12984cba101c22eaa8f0c0d1057a4782647cf5326e2323c89592c501a2478680780631d653d4e54080e11511216eb2c885b25b61a5c167900f0e16018c13d8eb301d239c275cc1190aee516a571c19115c5323e52f80e114d12b8e75c84bd23c2473c83c8c8f076a4f744eb876915c62f649d6822506563d4c83f4ae3aba24cec0969349101e205443988ff0f424d9c4ca87c50a7e15245e886fb059a4c24571822517654f96a7d8f9ea3c3473c64793dd01c247829eecc95057a2efa75cc1911d714f6650c9141a3aa08ca75cc19706fe28bc56292270916323c8a08eb91345450615e8eb9172d12f60c784bc966745042db44bd897a06344cc44bd831a1e8c59985910ba61ee46bc93712c3a406c31884bca6e32e3c9b84b33831a4f642cb913f24de1d943d18d791af61ee43db8dbf0e864d8c59983ab2aba15b4419863121d14f660c69379a6f250e46198d75177d4de66278d7517b54c9679193251fa92dae9bc8b6aa64b4c945ed44bd8d0612f29e5c0f11bd11f8e23387e2a78b0e7c1c28c54a7830e7c1c28c38a7430ec483c53899432466a8bcd1791c3d4c1e54f80e1157526661d893a091ef1e84b0888f71331220e03b858110e649f49c447e38fc620344419306a77f08d416f4bc98d922f22666cccd252d0f461d380db0d9e0f429d6c2bd056a2c629d4cae3057a2c629d2cf17187545fe068917ea743473c83c51e1997e0af45ed4aef80ee01d457748e791ce15348f05393a7261b2c3648ba2a7275a6461f538d88da50d29c4d3c52529159e28185672b7d4e0e8048de89dff1dcc77f52b981a2034c95c537984422efa9bbd11105151d6e0ac875a897b12f43745371875641e29b5c6b121d250049674ae585722b929b4cf4d04314d7e07488768e1b139431f870ca6b71614a668094948301dc03c8a4093cf1af44f353578c4a4ea29a8c1db277d402e2fc900a9d9b1da47664d2d8bfa34b29a2c6f9268923762af88dca41b078c9064f9980563e62800c48320011ce63b18738a69b09d4a2b4b17805a2c5a539c5ff14e504462c5811093ff011cac5478f8a061e3a36dc5a513fd1b5e89f86d70db6446c04a91f6968700a45a152b7872e4ada8d7c0bd235d200e0f1954a82bb05744014b318aca2cc204fc13f013d4d2e2ff946ea68b0a94a8641a980de06a2887c39f221d3ffe3108ffe8acf159c3b693dca66f039c6d544718d7214242389434a60b17043b9969688e311c497083ed0a120474982532f859e1de21cac39527194ca61c2964ea64b08845c252198f42486298ad33f29054c3e1648778a49b2ff441985972a764932088c12502212c1e03a8077160e3a745fc53038e36421291cd23921b54b9690c83bf0a9a14fc97252fb8992025294dc6bb29060b5494d52f9871e0ac4447519f8b2a467a3bcc3930ef14bc694b833897330e445cc52e98572585a973c6651a694b8e39d887ca5bf0d143ca52bf8ed24e92954c63108c54a9e9648512835706ac76452978ada44849c1529189fa4cb2942d2e3288d49ae9b986b1250d47ee1a380950b2e1d942e186650f1647ec5f7852105da2d5e00a813316ad496614195f7050d49066df92218e921ed27c9c5e72441035606a8f92a46f136c54a52338b261e42910c5ed0dd147261c78bd89b2b0e9c6ca470d88121c3282fc0c920bd32865aa93f72a712c0e5819426978f48848e48ca10d962f1a910d47f1975472636786c917a543662f585f10dd13d6e2d887b69e2f101ca9c4e8181a6102426f8b4c94a713fca108db314a539ae31387989b2b568c9fa4c9387a64182648cf172ac5323e80783cd20f11c3615e870c991b153446c442f8af610ba641d411037d316e27c8d94986320fc45081bf0a8214fc9b34bfd868e1da486b4acf959e48825decdd1044248cc4064b0986f22a7636194d694374bd492081be93df3c544f6c2311e49262e24d828a8d331a647ad8c308d33063434c8c93073e39ac6468a9d0afa491cb25812d101e324493e884713162ff40a4807500ee2c2498d8c5a93171a644aa8c928f8f0e9c36587c68d333d6c6188a2f17fa065c1bf90d902622ef47358c8d13de27b434c8a9d0afa47246488e81227e323c4c58c830dc61b848fb8ac48d333d6c618819706fe39ac64689ef13da4724648913f2aaa) (q (ReplayFast.packedGroup 6 0x39c46f486df033a41fc7388061039a37a421082250b8a11fc8428447211217e42408eb319ee423437986471faa200c7cf81ed1049191e12f956e89030394738447fa61e39c20e6cde90dbe3d8412d8de9084208942e2930f210a111c84490bb01ca3acc67b908d0de623ca0cec0611ce212040e6803f08fe403c800908b08d201842408421039a11fc738900f2002422c8df8455211217f4268803307ae08942e2934d1faa067404d91690b76039c759832f211a1bec149867f0c42387c710882d1176459c459864707d21d7439e91f0a69b00fc46651bfa01e39c407a9084a00310847ed86032002095443480f522d2039c463908501363acc9a68fd488ff0734240847f2116357e30b873f84ea528223fc1cd090201842108e711fb611fc8428455211205548008869118e180c11285c522d2402c04c908d19ee3aca23fc47f046a0924a508fd50bba46fc0748eb288ff400443488c70c0645a49a1809b013242347ea8eb304be4f4a0e6c4811ce2018421082250b8a3d843048d5f2116073480780f5210a11548448a7303ce207c44d80e708a753a4759908d065f1c4ca4441cd9ce201842408d5f21163d840e682412ad63f520e6ce7100c212046af908b146a3d843048421044a17148b4847f210a1c84220845508a61454844956b1faa4dc484686210e7e35e46bd805b065e075c0ee90611f3e46240e6832322410cbe33f8d791af606b440b8821105200141138f9f054607dc8c48cc920f20cbc890473fa11a19fc30481991ce200cc1eb8eb3099e472c2d9882d0302459c459810f07d21cfc476537199ee53ec7598f9f03ba19c440b81aca2d300cc8b483e69abf3d8401984211fb6400412d886b0fea02ec04b80991abe3aca9a6c455206e4224805908c890339c46f484810dbd120e8c48eb2890312042418caba69a4182241c4811bd239c401980610842422c3018483200221a443588bd0fea32ac11a82491faa44247cf937126f242240f1862301ca192c75986f327a642329bcc72304060b729b8c3e127aa1172655c2250b8a039405d8eb301e6026c8428fd519ee018c884825f211a41e47cf82a9165512066f48e7100c210847b08481211603cc8428b21046a09044618fd4964328d411285c5164242247cc8817105203947598cf720a242347ea80630cfe41e4151822696431c8411285c50c162c847ea80e50a2a3acc25f9171195512067b08de90906096c4b090bb03b63e7c05bc0e522e23aca030ce7100c2403c24080b720fe4eac020958501ce500c75940b7890201848078e7126e202da234c23508d14dc601f80e71d66016c0478e6d840a4182205c42507cd02de9b8840b1ce21204030900f1e2a2d6440b881d10521fcc07a90850e2642340738eb326f202dc70f8e6ca6f300cc9a3c0e71d6602ec04d8e6d96ce3f525accf61035a29cc0eb81d9211241847cf860b2a2e18b433983170f16416a205ce71090201849a3908526e2102c80782250b8a14448738435807e016ca4b8209011d102e9b893471ce20184240806f044a3d84145908b0906403c12a8b590af21bc484286030b8a14440738f9709563acc45284bf292e21cc846863b0cf639b421a904f1182102c15a9548a6e34d1c84282250b8a14629b3c1f129f1201e3138806a68f39c40308c6381ea403a403c209100d27f60788e708dbf03c4807469f8cfa3f52240c061201e4f2c73840618d3e1b7ca42907f0d3e39c44fe86df0e424214240871f211228d438a8225006610942fe80e909c60f9c7598c5910d6414403087f51faa3d8412080ba8dbf27f4378869f1ce208942e2908b0dbe421438d8511211a19ec0308f6118c641fc020854701264a3e105906080c3080401f8093011e018402d84cf0b66055c0c04c639ce24a3c0eb93248dbf12042688225268e1c9407484f509c63acc62c80630dbe2ebc83c83a718c54d1e107932581264c260af906093fb1a7c73882250b8a1464842848109851a7e7388de926121a7c845872123c11a7e3788de901e64214391871b211a42246f4869f20fe45dc7b090bb04b6456a34fc67b0bf2120c34f89fc946b026c04c8a351fa94c3e0798de8a61337a473882250b8a14648f0c0f321094526842908b0e5a11f48a44a478c2a291a8a4d55f20fd1206240847f2116521483f504b8d8a1a247924fdb8902120c8428f7b889241fa655d08d1f0e3e7a650cde91ec242ec0ed860b15aa3e7a647d08d206e3aca5e4d00f211621c412a8b6b845602947384b5b82f23c22583c0a11d652c067cf867b16712bde210851095c70a5c7cf4a35a0a23aca519cbbf01c22f6a3fdc235018d1b2e7bd8c6709d2321225ec4bd0d962f2225eccab0d9a2f72112c4bd044a1fec0c792ab26e20c3c5ad8a3315c64e8c74e8505012637a451a807700ea2c1c57f8af7160128d60498de9146a290403c8a39194228da51aca99261e28d2571c7fb26e22d6c5718a3295ef56742a48fda95c70ec483c93c107260e3c0708be2951b2a3454b4a33a556063c57b8e9d01262b8c6f48a7f00f228ca57bd2ab031e3d4c0969309186e30ac57b84eb0a0a42125add3710ff64aac0c7962101be3acc5ad8e9d012637a40688a3096b703440698c8b01c22eea58dc0d12a252bde61b8aeb985614ec6204ae381262bbc6f44999953e5a1c54947fba6f226640ca8d7b0b92) (ReplayFast.packedGroup 6 0x3d840dc81d7033a42240ee90611f3e0174219805f02b60594ae183171de906762e28f61033a42140eb803b2baa3f5412186050cfa24d483f803908fa0c9421090ef07cd0c9649a907f08fa00ecaea8fd50cfa130cab986f10e323acc3518d0b211906760eb803b1af235ec0ce908903ba41847cf805d0866017c0b2808f2b8611040fdc3250ad906e6845803b2baa3f5412186050b8a10d484281fb21121bfc0dc8421251e2c3439294fb1f3e36f445c889f21e506e68449085211600ecaea8fd50cfa2da426182d50e4a55cca7d81b91d6507ee1078b0d0de207ea21ac03b2baa3f5412186050cfa067484484350842112483f9371035a423440f889b087510d60ce9089007657547ea85190e36423431084352ae6023c759805f1ebe3e7a21ac03b2baa3f540fb82d51f3e031c7af8b06833b1c8c92d409180c2014c112900f01220674804908903c23e7c830805f1c3500de1f380371e110676845900f0b8a06748428703007623847ea88710cfa10d4210869f21121cb42fc8451161a07c47cf469fa10a403c8458935041241fc586847d0e52210456f44358b8a067484284c30e5a452410484f515fd0676807803b2116411c83f860311c23f54438819d0842115434f90891d661c0449f93cf105a3e7c45d864b0c3e39420cec03b11c23f54807908b0a32144425584351d66067449f90890e4e20b436e87df1ca22b8a0cec6f1041254842eb871704d2017c846943116010246807805300c235e46bd8f61033a075c0f381d920c242247cf805f2a2e4ccc18b8323115600ec048815b1de9175e01d9518833b422c8078f6100a60184112819d0bae403c84286dfa8ca1a9e0778eb28baf108412786050892115483f9089035a1c0440f87e51136192c2eb86a0833b422c8078f61049e0674842870303f61cb4261c4ef098507ee302893520fe06b423e81cd8d4e207a0ced08b201e3d84127803b0b8a146428884ab033a073475981fb2b9a4f0c7ea8547052a0a4483f8b2f16520f8c59541fb8b8a1464288908b0076403c7b084ab033a1c9c36c953e833b1bc412789350e2e41fc84681ad0cf6205c44c93571f3e017c9bf405380c2014c022819d04e607ec225c1d722bd07ee6f4908b13ea422413980452baa031c7ea80a10cfa3acc0fd844b1f3e0a749f388e320fd112e1398045018e004c0f681b70bb607420fdc35903da06e679d8f9e833b018402980451bd20894807819d03ae07ac0dc9088833b067411a8fab10e106768078de90b8a0674089900f1bd2112c21081fb0d3f422c84485f9201e1c0402280a1018e09a47ea867d08a23e7c692908d0e4e53a431082930a2a22dc255954888a30a34311864b11364cc2225d00f089637a20e6d4990a3106768078de92116044c8078de903f617146f489ff20fe180c6c0908d033a19ec37b87db03bd06767cf862d03e64622029cde9211601841128f610c0a014c80781e5049e12cc40f889b033a10840758eb3039a422438094e91b7a42347cf8d250225073608980eb1d6617146c0908d0dee093c0f2915a833b37a4112806100a617140ce81cd201e112e28c8511292e07ee0758eb2839b3d84845819d201e093c0f284b3102e208411285c50a321c5c84681df1f3e03ac7598f4503f641820ced00f022703dc8424053a1163d8402982431faa01f6052806b846a08aa029cf610c0a37a42e28d791af601ac842807d0966014c40b881f13fe011c41487e511364224aea8fd50226108421c843b211a1c6c67b85151d6612e43388f3d1f3e41e4319816f11ca16dc3e586e6822742142e285190de243ca03ecf611bd235e46bd81d72176076c3918f9f20c2145428c862d08a2237420981cd0ad9014e83f83d7210a18146f4802b0b8a06b440b881d103e1fac44d819d0a3210845b0807d001603041ac8113211210ec8468cf722aa3acc0298fd488771bcca734113841a418203ed07f210a17146f48605035a207c44d819d0a3210845b0881d0fd6205c1eb802b210a57547ea9209115a1ff42e2851908420abc05a80fb00a7014c3ec807d02262d6a0cec6f10e461c6c844908d0856539a035cf611bd235e46bd84d100d641fc023819d03ae42ec0ed955f089610ec7cf90612aee18b446e91a5039b0c9477e419d808e18146f484b3103e1f9427784f92baa1a7c351406b9ec218146f48d791af6109c23e8b1712c221a40eb90bb03b6231c7cf9061268618b484688dd0e32548c0e8831700d6498c82d40619ce201840ce907f039a185436f8449210a1d7439f8c6290830a441468eb31f3e07c498c475d833a41fc36f8935211201842249085039a18542108e711ec21d7411a8f15048256947ea908d20a21be475988cb1f3e0aac9a5475d833a41fc36f8935211239c40308449210a0734020822518c617fc7388031146a1d743f8881b219607748308f9f00be476a3aec4ef01751b7e7388de90dbe067483f875d039a09d488f475d9ce237a40e686df1ec239c46f4875d01e62c84842475d9ec237a41208fd520a21cf60728eb2839b067483f8061084239c484581cd089a112402089351fb6421439e8c6304022092017c09b0cfa3c24351802f22d91cf6844908b210a1bfc7388f6104b611fc7cf873d05161cb45b6473d9af235ec0748eb303ee462466495db026e448223fc1dd1b7a21049d941cda116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4224380847b0cf6188480588c1104220a444c832f1f3e078414c8297000a4d5c0e18eb31faa12ac0288fbc865f00fc02f81f1011d0b46015900f20023dea02cd08b211211ec24d805905a20c9611a91c110e10b462fc900f0e0211ec9b38f9f03c2188c1468fd5054b09a48e04059a0fe422c844900f1aee42341528f9f00b2066e11a8bc880b30a640f0819b0c4219ec1eb85f90e023ffc80584290846230446287e5104222642ec88bb107a38a40e186d10ebe1e7c32482d1071a01645a593ba854b00fc845805f03e2023c045842129be00de2fc900b118a41848b3815b006d0a460308225a01200aa021c455008501868078061210a0894089428d8cfa0a34a129330844b403c03090850dbe00aa0e6d4651d65044e07a8e7081231a9c8424061a116403c7b0824f000611ec0308e71051600c40488f9f0226422438081e714e6413c40e867b0cfa1fcc8468fd50176025c8aa40918062403c12786050056000c23d81d9129a205c40f88290fca410c04841139a9e00aa048c0e726aa323c7ea4061a116403c7b0824f0c0a00ac001847b093641fc01c806121121c040f381cd129901867b080392116403c127860500c23e7c0ec894d103e1f949aa908d022602447ea4113814a1bb2030c05f03fa175a015c02b1bd2403c030811283bf44343744061800612744fe402b9bd2403c4fe908b0056403c030823510e24704846911f20fe180c6f4800308f6534484481eb02cb4b4c45f8f1b087501866f4900f0226422c0158de9201e000c23d849b20fe180c03090890e0207ac96985d5117d0186807908b00c242340d086110e2e189c248849b1af235ec0758eb3097e025493a85b724e2118a048c67d0c06207c3f286a480c3126c83f860308f64d5446088c5104220a48b381df117e3e7c844862d03e635fc1348fd5127e120a015cde9201e000c01589fd201e3d840f2847b093a127c842907f084e05944b0402b9bd2403c4fe800308f6403c8458f610c0a093c6f4802b03ca253440f87e526aa423403090850e061a8c33e8fd5018a4702030c00308f6403c8458f610c0a093c6f4802b03ca253440f87e526aa423440e8869102e20a424d907f07ce22fc210908900c202441128eb3127e47047ea42259ec2403c12793d3097e34947ea85171f3e171414683ba8123031400140618de21c5c351867b2119014e1fc8e3c80871c5c4034003844a018402980910006010c7b0820113e5010e6bd8d79000609ec048803b018e0a4484480a7014205acaea8fd500864214152871509863e549db9568854b17fc8428eb3211a1be4256867f054a43c446788bb064a075c9849358864b188459c864b1f3e10840fb8ece85231c7c30591ae8087010c001c091000609fca90908913e607c47cf81d70c2e403c01d85c51af235ec47080c71faa02848d7828d1d661bc414b8827113a0a440779084852354848448617208e06e483f908d0bfa43c49e784ab15ed000e0488291210a403c01d8003018e0284353400381220a448428f61201e08d413780bd1faa0c94844870503ce000c341844108420cbc83f83db080a18542358f9f0346017c31995b10e8e17da235c1e7051a114e2ff86231b7a22dc45c88211032070c00090ca888300eca2784c2800742242ff900f03ce4214846872b09861084a7488b7117220a440c8e1f0006432a192c26f1faa08d401d8d791af624d483f8325211a1c44261844308ae114c0eb91dd20c21e1c22044538986108449a832f20fd0c9601d8d791af60c94210844308ae0cbc0eb81d920c23e7c999844180ba15b2197c4ef12c10c9601d829303ae0764047805f1f3d0a4ea288817104220a400291cb1f3e3acc0fe957285233d84807803b0d2e02d42e284d1064a42240f384412b9a031c7ea8f25012e02841498eb3211a0a4438993630a3236cc210832e88831714192908903ce134434b80b5046a09bc7ea8293211a1c4ca4485191d6610842248291013a0cbe83f945116c2258440b85b9241220a4451822710aa1a042444293864a42242ff81e70526108422494e920fe22e440c945085270a4c19290890df6079c2889485095641fc87895fd28a10c9638e925a812335e46bd809104f60c9402289f313ea185c0eb81ed21125694846832f210a1be48468f9f008a23840638fd52862028433f8eb3095a2ce2197c27b0e4246bc06343259ec20c9484485ff21760cbc8428de9012209ec6bc8d7b259a4b2c220845d008e18544a893e3082a4cfa220c42d0b8a130c52389830e2a41fc84686210c9622e443284ef117d0c96048827b1af235ec19291d8865f3d84048804384f6171439085151f2a010c34195a50c261edc3d186e6808709ec1978613211e1edc2d895a90142031c0218435860e3c22197c27b1af235ec362832582de460a048d29f012106e63899362812337a480780910225067618e9078812337a48078f610b8a0244844819d084206e44f68f98837317fc0f2881f113603ac229419d9ec217fc6f4900f03ca1464389908d148e41fc96994e9117220640d6816581d608d479283f91d6502467b0900f0c161c740488235209502464ff907f0c12171438e8519084213440f28697016a43945b08961102e16e49048829114603ac42a8eb309120cbc235908d1c3e08c47ea405380c208940298091287e00ec8458d791af6) (ReplayFast.packedGroup 6 0x127c842907f012e37a40b2c20f05b9025e304803903b6015421391eb29c50186305871f1af235ec8b881f90c5a3acc4658fd5048239c424e908501da37a42b49517086604dc33740539ec200a4001847b00c242242ff80971faa05947cf81dd00a639c402c892f2099014e23d849d093e014c8424165805205946f4908d0cfe0004001847b03ee41840e18e71146a01643f788292396089c75982a3033a33220e1c05f0076476a0b2c00308f63e6440e87f310d2016445f8164812f3d84030802b012e00a20b2d07f093e39c204bcf61211217fc000800308f608c40a58e710026002c04b803101761fc440d90cb2176044e8ed906080c33d8401580290002000c38f804300c2075c16e40619faa42341ac820f03f237a47cf94311f0e53fc7388823093e20640d6907e80870004014871f1ec200ac021820f00c2418205bc0e9210901861e982e2808700a400090511d6637a42408001005241447598003093a03b4842402b80524234000800308f608d413d82650d7a39c47ea8a350cfe01643f887ef103620a411391cb28620a8c759907922e242242ff904d03ae46b483040298002422c01482350056010c7ea824311d5010e11a8f91046a422c7b0825b16d500ae0148235211a422c000800308f637a402180611faa0924738804513ea42242fc86f3016e112c01540b793ea42248ae849b03da42147cf8091885a200a030cde92a4a39c439e86470001010e7b0908b0052090c7ea825b00fa39c2015cde902ca41fa014d08d211619ec000800308f600ac84486210de6402c46088c5105222648b38043005237a40308f9f01223f54a1891cb053e1b4c759809b0956016c9408e70812308048ef825f0c361874847907f232e59dc7844061807e08046bc8d7b2212017c7ea91cb1d664624aed808f2a1204dc2ca91208053010c846800308f6402c46387f3118a459c4608821000222fc83f80291f3e078c45794e52862191c75940298002000c23d81ed221245747ea82731ce2026c01480ba80874234001847b2016231c3f988c510362304414882100023d847cc8de900863f548e58eb300b239c40288f9f03ba001202cc031235101460fb805b25023024ab94043800611ec80588c510363d847cc8de9118e1fcc45d88c110421bcc0d280431f3e07746de93b3129a53940d684211ce200d4759907f014a3c2402d83db242e033a021cf611f3237a4000800308f607dc8f19509006e39c401880bb01324184759831727723bd201bc263276100ae845802b270600044fa8e71211a000c23d802900a2080c12f91728057422c8468001000611ec7b0802b1bd200dc7388031008601467ea809b01761fbc41491cb1a563acc8b8943080873d840018001211a422c0158de9006e39c41078b671d6603a4842872308aa403404990610f16056c21a908e806f083c7b086050cf611ec6bc8d7b006e3f540218eb3239620c483087e504224d0c35190850de211542eb900d01261e1c89440438c0a016cab985d70842113c842907f268600e443383e6806f098ca92402b9ec21814846802b1ce2010c01b8f9e808700040ed90e5102e2084a7f94e505523acc0319078806f02dc000402b8c0a4234000800300563f5401b8f9f286201540ed86252372070a01bc47b22e23acc8a991ca805702940008263045500068078043210a0184844805900a200dc01580030226403c382847b093e27cc83f81d703e217f42128f9f054a188c7ea864b108222dc45c882110ca070c00083e680c3089402cc03713de3d8480780612112079c0219085006e000c23d805880c33d8401b89ef201e000c015803700a2010c84280911faa044c80780611f3e076424f907f035a205c33881cc8123010c8428037201e08c408940618c4e26b2028c0370056014411a928d13dd01460219085201e423437e80370056000c0288225211201847ea867f0226127c4f9907f03ae07c421285fd08a23e7a030c051006e4d3401540518086421401b900f000611ec7b080512112079c02cc0f51ce2127c029c97920fd01467b08043210a403c3538043210a403c84680370056000c23d80511f3e076407a8e71093e08c483f8fd512c21084149405180a200aa021c03700061274738900f21ce00dc021823500061274029900e808700dc02c802b00061274738849920fe00cc807847b00c24234021908901223f5404d80bb0fe21f7c9b38f9f052e066e95e8eb2812300ac030908d006e000c24e8e7105a2403a030c03700b2185c015803f00061274738849920fe00cc807847b00c23f541358e6d036d018604d91790175016601b8003093a3c547b08e71093241fc019802b201e11ec030908900b229ca030c0370006127478a8e71093241fc019802b201e11ec22a8b5900b320743f9934680a307f47a24037a01e0144842811300a242148458291211217e4807870100c200ac001847b006e4d9c7cf81e10c460c94077828d1d663f5413493d2806f066c845908d0cf601441489085201e4224380802b00c2000c23d80912016230444c80371f3e07849ab84df1ffd00de02d908d007e11ec0f8808f2bb6108401b882520fd01468458291211217e4807870100c200ac001847b00b239c412a8051211a4d9c7cf81e10c460a347ea82d1a06e439a028d08b000600ac030829100b239c4168900f04aa)) (q (ReplayFast.packedGroup 6 0x142c15d86b9089618f42548afd223e137c206460382fa142c440837d0d720aec225838526a630aa2ebc89518851756a668555224a13f49ef846d1102565c0be83e48b3f12cc6204569ac26314a259d3ff229a12ca2b3c74117d914963d0836a8897129425491590895139e6828d5b05f6346a228c2c508a1134e4ce8974897f0b7c66d44b389ca47e2256c2df1dd512ae9d28c4a8913038434c4483825a567403a883f0a7e4d92211c42318ad120661b9353187111f62b9859e88d7540c1cb8bf288c71c3452d4457873e2b0a22ad655155d11461618b6c8897447c712432186423d3a219c387086511061f98566886b0b0c3bc4433a576559207ac0ef01ea365a214c0f31c05108e0708c38881758fc42b8b98880332042758c9e87f330ac2758c3685530aa470480f31d7d0aa607680e51cf907e606f9651015a131a0cec19d0551070ea85863500be34bca84834103f2070a191c0bd222e05e495a41fb864607ea1f5c49d0a3100b60168d2c87cf13642778c3c871b2e842738ba6865f3c8463b8c9509a6329a192c1690b6d0b463b292328213042417642a9a102378c215907a854f3cfc36542a5807e4642151c3dd07be4bea150c013281d0a7e00682ec852f09fc05093ec8527384473385271cdd0a462af8166805f00bc31c428d8f5a0162131c613233908b6360926a844f13c464c422584b639c20fcd2ef134e07520f0c24303c107de7e794db1cd107c6210851883c319c440b84b283bf00fcae441cd881e1ee20e1c7990b26024a0d6c4f7130506760d6907d085a37820cdc19d033506b621284271bc906760ce8e9905363a6a0cec2a705423df20cdcead1f3a0a747e541138226420a0cccfcb1eae090c83b41659caa1f4a08ace9104863a6a089cfcf04863d62080c7a526fa1a2a05dc0b1228102de61a960d187d026604c82b5254102665728af8812f08d41164061a08a3d6417d8f0480bb164c02e804d0b264b3c01f805dab924b5202cd6530005015e31386110ce5014ea67868f14325622018c7bd2bee00c2028c045009a129a021c76906a100f62ae85ad0f9d00e616189c6806704c495b40318f7a59cc21f402f8aaa1e42002c829000900ae210851280531084200400382de16da000c001005632ac014800100561c54001847b1af235ec7b0803103ae41840198de929f63e7c0ee90890c1615a48d191dd0842115c227878720fe15b401780390c120f9c7ea886b0fea00f4738824100b100f601d805c80673d84341871500de076c85d8ca11f3e189c8b881de80633d8401580290002000c23d80331bd200bc7ea803d1ce200c412080590fe2206c86581ad0bfe41fc844820f089e468a01ed4fb1f3e3d8413d94651d6600f4844862300a247a48a7403d8e2a0592019c029000200ac0199085007a03cc738403d8e2a09ec64982de80673d84015800308f6126424e907f1ce218240178fd50482016449790e4805f00acab58000805700a4000800308f6422c01e90890bf200ac738804300c2075c0298de90066421425486ff0c3a45748ef9581046a00bc7ea4033805200040298de929f63e7c021806103ae000c845803d211200ac738847b0e364af402b8eb31faa026414e82491a5620bc3f9916100663dec99240618086000c0008029211600f4844802b1ce217e423d80531bd253ec100803f1f3e188c030908509521bfc30e915d23be08d47ea867d1ebe1a8c75988c500b622ec04784210c950186a7d8f9f04021c6c95e8eb300ae3f5433e82491ebd015e12f82dc80a7000c0008029211600f4844802b1ce2478401e908900060004014908b005639c439e92bd0051010e01e9089005200047b08043217607749f2404380060004014908b007a42240158e710062096c23d93b3103a1fcc05d80991d664af484280f31bd2016c74581128057010c7b0827300563e446f4402b80863d84139847b00a63e7c0158057210900ae0158fd508f6126c83f8c6f053a066a02bd20d1172219445f911f20fd014e0f693191d6603b498182dc808700ac7ea867d08f6090c0218de929f63e7c0ee94fb1f3e188c0158fd5048619f42fc8f5f1d66016c94084bf210a1bfc35188c51036253401a8f0927724182021c5f908f63e6440e881f10d21f9445f86a320fe1bfc24d9084807b0004014871920c208341e982e080571a3c01b40298002000c23d908d005200ac6af8de9007a42240218f9f03c6014c73880e51d664144a188c6f20fe12648f040538c4237a423d849d093e421483f92d30df217f46fb88be80870004014802b1abe37a413a81ed13e639c40798061210900f60008029165a00ae014908d0002000c7b08053008642240158f9f007a3acc8288fd5048239c424e849f00a2421483f88690df2109445e8dbc807b3d84021908900563e7c0ee819900524234000800308f6015ca72882310ca01447388a350062245c0749085093241fc1eb83eb0fba14940808115007a3c22028c5ff08f6127424f908520fe00e4205402ba11a010c84486211ec217fc02980290002000c23d802b1faa0904738849d093e421483f86f9007210941f3886310d2226445e93450c963acc02890ba80573d8401580290002414475982311ce2245c0fb80b700c31c8416e404380a63d840158029211a0004001847b0e3e01847cf80431faa50c41208e71093a) (q (ReplayFast.packedGroup 6 0x49bc89f924109a205c40be837f037226243da87430a1602e449684bf097216dc16f8cd8897f0aec25f8aaa8a1744fc363926f06fe244c26a8a9b14be034c4f2447d86fa0aec16180f3031e171423e850b0172146c27880e1134a29a228dca9509d615ca285c6990ace2a8a23ec37d05760b0c079818f0b8a0db42c6963b0ba611f42688385125a12ce0708aac895b11541be82bb028603cc0c7836d2c424aac161847d095a13ac05c8385125a269453044b18e822d42256c385095911f62588a9a85834e8c0be913f05764c7c38d81a1058111ae2bb925488c748c434c445586fa0aec161856e8897082c3cc44318bb651b20b2cff302c90b063898ff31319050e0c881430862063c1be817102f605f415d9311089611545458c4b0172046416083af08d6384a160c2bb0172050c9888c4b151603cc2598c5505823a74049846288ab050c0bd931106fa0aec0be818f06da02e4161850b08aa0e141d78e130232305453e445586da050c0c7817b26220df415d82c30a1602e40be8171274603cc22a847c8a174a9455b447d82861da415d80b9031e13442c780f30b7e11f4560869d09560b8c98d834515324b8c3ca447d82861da415d82c30172163c079847d05c64c6c1a288df0c7a1e6403b83e32a36368223ec0b90232383a22ac769274613442c792ab0a0a3a7446f84551482024c6d08be907c62254652444b86fa0aec0a1817d02f605c40c7843101e602e4225847d0de21a742599503075e384c73987b328fa39d417782ff1cad12ce15d86f10b1e03cc2df876905be12ae16386f10172336c66c9183271d11f605c9311274612aca8183af1c2612cc955850508fa2a146128beb0b020e9223ec11914fe2a0c23e8a6c8967311c08c8a86895702e498893a30b1e1da416088df095630a46238a8707c6046470a44ab89a2141474e809309562a14612853b187512ae28d85bd08c612ac541446382322bbc6cc42c1a7461344955931b0582118a225c37d057610c405c817b02fa063c2598385089512ce15d82c30172050c2c780f306da1da425986f10d3a394c74282e30f664b7a259c2bb058602e498893a3096615142cc93c50a15166674e8b028a8b163c3b488df058602e42688545254a15ce4d28a668a8b1da4268858f0a0a3a7404992110a8a15cc1f18e4b1b421c8c03c87912bae28e22a2c545151d12ce15d82c301724c449d184d12556140498d93c505c6335c70784b30a17045c55944b38b7a046455584ab8f421f8a254c0d3191a2b42240c3af212911567d683852c45114699b8da288970ebc73b443583ba370a218c0f306da10c40c7837d15022a9421a82ba8863050c9d180f306da05ec1be93110d32112c2188451184204b403b859e88a30e4c08c87a125c910c622582bb25561404218444b8b3230e2218c431186a30bc9e081bc886315dc1c9845107824e1442c414386f6063c079814308aa2a2462b87a108960fe46158077090216040bd9567248e0e7c1f0880f102a21cc47f87c3086112060a184551512112c615807701e60fe461b8c490aee0f8c08c8bf51122224c33b87e90862152c9e6444ba55658ec629844b188111560a180f30b8a11547a94463a55658ec61a93c5127a30fa22ac143013e03cc240443391061fe4219414386da050c3128ac306fa10d452a443380ee58020a1c0f306da0df415d85c5086603840a140f3831e03ca225cf1718ad03ce1bd888101e6115453f844b274626ec26884fd1506034c20484630eca1e8c5a644639506034c5438a8b0d92303c4458815073e061a225c0f308aa112c2ea8a83110229fc2318a88889711540798a870a1617545418881089629fa22ac0f311020db425482cf06fa175415d95f909561154937913f06fe1b1c2eb84b314c1175e937837f0eca0b3c1b689dd268112ae25480f30baa0df415d84ab0f4618e42eb8aad27322a9a2ebc2cf2ca912ce06889e4895b590454744a9895603cc44085d50f4612a44dd8765152a3a0455544a986fa0aec16185d5095603cc2549655155512a61be82bb0f4618e42ea88810a161ae496b817d09521cec8ba840d095a137c98b8aac895b4c5c54b44ab81e60db41be85d505761156161877908a9112e26f80d319d103ce30480f31102112c9d184fd02f60df4988807b058e12b403b84ab24de0dfc096889511a230ea255c077025a12ac2598c430b3f20fc52644ad80f60b1c37884ad1849112e2df844b08da53342a8817d02e24e7c948444b81e618241be807b058e1bc4440844b00ee175c3a2859f00ee18fc6fe902d0126082c83845d780ee0b1c2eb93530b3d112e4408c2b0b064d4c2258c2d0f4618e231ed311242231d2256c119095918e62df93df0b0a05c40bd81c7091a14d2304c0f3059e15be1b692a481e7220407995911852175430443e5a24a565c1f24569ac0e2ed2225cc23184a046497f910127fd03ce43a856f02f605f428593df08965884440862501e601dc2b48c3b02323c349af8e1881e7308c61280d302323c3470c80f310ed18961b6922a8ad3034c26f8df91d820a8498e444b88964e8c27e89bb110215a463f8895195d15a622593a309fa26ec44093c50ad230a4304c895187d15a61b692508897112cac8856888670b0c219444b8762112a301c38508d5112e0be88810c0656442258c2c8c0705f4301844b86fa) (ReplayFast.packedGroup 6 0x2c240c8930710c22b12245c18d000e122c53d89d91806436c450914b294a2e6a245c18d000e0de402e848b16122b149138dd1101e452c93e88a121b62a8c2be85428917001c1db80730c8215f43be848a8dbf50cc5ee46d389f64e32368d59d14c9130ea198cc0835b130c0d640fd81fa021a34dc0730da106b60d68c7709d6325209dc0c10275195690d88a12296501ca528be28c83063439f8a690e3a2a8a262c4c525e9153688092948a8704bc83095ef0289135e93b845188a203ac0788e0a89171b4c64f4483a71208ca17cc2f924ba22c222bc6551bb90dde95695ef1e010d861ee83db08b1020e041944a821b0474086434b90024a520d9c59303650d063b3859319dd0cf66a68d4b252d0b367fc83611f6d01761bb818d059a0b5c35d9235162a1ef43d389e7067a0d041a581910f161e343c292590e5a1c9c63481a50cfa47dca9f805d0a210cf6166848303220cf4b17818d08ae4dbc24584d71986503460b44d7831a0b3435d923506ee1ef4241833d03220c2c3a78457091658bc9b7879d05ae50f4a5b9481248e267c4d08815267e23fca0f448ba91e2aea22bc377059a1aec3de8483067a48d44f3962f031a115c2be80070d36491c1d2914b180622848684457859a120c19e962f031a001c53d8ac308ae1f62241c377059a48d435d87bd0f4e0b5c3ed44118a9a1d121f8c5bb0b721a62166c2cd06960fc40c88341091606341bb84110e963b5c988882524ba416a232c6b121d249ec4c2441189064dbc2088465248e203c423923112aa3032232c7a126de2ae454f8ab10fc604c43b082e70622211442488472c2255c48fa88f91552119490f905f0f91104655e8b1d082232da241c48318620e7c3ec89a28907120c09684d715da1c3460244d78afa3744407914b24fa228497e8be11621120e2a18ac1156e135c3f142cd89160634166830b067a120c0c886410dbe0f2c9b78cc31f02572a36fc69b18622afc3be89a28d372b0c64f9203183d190600394810795120e1bb80c50d86523421f87bd0a62103a166c19107e2122c0c682cd10b6063424582cd0c82330c2418aba8c83063424583f10f3e0b361f883b7059a001c5918c31163d0b36166854d18622afc39c8c9a8a9b2b0c39c8c9e859b0b3436f848526a63272166c57b186213e416686410f8606fc87e854d0eb21d5445088a70fbe452c96d892b124e2a949fe88a90d3644621f8c19106ee031436183d3291a0fdc3ca85b107e11e7e983879f0cc91f8e53b8c3114f91f7e2be80751012435214fc29f12d900ce3d080328fbb0e5c1cd8b9680671d8401947dba4b208cc79889468fb31d8417394788fa73f6482947c38af6190499a81be8f3f491c09695c48cef012c33b42b5856a0b345ec4419882a106428947958f7a572414547878b1a55da3bdd0191bde03c473b475f9c0237cc2938dae8ebb12644c54745800e2c8a39fc00715851cf6062896f1c4601241404739825a1c362dd870c8e3b58fc87a470d89de4e9a36fc48515411b4e3eb8be287432f141d08c048da3214c64f46cb966e28bc59246bd802a3b4a352c2cd0d491a9e1a786588baf165c36b876522364c2c2eb87908d4b0af456d46a389c630fa34fd29f2bee1ef234ec6f3204906ce3b381b28d173c947d58f148d03164c56a467d8dba1b647e344f389e6138491b44f3955613cc5474677a2ee4dda07fccb501fd19c626c892c81231be4048445383ba114a337c041295111c64f184708ae715cc911432f9a6e3aa20f0c1db03c10a9e153832e864b148c192443b8bf210ea1fdc74f07f519261a392be8c8f02dc3bd463d816e520a31cc49f148d18963d287388c1302dc83445d78c9a47ea2eacf372621167e72a91b08b3302dc98a4471822211c22bac0b7253515ce4f18a528adf148c5ab45678ece4c3229cc58f248105965a783ab02c90fee1fd853889570e4c255447d872611f22a2c46521f514ee2dc92f88a374664292450b800e315a25fc4e3185d12c689b923f297112b67178e4f2429096e720825b1e5912ae1e0847d90ae338c8a592250b3a480222ac59d110910de2b8950688670e041df42c18b3a213444241b98586223a0a1c4f509de308207dc23b1fd503ce731900304aa41ca05bc37b031e050c2df87a306fa0aec22a81b906fa0aec0a187a3031e03cc2df82c101f6163c3b2913f248205c40be936313121ed43a182df086602dc2558a86816f0aec07d82df0f4644fc2c7876524824d8c3da874313121b1c9d184d10b7e10cc09684ab138a135405b4433a27e1b1c937837f186a26d416384d5163627945d040fb831e10cc5408a89150e2a143a0869d031e02e4278887d14fe58ec07d8a82886710dc05c847d013e312461583f918a604641f182c7086511f62c6963b0ba6134423e8c4101f6314a23ec58d0ba61344b1d812d202203ec8be8c3a81f70b1c05c80d308ce03ec65e87f6886f30dc34c858302325204a30918d17cd0b060dc837d0576050c079818f2c424aac04a82c1086e2a045448a7f15062a1405c857509d60f8c258443788fa2bac096843722fa225461d447d9842225461741b986fa0aec0a187a3031e16fc0dc8455a7be161446b8e1702e205f43d9874b038e45644c684552c3a1c6c16f445586aa3d420dcc45506fa0aec0a187a3031e03cc2df82c3095a11f42c787652746)))) (q (q (ReplayFast.packedGroup 6 0x33f2092cd910ac20d946c581e715c102c636182810162044636181370b161474958950f0cee2d242d387b68163013c3d680b10b52048c0c040b18b16147409b930501621dcc2f585e9169215b42db967d083a02bc963404f826e162c28e81250222013c95794950a8607940d48161260a0d4ca3b85d300020a9c0f5435382c204dc28e858b0a7e1dcc2b6863103520b4c09283fb067e0d0c0f29311009e494c17086bb0e4907ae7b783011e1905860d4851d0b1604dc005800f002204449579495024a0fec95887470a8607941dc853f001217dc99f90e90b6e0a24347816129b2132a0b0c00f024a4ac43a3801103ca162c2a190e9091604dc1698343067e0b8428e858b0012013c20f901b001a049495881e5001e0fec3a380110bee52542a192af21d20a248b1868f0cf206a40b0813705a60cfc1a1853f022208d4988925322761bc42cc835303d6531a1a9c3531bea42cc7b5915b21690d4e6fc83531da23d6417b8f4086a717fc7cc881f0fca1a8482a82f5210506a60f28543024a4ac43a383fb0022003c15a851d0b1604dc95794950a860794027811100160e320b0c51d0b1604dc007801105a64abca4a812507f60cfc1a192b10e8e14fc2a181e506a64c44027925322760444005816103520ad41c6d3050a261aec2f28233051106a60d48df882c3150c09b82d3067e0494988804f022200440078401071a518c0b0438d8222013c0c781ac82c30fe40c78161071a001c322857f20923142200c51d0b1604dc0078011292a04941fd85432622013c16983430a7e494c19f913b080207ac3b89463252e0b8445a4401824a4ac40069162877314642fb90e90d260a220f5c53f026e0b4c1a1833f024a4c442c5804f022214740c7835307620cec3a983b9000e07ac20043b98cca07ae1c9836f243107962a1812507f64c44027851d026e162c16983430a7e494c9588747067e525489d81111096450c31b807b06b20d0c19f90bb05b622d418e81e503d60ee46d682f71b990ee61dc81e71b6d07ae78c83b91bd907960f5864103ca3b9c17b8ff48c833cd41dc8f6283d707ac0f48ec905ee3cba31bc5430b164abc09b82d306860cfca4a800b05b644ca2acc007186d150e1be812525621ecc3d780b707f64c44027851d026e162c16983430a7e494c3a3833f02220044007800b02e2071c28c85f70d1a11cc2888725054e0b8c80a90268a7f0494958858b292a00348b18d088a331794982847888a3359469443d5848e3a3a1d1c2391c1a149c71c437984a2091476d85271f610dde12b82451e590be61228fae85a7162c16942d784923eda169c125272907e655480d714c900c613a80308387489c94e82ee837f1d9c7354139818a1b0ca46911312de103c3de87a51b66475a02ed5ad0c8d008601082d7079a065c48382d3031a06fc0c8837900ba0be43b4899b07461d0c3a48139056a070c3198637068214fc28c81ad1bf207e41bb43a38f26474494c937d0d010be601083cd032e06340df819106f2017417c874b244e1cec83295f10fba0e7c0879467108623b406c8bd701a23aaa17cc7bd04ea0be21bbca3101a23b02010c1bf06f201741ea80210ed2275c0c6819106ee156480384510e861e242a186bb246a279c39683a3004635bc17995f08a8706fc1bb859306f201740c884110a7f0314361948d07ee145c8ca4451837e0ddc2c9837900ba06443de86bb0d8610421bbc1bf06f201741ea802125320ddc35d95d91f0648d492c87a7034a08cc00f8fc686ef06fc1bc805d07aa008494c87431d9a28bc4eb818d120e14fc1bf837900ba11441bb453f82f2519c421924301b20ad426b834108ae024a228c021145e241c0df92990e863b340c8837900ba069c0839143056a25bc1a08410804306340df819106f201741da944d161258bc56294d70e861d2c913802108a2164c20844518eca1e8c9808c69061243a2010c00f004206840949260882314640d6906e879716b42d39459267d0e8e3a487a7267e482c1a087270dba14420dfc191037d0ad699f9440837f0ad40df8bdb056a06fc0c68abb025a0e8c5178cc3074e58fc993886f102a23fc87f8cbf2b3a1e8416b86bb246a14fc2a481d30f8a16c465486c70e4e1ca4ae083cb18f106fe15a83a3145e114416b82d3031a0edc2a1841100e606fa228c2b5074628bc1db85430afa11441bf8d110fda23f434d87c50d8e01cc32a85bb107e2f0c45092490b9e190426886bb0e511a6e34d8be2882301cc20841bf837e19065ef871d193506fe096857d037e22843e387df15cd150e1db80730c810ad600382b505a606341d18a2f06f201748e785430d7648d43de879d0e76279c33293072776160c47c887b2809150e2a1875710261b422a1cbdd27923302228c37900ba0f5215ac00706f201742a183cd20060ad435d92350f7a1e9c92c953f1c0e1a7c0ef84508a87001c1d18a2f00ba41b215ac2b52751130e2c58825292a5724a87448ba92a4abc14543cb8c76134456543a38746122c02e83cb076a4e744d18191172e3064a2e943d1b290f2e1d1848b161206441e543a3891606341d184c303225172261c191032e0dfc58483791446288455d8bdb192e4d24b17881129ae32fc96d8697045a0af427893128747122c02e8543076a4e740c886df09864bd440a88ff074652da2a1c48b031a) (q (ReplayFast.packedGroup 6 0x32a130c0cb04ee56441c280cb03ce295c3d185c306da051c858923b0b76072c525851d0e964c4476b87b502ea124a065c26105da051c13c8b451ba20e5c1a4914b18e2072c4508b7721b63e5c5b780cb16c50a661c781c080e30e140384261863a0bb413082992b7a23a214cc31d05da0a641668385028e16e42b8834906de079444789a30b92564a18ec07b031a098414c82ed028e29141cb834905990bb614c8001145e0dbc03d42e3ac8a4b841f6890312024ed214cc1e704c2295c17188a12296079c14c42e383ce051c86e90db1f2e072c5b8964516c90a669038b3684c30a64ac8807b145e564403d81e7028e15f417190dd21a20982171c1e705320c3c450914b294a1b2a130cb710396173c86a8f9709c62e2c5b2826116f10b360e582bb8e9641a2153c13f032904be097927e8533051c2be82790532276459e885316490a660a3857d13b20a645b484b48533051c90181470afa079c4ad8b6f16e22564641905d16d909e60038146843b11f410e41e783ce072c0a385c5000e0a644b5827900f60654a038c31179a16ec5c484f516de11c45b14279828e001c14c87bf076e01cc13c429983ce072c0a385c50b124c4487b874b1c2e047c0bd819513ae0bb482d427996de1c740e0427786f601ea130c6b90da507ae2bd955083cf50240a341e58ae216e484385ca828f0aec0a3807b06de051c03d8d750775051e0c68a51028e2e1c9a99433170a07945a04147831a0edc0a3896312ca0deca318197145e2e0c1dd83cd03863c8c15e82cd201d07960f283b7028d07960f289d700f507963b4896312ca183c5c189710775076e2ce836883b31dac87c818683a750ac8d591a48397072c15d8b7a8397072c5c0839f03a6063403d847d21d9074e527959103962e04527940707e204b43d0895f00f60dec5978ccb03a62df42b98b728397072c0a381cb031a01ea0e5c00716fe0e146388b7322362df4038c36f00e10446157811102c107066058b3482bb21c411c82531fd504760628b8c821b4db40868f75048e3cb2086c23f04b23faa059c4e509be30a2058c18d0166105428e858b026e2d243b985eb0bd2179c2f2810d095e11c495980b1020e0574a7a833481630434059851d0b1604dc5a480b12c56047435d82da823b169c60087b8821b14742c5813701662d242d380b10bca043408e87b704f236e208ec10d016602c43d9851d0b1604dc5a485a902460604b22827b1f29043628e858b026e02cc5a485a701621ee41be81232c560b8a059c5e7009e02cc086811d05e600540f2415b9bfa076c7d1411d8162063408e82da821b063408e8c01016102ce0c6811d0162162c28e8137260a1dcc2f585e9009e056c77b833b0b4a16a40e580df021a0b6c01281c104ee098405941c1823a02c40c681370ee6056c19d82db0396013c0f2415b831a047405881370ee617ac2f485e50bb60b841d8852d1ff50476058813706863bfc1e6804f023a056c03f837d03c9056e1a181371835047605882df06861dcc09b81c91dfe17a408e92b10a5a0ec2092cd291b1607a4669411d8ee6179c083833681634acc09b851d0b161dcc092856d0c624484a2c8b49023a0d0c26180b1016e4c143d9872702b63ce48198f8b205a40c40ee86f316322c4c58284db0a2e409a0adc1370a3a162c3b981250ada18c4058811d067e51643d983430e4e0df480a4125823a0d0c26180b10c3e0c3c95987b3024a056c3138d8f1aae34a46988d910c0a1bdc33d824f053207643508da90381056e6c78d571a5234c46c585f9049e4d440af8cd2824b18cc31687271aae0494694411d816204dc2c5851d023a448431981c90c5a130c6b092b30f661c9cae7411d816204dc3b98339078e53d40588773026e179c19b810725621ebc2c585350a3a17940278b4928b2042cb3e849506fa147470e90df095a1b92058c7730bce179402781370b1614740588e1d02b6079c19b81eb169251642b686e5083a47942f585e90b161474a388eb10c72543c29a87ad023a2b320f5c1370a3a162c0f393050b7e3454a9883590dca194432b8b5f0a2e361a0f3c77322420724666838c82b702c470e8773026e162c28e833f0686056c890862d063a2ba468e833d1ada35f40f3835882b70d0c1a380b11c3a162c0f582a706a60ee46638d2302b6113c29a43b9816238741a1838d03d50d4e70e8353071b54c41ac4353998e348c7e986b90ce907ae1a180b11c3a1dcc2f585e9009e04dc2c5851d28b215b420e81eb06a6252c1ac88b502b645ba1a9c1eb01620d1c1a1851d0b1604dc5a494590ee615b43188e1d1f561c9c7588dd906b23dcc81681d91f4507ae027851d0b1604dc5a487730ada107495985eb0bd21eb40f5863901464b1c29a41eb809e02c41a1851d0b1604dca2c87730ada107470e85eb0bd245bc0ad88b51e2a0d62058c1eb01620a9e2d387b883d7013c28e858b026e2d243b9856d083a07962f585e90246561488b896e835306a481090290dea40aa0d4c1a90dfe1be481741a98d3a408a0b0d5530dfa1c0c85f41118df61c1485c40b18b16147409b8773009e1b0c05884c304fe0d0c0e48111066e05845a494590eb659f20b0c5a911920602058c0b10d861aec02781370b1614740b08b492b09058613782350c3e34a46ab8d3f29de364433f81250c5a34c40ec8f5f29e2) (ReplayFast.packedGroup 6 0x2541be92c100f628847e1931105ce28344cf8f07068a246c4a08119057e06aa07fc17b02f20252063c0b7012a05e405b81a1034e3bd2045c0b7011502a60d081a701520df404a81792bd902a60d281a1001e069c03d824b09a645940bf87b312b902560d281a1248651c403d408f85063ac403d408b834a06840d395ed02f2092c921807a803f0dec04581a50342023c1e4801e811f008403d81a503423c92045c02100f60dcc0d281a706c500e62e187a30a3a0aec3a58ca31676460c1be8db8804752ac8af804503cd007e010807b1eaa418411f8fc8803300443de82630b1e18a2008c019000e004200cc01901160f6c14a8011003e24741e189c2803f0064008808b26b606449f44019ab22006404583db052a24749ad80fe8033006439d93170021006604583db052a0ccc00c8911285a3e5a00cc3a90023022c01c83db0022288c0c880a913950046045803907b60a5449280112b22272a008c039002217cc011801f0032008403d837b2a56023c5168a2f030a26a41788fb8811f00e404583db052a24942be87a1073e20fc3f688a111fa173c3e284d10d8e3c7a045c0950116023c282865a811f023c483408b811e00e40458a2d144e05dc09e408b8116031c4df94091385031e047809507b605dc0639421025e070403d8371265d031e063818282ef134432d40c787e2501a045c08f0022008c00f801900420deca958193004200442f7801f0bc2031c0bb808b0d8905de01080110bc2079c1158177036d070601c8a29143e4604515413da1fa0612047c7a3012a170428f83df0b6e023c1ed80110046007c00c813d28420fdc03d952b05be02542e083df0a3e05c40018966827b04f40c181c1007227dc50b857110a606120e0c13d000e060a0dac37f0fa21dc45c74183807225ec511413d80722bd430440ff80722522047c0390305022e04a83df07ba098201cc08f03aa0654336808b011e00e407f8915025f1b0c09740ff811e022c0ea890f1242025409e963b01fd04f61c283db1dae24640f2891c81ff023c04583db1dae246401c837d12220f8c04781d5121e0f6c0c28d8301a20dbc757408b811e02541ef802307ba006407f80b70b1e022c48387652b0e4e8c095813d09a207046c184cf0d8e535c937869706fe0c7c980863b0e1248b4469414181a203f2045c3db012a03fc045961f13be01dc0ea89c7030a07049d184d101a20e3c07e408d884a37b2045c58f011e0254008801901160234280866b06c104be0628b2681ff075404781948073290c0ea808f002217cc01185e101fe02dc8bd8d6f0072243c4e389bf1386556427c811924123a84452873b24fa04bc0da82f3132224e41a2895c807303fc05b836d1486075403d8039011e02542e0851f07ba076c48e8a0f2ab2046494283c52646268442c812b0ed249f42b681410b2601dc4ed41db9486023c07f836d03aa01ec01c827d1242076c509427d811e290c07f836d04fa24642dc854e84fb03fc1b68f7121a9076e2dc857725ba172a07fc1d500f617bc2f080ff0d8a076c24e82df011e075401c80b527460a8c064827d06e2403a13ec90f138e44b44e141db811e17bc2f080ff03aa1b140ed819481ff075407f82df0022008c00f80192a56079a07fc1d500f600e40478095016a4b344f588f509f600041b8890f138e270c4d980ff21a909de12c8f3884c3196c6c184cf0e261c6c010807b002217848bd898c83ab00840088023003e00641bd952b03aa098413b827980420dec03d929f0d1509de010807b0f7a47147584261804207549668261093a196a130c26106f6535c0bb426187b6025401081d5259a508416e41d586f60f6c76b802100f6023c00885f30046007c2f08d6f05e645ec89983d32bd905de16c8906811f06340c783db052a023c04a85c123860f7c2f783dd003e17a400c818501b2196c11983ab171e133c268926f03aa1b9c38d871302ee079c158822f86fa01ea115c5ef003e08bc06542158b2e473494441e794060a1c03d41db812a0f6c1ef84a280730b1c01c415d82ba21c47db8247206107564e18991232626fa0e5c3f10b9905de2f4801903aa06142f7801f04662e3c7d78f85053a3a7a047c08f02ee064e04a9537120d05de0c98176838306146b38021056601ea0c9c08f0cb6025400c801f01b244341ee91fd0b2e53341f580c51f1a0b7a0bbc08f0cb6025400c801f01b244341ee91fd0b2e53341f583df099e0f7404a91fd0b82004428f801f0bd21784062822b00f645ec75881770f460e52047c011003e031c0108a010326023c32d4193812a165c1ed801f0022031c48392e7031e0a5401085f30b82470c01182f10bd200640ea8185069e199c16a8215043609f40c9815705723b8a0c9c9c3132226dc21b87d6811f02542cb83db003e0044063890725ce063c01085e9003217048e181d5004648f400c8011011e134404a83df07ba007c06c84cf0d8e1c6c38b88b51272250c4a281931275051e24e85d281970a243ea807b819609dc065807b038243dc0e5836d2426051a0e0c0cb06da35d40e0407b83b6032c13c807b04c20db414c8ad883b709e403d942d03ce295c0a380cb06da09e403d826114aa076c52287710af6170c86e85cb0b9e072c2dd84d114960b8c27a8a4883b715ec1c0843305ce215c42e884d24ca076c2e5427986f6))) (q (ReplayFast.packedGroup 6 0x1ea31ec7db00f50f161e2807a806300c403d4139827201ea186c30d00f518e639e807a8c6f1d7403d4021804201ea0b2c23502c918b611a868a86470c8c03d4629846a354a307ca9d00f5181611a925e8bef08d470e4397872e01ea2fac23525d115d62ba807a845b08b403d45f3a91a01ea2f8c2351e5517be11a8faa8bd708d479145e9846a47120ddc2350375178e11a8ee88bc308d470b45d5846a437a2cfc2350b3d173611a9014829708d40a545cb846a59da2e4c23522e5168e11a95ba8b3308d4866457f846a47622bec23526c515ce11a95a48ac308d49ea4553846a461a2a7c23527dd150e11a8b4e8a7f08d472a452da43a01ea293c2352595147e11a94688a3318f403d44e3846a583a26ec2352965135611a88c289a708d4abe44b5962a01ea257c2351fe5128e4b7807a893b08d48aa4495846a52aa245c23528d511c611a93c288cb08d48ac444f846a455a220c23522a110de11a912285130a2403d44338d6601ea20ec6b100f509fe13f807a84eb09d403d41af835e01ea200c23522f509c6138807a84d309a403d427384e601ea13dc27b00f509be137807a818b031403d40c1818201ea135c26b00f5097e12f807a84cb099403d4229845201ea05ec0bd00f50fee11a918485b708d416d43f98d5a01ea16ac2d500f50a2e145807a850b0a1403d43f78d8201ea0d8c1b100f50fae35b807a85030a0403d43df8d8601ea1e1d3df0b0a02dc988874b1dae3ed41ee80330f7a012c3d3849922220f0c6dc42b5856a01ea1eec0b71b661d3caab43db816e1d2c76b8db3207d0dc61b8837d86f6008403d837300010dc61ed8cc106e20df465f926f07ba0eaa1bec3710e764c5c626437187b633043d1837100f60df43db43dd87ba0f6c66087a306e201ec1be8a1d00721d0c3a48cb3056a48c418492ef15710f768e48c4c87b731349618bd886e331341b88d7517b1047608e807a846f34f41ed8239046e345a1edcd47047e343a1e5c3a305ee3b6c1228e0e87930bdc70643a38746390c11c8e30874709441228fa886f30dec01095ba852738fc1bc8ee5052608ec76e85271f990de61bc83a312ed04ee4618e550f69001641080048023004409d43c780220f2a1e2c01112d10ad600882b48787004423243bd80221a9a1ddc0110cf90ee60088440864700441914101802204021d4c01129390e5e008936a845b004411643958022482a1c8c0110cb10e3600885d4870f004493d4361802232421acc01109a90d4e00893388693004430743438022307219fc01117dd0cf60088b308677004425743358022579a199c01122290c76008886c862300445ba42ed80224fc2171c01128010b7e008895285bb004497b42cd80224cfa15fc01123ed0ae600892868567004493842a3802245ba14ec011222d0a6600890ea851300448744287802217da012c0110049096e2a98bc10486096a141d0711eaa07a46ef427da2aa032a130c39f2c35092e41d8c27187a1374626422b9d1239e42938e18844b34f46aa823b19d907867bc82411d11076e75e8b3283ab18cc6b541c19f7659920dbc5c10a2a03fc6c341ab83563d84715825d1ee906ae0d58225211506ae12c82571d09066e7fb8e5904763efa0c9c9d11dbd060e6a28cde82eb347c69085b681ff045c07f84d909c6325208bc4e509e213e464240ff994e13bc6434033816e1eda00fcfc920e60924731401d8d7601ea00bc017003e060c07f89c9003a00cc4de90f7022d00ce4c780330326263c098817505ce06940d081a71e0627341d7876129ba0c0c5ae83108327263c17381a50342069c0c98301075653720c9c98f00673c0c01989cc8307007400b801f01fe27244198117921a05d49399231021e045a0bac37f073e49bc4e640c7ac5e01ea00bc385012a0df403d817b02fa005c0d281a1034e031c7a3401782ea06940d0800f0346069c00b87b31c4a3d0c5e0898d00c60bec8ed8e8d1db236bc77081e11e2105d60d081a724c103fe003801c81530dbc858409586de0002045c22106e23f5201cd311057605d401c401d811600741b78d7512fd022e05486090e7602dca6b818f003a17d42f181830ea24f7c0c9808b055e2222045c0b7003e068400781a3002e025407f808b093a559c1ad93870cde085a0c9d3171245060e05480b729ae1e8c0c7801d0eca4e8c93782bb12120dfc0c1891f059e0dbc56980d11209060e9188a11027b0b3c444412fa22601ea00ec01f138202dc054818f121a00749d1812f136a49bc30482bb06fe1cec4de934923fe3ae2097c50709fa26c444a89b8803b007c4e4818f121a02dc2fa85f1003a17ac2f180170f461824a6b875129024f7c4c792c50ee258741bf890912e6036437484b9138a2e9488589b08153007c054812f027a060a0c2c7210195060e05b83b112e606940d0801d0346069c00b80d901a2066c74982f51d49045e98889bc815302a408b82af02ef0dbc3bc4117803e04f409780a9139a0abc1b78117031e24a209ec01f027a0e144e6413d803e0e1c1ce8972825f007c4e08a25025e0e444bf412f803e270451280a9055e1e841b7812f159e0ef2097c01f138202a41578a2506de1e841de8857244a4eec5108f0712364b94087811926222832063c9370b4502a60638a25003e270405481a1034e03fc097817d1de904be0d281a1034e) (q (ReplayFast.packedGroup 6 0x19e0338be281f7141402980ab2b42533c02940e981d23692033c0e100cd014e28296210ba603d42aa86dd00a503de0cd80f681eb50a426640a18142019401240f381ea451c6fc40558a3e002c227806b0f6617a407d8e5302c20b5c3d994d50bd2394c7ef83d7033e154c079820703de147c01f80270916064c7d98dd51f1240a4081809b0856015431185fd066e1f845a182e9115e088c44b40fb8692095407d43499c8208f474240f38bd21ecc079433999ba350c6b142918aa20a4207ad14701e90cde2a981d70a3e00fca6a85e91ca6375480e8f89205201549a785fd08562d0a19ac20529850ca625c943a85fb119425242b7a2962284408888718f614f415b42ebace6077c0b342e58b86447486742df8dda2962168c3510cce0d52074c0ef01d2366a0cdc0ed033503de57980f70851017e02f8260858b106c14e42c39ee63c3c18390c485833cb477083071fdd0ace75e8d5d1a4e0bf46c942b18b825122002c005102d0ab630183af04c742a47b382fd20a5092e8548f67060e3c2a10fcf6f217a0c1c78641fd89de13c41b841b98d4606a627c84e51879059605b824b00bf017c1b683852476017c1b6838523de15041df885d24ca173c26890b10b7656440b281a90ee2170c00b822f031606e45318a5f066a297432e84db032e4dd453041b980be08bc0c5836d216216741c283bf10ae21341b5821f035205941db841103724acc2fb81f98f6605f412d41b9800e2f520d4c3b70762017c1c2836d045e06a4255910f055e4a8ca5a8524835308bc1db83b100be0e141b695910352062c0dc85f5078106e6117836d10ae495c426859d0b720da45eb82e5024617dcacc418b870a062c4d541a9870a29ac2f0818b90ae0b0492b416580be159c0b289a3031608bc1c2968110ae11f492b884d08aa2e720c5c05f076e0eac9378007031505961db838502ca0eac00b822f26ba1e8cb1684af06c20b7c2c441658ace017c0b2836d045e06a4609853b173906a6a03847d0b7226ac5ca4165835205920c5d59102ca170c02f83850ace0db453d87a3045e062c0dc8c10831708bc95985f70f6605f40b8825b08ca071a0b2c05f06da08742b3805f2b220e141b68c1f14fa4c5c91d873b2566304a02fc22f016e0ab41b882c52b2207f402f82c3070a0edc1b68a650442195455e8039227e05943638263155207e40c542638f4644fc1178221002e02dc1b686e10dc60afc3da82b110a20d9c172862505320a1c30282630c2a0b441a28a93133228f43218fdc856344fc363883713f10ab6ac8822f0586017c05b836d05622994156911b06922af2156ca6504420e141db8aa903f20acc0c5c2ad106a20e495191f5110a16840c542b394ca1b1c367935d15790ac605b82b083fb017c2b380b72b2229da02fc3b700be0eac1178567016e017c161836d24de30641a48b9680bf0ce416184e3068e04dc3b48597076e0ec4159833700be07f4697930083fb138c09b8769068e0cdc0fe928885670b0c19c83b70762170c27187690b2e005c75e8329226a110c0428089053a0acc88282f3004a179c20f84750b6d0ace00b8339076e0ec42e182c309c61da42cb8ebd226a0ca42218085053a04dc044834705d64c042e1866128b20c4415991e7083d110e1a387690886458c86b444389c60d1c2cb86bd08864c02271c347026e146a19cc13705860d1c3b483390c92138c11782c3070a0edc05b8371058a08bc1a393bf1ff9138e3b48bfd25de03349cd8d2e858708bc32384e30daa0b0a271c647070a02dc1b684e3254a2b5c53292690e761d049598bd085871bc41db8385016e0db416192c115a62f7495c935c8cab149442789948317035c0c582ad0a9620e43f384b68c8f02dc36a8bda8a7715c429d4411a49a10422f5c7b304b50ac61588a648bc30e143838a6a8acf159c11745898f6a186c0be8e248acf0db409882c32651146e2cb846f82f6059a1a4c39f0442146c90341a9845e005c2c485e10e964c441a4813b25aa05fc3b1835304b5066e8a38af301ca39320b0cfa903360924721411183520444380816085db179423782ec890b4014732823b1f950f1e72d8e1905fe3a221b9ceeb1ff20bfc81a42e79fc239e41208f68832f0f1c560848513464fac5438021032e299c1bf837305ce2ef2242c3c7158228bc9f58a86878f0f1c43f8a86878f0dec010837314ce17aca604381818a0f7c9484095831a025462a818f06e2501c2dc85bb107e311c61a88a12c8a3e5c61441b98ae216e40dc4095831e0dc41c08095000e08746624381812a0e041b78399986a1214629438186da0dcc09c409586e2165c00b809507022ff409b834725de1d0c3a483c7082217cc1b9839888234bbc1a3813717fa165c11787b302fa05ec0b39009277e12c21cccd791af61ee42b382988703268c1cc90f706de0e04208923b197510461cc920f13450e6687b8398812b0dc487b80950822191c1cccc550732311a323c371012a1954208c0170b2e2ff409b834725de1d241e387b9045e05f40bd81672012104499d84b0812b0dc4323809517fa19564d1920f134632741b78381247102563d98371012a191e87b83f1280e3152322d25d11922ff21ccc9a3073201cc09892eb186908d611a93b0827708d409d427d846a09f2011c2350045190611a924a80f74a0c03d40118022) (ReplayFast.packedGroup 6 0x88c05b8521007a174c16e82390252183c2894239807a1a0c01180b7050216bc28e80b7031e58a411940238b1e1d946df8609002e088c05b85c3227e1d0c2be8299028e06fc31884d500460b441a2834f0be2002400682391a9109e644384b684d3031425342238b1e005c11142519ab2345c17d8d02844b33d467982f519e107ce09b83372b09064e0c993c681f71c849df406d80da03eca6a822e81f703ec036851d01f216b42f941298a3a01b407c85070a1213ec224849b03e61cec026861d034214842918551104a1d441a18225021e04a404a86eb01be09a41288cea84d312f44768bc684a3333c0728cf8844b01b4a6a851d01f216bc25141f380da013428e80f90b5a156c2a889fb1326118424c87b881f7535403640bf817a0092036c06d01f602fc01f825108d20cd419c40bf8aa2156c22f861108b607cc07d806d017e094420085c9139e19a419c89330449094603685af03e608bc0c041f3834216b4290851d0ab615440248c5f08be49e4308866b08021d440bd83970f7503ee28e852301f60124094815701f601242ad855108be080c93c40fb8ab6154407d845f08b61c8c2b0820300420b8207dc06d0b5e4ef40c0406d8ab6154403689f504e6055422f406d817e01b407d802080db4a7c02281a10b5a16ac290855b0aa2094422f845b24f2184417181f30a9e09a434a92bd017a01b2128c0bf0aa2402407d81a1008a148c2ae80bd004a0204aef8add06b635a207dcb4702fa03ea05fc1a10a4615441288279008a53dc2a786112bbe02fa13cc251034216ac290855b0aa2129c2348495007e117c35782e2847334f413c8ce10472336213cc2450476351a128c1a10b5e16ac06284a7045e09ac2198275094601242d784a30a421474291855b0aa218e409482e321c503de01084d529c102e605c84d5004102e613c837b05b20b4405c802109160a4c17c83a301ee0f2401082f905b202e413c837b05a2122c149825107950be607b837b1fa903de1bd8279004203dc71a80f706f60b6413c82d10172008424582930796391a149c44f004103de1bd802105b2091411d900e8173008416c827906f603dc13c82d906f60084168859901f20a4c34c80b90042008c185841a85b30dec16c827900020f34720835f1ced0b6613c802105f21edc3d394e10042185c1bc82d91de50be600082f906f20dda17cc021079a09e400083d305f2113ca7042f98c2615cc9c5824529c207b41988fc5073e02e41d0419983320be2214c485033239221eacd271a5216da13cc3d507a609e21ead29f07aa0dec2e843d586f60f5411880210f5a03ec2148783008a3c92214d29f1a190f563d6837b004205bc23a85ef253e10a41ea85b708aa35e223ac02102f20dec16c8379000211f43fd801b08e911f616c837902f2003423ad1632079115669e823f1a4d0f562e085a90b4a16fc07f94d31ae205d411f8d3a8333094411c8e36817f02fc0124115833204541cf917e876f37ec6f282471b9101b62af855b0a4601b20ccc3b70331045674a811504b20f52089c11308aa091c12c8f2888ab3f9411f8f6c87ab0f5474a44439cf609147f244298d0e3d6c3098ef2883f02dc1c64185830a0b4220dce331c8a08e472e441198ba174a1edc2471d090dde1bb80208783119429f91d500d50efe00d800d0ff50ee6a6f83fb001a46da1b6c36d1e490ede1db8247047e3d921dbcf2704b23f5a1c8c14b001623321c6c53f0f71008e01182d086db057494f8966867f179419f436b83d2349a1b4c34706c103263db80c90f790d9e3a692b286c3165c1c88f830bba0cfe2f6807886771e8c36b87b681f708dc94f80fa856f007416a86670e4d061e1c780d7056e061a19bc78f0a3a161cadf93050eda0ee419d8d3485cb1eac17242ed8bba0bb2017c767005d0cae4a3808e823b08bc08e41938d52064a191c3350bc50ba600b82cc8143068c0504297808a0a5a142c98d05090b46a3882808593069c399828685170a742db42238f464b4436b833f219e1d943c887110f7a4c2c1bd83150bae0b420ecc0c10645064e3a5838c82c3035c0ec41038b1e02dc01987bd25aa03263d2835280f30d4c16687b880c75644a1980632556063c02e80b70b8a058403c85050a520d5c195819315461d5c46c80c901a2040a0c9c0e109d656bc55a416180ba17145468e9d14dd01e61c992ab031e017403c816107ba40fc39d822303262a8a111c18f0b8a038455684090951058603c92ab031e017405b85c5065605842448ab482c301740c7822320c60582111c05d031e088c0b0c1611545088e2e984d10b8a03841f1822280f350cc1c980632556063c3df83b700ba02dc2c795d907b629c41958a7507c61202031d591031e4aac02e80b70b8a018c51b80e1147e0f6c51d832b06de41fa031c2c907265644955818f00ba17140318079151a14a4547864f1591018e16483932b22063c95580931bde375c0318dab01a2034c0818a60844742b428280df19163aea0cdc94b0515064ea298161ac322a6a081c505031e14a402e80b727be174c2aa84c90b6214647ad87b90e761a5c0818bc328a6297a081d439176e2f5405c954481f734f407d8239048e354207dcd47047a35ca07bc1e709ba51c2036c06d004903ce232849d220d03a607b8df901e603a2029c053015601ac07d85b10a31))))) (q (q (q (ReplayFast.packedGroup 6 0x1cec00d817d008607fc006c00d0199010e04c839729aa1cec010801b008604ec2208383004e0c3c081816502fe060c30380af1fd208ec81641838042006c6e5823b1bad02be21581c5015e208c43283e882ff006c7bf823b1f15059600d8fe10476407a081cda31c3239e47418e2d03c6469a04cc17f00920d2409d40438036040a01ac0211b7636bc1838e00804305f40c18e6302fa05ec0c18199004200d401f900902ca27ec2ef83c70086057c1ad40438086540489e4035830605ec70c801b1c560c1c74485eb030605ec04c8e191c560c1c7448035004206640af81910e66281c73b8e2b003639041a894a3061e0c5c7418e2d03ba188c9c8829b29d9064600d81908043006c01083cf066a12b20ccc01b041608140c8c4ad045d060e0c1822e831b006c0f041838306006c05a825b095a0e8410587b302f648120c1d3bd016a00fc117813b88d204ea0b2c205054904ee00d819f20620b5c729410384460f1c11d8372815f242c3af80f10455006e00d822e80bf040c86190c10dee40b200dc26d06f604ec0dd807d02f61ebc257846500d602bc02f859f0b6e433c00d405f95d2261c672401b80d6006c04b85ed05e61ebc257898700be139a08ac4910651026672d8e2b05f63862021c0990085040e94990310de61c048194019816e0d14081937d0031040e1a2828080f301e420f84d500f301640c893bf016e0db202cc58f0046064400b80b702064e8c3a1874900f23e0c02c8115030a168caec81ff075e180c0cc411589aa107a02cd3a300ba059400b81030e92153c05b833f0a0a008c0c880591d3a0b6c08a8231083d045605b85bf046e0a3404740598c524a040bc8191016e16fc8dd83b3017601f402c87ad0229059602e83be82ab115c15f40a383ee110c12e82471c750036a6f84d3001a441204cc18d0132028c3d787b30b2e059409b834705d60554117817d1d7a0a140c18240831b02641bd8c0082cb055491380a282ab028c04c81550c3605920aac22f02fa028c04c8155069a0b6c1a1416587f608ba0aac09906f630041bd81550b2e028c04c816523160bac0ef81370c060ebc3bd416582f649820aac1550146005c36b4155845e02641bd82db0b9a400a085cf1d060e3e9a051c09901462ff4603829f045e03368c584950b960892051c37b17fa3c0c5fe83af0c060ab4322824a8133165c1a7817b01321e4c96c81670412481204cc09909c605ec3cb813323760d3c0b8818d05220cdc00b82bf07560b940aa8254813302dc04480990ac617040668517031a05946c34099845e0c8c0bd834f0b2e028c1078099031a4bbc3b28214814708bc191817b1cbe005c042829d01120cdc1a782bf0f661ebc3a1810b1fe255fc7c7824d004a08f43208d3d0145085691382548217165c17782f302161da4239856e82ab0d3c1288155091608ba0aac3c904e215840aa821484a30d3c2cb90d70f26082412843c980aa00845c7906487730564944408d811a37e4848842b212d02360468deb085a424a046c42701190e8e3a3874f050d066624281990851099e80982670e021bdc84f426784ce42720dcc3e7186506a60dc81a906e10e861bd82da869307fc2e542af84160b6a133c6fb21450906232824084ab180c1d78f4a849b09347f8419fa26e09541a48e85033e094c74382671ce1095612a9073066a03c46ff419fa26e0abc1a48e850dee19ec1298e7100aa53547448e790c020f5c1d181d7074210042ef861120763a0c72d8621033e1cbc73193af0bb208143a08863005a368a1d0c04907410e8ea6f85cb074328241e342f585ea3bc41808f4085eb0bdc17a8ed0849b2354126824f1cc10e7618781c4872f081c2e44383862e07bc1dc43798b6e0f541838d06844b0894111437794b60e7454541e390c6188c0f1882129e50d660b58477038d0d0e3d984b086731d3c3a380b1050d0cde2cb834f08ad0cc62f983df081d00662c780b708ae00643a182b4862b0dfc3e08b8e80cf09841c1839f00cd07860f08fee816702cc61f84f718450c4634182b882c30e9c0b0430ba9ae1a0c15f4309845e183a17cd183236a016216cc0d3185d0a6661084d918450a4e2ac8c3283bb3a0c71581dd1c59095e7b782571cfd0a063b4858f0f3109666bc8d2704b23632128c56b08dd050e0a1953284933dcc78e81e31b75010e3c880430f2509060ed85d4844b0f1c12490c920b20bfc78842239f823b8417f8fee828f3ddc7f682411d0d04a62858c50804706442c780230c12005c1118765016e1e8c29c926f227e4efc3a182b505c206fc1a283aa8177094405d8d010602344a05dc2f705ea33fa04cc20f089500f680489fb0f31008e01180b729ad008e0c88609002e088c3b2858f016e170c6df80230ba602ec01e827f028e144c3d183c324de44fc3a182b52ba6037c4788309037e106422f803b02be000c29180bd004a577c1a88315025202641678b1b044904a66a38d4105ea343a05dc58f0eca36fc30480170e860d6201ec03d016e008c094828107be1a242e187a3017504a62c787650c12005c05b81290f320a4c3d487ab062259ccafd42938252163c3b287990446433c1848c60825302dc15d8128847304b42a680868253163c2e986090046005c11180b713f61e2c307913f0e860a2407c85130c62117a01ec0230b1e1d946df8609002e) (q (ReplayFast.packedGroup 6 0x1e4059d59100e501e603980b300f20b041b7821c816702cc167807281770f7c062932c816705dc039407980c6042a039c37d00f20b040598c2d280e16ec0398c2081670df45cf837d00f20b044d892070736452c63888a1011643741078c2507b2094c8978c2a80f30df405d8023185a02cc61080790116063c53f812d05322e7c06993270d9e582a03cc37d037a30b40c78a7f025a26c43d09247073e2034407927d038202ec1e18c250aee0ae43b08be500f2052400c8aee85730df40c78a7f037a567461641c186fa06f461680b31842063c53f812d0a5214141ab8c2b0ba630943ab85550a8a55c205dc37d016630840c780bb14fd06f61be80b31842063c53f80230177027c61540b386fa02cc27e805d18524e8c61580bb185a1d5c6ca8b9e817711b427e94cd27be02ec2aa83e481670df402e8c291362022c05981bd185a070416381470d2e1afc35782b926e62774363910283830df40de8309185906f61be805d1852022c1be87bf038206f2161c00705832ecc1be9381184d0aee2d88042817f030405f42b586fa0a9a140c37d277d022e1be808b18ce063c5478c232c0e2ec2045c2b5057631b4045828085770df46119591151e50249608c6521ee31aa15ac00718d50a0662c85bb280e31b41be89d318461714140850f1e420dbc0cc408b86fa308c18482a30a86022c5d841ab802e064a0c6c18d03550ab615681c4831b0c1c0c642b3a2c608820cac37d03290ab618183011e2507167bc81c5060a3b520dcc37d037213bc25f42a5802e0a02151c37d1e050a7e0969320829b05340c04291a27e1e8c0a381dd0c261d0c00b82dc837f005c3d181dd227e165c0df82908027005c009800b28ce077a12cc5b3030105fe16681dc82e70df41d540d588ce0352086cbdf01ae32b201bc165006e04340b981c4821b0434af5403782fe0434818402d88ca00b412c919b006d06767428ec501ca37fa006c00d0339073600681cc830b00340c24259801a096214dc00d2995028e00680a2852f00341984291801a0c2a146c00d07190a1600683688503003419d427d801a0eda13bc00d067d044e006811284e300341b040c9801a0322097c00d025d09b600684a28273003409c425d801a17ca12dc00d0be10956006827c811700340454253801a0aea03dc00d00f5070e00681c284a3003431e424f801a3cca126c00d0789092e00682b4806300340184245801a0c32121c00d0c6d090600683ba847f00347ad4101801a040211ec00d267908ee0068966846f0034713422f801a3ed2115c00d1dd90896006836283cf00340f34223801a3b2a110c00d1de9087e006843e833700340cd4215801a57ea107c00d066508360069056840b003466a41f9801a12d20fbc00d065507b6006937c83c7003482d41e1801a0b420efc00d0545077600687b6838b00347b040cb801a032a0ddc00d1b69023e006808e835700347844181801a06020cfc00d210106660069084832300346f4418d801a423a0c1c00d1d6505fe006900e82fb003483c4173849e033208ec00d2be104361298276803f003400f903882073f9c1228e7e8173003408180b9023a043435c93be820700340be40b9801a0474086800d023a18b405c83d3001a1eb43d28f32817302e407bc00d0f7102e605c800d01ed02e608e8497017200342d4951d07a902e6006811d092e0c9405c87b707a6458caf68173020634f205cc00d092e02e408e417d9e4a047205dc7a3017505ee00694e082eb00343c587bc82e3003493a84a282cb00344f74001801a00020aec00d1bce378c6ce867b2b55051e00694d682770034150809305aa0804238806b0195042e0c7819681f7108468c40cd801a422a05cc237000502de05b86af0172107434486a902de534c8c180cd01f5040e0068d27047e35e207dc00d01f503362ad8683052e01b495340b782f24a7c05b40bb82de104205bc00d0206033434286830d0e02dc2df816f01760be2081c00d019a16fc35780b9083a1a2435485ed2286460c07dd3bf046d03363578687083a1a0c35485dd019a2d4c2a780fa80c3003417a806081f705bc07f800d0d0e1a24342817501f6549c8c140fb801a27a2066d29f0d5e1aa420e8689035a02ba05bc4cb098e05bc26040af801a3dbc842823f1fcd0296006815c813300348828eca80ab003402a8021014a10dc232825900060034a974091801a1ef202ac00d019614fc021c00d0f7500d62d783c0805b00340d54021801a043200fc01f1fd60974720401f848a0f6a00dc58b255e0cf2006c37b045e008400f800d003607e4010801f001a05f40c6400d803600b477781ff0c360032016c17d0036015481a8fef04763a2200fc22f00363f2401090750f6641cc00f82430bd23d52010c035045e010c0bd91f30042400c11d823d23410086010801b02fa007a010d1f30ac2535439d8021092a07b46ef8f9b1e02419cabd907105fe00b48208863088220841ce404380363f2201ac22f02fa1cec02182b3003602dc256825b08a205ec0b887b1006a0b041bc809903ea083416185fb015e02440a380cd043e03ec23d849305ce088463740fb8036096c2568715004202dc2b9861508ba06b2066c715091e56da048c17b003612b404c81f5015e083416182c1006a096c04880fb043d02be0858ed88133006c16d84ac8087) (ReplayFast.packedGroup 6 0x1ae400e874b253e574c118816505b615cc39083bd015e0034914803908e2062a006c2db03ae07d4157800d022a03261ba8142805f024400e86b50d7206cc293929f0192059432682db0ae649140fa802e8367024435c86b5003a06cc16d8573248a1c7c0fa8017005e03220d9c091003a04260848036829f4a7c084c391047500f63b380170b2606cc96780110212053c01e81490616566219fc5950071084e47782128667371c123885f21550a6e6fd8427215d098621684251be2091c6e24255870a0982071c0e30071062e69c8dde822b194c0c540a7814e045211bc7210501060e016828082bb117c01c414b842a010a076c50900710336b1d803880ab0b3c199400d801a1bc416a802d01da00e48bb80550016011c066814b05350336066840d04aa08dc216815c80ab45dc888939700a903b600682d5005a03b40c181bba45e037a0c1c1830012002c06e80030323467c0ca418381f25a2c8c7861900a903b60c8819901da060a0aec15d03750cf66e78e4901ca3a7a19dc2dd099d0cde0118210801b11740068038829b04d414e833d02990cd606283df03350c46aca80388543104c01c40f39f4200e204bc58d0071024e268808da65600e2029c1fd059213e41684045828e1824309924f06224e2a001c00300774aac01c4003884200ec02980030a0a063c04982a101e615d201dc053000600ec04780cb012e0b54022405380a614149ef80030076032c282805d011a253c02384130f0d023628285d30aaa4e8cb0f8039000600ec047962100ba17140468719027a131a157c37d055d050e1be814286670df4352431586fa0c5216cc37d05b10a4e1be829282530df4094433186fa405a195c37d073106a61be81a884c30df413041b586fa06d2194c37d2a050c961be860286470df4211431786fa3d4a189c37d27890c3e1be93c0861b0df49c9430b86fa2e3a183c37d130d0c161be898086070df44be409f86fa027a180c37d22890bfe1be89c485f70df44e442db86fa0b6a170c37d05c10bd61be8bf285db0df461c42eb86fa2bc2173c37d185d0b961be8c3685af0df45f342d186fa30d2164c37d18650b1e1be89b4858b0df462042c386fa30ea160c37d187d0afe1be8c4285730df45d142a786fa2a0a151c37d18790a661be8c4a84f30df4622427186fa312212dc37d15f508761be8a8084270df4544421186fa2a2a102c37d139907961be83b083c30df45d041c186fa2e9a0dfc37d175106f61be8a5a82f70df462b413b86fa2fc208ec37d18a503d61be8c4e81df0df4623406b86fa2eb2033c37d18a9015e1be8c50808b063c049400380ba01149559177000600ec28292ab00724e8cb10805d0b8a063c09d808c808b000c01d85050e59000e28293a300ba16fc955800300ce16ac2d880570412080c07480450f06146202bc6110ce6015c31584cc80cf1414a1484c88007019ca6785bf00ba00ec30880670db21b7438c850503420a1c29093a32556015c10386db03ce05e400187370239019e03380ab00761414035825f0e51019e07792ab0c2214149d1803b03ce080c3398eb50b66019a077c505007627d439440679d8e060201dc37d007658841d8403b8a0a00ec388963b01ea182c2e985550b224f6c033805b012608449eb8651041203ba033c37d0a0a174c2c893a32c7600e4b10806700ee05ec1c2837682f71414b1d803900ba4f7cb1e9095084e426a033c37d00ba17140338dee81df481416492608077171402e85052c4200ecaca803927be58f49d1808d86fa0ec4033808c807f0df41aa403b807e00ec1f5963b012d00fe00e80ef007e06f2077c17b0e2a03bc0f0417b8a0a03d4395905102f506f612d801c81df135400e403b8a0a4f7c02e8805012e09ec0c7850500764f7c02e880528060df428293a32c4201742e283b100ce141480c8eb701de426a04bc05d031e11c201acd19030100b6016816f012e00b42d48035003d025e24f86ab29aa025c0bd402d8d7200b20c5c557236500b6a6a818b0196066c102802c831753540b0c07d017101b628e806d22e900c600e8091002e1d243a58161043e519c13b823303ce032c16a803082c3007400b827102ea02443c283b9043d04f62d880f681b70afc0ee40d7811200e2059c0d709c21b3450a838a8117035c0b080db07a21684408854904f101ce5a9803880e30df45d5404f89ee57a201cc039009e01cc038818f0ad2065a038c039009e01c40598197058631f403cc1770545013e038807300f20b04063818b000e013c038407986fa01cc03896210116034c0618811106e0e1402e87a326ba1464363867113f22eba038c07306de01e40398d751771013e1528bb6807300e44cb8072807300e45c88039009e01c4537818f058201cc1c78c7101160a442178bf680e304f4039404f80f201cc01c899717f100e6039803900e20b0201cc073059e01e401c818f15322224039403986fa06fc15381bf007206f402741bf80e604f4011818f0b8a1bc40398a8d14ba44ac18480d111b506f60bb82c301a22eda027c2c1000e06f4b3740398ee20b0437880390582001c2e1817713c206fc639851d0b16048c9598339009e59f480d82ed058a084a0dfc07305822edc1c781e48073001c3d18a97037a00e404584f3152215c418941bd85222a5a0bbc347037d05261be83ac80f3))) (q (ReplayFast.packedGroup 6 0xdc486890d305a2134405d81a880a749f445287ff229600d407489a301d6008c041805281d700d49f0806680a7094c0298371241203ba074c0e9032e05dc04a40e9a6920dfc937831281cf4c9c0df407b832e3e4cb1d829f007100d601a81dd0f460254ac88196806b01ec04a8035015317140ca403580f602540cb801f06e202a407380c511020f7c09780350399039e04a81972c0e1cec0738bd30e962f7a073c12d24624fcc1c985bd193902a639d801f0eee514c0708139060501ee03d80a9000e005c00f830906e201141bf8371031e03842318196815301ec00b80a906e2008c0228cb906fe48c408540a980f602a2067c5c501fe145406f8a051d8203445e540a9803e0c241f880a880f7005c00f83090f461cec3a5807b049a02dc31786310dc64c5c64d8bdf195a043423380cf030e0dc2067d3df224e134409593fa817b007c12e40b7803e08b40a340af82ae077a052c24902b607a421a4019802e006204cc50d0071022e00f851881131b3c0454083803e0c2202fc5070071017673b8b3f1d6d00de19e803701d603c470240379b3e039c6d3401181f200440d081ab0786017a008c05f002216fc02e80f9009a187441281ff1ba645dc2c3806d034200b401b91b3010603a416681df01120c7201bc5bf01f245dc2c3805d003e00dc01f806d087200b4026861d1ba656549558825034209341b2877316920c7c92786ea802300b430e80f922ee013401b805d1ba620940ff8099003e09fc0a39595255616fc2e2803f0b0e01b40d08011017a074c2b6816908724aa408881972b220cc204cc01f007e06843b9824c80bb017430e917701f2068400f88250cae0932044c0ad0515017630e80f90342007c126805d005a209410d81c90c6a18cc9b981490616419202fc0370329017600f827500ba1e6c048405d803e09cc13a821e806f03e48bb804d0342007c261803700ba09cc0ff85c703bd0176016804d00da03e48bb861d006e017494587470986161c0d0801f00be059c2e385650266009404480bf03cd022600f913904521e8c17482e3043618cc044405f805a013403680f922ee187401b805f0132026e2d48180813300b40d0804d0c3a01b407c9177098600dc945805d00be051c0f387470b0e58c4988809b0d1e1dd404c409b805a013403680f922ee00dc945805d1326051c04440999df60e8a02fc4c32516264c02e81a10132051c0c7801f0376025412681b700be105431781628133054c26181ef25161d1c2c39631034255e400f82ef03b10226393805f0129017694587470342007c14484150986107417187ad04d609fc13a858700ba068400f8d571f6e394c04d8089029a4482044cd571bae075c10d8f8b02c620ac317903280bb4a2c3a381a1003e0a242c384c3083a0b8c20a87ad04fe007413a805d02a602242e1876f0ad902262c3963102920c943bd405dac62059c10d8f4d0c660524192809521421bec8534037824603e2016c02d006e03e48bb8089098500de0168157005a057c01680410a8e020400b81df006e574c9024037803e00b40208547002e4acc3bf8747006e17941254037805a4acc3a380410a8e005c00f808103be05440ec833905dd00b602e8041005a463c30c823d006e010c2d685a70132519c0bc80a481330174020802d231e18641ff843d089a00dc02185a70b5a177c11182ef0146093a016c0990c3214bc197802c8133017401b8043015e45ac04c80ce815f05e402e8037033602bc02187a5016e082c12740b780ba00dc06580af0086169c11e851d26b2120a057c05d0f36087a052c4830195026600a809881470c6c18c405da90a11240168dc0806f411c07c802da7be065200fc01f005a00dc07b87a7046a029201bc109005b00b400f8036805b007c0a740218156135a00fc05d004200b41408001003e1c84081407d89325a2a02ec53f01ee0e4407b8021005a0a0439082570331008603e82db004200b40b080af022601740518201031a00e48bb8142815f058416d8021005a02bc05b857f005a08040c68df9007245dc85b842b2159058616d80210172080c1008175253e00e405c802d014653540a1c3330001008611b80208193126c8c7402180420242051cfe32166091c0cf405d814627d4089402d819200b402e8280805b03240b0803909ee13d416d84d106e21ae401684a108ca060c05c40c982c200e426f84eb09ea062c64281ad028627c41078c99177e102c0b080c9031713449d181610072137c275818f0502000c54d82e71eba32220c1c20304020004130827d0536109c1238fdc82c3062c268818302ea05820c1c18b09a206440bac18302e906460c584d103221ae4140419185fa02e20c6c9f529aa11720c5c28125560b6c0c88281255606e41ba800082eb0b6c100820308b905962808038822b16041a5852a807b0c5412a403190b6001c587402f838a0ab40c6400d805e1d2c3a48743002e0a940068115006207e40b2818b02ea1cb43938241018a03dc12595d30a2216b401e418b82ca0454018800d005e005c3a18749018a09dc12582511fa20d0415b82410a21059608a803102f200bc00b8115006209cc3a1822105de0a140ca4115801a00bc0108109851a007a010c5e9051a0082006c01d001a0424354801d002e0b6c1de8194801b00bc00b86a9072a1d241c3874306a6) (q (ReplayFast.packedGroup 6 0x6e002827b001e007408182e104ca042c28e80f90002170424c80ff01de021c0088cf70036086405c816b018a05a406c804d238e1cd405182f0803709ec03281a3053a02e2002c00f0216007408180330b82126430a804701fe03bc07c80870022026c137801b0976023c00280a102d2047c0e380558f5a49b2002c21700aa3edc8168dd71e723e2c81980051f31006e137851d006617040b7817911ca49b43d68017038e029c00d821700aa3edc6eb8ea31f1640cc04e882a8037147400d81948137003c07c8011048a135a00ec499003a1452047d48919ee1c4c0474091a142429c37990a480a316cca2f80c90301006e0d092b3003644842b68731050d011e00780ff01f200440528011001e021c07c80ef01fe075c1418125008236241b58cd0808307ec77e4029856600ba007c00f0136004401480470bba0fac0fb4029801e024404d80110336061430a83f90052010470384d6801f024404d87210e360144007861901f614bc0238029042a0cbc004800b025d014600881350272032a007c00f00a102e60d081948123026c00780110932090c38d82d501720244062c5b5060d0246062818101f6024208ec125299233f205cc011018a14b405c8181009603ec0ca81a102b204742ef824e817316d405c803d1b62057c832409b801e026a009cced19a2039467d400f8022004c30a8499008e00a409580090016003c020804b2bc203640c2802b026605dc37180b6826708540c181e500b9046e7418ec301ca37f2009c01301f61864023818102d208540cc8011019616fc4ea803d060e046a097c0d90265046e07d91632b31011e02381968027063c008811b026a032c00985bf143208cc09e869103b604ba09ec1a50dda0b7c11981730bba0ea209cc1130256002ca7e4135808e0314089411b8042046a097c25503ca098a08dc0110b0a49b402580290bbe047c17981e2820b0084014403981d600e200ac015023e077a063c11b03bd02e606f813280230084008409b804207c2042c017006901fe04c803280db000402e835d1d4e396c0728dda80bf00840e5404d809a1f4a024c1a7034a0894024804d86be0d747e04049834e06943e98224806f00cc0fe84f913e100860108151003e031409e84a48043008401b805f032900de09c81b3003e03140a880fb043d00860d980850c3604e40268049004200da024c33f0b160472010c017003e03140428139104a01fc024825f004100de00b801f018a021409c882500fe063c026806d0366186c024825f02a202e404d821503be58c40a68e5f02ce081c08280f7006e13fc019817306161bb413340378286031c192814901be00da082c11d0ea21cc409a40b9810a04e4412804d0366186c29880fb0209021600f80c502c206cc09780fb02ea021430c85310096021c0824085803e03140a8821f036603ec07682e080a34acc0ca404982a2007c05c8049010a055415d805102e206c408e826882e3054405c81550576007c0d641558172054400f81552ce620940b841558172186c0428049003e06bc08e8139803e054409e8268810b0544048874b027101260248085027102f603380eb02b901260a880910092014c05c80170c3610c416680bc809304bc05c80490366186cb398105817a005c3d387a5059a1d440aa80670ece04120d9c151012106b64128268820b0414aee412f803e04bc136406d82a216ac03684a68357025c150818c8007000c019419f8de20b8209ac135033d06a616782bd057104ce01e830700b9044616a8c6103aa474a05fc135026602fa01cc067007100b6088802d007102be16e84c6810b03dc76b407f810a01fc05741a182460602058c1230b1629e4058801702ed067e03d856c833316bc0c0400d801a00ca0cbc0c50051064e15280328323031c019418d807255d4086418b82de0be20c3c7a706b104e600f8138830706d412a4177803e0932064c047019105d600f83348033007c00c4161803e0a5a0adc193078504be00f812e818f007c0634153803e10720a8c01f07bd007600f801c829f007c1fb41438842145a095c42107f904762108402822710841ff403988c200e2088c4590071043622d803882170fd401c410989f600e2081c503007103fe223803881f3112401c40f787da00e2077c439007103ae32b803881d30fcc01c40e787de00e2067c663007102ee3298038812b197c01c4087888a00e2040c0810071020e2c3803880f7105c01c4067882a00e2029c593007100d600f824a806700d417f801f006602543d1818f06e2097405b832b0d8e0a440674033806a0bfc0198195008a0dfc0cb805300ce204444382ff016e1b1c00f814707ee0c2416881bf00f6034416e82c109b2521a033c08701a206fa019c197025a014c01a82ff0176228404180330f3a16d41899349101a019c1e180ef01ce0b44b0882c12c764c8401c40e7803e03141ef81cd110209b468c809080cf065c0198313006a4d2440a88ff0f3a019c9dd811c806700d40cb80bb1142020c2e2888d00ce00cc08e8757037e0cc400f838107a20b02019c2ff003e0f0c019825d01de1cec75c82d08177019c0cb812d2296039a029c0350ffe452c0298067012a065c09680e680a749f44528035003e1e8c029818f06e2097486d82d080a7014c93e88a5032e00d400f80830b8a0c241984083803e) (ReplayFast.packedGroup 6 0x265c00140e1880e000a06fcba500050376673800281b3062400140d7a886000a069c9af0005032e473800281930084a3d40c78042517a062d4130005030e1678002817f1b2400140b98042301205ac02108f102ae01082ec814f008417540a580420b9a051c0210d3102860108a70813b0084601409b80420b9204cc02105ad024e0108bfe81230084164408d80420b1a045c4e9000502262768002810f13c4001407f89f2000a03ec02117f5006e00d800280e71c2c001406d89ee000a034c63f00050196010821c80ab00845524053857a000a01fc70f000500de0108b928067008452f402980422efa00ac02103c10036001802109e213e4006818f002a2ffc5df8003004213c427c818f026247b4164400d832a000c0108029001a13c401182e51546581c5e140298006008400a84f909e200a41648bff153e2efc498838921c100a600184f70125005600184f709a202340108003001a13e427881170522325c00a8b0b0042000c16582c8802b000c01084f7022e0a842688195067e406c06b9631024214740c6400d8006134427b808d0019004e00a8002801b000c01084f909ee13c42688117006e089c1508029005a000c01082c9001a004c018c1ed0e8602ec01a40298006008427884f9059213dc0298013992e54b45df400d847e077408080728007004c018802900060644006938100a900c6009802900624e040108003146500a6001802900b200c6001800c8053000c0038029001a01c2014c007005200c486d871d1142452c97a813b03260bd2018c0210006003417240298042001c00b8137005200c41728193068e0bb41698089007e0b9a018d0db1142452c9034029832200a438e8003001a05ea014c0210d320b9486e8193114258fc1764013832a000e018818f0052004c01984df0006037c29b8ec08083022403840138062034c014818f000600cc26f80771bf2004c760403180524e8c0018041058a00c403640418042010400185c501c201941734041804200a49d1818f000617142598a9a8053063c00185c5005200c4020806900fa2abc0708023155901f601480410062000c03e80232c0e2f3a03ec029006201042e2806901c2000c036c191196101a601080410052063c0018a9b00cb581c5dd404180fe102401480d300821e044458815018501060108029006201040c8830280830084014803100fe063c0118895154900a6010807f031e000c01482e7112a0872014c07f031e000c01482a7025a010416185bd00c70f8c08c81148083000c01485c501c20b1401182bf0b1e063c153807f00820ae400280d1074e14d40878238805301fc5aa8021031e1714445881500524ffc19b83168053222c014888711f6063c3b581bd102a491a014c79d0051017604f825a80b7001c162405980420b2407080f480ab00840038bc32a522f8a028c0f500420a4ca948128801f1bc4007404d8de207c2015c6f10055011e3788514806f1bc401b403b8de2255a019c03b0065010602c8032807f07cc019403180c600ca017c6f121b100a60458032804f1bc47c9401d8de20c3200dc6f10dd1005637886e68027016c9b09454801f189c630400ba7161e8c183400981464bcc2b68785007d00160048005028e0792002c009001e00140b280df013216fc07780f9010e0044005801309ae0b840f28173060a1e8c19081110f9d0026007800502ca037c04c85bf01fe03e404380090016004c02e830b258a0952009c40502f201540c5400b8a3a101400940098066051c12a86eb012100160058005001e03dc085851d008e03fc07780f9010e13440088017032a4acc091801b003a216c01890db115a1ff400480b5002a00a200ec78502c653c408e401b8246306c05f80c68017003c0028011010e03e40ca81232c62048c1109227256500260038ae71a66096a002c005013600440bc802e800b001400780ef0022032c00d801d0212463c028800900160364267868f01410076002809b003a169c021401d8036007428a848d000a026c008809d019608f42db86910141006e00880050336011c00780ff01de03e404385db00ca1bc4081807d0e360b5402680df023a006c0ce8013004e07441938041039e01a419692f080cb003c07385dd0022001406585150b82019410a819927b10196008800503360b84065800f01fe03e403680ab01b201940ca8159043101b62ef800f01ce1454008800503360b84083806c8143004400280cb0142463c00582328143026c0d9409d8b5a010a04dc09b0022001430c80c90196007400780ef0d1e08a40108515231e46f4964409b8022001430c80c901961864119800b0042463a047c0210f3501b608480ff01de03e404380cb1432133c376800b231e1bbc03685c1060a05cc3e5801305620c849b4407d8022007430c81e2809b1bc438d8f73218237f48ad90c2804f009c7168e871c160aac229402788fe23cc7d2401d801e040c07686f1000a011c07f80f9002203248c7819b0012002c013871b05aa037408d801b2722207c44d8dbd003a17fc3258621218d00762fc864b0876187c0e88fa480373a5c6dd80e51c550016007801d0206126407c8087000a101403e95b30012002c06c84d705c208540ca81832c6205cc02e40058036001413d801d001e03bc07c8615017216cc2da818300ba08bc0f280170675)))) (q (q (ReplayFast.packedGroup 5 0x21c2df943904b600e4004817902da00941f080e9011e0b3402181c70d2e054c00e83110c7620fc43c88d3090e03c401f401d8f7e00dc1624009800e013c037858500ee01d401d943904b600e400b851d010e16fc09f853514f2589c00882cd0e8e0e8c837806122860c04004911d054200f400e9098806f44c405a80bf015a0aa2012c11f024e043401b807b030e0092027c03b000e50e4020c05300e100ee9d1801f000a3b5c01d80170b1e04b4923880f24fa0a7c018806f279900ee0969247101e038493e82c32642059200ac0410589003e003809f04e1001e003807f00ca003402f80a3002a024404190d30156229c96d800e802b001c03f806500be028c01d80ab009e021405380750029013e003803b0156024c04d403b800e02340118147016e01a404d85d3012e00ec0274015800e01fc03280ab00a60052042c577000e00641d2809880a7003402980d1074e03f2034c00700fe01940468023008a026c1bf808502ca01dc03480d900290216003808d008a02dc3e686090e760dfc3d1807f00ca017c051800d025a041c052864f27f622342cd846a80bf02142c2805f0ba5024e3ab88130029017e003807f00ca0234042815b0136160c2c2812d003e001402f85350e76043c065814502ca49f408393d0810b065403fc007031e01fc05190f7020501fe003818f012201fc90488a725b6020c055800f802a001c048807f011a014c0074083800e024403f9209114258fc00a407d8736037a039c21300e1012e025811280db01dc03680dc80bf499caab8021010500ce01080328077182c34186270202036c01d405582ca042a018c0550062025405d817e80ab05747a480670e921d0c0424029812e0594014403781060e8c9334033808e001415080e280530a84016400f828e02dc34b86c700e5001e0729591000e003c01480c3001a00dc02a8771028e4dcc34b80330d8e481c4058072806f1e8406b80328053063c9c08028801f024c0c780a0800f564402f80a1006e02e41c9800721ee003a01bc037016601f41488007800e027202fc0a900be02c405180f51415017e00680c30f461dc400b814726e6077434b81530d8e0ce4039828f00bd003e50580a28007003c001404d8352000a010c021009a000a015c003004200aa023c0030042011a06ac0d50005044e010811282230084095402d804200b201dc03b0005042e01081aa816702cc001404f809e000a084ca1b0005041e01082d882070084149402f805e000a013c027000503fe262800281f7008419140f980420c5a07bc19f000503d6010830e81df23dc001401d803a000a076cc5b0005039e618800281cb) (q (ReplayFast.packedGroup 4 0x162007c01f001200343df8011076a0ca484d800502fa0124007833f0062070c0ab815f20a60bdc77c4011800e0024007801d00221da409b8017067e43dc00a85bd004a00842e082a1158e57740098034804b03bc00340218012063ca0382a280231da409b8017067e063c03380bb003e00b4019801102ae020475e81d9033100760038009031e00343df801c801f001c004818f001a1efc007801d80a201643ab857b0b760954299400f8012007409b8347001e0a5416983670209003e00380090f7e063c0068021003e005400783e3004a095484840258f7e079200ec0070f7e00240c7800d0042007c1da832921ee00541f19091001f04d4007400980121e8406b81bc802b063c07382788027053c9104011804203cc023400f8222012c30a86190295002615a8007007650e4004825b00ea0102004c007007650e400a800f003a025c01482a100120044104810c8013001c01d87bf001250e417d801f001e007400a802901d6033c1668025000e0a8404b80870b7e015408680c1018e096403084c703b6004a012c06f0081007600394390039003e003803b0012003c2de9439025a00540318164803b01b40384009800e00ec00f8585002e013c037807500ee0024002822f07ba00d405e805c8013001c027807700ea01bc00b85850076) (ReplayFast.packedGroup 3 0x224006829504e215c4429400f800603342e2818f01f201f4038400b800e04ec007808b001617140c7801101f1002e00780590af2002c09d400f800e04ec00980590b76003a009c0cd0005004603b80ff00e1003e0768070801704240384003801e171400480fb028e053c0a9800b005e01141bf801b0c621dbc00180270d8e1e8c304801f031e00442e98005005605740378013000e119c043906b0a9656e2009c007010e0a9c15c804d0281004600785850ea1003e02c800700b6436c45092ed01aa50e4038400d800e16ec0394009800e002400883290f7e0ed40c7800d003e426c0028295002a16f4007805103d6))) (q (ReplayFast.packedGroup 2 0x1a0c013869701920bcc0058089008e36144ea820c8017001c0e080d305450016004806b03ca0312001c0072872001c007805900e2000c2bc88528007001c005800902f6000c00780590112003409b80050ee20bec2e082a1067e15b4563802d0b563af4057860d0c2208aa002c007001e007c002807100b2) (q (ReplayFast.packedGroup 1 0x1aa001c003032a008c002800b01ed003603c8002801700241028003031e056c00c8211064a48c414c4005800e000c00285c3004644fc14887a3028e) (ReplayFast.packedGroup 0 0x20dbc001800d000e000c0c7800900ae436c450914b240e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36939 : (runProg 6 (evenMask 217) (s36939,get4 s36939 0) p36939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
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
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h26 h28 h29 h64 h78 h79 h80 h87 h90 h93 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s36939 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3433,(R Z7648 u28 28),(R u1 Z3 1)⟩,⟨Z1027,Z4656,Z1027,Z1027⟩,⟨Z1780,Z5683,Z1780,Z1780⟩,⟨(R u49 Z2527 49),(R (R Z6883 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z176,Z3680,Z7782,Z176⟩,⟨Z1142,Z5013,Z1142,Z1142⟩,⟨Z1959,Z5815,Z1959,Z1959⟩,⟨(R u49 Z2700 49),Z7027,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z406,Z4062,Z406,Z406⟩,⟨(R u26 Z1324 26),Z5383,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2080,Z6190,Z2080,Z2080⟩,⟨Z2853,(R (R (R Z7256 u28 28) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R (R u78 Z722 78) u110 110),(R Z4404 u87 87),(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨(R u29 Z1573 29),Z5498,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u43 Z2251 43),(R (R Z6650 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7501,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,Z7673,(R u65 Z31 65)⟩,⟨(R u29 Z1044 29),Z4698,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,Z5753,Z1837,Z1837⟩,⟨(R u49 Z2576 49),(R Z6936 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R (R Z7811 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1162,Z5032,Z1162,Z1162⟩,⟨(R Z1990 u110 110),Z5839,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R Z2756 u62 62),Z7112,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u78 Z496 78),Z4108,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1393,Z5414,Z1393,Z1393⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6328,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2882,Z7412,Z2882,Z2882⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4496,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u15 Z1589 15),(R Z5543 u87 87),(R u15 Z1589 15),(R u15 Z1589 15)⟩,⟨(R u45 Z2309 45),Z6724,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7552,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3564,(R (R (R Z7696 u28 28) u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1101,Z4951,Z1101,Z1101⟩,⟨Z1870,Z5771,Z1870,Z1870⟩,⟨Z2646,(R (R Z6970 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u78 Z290 78),Z3810,(R (R Z7845 u64 64) u128 128),(R u78 Z290 78)⟩,⟨(R u8 Z1213 8),Z5053,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2035,Z5865,Z2035,Z2035⟩,⟨(R u126 Z2778 126),(R (R Z7162 u64 64) u128 128),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4294,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1446,Z5449,Z1446,Z1446⟩,⟨(R u43 Z2214 43),Z6450,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u26 Z2962 26),Z7438,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z958,Z4570,Z958,Z958⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5562 u87 87),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6801,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7587 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R (R (R Z7740 u28 28) u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1123,(R Z4972 u87 87),Z1123,Z1123⟩,⟨Z1888,Z5793,Z1888,Z1888⟩,⟨Z2669,(R Z6997 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z3859,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5333 u87 87),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2057,Z6066,Z2057,Z2057⟩,⟨Z2827,(R (R Z7226 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u80 Z609 80),Z4348,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u29 Z1471 29),Z5477,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u107 Z2235 107),(R Z6552 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3018 43),(R (R Z7460 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z996,Z4610,Z996,Z996⟩,⟨Z1731,(R Z5583 u87 87),Z1731,Z1731⟩,⟨(R u113 Z2509 113),Z6849,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3325,(R (R Z7617 u64 64) u128 128),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3439,Z7654,(R u65 Z19 65)⟩,⟨Z1031,Z4670,Z1031,Z1031⟩,⟨(R u43 Z1789 43),Z5689,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),Z6898,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z187,Z3686,(R (R Z7790 u64 64) u128 128),Z187⟩,⟨Z1146,Z5018,Z1146,Z1146⟩,⟨Z1967,Z5820,Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4074,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u26 Z1329 26) u28 28),Z5391,(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨Z2087,(R (R Z6232 u64 64) u128 128),Z2087,Z2087⟩,⟨Z2863,(R (R Z7264 u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨(R (R (R u15 Z749 15) u16 16) u47 47),(R Z4417 u87 87),(R (R (R u15 Z749 15) u16 16) u47 47),(R (R (R u15 Z749 15) u16 16) u47 47)⟩,⟨Z1577,Z5503,Z1577,Z1577⟩,⟨(R u107 Z2271 107),(R (R Z6686 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3092,Z7508,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,Z7678,(R u1 Z36 1)⟩,⟨Z1078,Z4712,Z1078,Z1078⟩,⟨Z1851,Z5757,Z1851,Z1851⟩,⟨(R u113 Z2603 113),Z6942,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3762,(R (R Z7817 u64 64) u128 128),(R u65 Z231 65)⟩,⟨Z1166,Z5037,Z1166,Z1166⟩,⟨(R Z1995 u110 110),Z5844,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R u126 Z2762 126),(R Z7129 u28 28),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z509 u90 90),Z4118,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1398,(R Z5422 u87 87),Z1398,Z1398⟩,⟨Z2176,(R (R Z6348 u64 64) u128 128),Z2176,Z2176⟩,⟨(R Z2890 u128 128),Z7417,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z883,Z4504,Z883,Z883⟩,⟨Z1605,(R Z5547 u87 87),Z1605,Z1605⟩,⟨(R u109 Z2321 109),Z6742,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3143 109),Z7567,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3578,Z7703,(R u65 Z69 65)⟩,⟨Z1105,Z4957,Z1105,Z1105⟩,⟨Z1876,Z5776,Z1876,Z1876⟩,⟨Z2650,Z6974,Z2650,Z2650⟩⟩,⟨⟨Z300,Z3817,(R (R Z7851 u64 64) u128 128),Z300⟩,⟨(R u8 Z1218 8),Z5317,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2044,Z5976,Z2044,Z2044⟩,⟨Z2795,Z7190,Z2795,Z2795⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4316 u87 87),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1456,Z5464,Z1456,Z1456⟩,⟨(R u43 Z2222 43),Z6460,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 Z2983 126),(R Z7444 u28 28),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z971,Z4578,Z971,Z971⟩,⟨Z1656,(R Z5567 u87 87),Z1656,Z1656⟩,⟨(R (R Z2457 u16 16) u47 47),Z6813,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨(R Z3237 u47 47),(R (R (R Z7596 u28 28) u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R Z7754 u28 28),(R u65 Z128 65)⟩,⟨Z1127,(R Z4976 u87 87),Z1127,Z1127⟩,⟨(R u45 Z1898 45),Z5798,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2673,Z7003,Z2673,Z2673⟩⟩,⟨⟨(R u8 Z357 8),Z3863,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u26 Z1258 26),(R Z5339 u87 87),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2061,Z6088,Z2061,Z2061⟩,⟨(R Z2836 u87 87),Z7234,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4356,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u29 (R Z1489 u13 13) 29),Z5482,(R u29 (R Z1489 u13 13) 29),(R u29 (R Z1489 u13 13) 29)⟩,⟨(R u107 Z2239 107),(R (R (R Z6566 u28 28) u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3035 107),(R (R Z7473 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z1005,Z4623,Z1005,Z1005⟩,⟨Z1755,Z5665,Z1755,Z1755⟩,⟨(R u113 Z2513 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3339,(R (R Z7626 u64 64) u128 128),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,Z7661,(R u65 Z23 65)⟩,⟨Z1035,Z4678,Z1035,Z1035⟩,⟨Z1807,Z5695,Z1807,Z1807⟩,⟨(R u113 Z2552 113),Z6908,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z191,Z3712,Z7797,Z191⟩,⟨Z1151,Z5023,Z1151,Z1151⟩,⟨Z1973,Z5825,Z1973,Z1973⟩,⟨(R u113 Z2725 113),Z7073,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u26 Z462 26),Z4088,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R Z1383 u28 28),Z5396,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2097 u72 72),Z6304,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2867,(R (R Z7289 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4476,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1581,(R Z5523 u87 87),Z1581,Z1581⟩,⟨(R u107 Z2275 107),(R (R Z6708 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3099 u128 128),Z7514,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3525,(R (R Z7684 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R Z1093 u93 93),(R Z4938 u87 87),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1859,Z5762,Z1859,Z1859⟩,⟨(R u113 Z2613 113),Z6960,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3767,(R (R Z7826 u64 64) u128 128),(R u65 Z239 65)⟩,⟨Z1203,Z5042,Z1203,Z1203⟩,⟨(R Z2018 u47 47),Z5851,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u126 Z2769 126),Z7141,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u43 (R u15 Z531 15) 43),Z4256,(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,⟨Z1407,(R Z5426 u87 87),Z1407,Z1407⟩,⟨Z2201,(R (R Z6400 u64 64) u128 128),Z2201,Z2201⟩,⟨(R u113 Z2921 113),(R Z7424 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z922,Z4554,Z922,Z922⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),(R Z5552 u87 87),(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,⟨(R u109 Z2325 109),Z6779,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u126 Z3193 126),Z7571,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩⟩,⟨⟨⟨Z88,Z3594,Z7708,Z88⟩,⟨Z1109,Z4961,Z1109,Z1109⟩,⟨Z1880,Z5782,Z1880,Z1880⟩,⟨Z2661,Z6980,Z2661,Z2661⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3825,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1223,Z5321,Z1223,Z1223⟩,⟨Z2049,(R (R Z6026 u64 64) u128 128),Z2049,Z2049⟩,⟨Z2809,Z7196,Z2809,Z2809⟩⟩,⟨⟨(R u80 Z596 80),Z4330,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1460 u90 90),Z5468,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2226 107),Z6478,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2996 u90 90),(R Z7449 u28 28),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z985 u87 87),Z4592,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u80 Z1663 80),(R Z5572 u87 87),(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u80 Z2479 80),Z6823,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3260 u128 128),Z7601,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3653,(R (R (R Z7762 u28 28) u64 64) u128 128),(R u8 Z146 8)⟩,⟨Z1132,Z4994,Z1132,Z1132⟩,⟨(R u109 Z1925 109),Z5803,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2677,(R (R Z7008 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u8 Z365 8),Z3875,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1304 u90 90),Z5374,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u8 Z2065 8),Z6110,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2840,Z7242,Z2840,Z2840⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z4376 u87 87),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u29 Z1521 29),Z5487,(R u29 Z1521 29),(R u29 Z1521 29)⟩,⟨(R u43 Z2243 43),Z6580,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3044 107),Z7479,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1018,Z4630,Z1018,Z1018⟩,⟨Z1770,Z5669,Z1770,Z1770⟩,⟨(R u113 Z2517 113),Z6865,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3375,(R Z7633 u28 28),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,(R (R Z7666 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1039,Z4690,Z1039,Z1039⟩,⟨(R u107 Z1827 107),Z5701,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3733,Z7805,(R u1 Z195 1)⟩,⟨Z1155,Z5028,Z1155,Z1155⟩,⟨Z1981,Z5831,Z1981,Z1981⟩,⟨Z2737,Z7086,Z2737,Z2737⟩⟩,⟨⟨(R u26 Z475 26),Z4100,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1389,Z5408,Z1389,Z1389⟩,⟨(R Z2101 u72 72),Z6316,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2873,Z7405,Z2873,Z2873⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4488,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1585 29),(R Z5528 u87 87),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨Z2294,Z6714,Z2294,Z2294⟩,⟨(R Z3103 u128 128),(R Z7526 u28 28),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3542,(R Z7689 u28 28),(R u1 Z45 1)⟩,⟨Z1097,Z4945,Z1097,Z1097⟩,⟨Z1864,Z5767,Z1864,Z1864⟩,⟨Z2626,Z6964,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z263 8),Z3794,Z7837,(R u8 Z263 8)⟩,⟨(R u8 Z1209 8),Z5047,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2025,Z5857,Z2025,Z2025⟩,⟨(R u126 Z2774 126),Z7152,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u107 Z554 107),Z4276,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1411,Z5444,Z1411,Z1411⟩,⟨(R Z2206 u110 110),Z6426,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2942,(R (R Z7433 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R Z933 u90 90),Z4562,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1627,(R Z5558 u87 87),Z1627,Z1627⟩,⟨(R u45 Z2330 45),Z6788,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u126 (R Z3208 u110 110) 126) u128 128),Z7579,(R (R u126 (R Z3208 u110 110) 126) u128 128),(R (R u126 (R Z3208 u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3616,(R (R Z7729 u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1113,(R Z4967 u87 87),Z1113,Z1113⟩,⟨Z1884,Z5789,Z1884,Z1884⟩,⟨Z2665,Z6988,Z2665,Z2665⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3830,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1245,Z5326,Z1245,Z1245⟩,⟨(R u8 Z2053 8),Z6054,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2816,(R (R Z7214 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u80 Z603 80),Z4338,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1464,Z5473,Z1464,Z1464⟩,⟨(R u107 Z2230 107),Z6498,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3007 43),Z7455,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z990,Z4600,Z990,Z990⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5577 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2505 49),Z6834,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3317,(R (R Z7611 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3671,(R (R Z7775 u64 64) u128 128),(R u8 Z160 8)⟩,⟨Z1136,Z4998,Z1136,Z1136⟩,⟨Z1939,Z5808,Z1939,Z1939⟩,⟨Z2681,(R (R Z7021 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3883,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u26 Z1314 26),Z5378,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u8 Z2069 8),Z6158,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2846,(R Z7249 u28 28),Z2846,Z2846⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4392 u87 87),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u126 Z1560 126),Z5493,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u43 Z2247 43),(R (R Z6598 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3073 u64 64),(R (R Z7488 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1022,Z4646,Z1022,Z1022⟩,⟨Z1775,Z5679,Z1775,Z1775⟩,⟨(R u49 Z2523 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3394,(R (R Z7642 u64 64) u128 128),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3434,(R (R (R Z7651 u28 28) u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z1028,Z4660,Z1028,Z1028⟩,⟨Z1781,Z5684,Z1781,Z1781⟩,⟨(R u49 Z2528 49),Z6889,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z177,Z3682,Z7783,Z177⟩,⟨Z1143,Z5014,Z1143,Z1143⟩,⟨Z1962,Z5817,Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4064,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1325 26),Z5384,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2081,Z6198,Z2081,Z2081⟩,⟨Z2856,Z7257,Z2856,Z2856⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R Z4408 u87 87),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1574 29),Z5499,(R u29 Z1574 29),(R u29 Z1574 29)⟩,⟨(R u43 Z2252 43),Z6664,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7502 u28 28),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,Z7674,(R u65 Z32 65)⟩,⟨Z1046,Z4700,Z1046,Z1046⟩,⟨Z1840,Z5754,Z1840,Z1840⟩,⟨(R u49 Z2579 49),Z6937,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3759,Z7812,(R u65 Z225 65)⟩,⟨Z1163,Z5033,Z1163,Z1163⟩,⟨(R Z1991 u110 110),Z5840,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2757,(R (R Z7117 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R u78 Z498 78),Z4110,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1394,Z5416,Z1394,Z1394⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6332,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2885,(R Z7413 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4498,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1590,(R Z5544 u87 87),Z1590,Z1590⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R Z6730 u64 64) u128 128),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z7560 u64 64) u128 128),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,Z7697,(R u65 Z66 65)⟩,⟨Z1102,(R Z4952 u87 87),Z1102,Z1102⟩,⟨Z1873,Z5773,Z1873,Z1873⟩,⟨Z2647,Z6971,Z2647,Z2647⟩⟩,⟨⟨(R u78 Z291 78),Z3811,(R (R Z7847 u64 64) u128 128),(R u78 Z291 78)⟩,⟨(R u8 Z1215 8),Z5055,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2038,Z5867,Z2038,Z2038⟩,⟨(R u126 Z2780 126),(R (R Z7166 u64 64) u128 128),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4296,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1447,Z5450,Z1447,Z1447⟩,⟨(R u43 Z2216 43),(R Z6454 u28 28),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 Z2973 126),Z7440,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z959,Z4572,Z959,Z959⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5563 u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6805 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7588 u28 28),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R Z7742 u28 28),(R u65 Z125 65)⟩,⟨Z1124,(R Z4973 u87 87),Z1124,Z1124⟩,⟨Z1889,Z5795,Z1889,Z1889⟩,⟨Z2670,(R (R (R Z7000 u28 28) u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3860,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R Z1253 u72 72),(R Z5335 u87 87),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u8 Z2058 8),Z6068,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2830,(R Z7228 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u80 Z610 80),Z4350,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u29 Z1477 29),Z5478,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 Z2236 107),(R Z6554 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3028 107),Z7463,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z999,Z4612,Z999,Z999⟩,⟨Z1742,(R Z5585 u87 87),Z1742,Z1742⟩,⟨(R u113 Z2510 113),Z6850,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3327,Z7618,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,Z7656,(R u65 Z20 65)⟩,⟨Z1032,Z4672,Z1032,Z1032⟩,⟨(R u43 Z1792 43),Z5692,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2549 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3688,(R (R Z7793 u64 64) u128 128),(R Z188 u72 72)⟩,⟨Z1147,Z5020,Z1147,Z1147⟩,⟨Z1969,Z5822,Z1969,Z1969⟩,⟨(R u113 Z2718 113),Z7047,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4076,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u26 Z1330 26) u28 28),Z5392,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨Z2089,Z6296,Z2089,Z2089⟩,⟨(R Z2864 u64 64),(R (R Z7271 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R Z4419 u87 87),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u15 Z1578 15),Z5505,(R u15 Z1578 15),(R u15 Z1578 15)⟩,⟨(R u107 Z2272 107),(R (R Z6688 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3093,(R (R Z7511 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,Z7679,(R u1 Z38 1)⟩,⟨(R (R Z1089 u87 87) u93 93),Z4720,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1853,Z5758,Z1853,Z1853⟩,⟨(R u113 Z2604 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,Z7819,(R u65 Z232 65)⟩,⟨Z1167,Z5038,Z1167,Z1167⟩,⟨Z1996,Z5846,Z1996,Z1996⟩,⟨Z2763,(R (R (R Z7136 u28 28) u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨Z512,Z4119,Z512,Z512⟩,⟨Z1399,(R Z5423 u87 87),Z1399,Z1399⟩,⟨Z2177,Z6356,Z2177,Z2177⟩,⟨(R Z2891 u128 128),Z7419,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u26 Z894 26),Z4509,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(R Z5548 u87 87),(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨(R u109 Z2322 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3145 109),(R Z7568 u28 28),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,(R (R Z7704 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1106,Z4958,Z1106,Z1106⟩,⟨Z1877,Z5778,Z1877,Z1877⟩,⟨Z2651,Z6975,Z2651,Z2651⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z3818,(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨Z1219,Z5318,Z1219,Z1219⟩,⟨Z2046,Z5984,Z2046,Z2046⟩,⟨Z2796,Z7191,Z2796,Z2796⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4322,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1457,Z5465,Z1457,Z1457⟩,⟨(R u43 Z2223 43),Z6462,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z2984 126),(R Z7445 u28 28),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z982,Z4580,Z982,Z982⟩,⟨(R u80 Z1657 80),(R Z5568 u87 87),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6817 u64 64) u128 128),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3252,Z7597,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R Z7755 u28 28),(R u65 Z130 65)⟩,⟨Z1128,(R Z4978 u87 87),Z1128,Z1128⟩,⟨(R u45 Z1899 45),Z5799,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2674,Z7004,Z2674,Z2674⟩⟩,⟨⟨(R u8 Z359 8),Z3864,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1296,Z5358,Z1296,Z1296⟩,⟨(R u8 Z2062 8),Z6090,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2837 u87 87),(R (R Z7237 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4358,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u29 (R Z1490 u13 13) 29),Z5483,(R u29 (R Z1490 u13 13) 29),(R u29 (R Z1490 u13 13) 29)⟩,⟨(R u107 Z2240 107),(R (R (R Z6568 u28 28) u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3037 107),Z7474,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1008,Z4624,Z1008,Z1008⟩,⟨Z1756,Z5666,Z1756,Z1756⟩,⟨(R u113 Z2514 113),Z6856,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3357,(R (R Z7629 u64 64) u128 128),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,Z7662,(R u65 Z24 65)⟩,⟨Z1036,Z4680,Z1036,Z1036⟩,⟨(R u107 Z1815 107),Z5697,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),Z6909,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3715,Z7798,(R Z192 u72 72)⟩,⟨Z1152,Z5024,Z1152,Z1152⟩,⟨Z1975,Z5827,Z1975,Z1975⟩,⟨(R u113 Z2726 113),Z7074,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z463,Z4090,Z463,Z463⟩,⟨(R Z1385 u28 28),Z5399,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2098 u72 72),Z6306,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2869,(R (R Z7292 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u80 Z822 80),Z4480,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u15 Z1582 15),(R Z5524 u87 87),(R u15 Z1582 15),(R u15 Z1582 15)⟩,⟨(R u107 Z2276 107),(R (R Z6710 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3100 u128 128),Z7517,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,(R (R Z7686 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R (R Z1094 u87 87) u93 93),Z4942,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1861,Z5763,Z1861,Z1861⟩,⟨(R u113 Z2614 113),(R Z6961 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z244,Z3769,Z7833,Z244⟩,⟨(R u8 Z1204 8),Z5043,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2020 u47 47),Z5853,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2770,(R (R Z7144 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u107 Z542 107),(R Z4258 u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1408,(R Z5427 u87 87),Z1408,Z1408⟩,⟨(R Z2202 u110 110),Z6402,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u113 Z2928 113),Z7425,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z930 u90 90),Z4556,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R Z1623 u79 79) u87 87),(R Z5554 u87 87),(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u109 Z2326 109),Z6781,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u126 Z3202 126),Z7574,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,(R (R Z7711 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1110,Z4962,Z1110,Z1110⟩,⟨Z1881,Z5783,Z1881,Z1881⟩,⟨Z2662,(R (R Z6981 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3826,(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨Z1238,Z5322,Z1238,Z1238⟩,⟨Z2050,(R (R Z6028 u64 64) u128 128),Z2050,Z2050⟩,⟨Z2810,Z7200,Z2810,Z2810⟩⟩,⟨⟨(R u80 Z597 80),Z4331,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R Z1461 u90 90),Z5469,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u107 Z2227 107),Z6480,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2999,(R Z7451 u28 28),Z2999,Z2999⟩⟩,⟨⟨Z986,Z4594,Z986,Z986⟩,⟨(R u80 Z1668 80),(R Z5573 u87 87),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R (R Z2482 u110 110) u128 128),Z6824,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,⟨(R Z3261 u128 128),Z7603,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3654,(R (R (R Z7765 u28 28) u64 64) u128 128),(R u8 Z152 8)⟩,⟨Z1133,Z4995,Z1133,Z1133⟩,⟨(R u109 Z1930 109),Z5804,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2678,Z7012,Z2678,Z2678⟩⟩,⟨⟨(R u8 Z366 8),Z3880,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R Z1305 u90 90) u93 93),Z5375,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2066,Z6126,Z2066,Z2066⟩,⟨Z2841,Z7246,Z2841,Z2841⟩⟩,⟨⟨(R u78 Z702 78),(R Z4382 u87 87),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u29 (R u26 Z1524 26) 29),Z5488,(R u29 (R u26 Z1524 26) 29),(R u29 (R u26 Z1524 26) 29)⟩,⟨(R u43 Z2244 43),Z6586,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3045 107),(R (R Z7482 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1019,Z4632,Z1019,Z1019⟩,⟨Z1771,Z5671,Z1771,Z1771⟩,⟨(R u113 Z2518 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3378,Z7635,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,Z7668,(R u65 Z28 65)⟩,⟨Z1040,Z4692,Z1040,Z1040⟩,⟨(R u107 Z1828 107),Z5702,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),Z6933,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3735,(R (R Z7807 u64 64) u128 128),(R u1 Z200 1)⟩,⟨Z1159,Z5029,Z1159,Z1159⟩,⟨Z1982,Z5832,Z1982,Z1982⟩,⟨Z2746,Z7098,Z2746,Z2746⟩⟩,⟨⟨(R u78 Z486 78),Z4102,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1390,Z5409,Z1390,Z1390⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6318,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2876,Z7406,Z2876,Z2876⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4490,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u15 Z1586 15) 29),(R Z5529 u87 87),(R u29 (R u15 Z1586 15) 29),(R u29 (R u15 Z1586 15) 29)⟩,⟨(R u45 Z2299 45),Z6719,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3104 u128 128),(R (R (R Z7530 u28 28) u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3550,(R Z7691 u28 28),(R u65 Z62 65)⟩,⟨Z1098,Z4946,Z1098,Z1098⟩,⟨Z1866,Z5768,Z1866,Z1866⟩,⟨Z2628,Z6965,Z2628,Z2628⟩⟩,⟨⟨(R Z272 u14 14),Z3795,(R (R Z7839 u64 64) u128 128),(R Z272 u14 14)⟩,⟨Z1210,Z5048,Z1210,Z1210⟩,⟨Z2026,Z5859,Z2026,Z2026⟩,⟨(R u126 Z2775 126),(R (R Z7157 u64 64) u128 128),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4280,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1412,Z5445,Z1412,Z1412⟩,⟨(R u43 Z2210 43),Z6428,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2946,(R Z7434 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R Z934 u90 90),Z4564,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5559 u87 87),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u45 Z2331 45),(R (R Z6792 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u126 (R Z3209 u110 110) 126),Z7580,(R u126 (R Z3209 u110 110) 126),(R u126 (R Z3209 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,(R (R Z7732 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1114,(R Z4969 u87 87),Z1114,Z1114⟩,⟨Z1885,Z5790,Z1885,Z1885⟩,⟨Z2666,(R (R Z6991 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3831,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5330 u87 87),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2054,Z6056,Z2054,Z2054⟩,⟨Z2818,Z7215,Z2818,Z2818⟩⟩,⟨⟨Z605,Z4340,Z605,Z605⟩,⟨(R Z1465 u90 90),Z5474,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u107 Z2232 107),Z6502,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3009 43),Z7456,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z992,Z4604,Z992,Z992⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5578 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3318,Z7612,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z161,Z3672,Z7776,Z161⟩,⟨Z1137,Z4999,Z1137,Z1137⟩,⟨Z1943,Z5810,Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z7023,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3884,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u26 Z1315 26),Z5379,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2076,(R (R Z6166 u64 64) u128 128),Z2076,Z2076⟩,⟨Z2847,(R Z7251 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4396 u87 87),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u126 (R u78 Z1561 78) 126),Z5494,(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u43 Z2248 43),(R (R Z6600 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7490,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z1024,Z4648,Z1024,Z1024⟩,⟨Z1777,Z5680,Z1777,Z1777⟩,⟨(R u49 Z2524 49),Z6874,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,(R Z7643 u28 28),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3436,Z7652,(R u1 Z8 1)⟩,⟨Z1029,Z4662,Z1029,Z1029⟩,⟨Z1782,Z5686,Z1782,Z1782⟩,⟨(R u49 Z2529 49),Z6893,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z181,Z3683,(R (R Z7786 u64 64) u128 128),Z181⟩,⟨Z1144,Z5015,Z1144,Z1144⟩,⟨Z1965,Z5818,Z1965,Z1965⟩,⟨(R u113 Z2712 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4066 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1326 26),Z5386,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2083,Z6202,Z2083,Z2083⟩,⟨Z2859,Z7259,Z2859,Z2859⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R Z4410 u87 87),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 (R u15 Z1575 15) 29),Z5500,(R u29 (R u15 Z1575 15) 29),(R u29 (R u15 Z1575 15) 29)⟩,⟨(R u107 Z2269 107),(R (R Z6670 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3082,Z7504,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,Z7675,(R u65 Z34 65)⟩,⟨(R u29 Z1056 29),Z4706,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1849,Z5755,Z1849,Z1849⟩,⟨(R u49 Z2588 49),Z6938,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3760,(R (R Z7814 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1164,Z5035,Z1164,Z1164⟩,⟨(R Z1993 u110 110),Z5842,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R Z2759 u62 62),Z7120,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z500,Z4112,Z500,Z500⟩,⟨Z1395,(R Z5419 u87 87),Z1395,Z1395⟩,⟨Z2155,Z6336,Z2155,Z2155⟩,⟨(R Z2887 u128 128),Z7414,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4500,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u15 Z1591 15),(R Z5545 u87 87),(R u15 Z1591 15),(R u15 Z1591 15)⟩,⟨(R u109 Z2319 109),Z6736,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7565 u64 64) u128 128),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,Z7699,(R u65 Z67 65)⟩,⟨Z1103,Z4954,Z1103,Z1103⟩,⟨Z1874,Z5774,Z1874,Z1874⟩,⟨Z2648,(R Z6972 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u78 Z293 78),Z3813,(R (R Z7848 u64 64) u128 128),(R u78 Z293 78)⟩,⟨Z1216,(R Z5313 u87 87),Z1216,Z1216⟩,⟨Z2041,Z5870,Z2041,Z2041⟩,⟨Z2783,(R (R Z7169 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4312,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1448,Z5451,Z1448,Z1448⟩,⟨(R u43 Z2217 43),(R Z6456 u28 28),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2975,Z7442,Z2975,Z2975⟩⟩,⟨⟨Z960,Z4574,Z960,Z960⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5565 u87 87),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨Z2435,Z6811,Z2435,Z2435⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7589 u28 28),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R (R (R Z7747 u28 28) u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1125,(R Z4974 u87 87),Z1125,Z1125⟩,⟨Z1890,Z5796,Z1890,Z1890⟩,⟨Z2671,Z7001,Z2671,Z2671⟩⟩,⟨⟨(R u8 Z354 8),Z3861,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1254,(R Z5336 u87 87),Z1254,Z1254⟩,⟨(R u8 Z2059 8),Z6070,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2834,Z7229,Z2834,Z2834⟩⟩,⟨⟨Z611,Z4352,Z611,Z611⟩,⟨(R u29 Z1484 29),Z5480,(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨(R u107 Z2237 107),(R Z6556 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3031 107),Z7464,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z1001,Z4621,Z1001,Z1001⟩,⟨Z1746,Z5663,Z1746,Z1746⟩,⟨(R u113 Z2511 113),Z6851,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3328,Z7619,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,Z7658,(R u65 Z21 65)⟩,⟨Z1033,Z4674,Z1033,Z1033⟩,⟨(R u43 Z1801 43),Z5693,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2550 113),Z6904,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3707,(R (R Z7795 u64 64) u128 128),(R Z189 u72 72)⟩,⟨Z1149,Z5021,Z1149,Z1149⟩,⟨Z1970,Z5823,Z1970,Z1970⟩,⟨(R u113 Z2719 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z455,Z4082,Z455,Z455⟩,⟨(R (R u26 Z1331 26) u28 28),Z5393,(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨Z2092,Z6300,Z2092,Z2092⟩,⟨(R Z2865 u64 64),(R (R Z7282 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4420 u87 87),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1579,Z5507,Z1579,Z1579⟩,⟨(R u107 Z2273 107),(R (R Z6698 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3094,(R Z7512 u28 28),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R (R Z7681 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R (R Z1090 u87 87) u93 93),Z4728,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1856,Z5760,Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R (R Z7822 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1172,Z5039,Z1172,Z1172⟩,⟨Z2006,Z5847,Z2006,Z2006⟩,⟨Z2764,Z7137,Z2764,Z2764⟩⟩,⟨⟨(R u43 (R u15 Z519 15) 43),Z4120,(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨Z1401,(R Z5424 u87 87),Z1401,Z1401⟩,⟨Z2178,(R Z6364 u28 28),Z2178,Z2178⟩,⟨(R Z2892 u128 128),(R (R Z7422 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z906,Z4511,Z906,Z906⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5550 u87 87),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u109 Z2323 109),Z6752,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 Z3189 126),Z7569,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,Z7705,(R u65 Z71 65)⟩,⟨Z1107,Z4959,Z1107,Z1107⟩,⟨Z1878,Z5779,Z1878,Z1878⟩,⟨Z2659,Z6976,Z2659,Z2659⟩⟩,⟨⟨(R u8 Z304 8),Z3820,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u8 Z1220 8),Z5319,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2047,(R Z5992 u28 28),Z2047,Z2047⟩,⟨Z2797,(R Z7192 u28 28),Z2797,Z2797⟩⟩,⟨⟨(R u80 Z592 80),Z4324,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1458,Z5466,Z1458,Z1458⟩,⟨(R u43 Z2224 43),Z6464,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2986,(R Z7447 u28 28),Z2986,Z2986⟩⟩,⟨⟨(R Z983 u87 87),Z4586,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u80 Z1659 80),(R Z5569 u87 87),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6818,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3255,Z7598,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z139,Z3651,(R Z7757 u28 28),Z139⟩,⟨Z1130,Z4992,Z1130,Z1130⟩,⟨(R u109 Z1918 109),Z5801,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2675,Z7005,Z2675,Z2675⟩⟩,⟨⟨(R u8 Z360 8),Z3866,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R (R Z1301 u90 90) u93 93),Z5362,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2063,(R (R Z6098 u64 64) u128 128),Z2063,Z2063⟩,⟨(R Z2838 u87 87),(R Z7238 u28 28),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4360,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1519,Z5484,Z1519,Z1519⟩,⟨(R u107 Z2241 107),Z6572,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3041 107),Z7475,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1016,Z4626,Z1016,Z1016⟩,⟨Z1768,Z5667,Z1768,Z1768⟩,⟨(R u113 Z2515 113),Z6858,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3363,(R (R Z7631 u64 64) u128 128),Z3363,Z3363⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,Z7663,(R u65 Z25 65)⟩,⟨Z1037,Z4682,Z1037,Z1037⟩,⟨(R u107 Z1818 107),Z5698,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),Z6910,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3716,(R (R Z7802 u64 64) u128 128),(R Z193 u72 72)⟩,⟨Z1153,Z5025,Z1153,Z1153⟩,⟨Z1976,Z5828,Z1976,Z1976⟩,⟨Z2731,Z7078,Z2731,Z2731⟩⟩,⟨⟨(R u26 Z469 26),Z4092,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1387,Z5402,Z1387,Z1387⟩,⟨(R Z2099 u72 72),(R Z6312 u28 28),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2870,Z7399,Z2870,Z2870⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u79 79) 80),Z4482,(R u80 (R (R Z828 u72 72) u79 79) 80),(R u80 (R (R Z828 u72 72) u79 79) 80)⟩,⟨(R u29 Z1583 29),(R Z5526 u87 87),(R u29 Z1583 29),(R u29 Z1583 29)⟩,⟨(R u107 Z2277 107),(R (R Z6712 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3101 u128 128),Z7520,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3538,(R (R Z7687 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1095,Z4943,Z1095,Z1095⟩,⟨Z1862,Z5764,Z1862,Z1862⟩,⟨(R u113 Z2616 113),Z6962,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,Z3773,Z7834,Z247⟩,⟨(R u8 Z1207 8),Z5044,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2021 u47 47),Z5854,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u126 Z2771 126),Z7147,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u107 Z547 107),Z4266,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1409,(R Z5428 u87 87),Z1409,Z1409⟩,⟨(R Z2203 u110 110),Z6404,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u113 Z2934 113),Z7429,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z931 u90 90),Z4558,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),(R Z5555 u87 87),(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,⟨(R u109 Z2327 109),Z6784,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),Z7576,(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,Z7719,(R u1 Z91 1)⟩,⟨Z1111,Z4963,Z1111,Z1111⟩,⟨Z1882,Z5785,Z1882,Z1882⟩,⟨Z2663,Z6983,Z2663,Z2663⟩⟩,⟨⟨(R u8 Z310 8),Z3828,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1240,Z5323,Z1240,Z1240⟩,⟨Z2051,Z6044,Z2051,Z2051⟩,⟨Z2813,(R (R Z7201 u64 64) u128 128),Z2813,Z2813⟩⟩,⟨⟨Z599,Z4332,Z599,Z599⟩,⟨(R Z1462 u90 90),Z5470,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u107 Z2228 107),(R (R Z6490 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3002 43),(R (R (R Z7452 u28 28) u64 64) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z988 u87 87),Z4596,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1673 u128 128),(R Z5574 u87 87),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2490 49),Z6825,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3262 u128 128),(R (R Z7604 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3656,(R (R (R Z7768 u28 28) u64 64) u128 128),(R u8 Z158 8)⟩,⟨Z1134,Z4996,Z1134,Z1134⟩,⟨(R u109 Z1931 109),Z5806,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2679,Z7014,Z2679,Z2679⟩⟩,⟨⟨(R u8 Z369 8),Z3881,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u26 Z1312 26),Z5376,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u8 Z2067 8),Z6134,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2843,(R (R Z7247 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z703 78),(R Z4384 u87 87),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u26 Z1530 26),Z5489,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u43 Z2245 43),Z6588,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3047,(R (R Z7485 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z1020,Z4636,Z1020,Z1020⟩,⟨Z1772,Z5676,Z1772,Z1772⟩,⟨(R u113 Z2519 113),Z6869,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3380,Z7638,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3495,Z7669,(R u65 Z29 65)⟩,⟨Z1041,Z4694,Z1041,Z1041⟩,⟨(R u107 Z1830 107),Z5704,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2558 113),Z6934,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3741,Z7808,(R u1 Z206 1)⟩,⟨Z1160,Z5030,Z1160,Z1160⟩,⟨Z1985,Z5834,Z1985,Z1985⟩,⟨Z2750,Z7103,Z2750,Z2750⟩⟩,⟨⟨Z489,Z4104,Z489,Z489⟩,⟨Z1391,Z5411,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6320,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2878,(R (R Z7410 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4492,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1587 29),(R Z5531 u87 87),(R u29 Z1587 29),(R u29 Z1587 29)⟩,⟨(R u45 Z2300 45),Z6722,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3105,Z7531,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3551,(R Z7693 u28 28),(R u65 Z63 65)⟩,⟨Z1099,Z4947,Z1099,Z1099⟩,⟨Z1867,Z5769,Z1867,Z1867⟩,⟨Z2639,Z6967,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z281 78),Z3799,(R (R Z7842 u64 64) u128 128),(R u78 Z281 78)⟩,⟨(R u8 Z1211 8),Z5050,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2028,Z5861,Z2028,Z2028⟩,⟨Z2776,Z7158,Z2776,Z2776⟩⟩,⟨⟨(R Z559 u79 79),Z4288,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1444,Z5446,Z1444,Z1444⟩,⟨(R u43 Z2212 43),(R (R Z6446 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2949,Z7435,Z2949,Z2949⟩⟩,⟨⟨Z941,Z4566,Z941,Z941⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z5560 u87 87),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u45 Z2334 45),Z6794,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z7583,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R Z7737 u28 28),(R u65 Z116 65)⟩,⟨Z1115,(R Z4970 u87 87),Z1115,Z1115⟩,⟨Z1886,Z5791,Z1886,Z1886⟩,⟨Z2667,(R Z6992 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3854,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5331 u87 87),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2055,(R Z6062 u28 28),Z2055,Z2055⟩,⟨Z2819,Z7218,Z2819,Z2819⟩⟩,⟨⟨Z607,Z4344,Z607,Z607⟩,⟨(R u29 Z1467 29),Z5475,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u107 Z2233 107),(R (R Z6530 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3011 43),Z7457,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z993,Z4606,Z993,Z993⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5580 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6839 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3319,Z7613,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z165,Z3675,Z7777,Z165⟩,⟨Z1138,Z5001,Z1138,Z1138⟩,⟨Z1955,Z5811,Z1955,Z1955⟩,⟨(R u49 Z2688 49),Z7024,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3885,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u26 Z1316 26),Z5381,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2077,(R (R Z6168 u64 64) u128 128),Z2077,Z2077⟩,⟨Z2850,(R Z7253 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4400 u87 87),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u126 (R u78 Z1565 78) 126),Z5495,(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u43 Z2249 43),Z6612,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7492,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z1025,Z4650,Z1025,Z1025⟩,⟨Z1778,Z5681,Z1778,Z1778⟩,⟨(R u49 Z2525 49),(R (R Z6877 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3399,(R Z7644 u28 28),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3437,Z7653,(R u1 Z18 1)⟩,⟨Z1030,Z4664,Z1030,Z1030⟩,⟨Z1784,Z5687,Z1784,Z1784⟩,⟨(R u49 Z2530 49),Z6895,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z182,Z3684,Z7787,Z182⟩,⟨Z1145,Z5017,Z1145,Z1145⟩,⟨Z1966,Z5819,Z1966,Z1966⟩,⟨(R u113 Z2713 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4068 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1327 26),Z5389,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2086,(R (R Z6230 u64 64) u128 128),Z2086,Z2086⟩,⟨(R Z2861 u64 64),Z7263,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R Z4412 u87 87),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1576 29),Z5502,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u107 Z2270 107),(R (R Z6672 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3087,Z7507,Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z35,Z3506,(R (R Z7677 u64 64) u128 128),Z35⟩,⟨Z1065,Z4708,Z1065,Z1065⟩,⟨Z1850,Z5756,Z1850,Z1850⟩,⟨(R u113 Z2602 113),Z6941,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,(R (R Z7816 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1165,Z5036,Z1165,Z1165⟩,⟨(R Z1994 u110 110),Z5843,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R Z2760 u62 62),(R (R Z7127 u64 64) u128 128),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u78 Z503 78),Z4117,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1397,(R Z5421 u87 87),Z1397,Z1397⟩,⟨Z2175,(R (R Z6346 u64 64) u128 128),Z2175,Z2175⟩,⟨(R Z2888 u128 128),Z7415,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4502,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u15 Z1592 15),(R Z5546 u87 87),(R u15 Z1592 15),(R u15 Z1592 15)⟩,⟨(R u109 Z2320 109),Z6740,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7566 u64 64) u128 128),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,Z7700,(R u65 Z68 65)⟩,⟨Z1104,Z4956,Z1104,Z1104⟩,⟨Z1875,Z5775,Z1875,Z1875⟩,⟨Z2649,Z6973,Z2649,Z2649⟩⟩,⟨⟨(R Z296 u72 72),Z3816,(R (R Z7850 u64 64) u128 128),(R Z296 u72 72)⟩,⟨(R u8 Z1217 8),Z5315,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2043,Z5972,Z2043,Z2043⟩,⟨Z2787,(R (R Z7171 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R Z589 u28 28),(R Z4314 u87 87),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1449,Z5453,Z1449,Z1449⟩,⟨(R u43 Z2218 43),Z6458,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u126 Z2978 126),(R (R Z7443 u64 64) u128 128),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z970,Z4576,Z970,Z970⟩,⟨(R u80 Z1654 80),(R Z5566 u87 87),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6812,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨(R (R Z3236 u47 47) u64 64),(R Z7593 u28 28),(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R (R (R Z7753 u28 28) u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1126,(R Z4975 u87 87),Z1126,Z1126⟩,⟨(R u45 Z1892 45),Z5797,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2672,Z7002,Z2672,Z2672⟩⟩,⟨⟨(R u8 Z356 8),Z3862,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u29 (R u26 Z1255 26) 29),(R Z5337 u87 87),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨Z2060,Z6072,Z2060,Z2060⟩,⟨(R Z2835 u87 87),Z7233,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z615,Z4354,Z615,Z615⟩,⟨(R u29 (R Z1487 u13 13) 29),Z5481,(R u29 (R Z1487 u13 13) 29),(R u29 (R Z1487 u13 13) 29)⟩,⟨(R u107 Z2238 107),(R Z6560 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3033 107),(R (R Z7467 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z1002,Z4622,Z1002,Z1002⟩,⟨Z1754,Z5664,Z1754,Z1754⟩,⟨(R u113 Z2512 113),Z6853,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3337,(R (R Z7622 u64 64) u128 128),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R (R Z7659 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1034,Z4676,Z1034,Z1034⟩,⟨(R u43 Z1802 43),Z5694,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2551 113),Z6905,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3708,(R (R Z7796 u64 64) u128 128),(R Z190 u72 72)⟩,⟨Z1150,Z5022,Z1150,Z1150⟩,⟨Z1972,Z5824,Z1972,Z1972⟩,⟨(R u113 Z2720 113),Z7069,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z459,Z4084,Z459,Z459⟩,⟨Z1360,Z5394,Z1360,Z1360⟩,⟨Z2096,Z6302,Z2096,Z2096⟩,⟨(R Z2866 u64 64),(R (R Z7286 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4474,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u15 Z1580 15),(R Z5522 u87 87),(R u15 Z1580 15),(R u15 Z1580 15)⟩,⟨(R u107 Z2274 107),(R (R Z6700 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3098,Z7513,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,Z7682,(R u1 Z40 1)⟩,⟨(R Z1091 u87 87),Z4937,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1858,Z5761,Z1858,Z1858⟩,⟨(R u113 Z2612 113),Z6959,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3765,Z7823,(R u65 Z237 65)⟩,⟨Z1201,Z5041,Z1201,Z1201⟩,⟨(R Z2017 u47 47),Z5849,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u126 Z2768 126),Z7138,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4254,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1403,(R Z5425 u87 87),Z1403,Z1403⟩,⟨Z2195,Z6384,Z2195,Z2195⟩,⟨(R u49 Z2902 49),Z7423,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z921,Z4512,Z921,Z921⟩,⟨(R (R Z1621 u79 79) u93 93),(R Z5551 u87 87),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u109 Z2324 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u126 Z3191 126),Z7570,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩⟩,⟨⟨⟨Z87,Z3591,Z7707,Z87⟩,⟨Z1108,Z4960,Z1108,Z1108⟩,⟨Z1879,Z5780,Z1879,Z1879⟩,⟨Z2660,Z6978,Z2660,Z2660⟩⟩,⟨⟨(R u8 Z307 8),Z3821,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u8 Z1221 8),Z5320,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2048,Z6018,Z2048,Z2048⟩,⟨Z2807,Z7193,Z2807,Z2807⟩⟩,⟨⟨Z593,Z4329,Z593,Z593⟩,⟨Z1459,Z5467,Z1459,Z1459⟩,⟨(R (R u43 Z2225 43) u47 47),Z6476,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u126 Z2989 126),(R Z7448 u28 28),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z984 u87 87),Z4588,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1662,(R Z5571 u87 87),Z1662,Z1662⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6821,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨(R Z3258 u128 128),Z7599,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3652,(R (R (R Z7758 u28 28) u64 64) u128 128),Z141⟩,⟨Z1131,Z4993,Z1131,Z1131⟩,⟨(R u109 Z1924 109),Z5802,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2676,Z7007,Z2676,Z2676⟩⟩,⟨⟨(R u8 Z363 8),Z3868,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R (R Z1302 u90 90) u93 93),Z5373,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u8 Z2064 8),(R (R Z6100 u64 64) u128 128),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2839 u87 87),Z7239,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R Z4374 u87 87),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u29 (R u26 Z1520 26) 29),Z5485,(R u29 (R u26 Z1520 26) 29),(R u29 (R u26 Z1520 26) 29)⟩,⟨Z2242,Z6578,Z2242,Z2242⟩,⟨(R u107 Z3042 107),(R (R Z7478 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1017,Z4628,Z1017,Z1017⟩,⟨Z1769,Z5668,Z1769,Z1769⟩,⟨(R u113 Z2516 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3372,(R (R Z7632 u64 64) u128 128),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,Z7664,(R u65 Z26 65)⟩,⟨Z1038,Z4684,Z1038,Z1038⟩,⟨(R u107 Z1819 107),Z5699,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),Z6913,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,Z3719,Z7803,Z194⟩,⟨Z1154,Z5026,Z1154,Z1154⟩,⟨Z1979,Z5829,Z1979,Z1979⟩,⟨Z2734,(R (R Z7081 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u26 Z473 26),Z4096,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1388,Z5407,Z1388,Z1388⟩,⟨(R Z2100 u72 72),Z6314,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2872,(R Z7401 u28 28),Z2872,Z2872⟩⟩,⟨⟨Z830,Z4484,Z830,Z830⟩,⟨(R u29 (R u15 Z1584 15) 29),(R Z5527 u87 87),(R u29 (R u15 Z1584 15) 29),(R u29 (R u15 Z1584 15) 29)⟩,⟨(R u107 Z2278 107),Z6713,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3102,(R (R Z7521 u64 64) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,(R Z7688 u28 28),(R u1 Z44 1)⟩,⟨Z1096,Z4944,Z1096,Z1096⟩,⟨Z1863,Z5765,Z1863,Z1863⟩,⟨(R u113 Z2617 113),Z6963,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3793,(R (R Z7836 u64 64) u128 128),(R u8 Z251 8)⟩,⟨Z1208,Z5046,Z1208,Z1208⟩,⟨(R Z2022 u47 47),Z5856,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2773,(R (R Z7151 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u107 Z548 107),Z4268,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1410,(R Z5430 u87 87),Z1410,Z1410⟩,⟨(R Z2204 u110 110),Z6416,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u113 Z2937 113),Z7430,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z932,Z4560,Z932,Z932⟩,⟨Z1625,(R Z5556 u87 87),Z1625,Z1625⟩,⟨(R (R u109 Z2328 109) u110 110),Z6785,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R Z7577 u64 64) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,(R (R Z7722 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1112,Z4965,Z1112,Z1112⟩,⟨Z1883,Z5787,Z1883,Z1883⟩,⟨Z2664,Z6984,Z2664,Z2664⟩⟩,⟨⟨(R u15 Z320 15),Z3829,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1242,Z5324,Z1242,Z1242⟩,⟨Z2052,Z6053,Z2052,Z2052⟩,⟨Z2815,Z7204,Z2815,Z2815⟩⟩,⟨⟨(R u80 Z602 80),Z4334,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R Z1463 u90 90),Z5472,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u107 Z2229 107),(R (R Z6492 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3005 43),Z7453,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z989,Z4598,Z989,Z989⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5576 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),(R (R Z6828 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3263,Z7608,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3660,Z7772,(R u8 Z159 8)⟩,⟨Z1135,Z4997,Z1135,Z1135⟩,⟨(R u109 Z1936 109),Z5807,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2680,(R (R Z7015 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u8 Z372 8),Z3882,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u26 Z1313 26),Z5377,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u8 Z2068 8),Z6148,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2844,(R Z7248 u28 28),Z2844,Z2844⟩⟩,⟨⟨(R u78 Z705 78),(R Z4388 u87 87),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u78 Z1559 78),Z5491,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 Z2246 43),(R (R Z6597 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3052,(R (R Z7487 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z1021,Z4640,Z1021,Z1021⟩,⟨Z1774,Z5677,Z1774,Z1774⟩,⟨(R u113 Z2521 113),Z6870,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3392,Z7639,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3496,(R (R Z7672 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1042,Z4696,Z1042,Z1042⟩,⟨Z1833,Z5706,Z1833,Z1833⟩,⟨Z2575,Z6935,Z2575,Z2575⟩⟩,⟨⟨(R Z218 u13 13),Z3756,Z7809,(R Z218 u13 13)⟩,⟨Z1161,Z5031,Z1161,Z1161⟩,⟨Z1988,Z5836,Z1988,Z1988⟩,⟨(R Z2755 u62 62),Z7110,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u78 Z492 78),Z4106,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1392,Z5412,Z1392,Z1392⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6326,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2879,Z7411,Z2879,Z2879⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4494,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u15 Z1588 15) 29),(R Z5542 u87 87),(R u29 (R u15 Z1588 15) 29),(R u29 (R u15 Z1588 15) 29)⟩,⟨(R u45 Z2306 45),Z6723,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3117 45),(R (R Z7538 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3563,(R Z7695 u28 28),(R u65 Z64 65)⟩,⟨Z1100,Z4949,Z1100,Z1100⟩,⟨Z1869,Z5770,Z1869,Z1869⟩,⟨Z2645,Z6969,Z2645,Z2645⟩⟩,⟨⟨(R u78 Z282 78),Z3800,Z7843,(R u78 Z282 78)⟩,⟨Z1212,Z5051,Z1212,Z1212⟩,⟨Z2032,Z5863,Z2032,Z2032⟩,⟨(R u126 Z2777 126),Z7160,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z565,Z4292,Z565,Z565⟩,⟨Z1445,Z5448,Z1445,Z1445⟩,⟨(R u43 Z2213 43),(R (R Z6448 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u26 Z2956 26),Z7436,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z954,Z4568,Z954,Z954⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5561 u87 87),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6795,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3211,Z7584,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R Z7739 u28 28),(R u65 Z117 65)⟩,⟨Z1122,(R Z4971 u87 87),Z1122,Z1122⟩,⟨Z1887,Z5792,Z1887,Z1887⟩,⟨Z2668,(R Z6995 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z3858,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5332 u87 87),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u8 Z2056 8),(R Z6064 u28 28),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2821,Z7223,Z2821,Z2821⟩⟩,⟨⟨(R u80 Z608 80),Z4346,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u29 Z1468 29),Z5476,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u107 Z2234 107),(R (R Z6532 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3015 43),Z7459,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z995,Z4608,Z995,Z995⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5581 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),(R (R (R Z6847 u28 28) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3322,Z7614,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z175,Z3677,(R (R Z7781 u64 64) u128 128),Z175⟩,⟨Z1140,Z5012,Z1140,Z1140⟩,⟨Z1956,Z5813,Z1956,Z1956⟩,⟨(R u49 Z2694 49),(R (R Z7026 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3886,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u26 Z1317 26),Z5382,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2078,Z6174,Z2078,Z2078⟩,⟨Z2852,(R Z7255 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z714 78),(R Z4402 u87 87),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1572,Z5496,Z1572,Z1572⟩,⟨(R u43 Z2250 43),Z6616,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3076 u28 28),(R (R Z7500 u64 64) u128 128),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z1026,Z4652,Z1026,Z1026⟩,⟨Z1779,Z5682,Z1779,Z1779⟩,⟨(R u49 Z2526 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3432,(R Z7647 u28 28),Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36939 ok36939)
