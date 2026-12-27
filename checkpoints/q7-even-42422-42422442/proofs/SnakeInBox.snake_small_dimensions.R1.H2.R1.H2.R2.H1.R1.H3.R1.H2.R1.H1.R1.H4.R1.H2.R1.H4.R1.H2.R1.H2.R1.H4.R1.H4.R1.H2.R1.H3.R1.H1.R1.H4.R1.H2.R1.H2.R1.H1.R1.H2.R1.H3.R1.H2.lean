import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s19846 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927836086473162776) (lf 57349) (lf 57349)) (node (lf 104465014505614) (lf 90163174998028) (lf 104465014505614) (lf 104465014505614)) (lf 1704096) (lf 3326257)) (node (node (lf 13624500363) (lf 8855301933377975222302) (lf 13624500363) (lf 13624500363)) (node (lf 103916399648939) (lf 12617777200) (lf 103916399648939) (lf 103916399648939)) (lf 16175145161) (lf 3252619)) (node (node (lf 1532059) (lf 9371783759039157452854) (lf 1532059) (lf 1532059)) (node (lf 13893165191) (lf 1062942977795948586) (lf 13893165191) (lf 13893165191)) (lf 13577312604388730732592) (lf 878307491996762156)) (node (node (lf 31339370061861) (lf 17181597884) (lf 31339370061861) (lf 31339370061861)) (node (lf 132505178579145) (lf 140751448539216) (lf 132505178579145) (lf 132505178579145)) (lf 2089087) (lf 1144001176435408926))) (node (node (node (lf 1597587) (lf 927847081589604376) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 101158828245004) (lf 1466419) (lf 1466419)) (lf 1892547) (lf 3522881)) (node (node (lf 10671497359) (lf 6715389554328785485864) (lf 10671497359) (lf 10671497359)) (node (lf 35738356211743) (lf 17181409440) (lf 35738356211743) (lf 35738356211743)) (lf 16846250155) (lf 3506559)) (node (node (lf 855771900802187406) (lf 9371810782835944980538) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 936859236700815496) (lf 129754989428784) (lf 936859236700815496) (lf 936859236700815496)) (lf 16846315699) (lf 927848738104918074)) (node (node (lf 828755251310133384) (lf 6125057697579801018376) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12544200349672429731908) (lf 1153052360450097232) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3162371) (lf 1080958478233501740))) (node (node (node (lf 2617319431) (lf 1144046255204073496) (lf 2617319431) (lf 2617319431)) (node (lf 101717107957927) (lf 1071961172301299724) (lf 101717107957927) (lf 101717107957927)) (lf 15638241477) (lf 3440975)) (node (node (lf 114359947894926) (lf 8855364989270316662824) (lf 114359947894926) (lf 114359947894926)) (node (lf 140200551833759) (lf 6789167521225479897124) (lf 140200551833759) (lf 140200551833759)) (lf 8855504637150434525356) (lf 112163273441356)) (node (node (lf 3020234789) (lf 8855355995265201438784) (lf 3020234789) (lf 3020234789)) (node (lf 114912724082885) (lf 846777896961245234) (lf 114912724082885) (lf 114912724082885)) (lf 16577880247) (lf 1144024269602144328)) (node (node (lf 8633913990596238000266) (lf 936823494652854280) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1728663) (lf 3162383) (lf 1144016569598197818))) (node (node (node (lf 92918464454791) (lf 7084369466302363254814) (lf 92918464454791) (lf 92918464454791)) (node (lf 4362543159) (lf 140747018207246) (lf 4362543159) (lf 4362543159)) (lf 16577781927) (lf 3195235)) (node (node (lf 12282224791) (lf 7527172396562072010796) (lf 12282224791) (lf 12282224791)) (node (lf 1613893) (lf 8781587017975575740452) (lf 1613893) (lf 1613893)) (lf 17114718415) (lf 131952334995480)) (node (node (lf 15503532199) (lf 9372026966613175435342) (lf 15503532199) (lf 15503532199)) (node (lf 1071971074416656526) (lf 8707908139066776682552) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 2056315) (lf 109960827043864)) (node (node (lf 103365704237220) (lf 8781587002582412951560) (lf 103365704237220) (lf 103365704237220)) (lf 104576584825608356753915930) (lf 3309861) (lf 1080980468466057300)))) (node (node (node (node (lf 1106053) (lf 864791188308672536) (lf 1106053) (lf 1106053)) (node (lf 130854635749518) (lf 936838887815544844) (lf 130854635749518) (lf 130854635749518)) (lf 843877) (lf 3506485)) (node (node (lf 9887797121270128132100) (lf 8855337962174994251806) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 138001528610987) (lf 828760198708920370) (lf 138001528610987) (lf 138001528610987)) (lf 8855486620552901755048) (lf 3375485)) (node (node (lf 1548443) (lf 8855301946572114755638) (lf 1548443) (lf 1548443)) (node (lf 57729796874309) (lf 1062952877561839658) (lf 57729796874309) (lf 57729796874309)) (lf 141303419363561) (lf 1144008874291871788)) (node (node (lf 57728185999397) (lf 738665108095467528) (lf 57728185999397) (lf 57728185999397)) (node (lf 132505178579089) (lf 1071986466303623276) (lf 132505178579089) (lf 132505178579089)) (lf 14093884494345342271550) (lf 918826692624613416))) (node (node (node (lf 2483101701) (lf 918844280247222296) (lf 2483101701) (lf 2483101701)) (node (lf 133602945163411) (lf 129749620228108) (lf 133602945163411) (lf 133602945163411)) (lf 1990851) (lf 3342661)) (node (node (lf 13892706443) (lf 7600833269868454576168) (lf 13892706443) (lf 13892706443)) (node (lf 69823216705591) (lf 1062963872007028816) (lf 69823216705591) (lf 69823216705591)) (lf 7584194605) (lf 86871082557470)) (node (node (lf 10805829777) (lf 9371864826031473524794) (lf 10805829777) (lf 10805829777)) (node (lf 1663051) (lf 1044942872669356080) (lf 1663051) (lf 1663051)) (lf 16443662549) (lf 900827140743299136)) (node (node (lf 1044936279962468488) (lf 7231862342004387381256) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 729171) (lf 1153055660864077932) (lf 729171) (lf 729171)) (lf 3514795) (lf 900819990696493110))) (node (node (node (lf 11208302727) (lf 8855193846986918133790) (lf 11208302727) (lf 11208302727)) (node (lf 135802505339063) (lf 140753326931980) (lf 135802505339063) (lf 135802505339063)) (lf 15906676901) (lf 3375445)) (node (node (lf 1466515) (lf 7822239236948668891180) (lf 1466515) (lf 1466515)) (node (lf 35738356228145) (lf 103365099257892) (lf 35738356228145) (lf 35738356228145)) (lf 1957999) (lf 139648916652158)) (node (node (lf 774711505958748292) (lf 9371873836529263165504) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 129756332400842) (lf 140750106279986) (lf 129756332400842) (lf 129756332400842)) (lf 17249001717) (lf 1144026466477916236)) (node (node (lf 59926672416811) (lf 6789203534629336137736) (lf 59926672416811) (lf 59926672416811)) (lf 5973385289) (lf 3424537) (lf 954868683783176256))) (node (node (node (lf 110512261177481) (lf 9371765731446508404766) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362543145) (lf 8781532962685419290638) (lf 4362543145) (lf 4362543145)) (lf 62129453998121) (lf 3342697)) (node (node (lf 1261038683667218440) (lf 7600977387255553949740) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 117111747322053) (lf 1044926379994775590) (lf 117111747322053) (lf 117111747322053)) (lf 62129856946257) (lf 878296495940796446)) (node (node (lf 8486322021408760414342) (lf 129756532932620) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523156041) (lf 1044939579771912254) (lf 44535523156041) (lf 44535523156041)) (lf 17114816755) (lf 131951059927064)) (node (node (lf 1062952877763674276) (lf 747675606019325964) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 2056395) (lf 3227943) (lf 837756396002066456)))) (node (node (node (node (lf 1138823) (lf 1144014369366392856) (lf 1138823) (lf 1138823)) (node (lf 62126769446957) (lf 140748494503948) (lf 62126769446957) (lf 62126769446957)) (lf 106994141370981130044981282) (lf 3391803)) (node (node (lf 1171471) (lf 8855355976573503766558) (lf 1171471) (lf 1171471)) (node (lf 9224227824150619963546) (lf 1062950677867495480) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7449960491) (lf 3473789)) (node (node (lf 10551960965571011592206) (lf 8855355989767643299894) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 99135754527527676485877828) (lf 103366038798384) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132507057856721) (lf 927848737836482614)) (node (node (lf 57727649128457) (lf 140746615259144) (lf 57727649128457) (lf 57727649128457)) (node (lf 16174948497) (lf 140753864458356) (lf 16174948497) (lf 16174948497)) (lf 1153061709118619838) (lf 1144006673993547816))) (node (node (node (lf 4630814725) (lf 927853678659469336) (lf 4630814725) (lf 4630814725)) (node (lf 7852204083) (lf 1062950674377408524) (lf 7852204083) (lf 7852204083)) (lf 7047258181) (lf 3490121)) (node (node (lf 13892837519) (lf 7084387486198430908456) (lf 13892837519) (lf 13892837519)) (node (lf 17114341567) (lf 140753327358060) (lf 17114341567) (lf 17114341567)) (lf 110016382146554406048989228) (lf 107213659177000)) (node (node (lf 303139) (lf 9371900854828492554298) (lf 303139) (lf 303139)) (node (lf 13758980235) (lf 1071971067906097200) (lf 13758980235) (lf 13758980235)) (lf 8523800691) (lf 927848738507571264)) (node (node (lf 10994736873683535806474) (lf 747672308155727880) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 679959) (lf 3227913) (lf 1080963975791640630))) (node (node (node (lf 13355835527) (lf 7084324430306089467934) (lf 13355835527) (lf 13355835527)) (node (lf 105015642742935) (lf 6125057700878335901710) (lf 105015642742935) (lf 105015642742935)) (lf 7449944167) (lf 3490133)) (node (node (lf 14228275332) (lf 7822257251347178405932) (lf 14228275332) (lf 14228275332)) (node (lf 175926222979120) (lf 8560118002699601379364) (lf 175926222979120) (lf 175926222979120)) (lf 13503521126143666995278) (lf 107213926793240)) (node (node (lf 1026915284114751620) (lf 8855355999663247949896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 61028331806735) (lf 1044938479991849016) (lf 61028331806735) (lf 61028331806735)) (lf 17248985273) (lf 1144030866671910996)) (node (node (lf 26941055082509) (lf 882808890184990728) (lf 26941055082509) (lf 26941055082509)) (lf 1007709) (lf 3359007) (lf 927851484065415240))) (node (node (node (lf 900812293645844612) (lf 7600896314765679738910) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12416639145) (lf 90170691289124) (lf 12416639145) (lf 12416639145)) (lf 13282160193960214593576) (lf 3342701)) (node (node (lf 10330573028832560988168) (lf 8855364991469339918380) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8412670170696942895236) (lf 882808892198256678) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 62129856716849) (lf 927831144039825438)) (node (node (lf 22542605918217) (lf 1062965521542905892) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858317001) (lf 936856487249707076) (lf 114912858317001) (lf 114912858317001)) (lf 16846250171) (lf 819742003264143390)) (node (node (lf 16040419495) (lf 90170691190796) (lf 16040419495) (lf 16040419495)) (lf 6241820749) (lf 3195179) (lf 1080950779503951896)))) (node (node (node (node (lf 1204363) (lf 1080966172666970136) (lf 1204363) (lf 1204363)) (node (lf 1369155862660481064) (lf 828755793682972684) (lf 1369155862660481064) (lf 1369155862660481064)) (lf 1876163) (lf 3408193)) (node (node (lf 87420906365067) (lf 9371873817837565493278) (lf 87420906365067) (lf 87420906365067)) (node (lf 1564735) (lf 127555966599272) (lf 1564735) (lf 1564735)) (lf 15906726059) (lf 3383707)) (node (node (lf 86441664369572064459407374) (lf 7527136375461634375738) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 114912455598217) (lf 1062950674377408560) (lf 114912455598217) (lf 114912455598217)) (lf 1085498367919587536) (lf 864793393975787578)) (node (node (lf 128104447402121) (lf 8781289765007005958152) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728707) (lf 8707908152260916215888) (lf 1728707) (lf 1728707)) (lf 2105599) (lf 900814493138354220))) (node (node (node (lf 1351813) (lf 1080977167783411736) (lf 1351813) (lf 1351813)) (node (lf 1499191) (lf 127555966140428) (lf 1499191) (lf 1499191)) (lf 7315693605) (lf 3457357)) (node (node (lf 114909770817679) (lf 7822284270745919422504) (lf 114909770817679) (lf 114909770817679)) (node (lf 12819325087) (lf 7674593222366639472676) (lf 12819325087) (lf 12819325087)) (lf 132507057627309) (lf 107214867136570)) (node (node (lf 1368227) (lf 8855337980866691924032) (lf 1368227) (lf 1368227)) (node (lf 42336231399437) (lf 140753058463792) (lf 42336231399437) (lf 42336231399437)) (lf 2089207) (lf 1144019869408149568)) (node (node (lf 15772000427) (lf 1153012773199069192) (lf 15772000427) (lf 15772000427)) (lf 974871) (lf 3195149) (lf 918836588229263418))) (node (node (node (lf 9740061028098481635332) (lf 7822194193255813709854) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 9076626847213796245654) (lf 846767998940528654) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16040927463) (lf 3391835)) (node (node (lf 3691241495) (lf 7527136367765052981292) (lf 3691241495) (lf 3691241495)) (node (lf 565315) (lf 140750106165284) (lf 565315) (lf 565315)) (lf 17114734831) (lf 109964249595928)) (node (node (lf 10847144904496058220550) (lf 9372026963314640552008) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100949364644900102929432590) (lf 8707718987882426777656) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140753999134904) (lf 94567664025624)) (node (node (lf 103915460059301) (lf 1071960074534895624) (lf 103915460059301) (lf 103915460059301)) (lf 679963) (lf 3522847) (lf 1080976070419546188))) (node (node (node (lf 1006739467) (lf 7379562407478526738462) (lf 1006739467) (lf 1006739467)) (node (lf 34638576115755) (lf 1062939682751217700) (lf 34638576115755) (lf 34638576115755)) (lf 16175145189) (lf 3375473)) (node (node (lf 3959676955) (lf 7084387493895012302902) (lf 3959676955) (lf 3959676955)) (node (lf 13893181639) (lf 140750106181670) (lf 13893181639) (lf 13893181639)) (lf 62129454063665) (lf 1144021518340046878)) (node (node (lf 57727649128487) (lf 129756532932656) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912858284177) (lf 140750643232836) (lf 114912858284177) (lf 114912858284177)) (lf 208915397509212) (lf 918821195066474526)) (node (node (lf 12819161231) (lf 12617777164) (lf 12819161231) (lf 12819161231)) (lf 1040479) (lf 3178801) (lf 837764092583575576))))) (node (node (node (node (node (lf 90117) (lf 954857684640038936) (lf 90117) (lf 90117)) (node (lf 130854635782310) (lf 828752495148040204) (lf 130854635782310) (lf 130854635782310)) (lf 2097312) (lf 3375413)) (node (node (lf 909820593553129611) (lf 9371810767442782191646) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 103916399583387) (lf 127554087092272) (lf 103916399583387) (lf 103916399583387)) (lf 16175145129) (lf 3449251)) (node (node (lf 10671579275) (lf 7527136373262611120182) (lf 10671579275) (lf 10671579275)) (node (lf 15503777927) (lf 846774597889441834) (lf 15503777927) (lf 15503777927)) (lf 132507192107241) (lf 918841537910636588)) (node (node (lf 26940786647049) (lf 17181409375) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724066449) (lf 1062977068025610344) (lf 114912724066449) (lf 114912724066449)) (lf 14093884496544902529118) (lf 774711504548495400))) (node (node (node (lf 7158066364012550996100) (lf 954868679756480536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959873587) (lf 12616859660) (lf 3959873587) (lf 3959873587)) (lf 1990891) (lf 3547567)) (node (node (lf 13892722831) (lf 7084324435803647606824) (lf 13892722831) (lf 13892722831)) (node (lf 69823350956087) (lf 1062953976402378814) (lf 69823350956087) (lf 69823350956087)) (lf 15772246187) (lf 3539327)) (node (node (lf 855771900802154638) (lf 8855337977568157040698) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1044945627757707400) (lf 130854501072944) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9224480056519836713138) (lf 1080966176089964602)) (node (node (lf 1044936279962468516) (lf 738665108900970504) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12544308438262711230546) (lf 8781713156148537688168) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3187075) (lf 1144008873016803372))) (node (node (node (lf 2617368583) (lf 6346436652957855711262) (lf 2617368583) (lf 2617368583)) (node (lf 101717107957911) (lf 140750642249740) (lf 101717107957911) (lf 101717107957911)) (lf 15638241445) (lf 3457359)) (node (node (lf 114359947894920) (lf 9372026945722454507560) (lf 114359947894920) (lf 114359947894920)) (node (lf 17114325151) (lf 846770199440212004) (lf 17114325151) (lf 17114325151)) (lf 1080994218401956012) (lf 116559172468820)) (node (node (lf 88255274378863047984037892) (lf 9371864829330008408128) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323595) (lf 7231952437086679138354) (lf 130306155323595) (lf 130306155323595)) (lf 17114783975) (lf 927853686511222860)) (node (node (lf 1417261) (lf 1044909887320358920) (lf 1417261) (lf 1417261)) (lf 1630359) (lf 3293455) (lf 900825488254632000))) (node (node (node (lf 110510650499207) (lf 7527091324072197799966) (lf 110510650499207) (lf 110510650499207)) (node (lf 3825655833) (lf 936852086116188174) (lf 3825655833) (lf 3825655833)) (lf 15503777959) (lf 3178857)) (node (node (lf 12282159239) (lf 7600959372857044434988) (lf 12282159239) (lf 12282159239)) (node (lf 46734412161093) (lf 1153051257985663012) (lf 46734412161093) (lf 46734412161093)) (lf 9372026984762366017742) (lf 131954482479128)) (node (node (lf 100616656707719) (lf 9372026969911710318676) (lf 100616656707719) (lf 100616656707719)) (node (lf 1071971074416623758) (lf 1153051259327840312) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1040507) (lf 112159850332184)) (node (node (lf 1062952877763674276) (lf 1153035862943596552) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1728715) (lf 3326245) (lf 1144030863249358932)))) (node (node (node (node (lf 1138821) (lf 918834384642424856) (lf 1138821) (lf 1138821)) (node (lf 1071961176328683662) (lf 1044925280483049484) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 876645) (lf 3424567)) (node (node (lf 1207006484530044938) (lf 9371846796239801221150) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 138001260109995) (lf 855781796473192498) (lf 138001260109995) (lf 138001260109995)) (lf 1925227) (lf 3391869)) (node (node (lf 1548449) (lf 9371810780636921724982) (lf 1548449) (lf 1548449)) (node (lf 44535120437257) (lf 140750106214442) (lf 44535120437257) (lf 44535120437257)) (lf 132507192074449) (lf 878304194132918326)) (node (node (lf 57727112224777) (lf 74770012012552) (lf 57727112224777) (lf 57727112224777)) (node (lf 16174948553) (lf 1099008064067895404) (lf 16174948553) (lf 16174948553)) (lf 115457101795695841518534718) (lf 927833891879370792))) (node (node (node (lf 4630585349) (lf 927851479636181016) (lf 4630585349) (lf 4630585349)) (node (lf 837769598262853778) (lf 130849266073612) (lf 837769598262853778) (lf 837769598262853778)) (lf 8929278100447367282850) (lf 3375433)) (node (node (lf 10671480967) (lf 8855211866882985787432) (lf 10671480967) (lf 10671480967)) (node (lf 69823216705567) (lf 1062977066146562152) (lf 69823216705567) (lf 69823216705567)) (lf 62129722466349) (lf 89620802043934)) (node (node (lf 12953329809) (lf 8855364999165921312826) (lf 12953329809) (lf 12953329809)) (node (lf 5302231115) (lf 1062957271447273520) (lf 5302231115) (lf 5302231115)) (lf 16443547861) (lf 918839888039215168)) (node (node (lf 1400875) (lf 8560027915313891016712) (lf 1400875) (lf 1400875)) (lf 974937) (lf 3547567) (lf 918834389206007862))) (node (node (node (lf 13355786375) (lf 9371702681051725103134) (lf 13355786375) (lf 13355786375)) (node (lf 101717107859607) (lf 140753863868428) (lf 101717107859607) (lf 101717107859607)) (lf 16443547845) (lf 3391829)) (node (node (lf 12013723795) (lf 8855256905078282829868) (lf 12013723795) (lf 12013723795)) (node (lf 1441187619047669808) (lf 1044925280483147812) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 69826572574827) (lf 139651064135806)) (node (node (lf 1026915284316102818) (lf 8855392024062220468288) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 129756131049668) (lf 1153051258925187122) (lf 129756131049668) (lf 129756131049668)) (lf 16577896633) (lf 1144026468625399884)) (node (node (lf 24741897609229) (lf 8707691939896383438856) (lf 24741897609229) (lf 24741897609229)) (lf 5973385241) (lf 3473689) (lf 1080969473349779520))) (node (node (node (lf 756683911430455428) (lf 7084387480700872769566) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4362543129) (lf 8781695092272004923406) (lf 4362543129) (lf 4362543129)) (lf 13282160193960349040680) (lf 3178861)) (node (node (lf 1261056275853262856) (lf 8855355984270085161004) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 125908377247941) (lf 140748628820006) (lf 125908377247941) (lf 125908377247941)) (lf 62129856946225) (lf 878304192522305566)) (node (node (lf 1384489) (lf 12617777235) (lf 1384489) (lf 1384489)) (node (lf 62127843434573) (lf 1062953978281427006) (lf 62127843434573) (lf 62127843434573)) (lf 17114816747) (lf 139647641436184)) (node (node (lf 129754989961380) (lf 78068546912268) (lf 129754989961380) (lf 129754989961380)) (lf 1663131) (lf 3309863) (lf 864777994168942616)))) (node (node (node (node (lf 1204359) (lf 864793387331960856) (lf 1204359) (lf 1204359)) (node (lf 62126769446953) (lf 103365233393676) (lf 62126769446953) (lf 62126769446953)) (lf 1892581) (lf 3506491)) (node (node (lf 1215988393071165446) (lf 9371864810638310735902) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 9224227823600260169882) (lf 104466222415934) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040960235) (lf 3506557)) (node (node (lf 10551960982613777399830) (lf 9371864823832450269238) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 99135754527527676485877768) (lf 103366441500720) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 141303419347153) (lf 1080963977066709046)) (node (node (lf 101716168335525) (lf 6051171642093026263048) (lf 101716168335525) (lf 101716168335525)) (node (lf 8855378520966094717072) (lf 8781695118660283990078) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1153061709118554302) (lf 819749699845537836))) (node (node (node (lf 1122437) (lf 954875276826345496) (lf 1122437) (lf 1122437)) (node (lf 7852154917) (lf 140749836845068) (lf 7852154917) (lf 7852154917)) (lf 7047258149) (lf 3539273)) (node (node (lf 7600770206283894702214) (lf 9371783751342576058408) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819325111) (lf 747687701318516772) (lf 12819325111) (lf 12819325111)) (lf 132507057873069) (lf 107213927612460)) (node (node (lf 319523) (lf 9372026955618059157562) (lf 319523) (lf 319523)) (node (lf 13893197963) (lf 140751447654448) (lf 13893197963) (lf 13893197963)) (lf 8523800679) (lf 954870336271843392)) (node (node (lf 90068884532266470469812234) (lf 6789149491433807593480) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 778263) (lf 3293449) (lf 1144014370574942262))) (node (node (node (lf 13356032135) (lf 7379472335485979164702) (lf 13356032135) (lf 13356032135)) (node (lf 135802505322663) (lf 7231862345302922264590) (lf 135802505322663) (lf 135802505322663)) (lf 7047274535) (lf 3424599)) (node (node (lf 1237015) (lf 8855274919476792344620) (lf 1237015) (lf 1237015)) (node (lf 1153027620231151800) (lf 1153022670682914852) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 13503584177088541573198) (lf 107214597963800)) (node (node (lf 1368103) (lf 9371864833728054919240) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465414) (lf 1062952878501363768) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443580601) (lf 1144046259834699888)) (node (node (lf 59926672416805) (lf 936852085713534984) (lf 59926672416805) (lf 59926672416805)) (lf 761883) (lf 3408159) (lf 1080973871396290632))) (node (node (node (lf 900812294115631238) (lf 7822257243650597011486) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12953526441) (lf 103365100175396) (lf 12953526441) (lf 12953526441)) (lf 16175145191) (lf 3162479)) (node (node (lf 1261056277933662216) (lf 8855392013067104190508) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 8412670172895966150788) (lf 936852087726800934) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 62129722695761) (lf 927848736225869854)) (node (node (lf 57727112241189) (lf 14161510448) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448525) (lf 1044942878306795588) (lf 14027448525) (lf 14027448525)) (lf 1144052310303654074) (lf 837756401773658142)) (node (node (lf 12819193999) (lf 93469226123276) (lf 12819193999) (lf 12819193999)) (lf 761941) (lf 3244331) (lf 1144001175226662936)))) (node (node (node (node (lf 1335435) (lf 1144016568389681176) (lf 1335435) (lf 1335435)) (node (lf 1369155863667154988) (lf 103365501861900) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 1876131) (lf 3440961)) (node (node (lf 9731956875) (lf 8855392005370522796062) (lf 9731956875) (lf 9731956875)) (node (lf 35738356244535) (lf 129754989854828) (lf 35738356244535) (lf 35738356244535)) (lf 16846282987) (lf 3408255)) (node (node (lf 105014166282395) (lf 7600923351756606799930) (lf 105014166282395) (lf 105014166282395)) (node (lf 128106595131529) (lf 107764756545584) (lf 128106595131529) (lf 128106595131529)) (lf 1153054011731837136) (lf 878307492936286266)) (node (node (lf 101716168319113) (lf 103364831543304) (lf 101716168319113) (lf 101716168319113)) (node (lf 1990867) (lf 8781695128555888640080) (lf 1990867) (lf 1990867)) (lf 17249067249) (lf 918828891647868972))) (node (node (node (lf 1613957) (lf 1144027563506122776) (lf 1613957) (lf 1613957)) (node (lf 34638441930791) (lf 129754989428748) (lf 34638441930791) (lf 34638441930791)) (lf 6778560549) (lf 3490125)) (node (node (lf 114909770817673) (lf 9371810772940340330536) (lf 114909770817673) (lf 114909770817673)) (node (lf 17114325179) (lf 8560036937906308562980) (lf 17114325179) (lf 17114325179)) (lf 130307497500845) (lf 105564056191040)) (node (node (lf 1400995) (lf 9371846814931498893376) (lf 1400995) (lf 1400995)) (node (lf 44535388872717) (lf 1071986461069115440) (lf 44535388872717) (lf 44535388872717)) (lf 2023655) (lf 1144021520621748288)) (node (node (lf 129204227498123) (lf 828737101985349640) (lf 129204227498123) (lf 129204227498123)) (lf 103367511432038938879508502) (lf 3244301) (lf 927843787484020794))) (node (node (node (lf 9740205152082650513412) (lf 8855211861385427648542) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9076653869361651826838) (lf 7231871352502177021966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15638257831) (lf 3490139)) (node (node (lf 10671546515) (lf 7600923344060025405484) (lf 10671546515) (lf 10671546515)) (node (lf 1614019) (lf 8781505953182282924068) (lf 1614019) (lf 1614019)) (lf 16175194319) (lf 112161125400600)) (node (node (lf 10847144912192639614982) (lf 9371873843126332932172) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912858300559) (lf 1153025970560024632) (lf 114912858300559) (lf 114912858300559)) (lf 135256306679992) (lf 100065222246424)) (node (node (lf 130303739125925) (lf 140750105935880) (lf 130303739125925) (lf 130303739125925)) (lf 1007691) (lf 3178789) (lf 1144026465202847820))) (node (node (node (lf 2885787659) (lf 7527136360068471586846) (lf 2885787659) (lf 2885787659)) (node (lf 11585104751532957909018) (lf 1071946882005975076) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 132506789388457) (lf 3457393)) (node (node (lf 1302683) (lf 7527109351664846848054) (lf 1302683) (lf 1302683)) (node (lf 15503794375) (lf 1153051258119880742) (lf 15503794375) (lf 15503794375)) (lf 13577312605488510992464) (lf 878304193193394216)) (node (node (lf 31338833174537) (lf 116011228954686) (lf 31338833174537) (lf 31338833174537)) (node (lf 16174948559) (lf 1044949475376562256) (lf 16174948559) (lf 16174948559)) (lf 208915397443676) (lf 927828394321231902)) (node (node (lf 16040583335) (lf 129753110380556) (lf 16040583335) (lf 16040583335)) (lf 778271) (lf 3211569) (lf 864785690750451736))))) (node (node (node (node (node (lf 90119) (lf 1080958476085461016) (lf 90119) (lf 90119)) (node (lf 130853293572238) (lf 103365099159564) (lf 130853293572238) (lf 130853293572238)) (lf 17181573280) (lf 3391797)) (node (node (lf 1206988890263601156) (lf 7527172388865490616350) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 138001394393259) (lf 129753110380592) (lf 138001394393259) (lf 138001394393259)) (lf 132506789159081) (lf 3187075)) (node (node (lf 12550660251) (lf 7600923349557583544374) (lf 12550660251) (lf 12550660251)) (node (lf 8486430125394151096454) (lf 8707691958588081111082) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 141303419363565) (lf 954857689941966892)) (node (node (lf 57727649128485) (lf 140753326932051) (lf 57727649128485) (lf 57727649128485)) (node (lf 16174948557) (lf 1071984267280367720) (lf 16174948557) (lf 16174948557)) (lf 14093884496544902398014) (lf 837761899331797032))) (node (node (node (lf 1089541) (lf 1080969471201902616) (lf 1089541) (lf 1089541)) (node (lf 102816619585683) (lf 107756703318028) (lf 102816619585683) (lf 102816619585683)) (lf 1925315) (lf 3195205)) (node (node (lf 10671480971) (lf 7379472340983537303592) (lf 10671480971) (lf 10671480971)) (node (lf 69823350956063) (lf 1098982773421408318) (lf 69823350956063) (lf 69823350956063)) (lf 1941613) (lf 10939924504)) (node (node (lf 10805829777) (lf 9371846811632964010042) (lf 10805829777) (lf 10805829777)) (node (lf 1044949476249747592) (lf 17181409328) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 2007157) (lf 1080971125435793466)) (node (node (lf 1044928033423917192) (lf 6789140484234552836104) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16443416773) (lf 1153051262549065832) (lf 16443416773) (lf 16443416773)) (lf 3252619) (lf 837769595913191478))) (node (node (node (lf 9597689991) (lf 6862945487022662680606) (lf 9597689991) (lf 9597689991)) (node (lf 105015777091751) (lf 1071971067906097164) (lf 105015777091751) (lf 105015777091751)) (lf 16443613413) (lf 3490127)) (node (node (lf 1237139) (lf 7084369473998944649260) (lf 1237139) (lf 1237139)) (node (lf 9371810785588751548574) (lf 8707628904894762926116) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1067481769849749676) (lf 116561319952468)) (node (node (lf 95119098552453) (lf 7822347334334842257472) (lf 95119098552453) (lf 95119098552453)) (node (lf 130306155323589) (lf 8560118010396182773810) (lf 130306155323589) (lf 130306155323589)) (lf 17114783927) (lf 1080976071694614604)) (node (node (lf 26941055131685) (lf 1062924286098276360) (lf 26941055131685) (lf 26941055131685)) (lf 2023575) (lf 3375385) (lf 918839886764146752))) (node (node (node (lf 92918464454789) (lf 7600878300367170224158) (lf 92918464454789) (lf 92918464454789)) (node (lf 35737953558553) (lf 1062952875682791438) (lf 35737953558553) (lf 35737953558553)) (lf 9076870068535266164902) (lf 3228009)) (node (node (lf 819742003734659206) (lf 8855337969871575646252) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55530505183301) (lf 828753594659766310) (lf 55530505183301) (lf 55530505183301)) (lf 1974385) (lf 139651063988248)) (node (node (lf 127005875314855) (lf 950349690455752712) (lf 127005875314855) (lf 127005875314855)) (node (lf 1071970524325265550) (lf 882809993186279486) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1007675) (lf 113259361976344)) (node (node (lf 129753983303844) (lf 1153051256106614792) (lf 129753983303844) (lf 129753983303844)) (lf 2056403) (lf 3162407) (lf 1144046256412147824)))) (node (node (node (node (lf 1204357) (lf 927841584031383576) (lf 1204357) (lf 1204357)) (node (lf 35737416605737) (lf 1062939679260966924) (lf 35737416605737) (lf 35737416605737)) (lf 876647) (lf 3522871)) (node (node (lf 9887797121270128132100) (lf 7600977379558972555294) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7010609527555859234970) (lf 103366442352696) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7449976939) (lf 3416479)) (node (node (lf 12617777306) (lf 9371846809433940754486) (lf 12617777306) (lf 12617777306)) (node (lf 57729259970569) (lf 8781505956480817807402) (lf 57729259970569) (lf 57729259970569)) (lf 141303419363537) (lf 864791194952532022)) (node (node (lf 31339370061833) (lf 103363219914760) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027399313) (lf 140753327587436) (lf 14027399313) (lf 14027399313)) (lf 141304358985967) (lf 954855489643642920))) (node (node (node (lf 2483134469) (lf 1080973869248479256) (lf 2483134469) (lf 2483134469)) (node (lf 1089973376620322978) (lf 17180262412) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 7315726437) (lf 3408201)) (node (node (lf 113810124955783) (lf 9371720700947792756776) (lf 113810124955783) (lf 113810124955783)) (node (lf 69823216672799) (lf 1071984265401319528) (lf 69823216672799) (lf 69823216672799)) (lf 7315693645) (lf 86871082819614)) (node (node (lf 1319057) (lf 9371873833230728282170) (lf 1319057) (lf 1319057)) (node (lf 13893214411) (lf 1044949469739221040) (lf 13893214411) (lf 13893214411)) (lf 134706416615636) (lf 918841539252813888)) (node (node (lf 10994520700901422022666) (lf 8781388844198808289288) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 729111) (lf 3178761) (lf 927841588460765238))) (node (node (node (lf 10134610055) (lf 6715389548831227346974) (lf 10134610055) (lf 10134610055)) (node (lf 135802102669479) (lf 738678309348737038) (lf 135802102669479) (lf 135802102669479)) (lf 16443547813) (lf 3424597)) (node (node (lf 1745043) (lf 9371765739143089799212) (lf 1745043) (lf 1745043)) (node (lf 175926223028280) (lf 1062939679261065252) (lf 175926223028280) (lf 175926223028280)) (lf 69826572574799) (lf 107212987154456)) (node (node (lf 8412490009117514285188) (lf 9371900858127027437632) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 129756332400836) (lf 855787295641944120) (lf 129756332400836) (lf 129756332400836)) (lf 17249001657) (lf 954876383787122766)) (node (node (lf 59926403964965) (lf 1153022668803866632) (lf 59926403964965) (lf 59926403964965)) (lf 5973286937) (lf 3490073) (lf 1144019868133081152))) (node (node (node (lf 900799099506311300) (lf 7379535385880762466334) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3825541145) (lf 747687708834709540) (lf 3825541145) (lf 3825541145)) (lf 108807456308923179341512744) (lf 3244397)) (node (node (lf 1261056277933662230) (lf 9371864818334892130348) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 7822338331541218279556) (lf 8560118003799113007142) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 62129856913489) (lf 878307491057238046)) (node (node (lf 26940786663461) (lf 129756533358700) (lf 26940786663461) (lf 26940786663461)) (node (lf 62127843434569) (lf 1071961177536184382) (lf 62127843434569) (lf 62127843434569)) (lf 17114816699) (lf 756691608480841758)) (node (node (lf 12819194023) (lf 103363622584332) (lf 12819194023) (lf 12819194023)) (lf 2056347) (lf 3326247) (lf 918821190502694936)))) (node (node (node (node (lf 1335431) (lf 918836583665713176) (lf 1335431) (lf 1335431)) (node (lf 1369129474381414440) (lf 140748628738060) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 1925349) (lf 3350935)) (node (node (lf 1216014781350232070) (lf 7822347315643144585246) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 12685107373) (lf 107764757299268) (lf 12685107373) (lf 12685107373)) (lf 16846266603) (lf 3539325)) (node (node (lf 10551960982613777399822) (lf 9372026953419035902006) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 110514274869385) (lf 855785088431358000) (lf 110514274869385) (lf 110514274869385)) (lf 141303419314385) (lf 1080971125167358006)) (node (node (lf 92919941079177) (lf 6124958618387998687240) (lf 92919941079177) (lf 92919941079177)) (node (lf 696403) (lf 8781587035567761784900) (lf 696403) (lf 696403)) (lf 1153061708850118846) (lf 837764098355052588))) (node (node (node (lf 11074084997) (lf 1080976068271767576) (lf 11074084997) (lf 11074084997)) (node (lf 169332575764530) (lf 107764756545548) (lf 169332575764530) (lf 169332575764530)) (lf 7852630117) (lf 3375437)) (node (node (lf 88520417992841) (lf 7527136365566029725736) (lf 88520417992841) (lf 88520417992841)) (node (lf 105015911309471) (lf 6789149506826970382372) (lf 105015911309471) (lf 105015911309471)) (lf 130307900154029) (lf 100066498052150)) (node (node (lf 352291) (lf 7527172407557188288576) (lf 352291) (lf 352291)) (node (lf 8634004080183119200394) (lf 1062977062656868400) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8523800631) (lf 1080969474624847936)) (node (node (lf 12550774955) (lf 846767998537875464) (lf 12550774955) (lf 12550774955)) (lf 974919) (lf 3326217) (lf 864793392700719162))) (node (node (node (lf 1122313) (lf 7527046288075924013086) (lf 1122313) (lf 1122313)) (node (lf 7010591510958326464662) (lf 7674584203072756809742) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7449927719) (lf 3490135)) (node (node (lf 2080579607) (lf 9371783753541599313964) (lf 2080579607) (lf 2080579607)) (node (lf 1153027620231151776) (lf 1044938478649671716) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 13503584177088541540430) (lf 107214866432024)) (node (node (lf 10846928731713944436742) (lf 9371873840927309676616) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 100948774286038799349235726) (lf 140750106329144) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17248886969) (lf 86871082516504)) (node (node (lf 59926672416781) (lf 1044938476770623496) (lf 59926672416781) (lf 59926672416781)) (lf 680011) (lf 3473695) (lf 1144024266179592264))) (node (node (node (lf 900812294115631236) (lf 8855274911780210950174) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 105565532897448) (lf 855774099891798052) (lf 105565532897448) (lf 105565532897448)) (lf 15638257865) (lf 3211631)) (node (node (lf 1269787) (lf 9371900847131911159852) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 1044938478783889446) (lf 1630279) (lf 1630279)) (lf 62129722695729) (lf 1080953531370700830)) (node (node (lf 31339370061863) (lf 116011227922480) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912858316945) (lf 1062957276816310340) (lf 114912858316945) (lf 114912858316945)) (lf 1711434936395595868) (lf 864777999537930270)) (node (node (lf 16040583339) (lf 10737811468) (lf 16040583339) (lf 16040583339)) (lf 761933) (lf 3309867) (lf 864783491727163416)))) (node (node (node (node (lf 1597579) (lf 900825483422728216) (lf 1597579) (lf 1597579)) (node (lf 1369155863667154984) (lf 1062942977795899404) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 1925351) (lf 3473729)) (node (node (lf 87420906365063) (lf 9371900839435329765406) (lf 87420906365063) (lf 87420906365063)) (node (lf 35738356244511) (lf 130854501482606) (lf 35738356244511) (lf 35738356244511)) (lf 16040943819) (lf 3441023)) (node (node (lf 720663361889681550) (lf 7822284280641524072506) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 128107132035209) (lf 114361826410544) (lf 128107132035209) (lf 128107132035209)) (lf 1153054011731804368) (lf 900827140340645946)) (node (node (lf 128105521160357) (lf 936836692550746120) (lf 128105521160357) (lf 128105521160357)) (node (lf 1728659) (lf 1153049061915164752) (lf 1728659) (lf 1728659)) (lf 2105585) (lf 927836090902626348))) (node (node (node (lf 13221798021) (lf 1080980466318344216) (lf 13221798021) (lf 13221798021)) (node (lf 93696104730989123407855638) (lf 130854501072908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906709733) (lf 3359055)) (node (node (lf 87970662170760) (lf 8855337967672552390696) (lf 87970662170760) (lf 87970662170760)) (node (lf 12819292319) (lf 1153012775078117412) (lf 12819292319) (lf 12819292319)) (lf 1080994218402152652) (lf 107215269789760)) (node (node (lf 1466531) (lf 7600977398250670227520) (lf 1466531) (lf 1466531)) (node (lf 59928551661581) (lf 140753326932016) (lf 59928551661581) (lf 59928551661581)) (lf 2023607) (lf 1080973869248479267)) (node (node (lf 12550758539) (lf 103363220209672) (lf 12550758539) (lf 12550758539)) (lf 1728711) (lf 3293453) (lf 954865385248292922))) (node (node (node (lf 9740205152083657170950) (lf 9371720695450234617886) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 9076653868811560468630) (lf 103363622862862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040911047) (lf 3318163)) (node (node (lf 12282159251) (lf 8855301941074556616748) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 7674728330355460833316) (lf 1630403) (lf 1630403)) (lf 17114718443) (lf 112163272884248)) (node (node (lf 12282306727) (lf 9371900864724097204300) (lf 12282306727) (lf 12282306727)) (node (lf 1071971074416656582) (lf 8707746009480191049784) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 140753999036600) (lf 102264245534744)) (node (node (lf 130304812884139) (lf 8781505937789120135176) (lf 130304812884139) (lf 130304812884139)) (lf 614427) (lf 3195173) (lf 1080977169931173966))) (node (node (node (lf 2885804043) (lf 7600923336363444011038) (lf 2885804043) (lf 2885804043)) (node (lf 11585104751532957843482) (lf 93469226172458) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 15638241481) (lf 3482023)) (node (node (lf 1269907) (lf 7600896327959819272246) (lf 1269907) (lf 1269907)) (node (lf 13490512007) (lf 828755793683021866) (lf 13490512007) (lf 13490512007)) (lf 13577312605488510992432) (lf 878301994438541356)) (node (node (lf 57728185999399) (lf 129754989428819) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027448465) (lf 1062963873886077008) (lf 14027448465) (lf 14027448465)) (lf 1711434936395595868) (lf 954849992085504030)) (node (node (lf 16040386703) (lf 747687700647411724) (lf 16040386703) (lf 16040386703)) (lf 17248690337) (lf 3244337) (lf 900814488306286616))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144008871808172056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130854635782286) (lf 882795691481792524) (lf 130854635782286) (lf 130854635782286)) (lf 17181573280) (lf 3424565)) (node (node (lf 1207006482449645572) (lf 7600959365160463040542) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 105015911211163) (lf 130852622024752) (lf 105015911211163) (lf 105015911211163)) (lf 15638012073) (lf 3219847)) (node (node (lf 1319067) (lf 7822284278442500816950) (lf 1319067) (lf 1319067)) (node (lf 1646665) (lf 936852087995236394) (lf 1646665) (lf 1646665)) (lf 132507192107217) (lf 1080971124496269356)) (node (node (lf 31338833158153) (lf 639585914816921608) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027432081) (lf 140753059151976) (lf 14027432081) (lf 14027432081)) (lf 14093884496544365527102) (lf 864783497096069160))) (node (node (node (lf 872488965) (lf 1144019866924613656) (lf 872488965) (lf 872488965)) (node (lf 133603213631667) (lf 114354578391052) (lf 133603213631667) (lf 133603213631667)) (lf 1925283) (lf 3227973)) (node (node (lf 113810124955787) (lf 7527046293573482151976) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638576148511) (lf 1062957274937262148) (lf 34638576148511) (lf 34638576148511)) (lf 7584194637) (lf 13087408152)) (node (node (lf 1319071) (lf 8855355991966666555450) (lf 1319071) (lf 1319071)) (node (lf 1044949476249731208) (lf 936856480001851440) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 958549) (lf 1144021520219095098)) (node (node (lf 8560118005452542083208) (lf 846766899026231304) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 134154714497220) (lf 1153052362060709992) (lf 134154714497220) (lf 134154714497220)) (lf 3350935) (lf 864791193677463606))) (node (node (node (lf 10134560903) (lf 7084306415907579953182) (lf 10134560903) (lf 10134560903)) (node (lf 105015777091735) (lf 140753058463756) (lf 105015777091735) (lf 105015777091735)) (lf 15906676933) (lf 3539279)) (node (node (lf 1269907) (lf 7379517379178834346028) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 828752495148138532) (lf 1581121) (lf 1581121)) (lf 1080994217999302828) (lf 131954482741360)) (node (node (lf 125905692598437) (lf 8855365002464456196160) (lf 125905692598437) (lf 125905692598437)) (node (lf 114362968260804) (lf 1071960077353467954) (lf 114362968260804) (lf 114362968260804)) (lf 16577781943) (lf 1080976073842098252)) (node (node (lf 26941055131661) (lf 140746615554056) (lf 26941055131661) (lf 26941055131661)) (lf 135254024700054) (lf 3408153) (lf 927847086018904128))) (node (node (node (lf 110510650499205) (lf 8855256897381701435422) (lf 110510650499205) (lf 110510650499205)) (node (lf 31339772715033) (lf 140750105985038) (lf 31339772715033) (lf 31339772715033)) (lf 1908841) (lf 3309929)) (node (node (lf 31337759301641) (lf 9371846803936382615596) (lf 31337759301641) (lf 31337759301641)) (node (lf 97926681079912863791333380) (lf 103365233475622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129856946281) (lf 774708756708950046)) (node (node (lf 12282290311) (lf 1044951121154342920) (lf 12282290311) (lf 12282290311)) (node (lf 1712209) (lf 936853188714823742) (lf 1712209) (lf 1712209)) (lf 8523833403) (lf 116557896908824)) (node (node (lf 129754989961386) (lf 738668406630367244) (lf 129754989961386) (lf 129754989961386)) (lf 1728667) (lf 3211559) (lf 774706000279355416)))) (node (node (node (node (lf 1597573) (lf 1080963973643681816) (lf 1597573) (lf 1597573)) (node (lf 62125695672361) (lf 1071946878649925644) (lf 62125695672361) (lf 62125695672361)) (lf 843843) (lf 3359035)) (node (node (lf 1207006484530044932) (lf 7822338308443889827870) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 9224227824150620029098) (lf 855785095008075832) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7315742763) (lf 3441021)) (node (node (lf 1302559) (lf 7822338321638029361206) (lf 1302559) (lf 1302559)) (node (lf 57729796874249) (lf 1153051258388316202) (lf 57729796874249) (lf 57729796874249)) (lf 141303419347177) (lf 918841538581725238)) (node (node (lf 57728186064937) (lf 882780298318807048) (lf 57728186064937) (lf 57728186064937)) (node (lf 132505178546321) (lf 140753461805166) (lf 132505178546321) (lf 132505178546321)) (lf 1153061709118619886) (lf 1080956279210246184))) (node (node (node (lf 4630618117) (lf 1144024264971190296) (lf 4630618117) (lf 4630618117)) (node (lf 1089973376418857106) (lf 140749434142732) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 7852597349) (lf 3457353)) (node (node (lf 13892706439) (lf 7084369471799921393704) (lf 13892706439) (lf 13892706439)) (node (lf 12953575611) (lf 1071986464424575084) (lf 12953575611) (lf 12953575611)) (lf 7315497005) (lf 107212988088350)) (node (node (lf 1581217) (lf 8855392020763685584954) (lf 1581217) (lf 1581217)) (node (lf 15772262603) (lf 1062963868517138480) (lf 15772262603) (lf 15772262603)) (lf 2023543) (lf 927847087293972544)) (node (node (lf 10994736881380184383522) (lf 1153011673687425032) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 974931) (lf 3211529) (lf 954863186225037366))) (node (node (node (lf 11208351879) (lf 6862963501421172195358) (lf 11208351879) (lf 11208351879)) (node (lf 100617327796375) (lf 1071944681774759950) (lf 100617327796375) (lf 100617327796375)) (lf 15369543845) (lf 3473749)) (node (node (lf 1745029) (lf 7379535393577343860780) (lf 1745029) (lf 1745029)) (node (lf 175926223028272) (lf 140748494602276) (lf 175926223028272) (lf 175926223028272)) (lf 13503584177088541573222) (lf 107213658325016)) (node (node (lf 1026913085091496068) (lf 9372026958916594040896) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1695823) (lf 936852088934760504) (lf 1695823) (lf 1695823)) (lf 17248985321) (lf 1144027568137027662)) (node (node (lf 59926403964941) (lf 855787292420718600) (lf 59926403964941) (lf 59926403964941)) (lf 761931) (lf 3522841) (lf 918844284810657864))) (node (node (node (lf 7379454313395251101828) (lf 7527109338470707314718) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35737953443865) (lf 765702107344224292) (lf 35737953443865) (lf 35737953443865)) (lf 13282160193960348811304) (lf 3309933)) (node (node (lf 10330573028832560988168) (lf 7822347323339725979692) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8412634141899923931268) (lf 1153022670817132582) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129856913457) (lf 918841536971112478)) (node (node (lf 31338833174565) (lf 1044951123033391140) (lf 31338833174565) (lf 31338833174565)) (node (lf 62127843418185) (lf 140750240579646) (lf 62127843418185) (lf 62127843418185)) (lf 16846315707) (lf 774706006990356510)) (node (node (lf 11476983951) (lf 1071934784021839884) (lf 11476983951) (lf 11476983951)) (lf 137453047988378) (lf 3162411) (lf 927828389891653656)))) (node (node (node (node (lf 1597575) (lf 927843783054671896) (lf 1597575) (lf 1597575)) (node (lf 11216124835161333661736) (lf 93461709930508) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1990885) (lf 3375425)) (node (node (lf 1216014782356905994) (lf 8855364983772758523934) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 105565801365676) (lf 114361827065936) (lf 105565801365676) (lf 105565801365676)) (lf 15906726091) (lf 3359103)) (node (node (lf 10551960982613777367054) (lf 7379562422871689527354) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 114912455614601) (lf 1044936275599491120) (lf 114912455614601) (lf 114912455614601)) (lf 1153054011731837160) (lf 1144021519950659638)) (node (node (lf 128104447402149) (lf 846754804398145544) (lf 128104447402149) (lf 128104447402149)) (node (lf 1745107) (lf 1153051260133146692) (lf 1745107) (lf 1745107)) (lf 17249067249) (lf 864785696119324716))) (node (node (node (lf 13221568645) (lf 1144026463994478616) (lf 13221568645) (lf 13221568645)) (node (lf 169332575764516) (lf 114361826410508) (lf 169332575764516) (lf 169332575764516)) (lf 7315693637) (lf 3391821)) (node (node (lf 114908697059465) (lf 7600923341861002149928) (lf 114908697059465) (lf 114908697059465)) (node (lf 140200551866551) (lf 846768000416923684) (lf 140200551866551) (lf 140200551866551)) (lf 132507057823917) (lf 107214598701110)) (node (node (lf 1351843) (lf 7600959383852160712768) (lf 1351843) (lf 1351843)) (node (lf 1679437) (lf 1071984262045827120) (lf 1679437) (lf 1679437)) (lf 2023667) (lf 1080971125838446656)) (node (node (lf 11611234443) (lf 8560036922513145774088) (lf 11611234443) (lf 11611234443)) (lf 581655) (lf 3178765) (lf 900822189719748666))) (node (node (node (lf 40134926082057) (lf 7600833264370896437278) (lf 40134926082057) (lf 40134926082057)) (node (lf 9076653869361651925158) (lf 8781388847497343172622) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7986798631) (lf 3359067)) (node (node (lf 3691192343) (lf 7379562415175108132908) (lf 3691192343) (lf 3691192343)) (node (lf 1153027620096901280) (lf 1062952877159186468) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 140203907735787) (lf 107215269134360)) (node (node (lf 10847144912192706764834) (lf 9371900862525073948744) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 100949364644900102929465358) (lf 8560145035292481929272) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140753999134952) (lf 92368640737304)) (node (node (lf 59926403915789) (lf 1062952875280138248) (lf 59926403915789) (lf 59926403915789)) (lf 1007699) (lf 3490079) (lf 927853683088670796))) (node (node (node (lf 1138699) (lf 9371783745845017919518) (lf 1138699) (lf 1138699)) (node (lf 1531963) (lf 882795697656070180) (lf 1531963) (lf 1531963)) (lf 15638257833) (lf 3342703)) (node (node (lf 2080595987) (lf 9372026947921477763116) (lf 2080595987) (lf 2080595987)) (node (lf 5302198343) (lf 1062952877293404198) (lf 5302198343) (lf 5302198343)) (lf 62129722499121) (lf 1080971123556745246)) (node (node (lf 26940786663433) (lf 129749620514864) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448521) (lf 1071964476071067716) (lf 14027448521) (lf 14027448521)) (lf 208915397509228) (lf 900806796556959774)) (node (node (lf 16040419471) (lf 101165807632396) (lf 16040419471) (lf 16040419471)) (lf 778319) (lf 3326251) (lf 819749693805658136)))) (node (node (node (node (lf 1335443) (lf 918839882200645656) (lf 1335443) (lf 1335443)) (node (lf 11216124835161333661736) (lf 140748897206284) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1990887) (lf 3506497)) (node (node (lf 9731956871) (lf 9372026940224896368670) (lf 9731956871) (lf 9731956871)) (node (lf 69823350956091) (lf 134153036365940) (lf 69823350956091) (lf 69823350956091)) (lf 16040943787) (lf 3473791)) (node (node (lf 855771900802187414) (lf 8855301948771138011194) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1044949476249747652) (lf 127555966140464) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16443662515) (lf 918841538850160698)) (node (node (lf 128104447385737) (lf 1062937482117349384) (lf 128104447385737) (lf 128104447385737)) (node (lf 102762974726248130400632900) (lf 8781713142954398154832) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2105537) (lf 954857688666898476))) (node (node (node (lf 1006706695) (lf 1144030862041055256) (lf 1006706695) (lf 1006706695)) (node (lf 93696104730989123407757334) (lf 17181409292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16443580645) (lf 3408207)) (node (node (lf 114358941237384) (lf 8855355982071061905448) (lf 114358941237384) (lf 114358941237384)) (node (lf 17114325175) (lf 765702099828031524) (lf 17114325175) (lf 17114325175)) (lf 1080994218402152620) (lf 109964250185800)) (node (node (lf 1351717) (lf 7822338327135587500096) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947140) (lf 140753461166128) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17114783987) (lf 1080973869248479299)) (node (node (lf 15772115115) (lf 882780298319101960) (lf 15772115115) (lf 15772115115)) (lf 2023635) (lf 3326221) (lf 1080966174814896186))) (node (node (node (lf 9740205152083657170948) (lf 6863008537417445982238) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1515577) (lf 1062927584633159694) (lf 1515577) (lf 1515577)) (lf 16040911015) (lf 3514795)) (node (node (lf 10671546503) (lf 9371810775139363586092) (lf 10671546503) (lf 10671546503)) (node (lf 1663171) (lf 8781532974780047196196) (lf 1663171) (lf 1663171)) (lf 17114718439) (lf 113262784528408)) (node (node (lf 11342766215) (lf 9372026965513663807564) (lf 11342766215) (lf 11342766215)) (node (lf 936862535504150670) (lf 8707800052675719594040) (lf 936862535504150670) (lf 936862535504150670)) (lf 140753864818872) (lf 105562780467224)) (node (node (lf 130304812884133) (lf 1153025967338799112) (lf 130304812884133) (lf 130304812884133)) (lf 1007643) (lf 3227941) (lf 1144027564714475598))) (node (node (node (lf 11476787339) (lf 7822284265248361283614) (lf 11476787339) (lf 11476787339)) (node (lf 105016045559979) (lf 1062942981286101034) (lf 105016045559979) (lf 105016045559979)) (lf 15638241449) (lf 3506545)) (node (node (lf 1269899) (lf 8855274924974350483510) (lf 1269899) (lf 1269899)) (node (lf 15503843527) (lf 103365501911082) (lf 15503843527) (lf 15503843527)) (lf 13577312605488510795824) (lf 864785697394393132)) (node (node (lf 57727112241161) (lf 17181409363) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027432137) (lf 1071971073140834384) (lf 14027432137) (lf 14027432137)) (lf 208914994790492) (lf 1080950781652107294)) (node (node (lf 16040583311) (lf 765702099425329164) (lf 16040583311) (lf 16040583311)) (lf 2097360) (lf 3309873) (lf 918828887084204056))))))
set_option maxRecDepth 524288 in
private def p19846 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x70609d81c0845f04f4117422b827a08aa116c13d045914fe29f861e880b04b4202431386261674631879686271fec32288dd0f2e04b46318c8b07f210041b38c3117ba0df446c88d711b60f3402b84690625325626184a71521324e2538ab086930cb41a44c918142041415c81250241323e17c83c68c5718442e9431385ee0cac26683130c560d4a646c37f0801322e2cc88de8c771a4c32f863a991318f43494c878886122261cc56d187132163258310813b026404e802299070fec06a8112990322ac0784c7f8c2e0b3a63ec3cd01e117262e486830c360b3263dc3ab177131e602b879898ef159c1fc82a90a6a1612614c2c1185118ae1d6862a87430e541d04c6598ca0b42639c2f706252eb629c85588ca30354076462f87f60ab45d645cb8c5e172a31ec65f0ca10eb634c863c81e7084c3d040e981e60eb40744c6d8aae187c23c4c6581da22ac30d43a7872e0e9a33dc67d0cf51e0e1fd878298bb0a7406a82cd185e3112627cc470c3130ae15588ad87f222b25dcc3f9189d095e2668a9c84ab09541e28256915b2ee408942b7856e30aa34bc697059d18463468610914b0e54171839e89bb13742a1c53f0a8610aa451c3df1769188e1c583fe8c43188c31048a18d3e190e33e864290870fec15688a4880b0e44202464598ba310c4518c6d115a228442182a50c8a3192450cc73114231d609382bc98e7317463688ad1886228c63282a30c8931c613582cc857b038415e8bae98d702940114c4d8ac62ed21c2c38507fd22962b188a51759176631185d898630e1c2004bbd8d061724076460b8d06182a455c6830b9122a629d853708551746166856701f2185c34c85d0914f159c63588a5976e2ed23c1cc3102251a2e346868b0af51916200878306ce16744558c6d115a0fe41be8bdd070e22a445288a7177a0bdc1958644985b0a8c6268c508d2f30b434b4c6f8ad615a4215461f873615a429145d78bae187c1674c6d8b3231921d3c2e9074d31ae06c8c4498d310f425f4c67872e0e9a632c78318c704b420144d781aa311203ac4d90b2901ce039800900e911e623c84d69833116421e8c1898c3088c5a44c5f8a5214ac26fc4dd09be10aa62ec12d0f05316e2cc840298b32a341648a80987715942bc423d84c608f22e8c3f90ba21a5c61d4bdb81be2f6a62bc1030132047261fc3cb072a30fa306c6230c19187e32f861e98ab12042ae4c538d321a5a628c3f90a6a0a8c2c24bb587f214d41568584856b0ad40708bb4988704bc6214c4f8b0a313634b86990c2e0b32625c0f90aca0fec06c8223054e09ec308868d0ba6044a624c2b9052d311e346868a988b0fec14e80f9022530de1ca8c369887167c201464b8c961a34316464d8d061932620c3f90ac6050c2c2868b0d1a1a6a61fc3a301da30f6325868d0b8d30ee08983b90b0930e615d859089af14e4239842b0ad6135c2c74c378af21a4c32f8651074530d613082cc9867197c2eb4a8984462a22618c2cd185f1744616c6990c2d050e2b18578806300c40a14bbd8b3a166445588ad099a158c2c345e586662ef2231c05b0bca1a142d6446188c611841e34c2b8ada30a62a285908b9b197c2e6499d933a274a338c13d0ce1309e02683c6984b14f4243855a8b7b17d432e85bd0109308e2f785da9843300c2ed499d8216267260fc2fd00452f8609e8be0983b01e40424c1b89ca12f260cc5030911305e2fe86658d0219922dcc493097d168634385b8800f16840034c158bca1a14609c5f90429304622484be981f13bc2354bab97f608722e7c137175516ae07885ab0b9d053e09b8443029d30362248c0b826e053a179c2db05e5014e02983c6981311642444c078b721a1c2fd414b826e052a602c5b701092f86064822a8ce303245f045a78b4e19c2601c6850bc906ce03d833d098e06ca600c137007a113c0a745e9826e113401c814e8b47168c2f245a58b4a17a25ffc48f035d2ff625e8497892a125c1f74bfb8bca1a142fc4bf981c6096a5fbc5f90431168e2d1866308d52fd603d81c7035917c634385f082a304dc0a84bf38bde16da5f8c2db007a113c1774bef85b600f422782f082af04cc0ab4bed826e110c0a545ef8d0a17ba5f5c49909812fa6198834897cf19bc5f2c65d0b792f8e2dd86278d02189a5f0c51f045d052609b81488fbb04dc01e844f029919b633685df8d02177a263c4b10bde1a1433544c38986105426347d78d3217423e8c7d10fae0dbc1b487dc8fa31f5c3e9836b0fa11f6609e80fd020208ba3ebc7d70fb20db43e74bdf8082114c0ac462f8cfa18ba5eec38d08012f6e04e8bd097b30e5c1e349ab82f205b44d54bd78b3a100a5eac013001203425e9c373065a0d7a5e8c0fb02392f3e24e84e2979b15c42b7842a9797040c0114bc9826e113c0a8449d893a126c1f74bc781fa03fc01144718d1a192a237c471081211ba5e2c10301050ede199836487670f7c1ee83b9076e0ecc2c28645899a1a841a985a98b5219125e1c3b9076616125e0c2f9065a0dc41af4bbf85f20d8a5dec2f906ee0d7a5ddc37f07fd2ee62c28bb78bae197c350428f89460fba146c28f07da0a325dac105023d2ece130829b044608f211ac22304692ec61508bac975f03ec08f4bad81b2044a5d5c03902a1281e0988142931f281c0168029131d281e50380271351) (ReplayFast.packedGroup 6 0x314c2c34d3788da196c2f64c23984606c269ac02f05b22f8c0434d338052281a336c4391a5e19b42584d3180f617c2697c02d140d17c624882190be206c2696c0431a59022610c8c07011134b62298d2b84322fec0ac4d2980f606c2693c49309790c6e18d8441006e0bc2692c43d088a155a691ca231592075c5904aad806e110418d82ee950f2abc54384f51559348605d83469363076c68d49a3934606140bc81911341268e4d1818b02e626c268ecd211649268e68e89a29a432b640e88a3e958734845618a1b039a2812561c1cf1585348651d8ad703962c2268fc17302f22b22571c37307fd2b0e0eb8ac294232b3c50881d515c534760bf8ab29a3711240a54d1999f2281a68bc1ef0349343609c8137034931ae080810c81bf34345d780fb0242033c06f8c6a9a2b0ccc0114d13813e02f25e5c0fb02190276686809c82472f1c086409d813a3434091812101be2f2a688c5430b29343e04d809f0045164e63784dd8b2213742c94105820a0482610c433140e30840ac462b8c5609ea686c0db175d342e0da81e69a1311b402d8d078b66199a1abc32b06ad34160da828c994f037c6534d0386de0cac5efc2f717bd0b560508120855f0abc16a4d01894e15942bd4cff81fa0cd41f74cfd87c21a4a67dc3f3187d33e62ef85ba99ef0f2c67ac3f30a4e236c326868f187533ce257857a99e333c467a8cf315fd33d60e281d1143533ce0e58a2299e32b2456181c7140933be06280e499db00e4675c44d02a133a6005801901a1339e05e809102310bce01d82f299cb04d40e2803099c72e445a4823315b1338606b80ec99bf03240684cdd9912050a666c3f31999336e03e81ac852306d4148460d8c1a1a8a2f8c5f10bf533662d384b098f331e4322448189020c7a666c0d70a4e333266bc389017d335662385d299a7002c03643a187920e82668cc470af1333e03f80229823126460844db86f6136c28e4ccd84c630fa665c2df07dd089622c8c6e82c705740b18255044a008a664c1670045331e2ae856b0ad2116421f842a998b31bc2c74cc382ba068a660cbe305b132fe243855c997b06fc1484c9381f2324a65dc44705dd040e08180a7023932e618283c691b3036446c4cb78aca195a65ac0d91967313429a83bb0d3932c618080af17a52eb62cc8bac834f05740d34caf85f20d72656c32b0cad32ae17b8c9a8157029405580229953165c29c855c8a4714e42c74227844e148a64fc5351949326623f842a992b113c17946638cc61964267411f8582047a649c2ab1905321664485748cab0fe406b85350caa1a842c14c3d86a622842c14bf98716100246fc0e117a1236e1f988da91bb00dc03648db8a4e0e8a46cc0f917f1235e022806c918b0b0c2b68590914730f4074485187be1612317c7d718a6228c31747fb8a8a0afc2c84797806601b2325c64b073d16a62d486928c9f0ab43278bb480cb01943cb40f181ae098c078433186620d1a380c2f706a91bfe222855a8cff111425f467d865e0fba032c06506ce04b433e84078b3a101a33ec065025a19e446c88dd06de2f7446b467781c619da33cc12d1861193e3508c33022d18e62ce83fe87430b8c1d0833f09f718e432743139142161a073c3f105c632141d040c786a613ec2d4867e80cb19f41be88db07220e1c46c838d025a0c4c3fd86ff0e02130c33c80d301ae0354462885104e2315c64a80e7193e018403280b70046031c08e467991ba129c1fa88d705ee0f341958c930b3219e446f80eb099a32642e24c939926237233cc2f70656166446f84cd06a618fc1d686370cf20cfc18684fa994f036c0114ca58ac61612651c0a10179328604880bc993f236446e84c3094e267a64ac8d9192a237233ec12d1862101c46c859d0cfa23722bec525094a15f25fcc567054e22b20b1c16317f132760138c1d17ca17fc10a4bc9807a2f2264dc32b06a532661d68352992f319c645c03b05dd2ffe61e83a097eb057412a4bdf899a0d4a554c5e117ca023a4d5c53d0ab51a6619f83db0af51a3617183a08d0f14942ba4685806601c2341c0e30d03012c1e342eb85d6319a33ec4c3094e2aa233bc0dd004519ce1b584a70cd30cfc1a983ad0c6906ce21b81b288f3165c23c40f3841a03ca018c43b006119860bb89aa8cbf05fc5ef465d826a2fd2173c13517fd04561fd811482ab04cc0aa4159826605620adc13302b506c609a81b0835b04d40d641af826a06ba16cc2d905cd0d561fb835487470e541d1439f872a0e7a2c2c3f90b0904661fd811882230fec088411787f6045a2c3c3f90b0d160e1fc85828b170fe42c5435987ee0d621a9c3f706a50d5e1fb835687c3197c1f046558cbe1952318c65f0c6116c634085b088231a1c20846258d0e18922eec6870bb918e633e863887771a0c1dd46078d06181a329c68d0ca518de34686368c0b1a3430246578d32195a307c6990c1d185630a86768cb7185433446298c2a18a22e1c65d0b8516ce32e85b2800f1a1400346598d0a19ca2e0c6850b811046330841087c3196c1f046578cae0f82329c65907c10eee32983ba8cab19541dd4c2b8ace03e46154c2581b2044e1fd81128b130fe42c44bb187f62ec230fc27118490bc616d82f08a470e6c291414d826e05320b4c13902d10cd616f833485db0b6c17642ef85b60bba182c2dd0609)) (q (ReplayFast.packedGroup 6 0x36b60578dac9877149461d4e4388fa11d46374e419c820aac14e89489c83246c152892c9aa32484266891e809b013467742eb8a560baa480c26b18b921a64808868996b04a46a842278a82089a346c3c90d19058e15981628247033c09141b387f232d209ac1350365162e1da858a9af703e462987d70ace35ea71fc2a5099a1622712c0d91c4938f628a850f069938ee17d831e99a30f7c66886189c7313646ba4e37890615722c4c7d718a6161c2c483df1af138d62b18261185938ce0f38c0d03c138c61708c66940b07545024e2f8a4e383a716c4430b9d38ae222852c9c53158c2bd4e278ac6161a6d6c32d1b59389629a88ac9997035408b4caf8732332a1b0c32d06c11906254857a86e30cb41b88cae87770dbc68184cd06560bdc3208c3d07ae0eea0d0c15d03410a9e47c82a71215112e01d844a9c4708441674e2183ae2a125fdc21917f6055230ac6150bd9351e14e8d469b570acc6d54e1f807205221aac0bd018602441b3835492030a944804e1d853a0a944924d4f91561942146c1771a9d04f609e813b051905a625c81ea809f013c0b44e1b888e111463345cb81de172c6394e1999aa15ea20ec41d097d385e31e81309c2b129451881cf03aa2bf2709c3f30e0d38461748346984f0ec408c405180a2309a6ddc389069936662538dba81e703cc6cc878e9bb30fd42538dd89c1f12a41e84e0d867e37ac2ba45d78bae044a655c3691955382e2d28d4286630ba41988dd29c130dcc2004dd3819e374c6c84e078ec20db43b24db9870e36e2702c0d519f513fe10884fe8d330fd434c4e0384260b4247cc2ad11f137ce6f982ca9c030acc1484cf387ea33ca6ffc3f51875128e2d285ba86ef0ddc1ff433589460cd26fec12d1aa137ee1508dda9bf304b46aa4c1f85ba307a6fbcc4707a137d610882d08a8b16842d740758a8a0afc03a459b8b3601d26f9c4ef06a537c62cd837b07fd37be32985d29bdb166c3114deb85c237a62928c669bcf0b8419f4de58a8a0afc2ca4de3838a2b626f0c5630aca24826efc32b072933261fa8cc89bbb197c02084629bb70fd42578dd9859a1e0c6ebc61907be1a2a1bcc379177d37561d78cb70d11374e33b8dc69b7b104c6de4b9b8852109416f8b9a992b00f464a4dd181ea320a6e7c0391815373601c8db09b97105420b8572819303241174dc986020e4a6e3c2fd17b1371624c81c09b8704dc09d81e09b83129c5af4dbf893212f26dec41d097936ee25788f69b730df419a425b907e0b8c41740dd84aa096c06e822e9b6f059c12d4db58aca158c499420182ba08026d9c417084612f265bc3fb196d36c622481509b5f11346054dad86020d926d5c1b5040d36a617c8bd89b4f06d41014cc98aca33ca259c4b308551c561048cc9040d1c4e389871500450bce22382f29b470fbc24e8da29b4b12bc1e84da389c20cd26aac101052a0432615c0d518552406150829d120121a66aa886910ed36861658d9f989e0f426ceca9307fa2d9a6cdc2130ead19d62088674967b365459e4d99842608443224b4f969e2a326cbc2a50f060f7c5dc4d95950a0ff45974b5f96be2a426c9cd8d1535364606680cf0045363e25383d09b1b2e341fe8b7c96bf2d8c1fe8b5e969f2d3c1fe8b548adb0aec2b6829182020a541484d8b838210540a84d8985ba0e641e34cff80320e7467f4d8781fe0ccc0414d85827a04e412c4869853a21a2325c69b0c2209ea1cac39507e2194a02fc64b0621017602e800100bd32de07c8cb6820b0ae40824d8386ee10026bec4a7095e216a6a8c37d08011a361f8868c90d30a6c14f88688cdb075c3364d2d82f234b267dc52719f534061fa8d008c9f036432740e78792039a68ac2a31aa132660e38d2898a300cc035444b8896326246dc56318a1047e070811e82630f2c46d4031826200c25edc12517b5184e13d86130c2230cc34d8d7c86c70d8c1b083011a29360617b8352986f1f5c1fd8565188a03e41d8865697bb04b45ee474780960c541824669865619a2339c32b07ea19ca16ac12501f60b52383c527186d1c0e38184a7095e1c1a381c74709521c0a6bfc2df05ba0df4051835e9aef0e1c1a34b9b8ae60fba5ccc2db05be0d2a4dbcb99165a13ac5cd4661934635dc3308abb030626da6bec0f91af70aac2c28d798772044a143c28707dd28c65108a31039228626bbc9a313862b2c0b88ae889030b6c16e84808e831d2c3a082e30ea135d62cb85229a4f349c25e84950b1d32161f98c85074535ce26484670a2d331e0ae82b304b532661d282f08aff11dc64c449b88b2126c21545778b3214e45d68595198e16421e8c57707a215fa27fc4a909fd35c62ec86a30b0d35be0ae82589a57010c695465f8266197a6b6c1f9034135ae07c8c829ad3110c0cf8d67806a05326acc1991ab1359614f886e9ac716cc2f04d31838e34c26b0c45f02d133260db8cc89abf1e046aec29d0f81356e153888291f30aac47c4d5988b601240b44d57891a12c246cc53511b1355615282a3053e217a67cccf90109354e15588ba90970a7c4254d51855a0aa44354d4f8082350a153c2a7124117762ee85fb043101f603e81b09a9b12440d84d4b89de11442364d498086350a6a3c2a51165351602181589a8711540ac4d4180fa17c269fc4e51a4d34f625a842a9a77010c22981589a73) (q (ReplayFast.packedGroup 6 0x1d0a26ac6df18861cc4344869518a6188446d87110a7a135472286f2918b0adc4628ae49caf0404162414f833e053a725c53d09ab03846c444d389a6103426a4e37853a24ca259c4b7096537ce24b8c6898a3129c1fa832b06d60e82510c5990aad19ce17b82e30ce528662478c989407288450181c5143115f62be8516985f13343be423d98ee1a7430582a90a6a08f258bc68318a12ac60b78b1691c314f413888e091cb14f424182710ab9238e6c881bd0152361a16ac2c305a908f606b8223047901d62cb807491c3167471b48cf98860192463c3f510a70dac25385631c5213343fec77d0d11028661780a117ae2392050cc2f0f3230bc0508c3111c1028661788e310a6395c3fe8c4300ca393405088cf118e34041328e4b0d29238e72b8c2f094e0fd427283370986310c0328ab10b32239c3b3837d1be6238a72bcc2f0f31384e0588104985f30bc6218d8308062f74646879b0f3a019470982bd0f2616640328e350f45384e1fa84a70ede316c3d18df39c7e36763448e288d2f1a5c2c34c2f97f22f743d049bb8252101a4d9c26b0ca1118609c813703450a4e00a801b01661ef2029c05308c1017e1e482e306d20bdc02f428f851e0a4a1d1c3f3074511ce29d84730ab926964dd89b302da2692576c02b185d2b9600b802101ca3622451caed030a2b922c8c26b11450e8e1e483a2844b14e42ca82250b2131f602b8c7c9a6f0f9c08642b1857e0ac413a4cf580660342663c24b049a331a312c43d0a0612fa255c17f08a60c3401584370c4a197c2558d368293070c0a44a7d83862f22537c4a5013927ce0e180350291168e22980430b45256e22980410b451d260e18dcc8b972aac1868aa681e303c44f981c513e103c60e881c714dd027604e80f103aa073c53e40f194fe071c542409d93ea27ec0e489f281330af43a481250e9603ec4898cf512ba033c04e8bdb021a20dc5ee84070ece32d44a9895f06ce256c6c88e4d01320bdc1e6829901ae09941638297036e02f45e28055065203c42e585c511560eb430d8df299eb20dc1e58c9119ea24a2663c16708c1028609480a0997f36745b74c7f8796384a636c12905692e561528588915b27841868b9487630ec41d788ac97871a6c2e985671786311248ac53d04e232fa433c8670d19028605088de92230a946bd8c7e921303e42eb48ff8a7231b2465c5390b2e11e42ab48678c920eb4655480f8a72166446247b18f62331c47f8c431212203c0968df91196395c43380d51b4624541528c31122209ac6ed4e57998e324447f4e4d814204126d1c12d18b534be14c80de998f331c43381271a5e316c48a4d2f98862424407826b0aca0a7c5dec2cd1772186c1dc83ab1779331e62189091202203a64dc37103fe2f02617c4311c99308e22a84911cad168e2d1815894d729ac534830d1331263e015898e97c710f425e4bb1891e1e3403d8c2296b703ec08f40f381e601943c3820f0f952afe5f1808c8fc70c3469a47c98f9229c23f0c1cf157d1076209841c8f9329f40e589f48f7b04e409d82048b1b16346d147af879a33823cfc50b08f11e3621c81d71a5d1df61d68c5319360ed42c14767825a1002362c52d0ab50b061608c430f91184e2b380f90556184a325c5670552088c3258c768d87057410242c185821df43c680f90d861ebc7358c2f17611b0e3b3879f0fc61e34160877d0d8a1b0c62e825f1cd11e7e3c682c10efa35ec30b8e450ecd0dee1bd86388f1b39cc3f18e670f7a39cc3f1856305821df415282b30f1a09c43b3826b1c8a331c5ad8b4d0c320f4c2ce8295188e1f84320879e8f1b1e3473987e30ac60b043be82a504d20b345dc861b07720eac45580ed0ecd331e66380d30f0609ac3b34e738f7a30e629c8599187139c633e842a993f0dcc1b042c1993e1ef416087af1cdf049c15a42c185821f8c2b18c2d0ecd39b62ce8d74993f31d464f4d75824e100a160cd75058239926bac5390b32231464f87bc88f311e42b48d74993f1ebc14d8e6d0fc6327c35186211cd539b63d7876718b6099462e81270ef939ae3d78e4984c23922734c2bf0aed380e1348e029ccf38d43d7485187562142732c0e1175d30b61328c2c9cc703140684c59887a157a549cc591525165629c859480fb123c03e44c183861302730c4b90699397e22a816d1a5539760ed8d689cb713ac6ab4e5989d2355a59cc02b1672016a2fbc5ed0bee395e0ac8005036133861328ce09cab036408b4e33824a2f42451c8a3026133461e98cd095d705c40c18aea9ac7276c1868b78973b002c03f8e329673358c01843df87be15ea599cb9d167213b45994b9d89e213bc5ce422d8a3e08b2729c03f1973009c02d46258862197c16c86250bcd303660681f303c1303601c8c0d03e6079a502ccb91409362e07d8cae998f14f41388cc688470a942b18587176e320a117c26b19f500660ec8281084608bc00c8d8a829f00d40a74e51830a34ba691c049032a01c2568cac715a205e455a412181f6048265cccb91a46074451d4cb983ae074c5114a0595ae2814691446188c232e211fc535047d096e12d88369c9f0e5c1cd852c975f049c5d74423801a002c14081d90382108c1174e4d861a0b6216bc1db1b6109ce13982d69c971884724c29b0599101e1c884069c8f149c383c70707563102722c2a518e1) (ReplayFast.packedGroup 6 0x72c1cc8a7903a227ea0e5ca711c4227d2053c3c3014d07160e281ca8df300d46b48ceb0abd075e37d86f88397072c3a981d70fc11d4e50081cd142d18ae2b380f9055618ac64943b79422074c0e88a48814f029c1db41cb838a2b3458081cb145112761df849d11511d462738d568e9f10dc01782d88e231c442d7474d8866062c503474b82fe1d060138ddc8e7729bc4fd8a7f039629e2123c247078d164e007859309c51cde2b4856b09be344213ccb6f04f22d22393c1390276080a13cc2791615155e21f852b0aad198e1318726846b098c11a443f888210fc633400d801a01ba235c42d091a198c23547338a722eb421f855c8e5b07f457c47299af23292393c22316811c8647988ef099a23d238fcc070431103e20781850306259a207c965032225ba099c1791a75001e02181331806001c2078d44894705e42518d3a885f1144217818f181d055e22a815680d700d40cd806a8daf110c36b46298c5216fc047471d98060a3238dc28d02ee3052236c43302e6114c236471789e2086238ac43d0a221222389c03f00b51c462d080868c2b11546a4861509a11c3e02183510e1735242f585c301291c0e185833b0f1212143e7414b8886065c0a546fd8386173a0e7cb211446073c57f46fb9c2a28c40e38b048df3385458c41c5838a07440ea81c71589071637c8a0d038a287237cc1c903a627fa37bc1d103aa25c2379cbf10bd2319a1e5c3cb19091bbe1cb83ee8dd70f244524289860e32ea143c289050d1ba650186e9158e071c56046e983a2072c57e40f181e21f22372c7a1094e1e6a02fc3f100bd1b660e88e50826b073c09a407d839201f236ac1db18211b4e29c8a208c4b124c31246d180aa263a35fc0351a450cd66bf800e8103020419a46b98f7a1c521ddc3f907751ac609280c089ab381c3b443a187e20e8209ac48f0269120615288f8844f15bc11344218872281a1ccc1d303aa27c20bec42107322b440ba817d1595108621088a3030206245744421956a2acc0c78aba873305b40b98ab082e327340b88ad287172a1c1c584eb09de2aaa1c5ca8509ce2a0a190ca070812351212bc1b7178900761cc8b9a801f120412b800f0dd6135421086f718721be426687430ac200743b386791bf20d9c37786e90efa1a24679401d801e1204357400f801e00741908c4318721cea190c01d001e1354621838b0b3a1cdc35e86b105b60b7c16e836706d60db4200872d06421ca2358c4cd0ac60b6c358873318ce149433c8df90e5a01943be86891b491ac65ee86790e523144396438b98c6310c00786bc803b003c12b8c430e35003e12b800f003a1c9c2cc8c630d710076007801d071630e436586b10db21d2a358c6e509ca0b6c2128419066e1d9c1c686b118ce12f4631812d0aa2129c1358a908d630cdc27282db0e821b4c0968df90e062a9a1c5c6f3056e1d4c20286ca801f1b4400e825709aa003c00b86b10daa1c941c2838b11c21c7c38e86fb00e20da402b86b907222672358c01d0d620a94159874d0da604b433c8df90e062a8a358c6d1003a0a9400780170d8e1a9c2ce838b11c201b435f86b100ae0acc4ef46d189aa1b443538e3f0c2e3912368c4d504ae0a943b38367099a16042b185870d361a7c623867b09fe1bf421186d51bf21b4237ec39901ea0f4c3888b9a86433484190401d84ae13540078021003a005c390870b0e9e1c4c61c8717054a13342b185870d36311c35b8df90cf21bf4679870e8e9f1adc3a6c3910ecd1c8624082570e421d3439382a10732236c3508c33173603d4612474d8a722b92390cc39090238d457286e505b633343a88c670a92318c36547119bf21d9c33c83910e0615ea359c0d504d639146cb861b0756353a240c1270e221204725825709aa1ae435b880f0d961acc5eb86c68d67236c34f867b099a355420086b306ce13fa388c48118861af2240c1251c9a1202376c26b01d11b8e26685350b051b762348c728db30b6c16f8d768daf06746e746d385b60b7c21284191aee12f2367cb0b164a07245c6458b871239821cacced18cd095e12b8395188609dc24086ec825304a4618439584ae13542c58c4307291b362668672872b0fdc07c832b0dae1af41ca85d31926368c39d439587ea159416d8c47072a1ccc61d8c668b17095c2c58c430cf21af22c5cc430e5910a62ec86a30baa190c26682ab0b160d6212bc6cd085203e412b84d50d9e1b4c572853910861b92367c6cf0dba19e435346cf884a106419b832b07ea1b3c37184bd10a6340425386e50d1216644c28cb68d9f1a9c14e80f90e22034c00780170b3a0e2c47083910db21b3c038836912121e0c0c689e28de716642ce87528d9b09dc240c39901f635d42cc8b9a8853095c36643b1853e1cc21c5c38b0901095e1cc82770e4213545cd80f508521d342b283f704ae0cac1fa885307621bdc210c59d0de50ec614f8bc30762194a12bc39904ee1c8426a8b9b08521d34212842112021bbc1c284e30dee041c0848256870b16741c2474d92021be2214c4290e4209dc21285731b151cc62b384cd0b0d1c8648086df0b321bce63186ae8dbf16646ba44d589aa1d3c2cc8539118a1c8436f8c430e6235d43794743820232ba379c9010de51c4629e8d8889ab1b7c2b184d518fe1d3226ac56305b6319c29284d50af20f441fa84a51732)))) (q (q (ReplayFast.packedGroup 6 0x12940f3461583ea07b45c78af9091a1852139c12f04e51b7606a8dda82b70a9c0ad46ad98062fda2c2cd2d15f111e66b18b8688d72de45188a3e854f049c550415b82b6310c153445784ca3172153c4050c460a9c235847908ae238403989db16122dbc2c289010f6e015c3c245858eba1dac3ab86ad1221115e311840511c2115a23cc623080a238403989db0eaa1ddc02b876c854f11ac4f182a70b0911ae3118405154237c426c800f0b2a0a64235829308f2232c65486dd0a4a097c2528d9f059911ae39284d90b2a0a645c7858109ca1d7c391816b09062e1c369845108d614943da8d6b1bee174a392c4d90b2a0a646f887750ee6003c26c86ab0ef211e44658ca90a4a097c1668619188e37fa391c073154a276a356c53d0d5a2d5462a818d02ea060457446ad848a2be40bc816d02ee2e1c5418ad8854f0b141538b6e8d5303e4506458591060b144308d1516dd056e569815a8997340466a84d682b7318c0ad85850d521dfc26587788d531aa43568299053a1c9440c872301aa14e42bb84dd04be155c67d892e8d5b1efc5b78c4b0d591aa626586a88d5b0afc3d846a98d520a743dc46a996de1ee43b18c5d04ca0afc3d545858f8a132c3e5452f8fa20e4c5c044cb894e24245c6415b82b60ed60968aa082b72b4c0ad83b516022c62208c29f0ee50ed60ad83118eea1f34172c2ab0f69056e0ad8b6f058a0b94188877f076a257c42089331ad636d41fa8e18876b2e344c083b515a220645a0853d0d1234943eb8dd117f90ed641a8901124d0c464a0894f123e2b4444042e596de0b1411c815b164a14bc3ba82130f121de43c086ad0d521ddc3aa876d1682158c1b783cd02ba1a243498af918a618c42c28587076a14c429984ef0996055c18885e705ca1042297cb170a5e1f6c3e08ae50ed514be5c68981122a158c5a086890fae314c394858501ea14bc6928bfc922b1d8c48087b88f13084c1bb89150f22084c3c588c70f112c5e58b89431242209c572cae51ad52c5e3e28b170d122d061fa8e28962f35ec3da445780e6276c0ffcaa50ebd056e0ad8aff03fe115c2538b0488af129c43d41ff894e2bf20adcb2516de0b140ad877f0f9607fc4af8841126631746b5825f0ba614f42ac8c470a4a37fa0ffc7bf094a2c9407c8d7b0ace287430b86890c220b3413e825f035607240f3880511d630ac6ff852f0a4a15620adc2c5047213ac5c781ff03f607d45338af91616010c03e85f30b4a05540ad821308ae1dd43e687b518561d7a584cb09162e2c663b9829f0f012c5e55287ea96132c246a38e1d054a015c50d4b09954a209c1558812960b35944494b01854a357257fcb0115fe38dc4a74afd95fa250c14e89289603220444f829f10e92bfe15282ab123d2bf615282ab12312ba64ed8ad90d7e2be2572ccd51a012b4e0978aa095a30fd46bd8d9c959b03e46f74acb83e62dba563cbf31a992b1625484af12bd1286633834508010e6625085728507159c1cc869b1149072e6bd868881e30e5c0e180f103960a0c560ce1b12dd2aee2b18c7e956b05dc55e4aab83862aaa559c4a9095e20d2558c4a9095e2502555ca0519e2386c5f54aa7855a389221fcc97087e156a1abc4cd06ad2a963c380570f852a2e6a8891a950f0db41eac3cd0a6a0f5231ac36b0c690f5626682f707a92a0e0a789da94ff19dc6d44a79913e084442e4a7583e20712538ccbb03d528c619e8b8c942f08443f245d5942e1752510cc67192e2fc422081a486c70d741b14751885a1d420e6c1cd17611d36014874c8e9f0cf43a747338b321cca36cc4330db110a62b3842891ff165c47f4a1d85562f0a192cc1f0649286e40d829d0fe5285e3218700872b2f241ca4a11976e2292501ca0312c91cde1c48be88e030cac38044dd8e6e1372506c29d0bad280e1d78584940337ac6c749ff979a0a3c2154233954a29d41198a8a8e030da438049fb9c6a1ec24f1c2c510d22dba4efc4a710150e9e1cb8b1685d32eec1bf82e9074e14a42a78e3b072e0bac5e68e708cfb14ec4548bcd0cf9273624e845d179d263e1358bbc930b0e5c70d8bfc92e30d7c00741038536040a4b7c497097d259e0078d0e92cb0fdc656495d8a7614dc259405d88de341c02e44bb897634f2073c2f706d2039a49fcb6f05922d521a4c3730691137e270800f09bd0fb66378522823f30a41f6811e82c30584637445d88ba0f1a2e4c7b1020709942e48ce0815b040c05680228dbb14641fe85168d2f159c34b46338c360ee4640435786d60d5a2d5c6dd00ae16ac319490f894e1952343c6890d0d242629c8d251a4d23e62768b1e91e707dc05f488f896a06e40f348339066310c49f4833906625746d182c0906720cc71a890e906731d444786b3106523160f581e11c3636fa129c081050d0946128825300a51a2e12580528cab158c5da868b0d350f5661e83d50ca918d6266856307ea129c195877d0c6a1a2470648a585561cc236ec3cd00ae1b72451c08107dd214e4ed8ad903162e1a3f0c04108a634223e4cbab1a751ef660b821c8f430c343a5425d84ba2c2a3cdc5c30bfd1d4e5858de316490d7616e82df06ba003a375c3f10dd51bee5d5815687330fdc6ef425d838e28fa0e7c1cf04ba0e640e38a3a87332c2412ec1d50392286a114c22904b9083e01a8db083a305041078ac68397) (ReplayFast.packedGroup 6 0x204003805903c628fc0ad8b2503aa2e1c27a8337091a11443a8866b0cde169c60185ef0cb22f94300815915f205e40998c2302ae133c10b8a6716160a8c5654159806a020419b819502b2299c03c808a82b7001c592843b02b508560bc85a283c701640e9c14f000d056602282e682970c741454135970e03de51f802d15521b62049c48f19b217da02ccb8d164a01645c084f715b2074c21c8081066e28fc016808f039a16ec2df8b8f0bbe169c3c684b102da123c07b8af880fb123c263807c80b32e345928ad901020cdc51f805915f2024c5c384f5030a19b4246848f171e03de0f88b0a80b300b459281d30872020419b816d0842176c2f085e30bde2f942d38a1900b1024e003831d009206643424059983a396c09a4007964a020419b89db04a601640038093170228fc12e80f7170e0644187814b14ce07bc3a08af88297009c03c87111ca503de4ed8b2504a6016400381c301262e0412e814b15f203dc3128b8e81ef05dc0208081147e009c19b84f1051a179c2f58c030b4216cc2fc80871972087403c830b14ce2de40f987dd033a24fa049c1c3089204dc0408337068a2de451f825d005612640498b8f0a0e07dc533803f00f2021c2dd85b70c4e17045768b8708b202541a781f50b25024e24c8081147e0d145bc81e3170e1444634400780b2094c4ed8b2501020cdc0038b81147e009c04785bb0b6e16942d885ef012603dc5c38191061e32e4297847a81ef02041298059164a276c0038a3f004e0cdc04785bb0b4a16dc2f7809301ee2c2c694840d042a2be4020817702b1085628184590926112409b81fd032e30640aacbc103f6164a07bc0590102094c59289db000e28fc0138337011e16ec2d285b70bde024c28186d4812728fc4ed8b25171e0a3457c82af171e2e040ed81ef14ce02fc1b083510f39001e0408337068a2de451f802b011e16ec2db8be50b4a189c2d885ef0bfe2bb45c3809315f201040bb828d171e001c5858d29081a0562049ca3f068a2de419b845b032e1c5418382d9081634a44d88b0a80b3094c4ed8b25171a28fc0ea802701020cdc04785bf0b4e16dc2dd85a50b622f942ff85ef14322c2c19b81d508122e3c003c5c1004e07dc533803f00f207c457c817702aa001c02c82150126035c07b826505421e0a204ce5b051a1d4421b843515f22e1c5bc8b91032e00f46d742d3964a24fc169806484a7276c5928081066e2b6401481830be628fc68e825316f2023c1a285bb0b6e2f945c085df0b4a17bc2ff8d330812102c38b8b8f096e07dc0f88a671a8a2be22f9c9db164a2b640c1802901020cdc5c681d3084217845f2808f147d142e0148cf90e99078e27781e28517142c14545dd89f21f222afcb2516161d4c6a04545805610c43898d071a95093612683c68a5f009c275cc1d0a8a1c4a26dc00500b50b5e01a82d6896f34a4585443b860e10ea0dfc079037d04d65c7813516150cee017833b1982023a24bc02f157e0b6223dc0410e5a299a21dc02f03aa0cf4314874e876b02dc46b4377838636c2173c0b700dd0abe585807b1a990a9e56c80310db206040b68b8716aa2be46ac82410aa6338a145c459033e321a139c03f0129094e51f8027164a2b6468e81830876346404741e3832234c45858027061a10c46a587e10cce2be42d98e5303de299a0dfc309037d07360478be71cb106fe19d84311a6906be216833d0fc506b60e184c282b70c645bc413583ee299a040c3b502b602040df862300e6276c0d68b25035e04d403989db164a06bc3228dcd1a3906be0c181ae826b2e3459281350c8906be70f8ad8835b188c03989db04ee06d45928b0b03ce12dc0d681831b9e2b620d6c1c309ca2fdc60185ef19b606b40d78a67000a103424881590e5a2e3a0dfc1bf15a603cc59241bf9a1606d4080898117fa11240f0412f88b6321a040c15b02022604097827303c6020403281bf0d9e1d4c24b81cc837f09cc0328b25037e04d45c681cd1a3904d60ea8a3e8103056c09781e3164a05ac0808277130204d424b808116161314223844916f22b6467282a70bb502060808981092e07340808981092e131423d844509b602041f7828b19c5073622484c4826b056c0978b250c4613940b58277171a04d4129893f039a2b645f8819b032606745bc89db15f22e1c21b895a839b28fc5c68b2503a613940b585dd0f1904d65c68b0b039a2b645f88b79026a28fa0e6c1cd147d094e4c08253069e13aa153c5ef0cba28fa0f1c1b51616070c592862302d609dc1ff8483170e1c8c5c68507171e114424881af0be61994607843308622b645f88b78825f056c0f1812f055d078e0f182a7036a09dc3928b251616070c0b582e70bde304a153c06509862ac45c641e3964a078c1598271127d078e1538b2506ee2dbc297893f03c6130c3728b8c8a5f08443d882a10efd078e13b81b503c50dde592816b04ee2604297830706ee094c5858487170e18542618b8d0d9e157a30acb0b164a05ac13b81c30e4a157e17384f50be61994237452f964a05ac297834f0abe130c5c684eb0d9e1b92275c1f303ea299c5c784eb0c29157e13b81b50abe078e0f18725971a04044c08bfd028e07820f1cb0b0386129417381e30be6064c0ce819b0b4a2be45c3865f13b5157e0da810113021c8c5c6849717c62ff4222855e8e47)) (q (ReplayFast.packedGroup 6 0x13fc27e877707720eac18780ea86b30a9c3598758854f0a942b18e230c2e18643eb8c53188e0a9c3944321894e2d0216fc26b05a218646238cf30ef2042c70442d78b3a1da4359877e854f0f4c32040a785be049c65180a6849b26146c8813702760792053c2df054e093463a81271c12160407d801d05ae029c46d823d06421a6a053c29f024e158c35a87ab076a34043448c53019e161c26480b117a2029c04742d78f4a1ee446d84a705ae1a6a126c12708020d9c63a858101f600741ea829f049a236c29a823d0c961a743058bb307661d92126c24d0f5a231c3d5424d853e049c2b18c8d049a0a7c16087ad0d6a1ea406784cd07620bdc34d869f0c22190c1a9835907ba0ca4048827d011e06ac5e243d5824e158c3d2875d0f760f5446387b7191a1ee21f2c8fb118e23f21dac24d05810b7e153856305be0cd40968bdd0ece19e41be836706ee0f942048c7f076a231c37882d911290ed644683b5110910263f788c70fd90f9614f890101f20f9468086890fae314c65283b919cd0f964188829076b13341d882f70d3e190c650835886ef0ddc3598871118e21ba1bbc81705cf231c40a42df82160b7c70482e706ee0a7c3aa826b059a18646238d010ef10dde4808375943a0c866238d010ec50b7e1738321053e0b7a190c90111b2096648886131b3608843b2875b04e205741d8853d04b21a840698c3318890b9e3ae86b30ee50b7e3aa826b059a185c62987310ef50b5e6238b40854f1674153812d0ece19e41be8ca305ad0b761268bdb0ac638d43d880e118ae263c3708d9110790b5e5ee812d0b020cd42b182c715fe0a8c16b8c7f1202226c37a82d9817a026c04f8d9085af158c1fc87f1105a20d441c80f905ee0fd419582d386aa02f431f86470122194c2ec8c26854f167413c82a6849b0fcc12642799c6a09e2153c59d05460a9c3bf42af8a9e06a2153c9010ed10a8e40c86b310e90a2e11e827998ea1ec2124c2b31545091e124824684bb0af43d8425381aa1aa2077c5cd01dd09362b18e46849731fc16042418b521c0210ec2c119ee1f0210dca750349085e0938400841701ec285415b82b6082a107c24b0499074e0e983ec82b31384007813b02b1032e065822a84172dec4e9830d16e1081e01a8c0a83f703ec72b41e385ba0b7c4b840118022334a025c04b17b1024e2a1809283a7111462c407d80fa2b244de818b163d07365d5828c835f011c3404199808232e20c1c44318110606162820a82b7056c5b9830f13a1056e184830b13a90556221815482b307d426e415780f206ba0aac4e1001e04ec0fa82248297035c117413581aa08ba07bc7a7199a1d7a047cca717a1022e33b82588007022c001808e812f0efc1f2858e81271194662408d81fa0342040c5ef184501f603e89a703222b5203ec18503062752037c30705dd01661868544800f2c94003805900de2e0403e808d006a11240498b8709f202040e1814d02d606540cd8af904ba07dc5338133180617e410e81f5127d0206592806f1702024c5c384f9011a01f402c800701020cdc51f8097161601ec04585b717ca17bc2ff865d043205ac0bc818f15f22d540248d6103f6090413c4097889200d40ed81f7029a299c0ca85848127074c046cd1d15b22c940468b8701020cdc07b408d95b2016403e808d03861892046cb250102001c02c807d01262be40b68337011a2c2c51f802d011e16ec2db85df0bde281c2058c988127140c22c843d092604e40cc8c1903fa0552046c07d164a020419b8a3f005a023c2dd85df0b4a07dc53381f115f205b4190407d80b2001c03e81c3041e347203ecb8f01020cdc046807d00b20b5c003408d9616124451f8d2900f605642fa407d964a020419b8ad9026a2b640378b81164a2e3c278807d14ce023472f8af8811b01bc5c08b2515b201f45338b8f09e2001c6ac808d0abe081c0c0824516a902365c78b2514ce01bc5c0835109e2020419b81ed16de28fc03c808b0b6e2f942e086590bfe025c26982a5043501f60378b81164a2e3c2788081066e01f457c816d147e00b438f808e80fb2e3c040833703de2c2c51f802d012501be003807d00b200d41bb805900fa11240038035010228fc1a28b79005e2c9419b8157171e141c249814b170e10c40ad8b0b00f6023424b85bb060e16940378af902660ed4533406f806a04dc024819508be01bc0fd83750b25056e003807d02ae2e3c0a58b8700b2112401a8081147e0d145bc802f164a076c0fb814d14ce065460e84a315f1055e02c807d0892001c01a8081147e0d145bc802f06862c9419b898101262c2c24c8e5d03b62e1c0a684ef02d6066c1698287038201dc044409380f62b1c046407d80b2020451f834516f2001c5928d1d00fa16ec2ef82a680fb01f45c780590102347451f834516f200bc19b8c1d011a299c03d815680fb01640408d1d15b228fc1a28b79005e001c5928337054e176c2f08c0317ca30740468a67000a01ec58581ef15f205b46a14059964a020419b8b8d03c62e1c27a842d00b22e0451f81d502b62e3c03e809282b710b43a881cd0cde000c0accbe50115055e0fb8b0a80fb2e3459281fd14ce07c458586cf00f901665c681e3170e10b459284f500b2001c0408337147e07540ad8157171e1afc049caf902f2114c0498b0b03ee34b45334157971a) (q (ReplayFast.packedGroup 6 0x1d7c17b84cd114a0e5c06780f901aa1a6c34f825108521844321809104f609f41a9822103560ca4041808a81bf310c053859d03a203ec5d783c1078a037c14a843b042e0d9c14a834100c9037e0e880fb024e310c053801d05521ce406f83a2855303ec00e8e65024e2a3c15483df08f6120438c80de890308f438680de88f7247411e89068553204c154880883a3042c0e844598eea0b04702875e84af095c6ad890a887737cc37f896e88230fcc32a41d18822310c053859d02020a54032843b072a1164254845f0f9a07445ac445f872e2b0222cc295072a0e5c0808c311bfa0b6437441d18eea074415684518f0e06843d3443b852a019421d894d1c5e1a4c31e8131104d10ee14a8065087219e42618ab1152110e62b18435858231fc3af44118822310c0538435124210de3e6824197ba30c46fe893b128602f44a48d010122090221ac435151d10a607c8429023110d61728c311bfa106e20d887b084318d443e441b95fa18d472042e585ca1dd2208cc43014e0e8c1ad8a8e874725341ef882686b70d6c1d183df9bc231fa1d1c87f0556247212bc48104ad0d6e40982ab0fd50d062548b5e85b7284464942579a2a21820b1c4a90422388c2eb83d31bad052e2538c471402108208ec833099622744638894822331d440640ab854a1042053c1110762044409385990802029c0a58295023a31d45f0876b043a03ec09380cd019e0dfc2cc801d04d61b243d987d50f82088c0558c670a9e15445a18b45061a2722055c3410156095c047411d82960a542cc80a7023a08743b5411d82960a542ce8111024e1664200836701f6058c0538985023a360c63a82db0aa208b43b5826b1b820cce1358913151224a216dcc6705c208d63ed83f5094e1f7c3e0832b1a0218ec19f411d81f616744c28599003a049c2008393019e033416d8c97191614942a785510a9202b43ed84a71b1e1a3c303811d105e249411a890c823b1ecc130843516b902b60708d85015a047216dc0fb0836372c377833306b6023a0a5c59d058e044409385990802058c0538297056a0b6c1bf83df0582149c0a58e0f07461a4c70b882e8297201c0a588cc8747149c70786930c7a0e8a1efc111024e167405381630b320b6c704800f058e0a5c1ef87a3042212a409382b50f6609846d082990d92037a1efc39701f60bac4b78395024e0b1c14b84010a4a319c1a086ef050a07143d142db824e0b1c14b82b505b60f7c21b830701420b0471786930c7a04c43b544378582149c2168c891b1d10b629381310dd620ba1efc8371066052c48942db8986049c163829708020d9c07d8397072a0b6c1838d8307be028216dc1270fb60b6c6c786950c421e8c36586c908590b6e09387db094e14946338c9705b60b8420d84210c321e8c216c2110ed609ac69782ca884318dc623869887670a843d9411187662f740968163014e1664200867906fa044441b882f10760bdc195842110360d54680442182c6029c2cc8295100e16742618101106e20ec19584a7105e10041b383a1107e0e5c1ca83df8e760b6614288a2822304b42cc840106fa19e45ee8163014e0b641ea811110ee222c44c8d0105ee0cac1aac42d0d11044625383f512020354492892d05ee0cac1aa80bd0c7e191c0488c470bb20f7c08842d984d61674096859908020df41b3867917ba0a5426182d910ba224c445889909520fd41958420886b2d8418689ca885b0eb41aa44219bea2d7c4cf86190aaa18dc6f385ca85b30a54096859908020d9c19a826b01aa33ec33c8bdd025a108438482d911e9108613580d519f608442548df5081a319430c8525079a18dc623895312ae38c434c440d9bea313c70743b3821616640b180a707661dac2cc83b508171e0448087c0876b166420082950f4609ac10884a91bea2a1430c834508e2311c0988e0f0a4a319c16043b38b3210041b38163014e0ecc3b5826b07aa129c20586190c6e11c462381311b1e1a646f583b48817357c16643d59126240449443b5913a240449843b38b32058c053859d052a0b5e3d18295098608442548a8482c7058c16b83b1824e328a0b1c163014e16742cc83599082227c47b8901052a24ca0b1c2c703860a5c16b812d1c9a0b5c0968c310b3a058c3d88261014e0d620b1c2d7025a30c416b8bdd025a070c053859d0986058c2578599108225641358a91133e09c402b88c286b31664420895f113e035c6fd42d7814e1674124c5990fc9058e2cc895e814f0b5c09680a7052a058c1d88e4d0b3a19e4261876706fa09241d58e3506b239143fb424984921d9a1d8c1630b3a27ea0b1c59d014e0a5416b867909861d9c096816318da0df412482b306b20eac1528e451546129c3ff43ab90aa231c42b43598c2e1864623832111d238fc42a424986ce08442548d9482c70b5c0538c6d0b3a0a5433c84c302c6216c359880482c731b43b383670cf204b419a8563049231fc1358359041a058c5af82710d6621220b1c53d095e29bc3a28833117e06f4067827102c509263f88ab3054a09221acc56304d60b4430c8c4719e61acc44842d7814e0b5c16fc127056a158c71a86b70eb61ad463f82b901be0b0216bc0a705ae03ae14a81010ac60d643aa86af0d561dbc63f826b042212a416f877b05820b4446384cd0c2e186c30e877918a622ac33d82e90b06) (ReplayFast.packedGroup 6 0x147c30f420b853e0482088c04d024e00245fc8d83191a082c13c8e350222231c3b1420b8ac60134093800917f2360c64680eb00aa30b413c812105320a7c73283e481d7013402a829505be16742b1821704160a54075885a842f16740268055042e0904153876884830a9411fc5630241085e2ce82df01d61dfa105c2a5024203ac402412184d60482047cabb1135012e023804a8023036c67a40098012005c3cb40098f2e00440048015008a023a090cc7b024107e62ce882483a313bc6394121859a18cc5dc40f191ba0d1a056c121016e085a053c0f9050501362cc80ad17ba310c053859d03a224e4096804d04be253c200867906fa25044a383f506560bdc078882504c61ec429e843f0a4a0d540a141d183f202b45ee80a7188604b42cc859d08020d9c1be81a7037a082c25383f5047e0a546f0857b0d12077c0e883f5094e37842bd86890fae04b41208635083621f406a80f919cd09060968240847f019414b84c3072a040411f420b83f202b45ee80a7188604b42cc840106ce0df4026825f034e06f4105826d0a7a0aa445a41bd84ba06f4253827e837b25342b181bc84ff086c55d893a84bb250c55d883284370fd434683a10c9a0f6c347857a834f209c40f88210c6a069a0fcc6790159077e490891915161df448d41bd929a20cc0ef8944834f209c40f881d10461b3441040b18b3a310c3e540ad8216166402681bd1886029c2ce80ad104a098c12e40ad988607e40de80fb052a0074026825f034e029c05887cd0f8a075c06f82630f8e1e9c06680cf0a7a02b2105c263120502c64098827103e34043448c53057a02c20fcc04d037a310c053875f04c61e9c7378296837b069c621804d014e16740fc8295037a2504440891f07ea16644a788251af618ac3448231028506f62cc81f9052a069c621804d014e1dd43e687c50f6a06f41888de11a0203e4344875f0fae183c62980d504da046413e85870f0e02440d584c90d8507e62cc8c43009a097c053875f03ae0e54131826d08a1077e26687fd0641069e621804d014e16742cc81a70f960a54704840106ce32340fc8c7502a637840ef8813103a208440482f7099a14d432583dd187907e614a87750f6a1f343e183110f8e378407c88a505ee133434d869f0c22311c321827b06a608c41e78142834f310c053859d034e1f2a0efc2630f4d054e0a98826834f310c2ce80a7009a166414b810100ca382412f875f03ae12a43e687c7072e0e5422f826304da13343d38787155e2f3c23b81a682a7098c48540df957618d416040b1902631dc404404d8b32013406f8c910161013606f80a7188601342ce891f129e0a2c41240f192962aec41240df814e310c2ce804d016204b45ee86790ece24e44a0836706fa251c17b832b01be040414a806509862ac41d0894b072a08fa06fc32b07ea253c2b1888107f2247c57f80f905a502c60538c430b3a01343e540a5872a03c204dcabb1295013602683b1013601340938c4301be39bc13a80a70b3a15542a8815305720a540328127175e048468680b1014a003c653803904360e2a0a9c3df03ad037e0538c4303a20132027c919047a240a026c10b1886167404d804d04e2054c14a840106ce15542a8854d014e013c5ee833506fa02f404880df03f2077c1ef866107460914345835b081e25d20fcc36704e20df405e809101be19e42aa81f9026e00e46e78d0f082a372c67f41dd8bb21a8c71340df908e22c445d83c10fea22dc06a8428809f1af40eb8787019e033463383df18020794330824503de07c435c404d82a60a540e1859d1886100404d85550aa2029c0de837d0cf201346de84a503ba077c1ef80bd01be0d04027866081bf095c16281a5074607f406f89dd14822e4c56d820b16190136621859d014e054c14a81bd08020df4162809b0aaa1544026827483f307940f78660809b19e419a8bdd1a1a02f40fc81d9032605140a38a2102120134068839d139a080a0fccd1703c906f63ba87cd0f6a23643d341538b3a310c200809b0aa21534053829702a609c40de84c307be07e20dec40100ca12a40de423f8e7625b416c41bd9c3e040403281c5027609fc14282810e8608fc1f7828f037a36e40eb875f01e6374c55289c4847f25e437b896882a716740538c4308020194254809b0aa2054c26183df070e0b043ba87cd08221e9a0a9c0a71886100404d85550a9a09d40a983950072173c5ea80d1082633bc1ce83c703ae2f741be830482a701940d281c502a607bc05e87750f9a1d7c3d380d5055a3134306823e81bf133449e887d01be24121efc4a1021226121e0c8471aa622c21a0c847115e22c446c88ba81bf0fd432a409b8136037c62180a718920a540e8c12718ea328c3e6875f0f6a08f43d3409b8216310c2ce809b014e0a5406f810106820a5413f81d086831004261845f03f30e1c0ebc4390f9907460eb80648137310c053809b1242074409687cc83a3029c62184368137042c62180a701be0b142008109003a3784621859d014e0a5c29e809b03be07444c28db31b7a10d47158bdd017a156c6b687148137310c2ce80a7052e14f40e88341017a027c0f981f90136079412681370072337c04543418a7a10d43e28635094e1f1c4e58d8303fe0aa621f815d055d07461b38299191a0dcc1c387c30f8e10d43ba87b50d76))))) (q (q (q (ReplayFast.packedGroup 6 0x95a008c29f0d2d00262cf80110012006c00a8bdd025a16640fc840106fa069a026c91f11b21ec200dc679002b167c00480110ebd00262cc800917ba04b4008859f009a015400a859d08020d9c1be801b0212261402982971bc2022c02783f50132129c2bd86890d260eb40ef863101f2026c49d8949079a25940528caa813703e41fa8de1094e15ec3448c530c1e043c05b837d0836161c07884c90356081435f81e481330fd46f08bdd006604b420080b706fa0d9c19a894f128e247c46c87b10a7a012c038824d04e205740db843f040a149426487fd0af1013e5ee812d080202dc1be8367066a25044a18935127a013c48c82f7099a229429e869f0096190c1268353036e0ca4041408b825a100405b837d01160fd404c88810842220a04ccde1130a2f740968401016e0cd40568bdb17a20a6412680e1036e079409f8bf10d7e319c1028525099215e4344868f18a6181c7138153046d022e43d88df009d014e008859f052a022c032401b8012167c096859d08020df41b3801517ba00440de801a802b19e4004c59900120054008859f009a02641cb803301361aec35e87c50f9a0fd425386550c6a1e9c02987c6813700440584009802a1674008859f009a1f2c3e28775024e00246c187c701be16643e640538a7a012c0368c8f003e19da027c04f1285006e04d894e802b167c026801b0b3202741cb803305d6014c03688d7002a005c024804b115214f429b832f02121bbc24e867d0732060204ec599013300442cf81d680a7042c646401f8152179200dc127191a0022008c04d0036167400f80530b3204b4618840106ce02dc1be8bdd00aa2104417883710760fd425383f705ee0cac00887f30132052c084862d0c7e26141a9809d052a206c2b28d0101f21a4c1f083a9014b07444bb409d8b3a007c0968c3100362f7402985990b3e10041b38841106e129c1be883b065602640848985052e022c4034099906e0fd412d883f067e13ec2164011825a02b40088c750532052c4088619186900460088e3280a7007c5ee812d0b3a006c2cf804d00aa029404c8599080230c41b3837d013a014c14a83d50296171c37640538b3a007c0968c31009a167c00d8bdd014a02642cc840106ce0df404e8109130a0cd414b80c500a6022c06a88cd11da09941508dd8813b015406d809d052a0f5426585911261027614b84c3020200cc068839d05b2027447688f511ce129c10d40db8b222272062c4c3112629e42538b3c8133007c16a804d003e04b40568299014a006c200812906ce02dc04c8e330066036c068814b0c3231c2052c01f17ba04b42ce801b009a01542cc895908020f3405b80c5113e0d642c889010386258c0528932818b04b40568e33053203842e4401f8b32007a047c033009601b200fc01b003e023c205876a811f006c2ce829502161f9416b801b0b3a042c3f283b50ed5007e047801f024e01340048c8d0036031440d88371a0231d434a88110c423922062c08f003e013409380090b3a100418b831906ce360c64680fb003608744c28c670aa215243388bd901c209ac11a833315220cf44fb408f8b3a006c124401f80361674093804d001232341838295014210041b384c3142e2b1459e401b818a09642ce811101ba04b42cf804d00aa10041be820b0036007c047823f06ee229c40588c71019023e3d888d90545007e00f840906ee08f443188c710c9007e3d887f1047a21d200dc5630b3e04442ce80c504b20374096840106fa082c02680b706ce0a5c19a8bdd00aa14f4047801f0066012c0388109049a09c44c2843f0a4a153c294852b01de08fc00d81a303b2081404184c90652161c34d869f0296190c4188d811051006e00d86bf02ca07940dd842a81df0a8c480883510720fd41958dff1baa310200fc0dd025a10041be804d066a2f7400f408f8b3e167429e85630222031412c80dd025a10041be820b009a02dc14b833517ba015404783970066012c0388109049a09c44c2843f0a4a153c3388d6f01a603bc204826b023a094466181b7027e081411b84c91a72180a08ecb1516b213d45ab40ef91221fc444488751bfe0f3413580ef0d25023e2c0808f08122aec08e8376811f023c3f840c584b203742ce8111025a013402a829508020df406282550482085a062c04d02020374096859d080200cc1be8259052a130c0624053809a00cc14a81010a7a007c1cb8395009601c4138843f0a9e14a42958461034609440b28053049e27fa062c08b01a20e7416c809c81170e5c1ca82d90389007e29e803317aa337c67480d100e2007c1ce80c504e2014c04542598cf2037212ac7ff1002231c40242178756216a105c581054a0a7c57f8b05118e21c2088c0dd17ba04b402680fb015a2f6c65a8299001e26ec0948401016e38cc01980e101b60444068824d130a06dc0f2813f17e21afc63382050a4a1324713869b0c0a311c11b826b04c20b744ef83d0822303742cf8c91052d03c62b3827c81d706dc6c340dd8b3a0444075804d01ba1d7414f8755122235ec30988d90c2e0884166825f0ed2366c1ba82590eb62fd46588c9b06e603c2090c37f0661037608880eb0ac6013402a820b01b903c619680f081bb158c026805501ba0a9409040dd8ac630b402a885f1576048429e887305320e9c025803302ba09c4036825501ba) (ReplayFast.packedGroup 6 0x359a18cc1c307290a06140806484ff09fc0324313911e019217fc1c31c590ba60e186f885cb070c63440f3838603ca12ec25d00c90b8e0e18e1e85bf070c5f642dd8b16019216ccb9d00c90b5e6d3806482d305a403242d5838633aa169c1c30cfd0af66d58064857737e403242b9838635a215bc1c31a350a9e0e18cec8547070c3ee4297896a01920a2c14500c905460e1815083b7076c03241b9837201920dbc1b700c905360e1814c852b12e40324291838613120e0c1c3038107ae0f58064828f051c03241e183c201920dec1c3097d04d655588c500c901366218009004204b46188bdd0ece0df40de8735129e250449c8947045e0fe41fa832b05ee158c44081e518d603d41f38aff052a1924346894b0246013409a82d2837b00840de884105220a940968c31106a0fd42b1876706fa20e45ee882d0012079463580f510320a5432486890d1a33242bc883d00ca1494067810f18cd06f6010876706fa04b46188009052e257c4b083f5065608bc44f8c6b1b6a2bfc0de8932852f0084359829187f21d9c1be8bdd025a30c40048563045e07946358889112e224407a8aff07ea0cac1488165052a1924344868d0af237a444d429598a6280a148c3f500ca130c6be8cf312fa33f2010c2910fca00843d88e350f9500863e5876904d639bc3bf82a500421f2c7378e450efd0a463f287cb0f7e159c14887b1185a1da2148c7690f96240463a877e851f3804032428b856636da142c3f30a4e0a942b1870681330acc062408198060202007c00f0131076600781d88243003c09041d3801e074a049c00f0125058600781608507003c1f64281801e257213fc00f097509e600782e881bf003c06f4267801e22a2131c00f09b9097600784b284b7003c4714225801e089212cc00f18bd095e00788fe84ab003c3cf4251801e390a127c00f066109060078d90846b003c33b4227801e126a10ec00f0afd07a600785768247003c09141e3801e150a0dac00f178d061e007842a8047003c011417b836a01920b8c307091105be0c3817102f605ba08bc00f083a12fc213849307d903ee0f780bc81cb002409d81371b8633c4032409d85220192010c61b1156185c62987d719062144328401d801e04ec66740179a4a137a007c335002e0dec00740178d4e003c0108017013a003c07280fb024e384c00e40e598861af436586af001e1b1c15280d501ca0dcc3608367084a106425e823481cb078c1ae80910992077408b409d8a72316c2cc8d89024e027407241e783ee054a0f2c0090219073e2b6806482a7073c0f38064824b0fac1bf8346820707a45618064813309c404c40b1819a0792050c1251795026611380b080cb233c0328099054a158c0048103043a04b461887670142130c1b3837d0482054c47588f107ea0cac12788d3037b25ac0de424f825a09360048c6a82a702840a9823511d1054e152856302a50906402880104821ffa11ac4a7021108763ac80990d6601920d1cbc106e202442648d711995054e26682f70b0e108c34f83dd0c860d4a081c0090b3a318c311810311ca01cc3ac8c7913b5040e3ac87930c5e17143d7879881330264093812d0edd0266032821d01321004081876e826b14f4341410398620df41d5409997ae216a032c065100e0194004809911aa040c0968c31080e23b447b84cb17962172081c0650f4502660328009013208d4635409982020194004813502061e8c0968c31080e23b422f8d99153501962cc800902a609343fc80650fce02640d187f680cb054c12687f918860194004829d16de312c15f87f6849b310c032815300120adc40787f70fce0a8415d8b6e82a7310c0328c5b024e054c0818c3904d6381467b884e82a714e46218c5b025a049c0328557187209ac0a986e70036213c00481a31099054e621806518ba1e5208fc11f02a509261b68bde848318d42668673020508fe2788422846b049c42e4103858204b44678103045e21645eb8401014223d4152856318620df441988ef0e420c4c655422f824e08760048bca8207233c4018c3911a2087442c812701422d6c1e681031191087661c88d110061c1462e825f04ca1ccc2cc801b119107e60fc820a84372ccc59f8ba709f22e8210bc11d165a2cd42748b36823b047427984ed1675047608e8b2e841726dc27884f7174507e627784f9173d0796051896683bf11dc0d441d9819e29fa0e8c5270795061e57789b9030e2af20e2c41f08ee14ec36241bd87f62b346b5416f82de26ba0ddccf71139069e3b881a397c231820c0c23d0f01059601d810e82a705940a98aeb156905fe17d82ff072505960a989af02da26e20a9c9c715d62b3a0a5c34503d504a624984e2801b004c00640e790ce35cc073411f8aaa198208ec4e71661044660680bc821f2fc4538410b86d630ba055c0ab05c904260048d9281e300246c640ef80122d3a045c369011503860138c1c80b3064402c40df877e19f206ec53b08b9036e1e685aa81a305fc3f040c5801232fa058c57f0ab502b62b88cbc814b33c46e28a048037006c007809d89c2379204dc22f0581013e02782c08133049c08f408b85c60fc4045405584ce1e9a029c3f500a5013e1e6805480130024027408b85ee19a202ac3f105c62ffc4d9405385c60f242938cdd073d013e085840280370afc26e401590d2)) (q (ReplayFast.packedGroup 6 0xd2a02ac0130b32113400b800902b2054a010cb21163e29740ab8b1a8037004c2268599002e0394004801b08ee0a0c0aa8152803717a40094017802e166403a8ae31211005e00d80170b3214e469280e50562098a00bc59900ea039400980170012032c04181e112122eec00d8553093214e46928da302b205840d281af0f2d006e00480cb0106078400b859907fe14e46928da301ca01d42ae81e9012e0e4c1a181f5050e074c22d84770036368c0398599188601540b780e503d2368c010878480ab01cc0ff8787134a015404c409781ca07a429c85990aba094406240838b3214e400980e50106157404b85690ad608742f4409781ca020c0f485390b3234946218da300260e6412c82c300360b0404b809904d603da041c0130aa6097c06581db027e166429c8d2501ca01d41ff80d70a5200e448485e9177609fc1a1827103261b7c009852918b6368c29280e50b3214e4041809104c60a6404c80d3046e180c30487d70b9a332c07683cd0eed020e06681070106008c18184df08c9035e62d859907fe004c12f8017019614e46928da301ca01d44848e2b052e0d0c20f856907de0a0c2c9811b0036025e04b80d38132035406b8770812f0b0467d8098802f166404b80e5073614e400b40cb8b3214e4692807501d503160fa839880272eb436980e500ea166429c8009018a034c0ce847708fe09c411282830226087461c839b0a7e08ac0658013060a07d457180dc8227127c249810281bb242408140d38012166403a86d3018a034c1588bac81a7165460c818303d5031603a86d308fa11d40728599044a0a0c0fa8bbb121201de004815280eb30e42cc83ff01ca095436985250742097c6f68c63188635d41c28df109ca14e40048e3909b201d42cd82b10ad215ac116829902d6145c69282911c5609740b08093011e0c0c0d2813f03b6090410280770122031406982370c0618243eb85cd1caa21ac3f487af10d9034e1118b11168e17c458140c59c72158403a82370c06181c3eb868f018a0f4c1fa811510c5031626c829304ae09542be402185860afc2cc8009013209dc48081a68023002404c822f004214f400885990ff615845b7829d0d56098c2ab824a8023008411780d30f0209a4026829f0012026406280110eda09c41358b4c80230a7c5b7826f04262d34008855509da2da2069c0210132159407c829d09ae174c308827b044200245b780c518ba094c2ce825f04de01345fa84f108461e42010c099045e0b1c13b80d310d203743d9877104d203e44888021047e031206ec4570301034e117859907fe0d9c2cc800905362dbc14e87708133310c3af80990ed6166461c83ff0eba35d41b38755053a312c3ad82bf018902660298c430ebd014e2b180090b021a9413481c300a638d43ad8c750eaa0a9404c81ab0eba0404159897b02321d94266858716da1a6c3508bcf188e30cc06e8e2901a60f4c0894119854a00241b98cb116ce04643448695172a188427882ce82330464105c25b058106ae04c8e350eb631d43aa8d7b0c26085c344823107a1026671a875b04d2070c63a8755054a14f4029856300121a9425283490eca13342c3869b0d3e1844623864302320b04090876109aa0bdc1a983dd01321d7413e81ab02a50466293820a80a70b5c13481c30ec6129c0048321118e1a243b28c531b06236c3b0875b00a631d41608755054a046408082b3130a2daa08cc26903861d8c190868918a6158c46d875b18ea1d541528587099232941d783b90a7a0b5c46387651b061d8434a86210d2219ec30787d708020d9c25383f50eba03e413e827b196e04640d58221065202441b283c305b21404165846904be35bc3ab42d98d86366a16bc26903861d8c25383f5024e1d5415286550eb60c8434486951af61624310875d059e0acc27880c484870f9c0d781b481b709b406d40cb878e090c06540af860202bc1af41bd893206f215ec10d006606d20b3c2b3057a0b5c0ae816705b202ca1d1c26f18f90e862cb85390c7209542ae439f894e1234256867509a10e662cc852284030acc100429b853603121a6c0d906990e560bc85dc81a300ac068428b81c60a2a174c36905d101960548064871733c40f0437f836a043206dc36d01b50d8e2ea8cca869b0d341ec83d7154d0d361fc8cb284d316742028623069a39b400482690eaa38d43b888e50eda01cc02b89da84d3167420280090d6609a471a875a84d30a94472875704d22dbc10b82b30eb9017e31c8623080a0e14004855908e6157429284670e2a017c16086f303d728140f5434d9cda1ddc359876082d30b745f78168808b0a8c15b834c803b011400e400d977e00341b14377828a07aa1bac499046b10f4148422980fe04ec00e823504510d062248340851b0104231828c86e312ac50a41c9943e07245244369833627ca1aec1f701810d6e021870a80e30c1c038435995be0c344d641e399f2281a0b0c1e302c2163a1aac4990521085e14e85d084170fcc0a140e786560e8425280e6822f112408b41f9842e07e427a820a8683110c28c433f88ca061a068c431061a034219ac1b70105070e3b481c31b4621020e1c5810099045e0e185b881d7070c08b406581d60192052c1c3014905960b2806486673414032414b82960192088c11100c9043e08780648663070c20e432f8386) (q (ReplayFast.packedGroup 6 0x2e240bb828c805707dc5c44003800602bc055802a800700240018b75015e275c0a88b8d170614345908b8900b229940abc0b91535000e057802b000602ae00480ab02a5000e0048003071e0582057c009015e051e05d8a9a815f002405785190167053c0f540af801204c4015c00900062bdc01589d701662dd45568b83164205e422980af09ca07ac1518d2b028d02ce0048af702ae00245c1802b13ae2c840b48a65016a02dc059815282d310c4272821482af00240f5800915ee00ac0a789d682ab022410c80051c1617f2015c009005605dc590402b801202bc001802b02aa0c1c0ab8b7502c32fc40f5415780121394068830b170605445be402b801200ac014815682ab002402080af09ca016c2da865b02aa2e0c068846d02af2dd46008ad682ab0024590828d02ad05060048a9a815f00240f5800909ca05040aa89d702c22e0c057819302b22bda0b0c00902aa275c0a98a3b164205ac0018485032e2fc457b8b7502a22df405f830b03ee06645c4871d0b5905460048515171902be004815513ae054c590800308ce06a40f78a65017e0e3c5c68bf1015e05420aac0091476000c034819f17e22e0c5ba8009153602d405d8a65037e2df20a0c009164213940a089d7032a067c57b8b831a5a051e53280b515350506004814706ee2c840b5800309ca058410f85fd0cca05545c18141171905560aa846e82c3002451d814706ee2c84001816116a606740c98b8315ee05543a541618012051c0b584e504d62e340a08b8302aa01720acc0091706034453e8b7482af2e242848b8c82ab0024183830d05de2dd20a8cb7500b22e22001c009000607aa050c0090141000e004813702a20b7401e844f18161cdc001806900c209040b4400380120cdc0a88a3b1642000c2dd85b105ba00f42278c0b02d6054c1c48b7d171a275c66b814103de2e0c57b830f0331054653e8dba829300240bb811e828300240b584e50a1206740cb8b8916a62bdc38d804104c22fea09fc17504761bea098c1f102a5047e0f78af6823700240f5850f1a390466072818681530efc054411780122a6208ac19b040d044e03c810d805a078a085cb1d11f22c8a082c53d001d03e600481eb063204b407640f78026013200cc0190b3a03ce0048d1c80330b8c2ce84830dfa112428b82e914fa00240a981f70032005a076c00900720236046810c81d70e341c382ee81cf066c19740e396422e0c2778b8881bb2a6c54081d513f1035e27984f91641032e3ec810c818b00240f540b386ba1462057c50d11e502ae0f780be81530ef41cd833e812f212c4224019876e025c0e48a49147e0a9c53e8a4b05c600e45218151082e110c00c8a47145e08c4519836903260dc44c84097807207545c68a7d172e0a9c5d481c7161e05440a48417088600645d28b4b04622d8c1b4819313ca1e8457d4093892a15ca036c0051671017e108800a8043084c005401f8026002e0eb800b06f61f2c0548097024e01b43d3853d0d76008400f81d88043002c1bd87cb0152025c093806d0f4e14f43e287c3011e0dbc02f83fd004209c4154405f8152025c005837b0f96049c03687a70a7a1dd43e284a707ea1f342b186bb07fe155c0498c9704b614943da81cb0ae9002e3e3800b01521f1c05582c1012e049c3ba8099072e1f143e6859d0c461f0c17b83cd069a1e9c29e88e100be023c3c386f3198e047a055c0a90f8a002c2ce86390c460d9c07387c281530e14054800b0f8d02a63e686bb06e6026470481270ac602cc3ba80ab1906174c2ec84710d46161c2648dad193e02a40578241058102be098809881571f342b1832d0d7602ac057825b058203140e840b3870a002c3e38e09024e1dd404c8373065a1f342b186bb01f203143da80af03a2082a036c0990eea1f342b18843055a193c1ec809100da068c5e987c305ea0f340d9406d8eea1f3442183d3121e1f12005c7cb00161e1c117877501661e9c29e87750f9a1aec04c80d501b609b43e184590c6a04843e2400b801608bc3ba400b81661e9c036800b01ad01b63e680b30f4e1f2c254806d01320b6c3da80cb0f8a06b41b580f080db1f2c25487cd01661e9c20080dd019601b206ec34f0f961f342b187c507260fd408586870c3d02ce3e587cd108603d42b188d90f6a08e435d80f7058218d404c87c5150e09e43e1400b869e1f2c3e68c750eea002c036c7b505b60262005c15d04e214f463a80090d7604040bd828b056602b410084e30166054c20981df038a002c6de827900d9035e3e687cb099a00245c78a9d07fa2dfc1b687c31646121c27c8b8481970d3c3e682b30012040405687cb099a12a406580d709c62e2416982e504e226aa06bc0090f9a1f2c26680cb09521aec20983310a8e04241b3836d0f8609c412781c481971f2c254878701e605045908b23022e2b22062c4a50691025e5eb87cb0f8a129c1fa87cd0ac6002435d8099018a1e9c11e86550f6a025c3ba40c588022f5c0498122812f0ad43d387cd020a384c04887c706ae228437140938a7a038c6e38dc917b1020e20a81c080ab01543ea40758156357c18840558f22015c04c402180e607fc4ce401b84ee2f8200bc9bd0042288a009c017001207ac2cc83ff002e368c00980e500ea14e4226801b0aba01541cc828307d215a42b5852d0bd2064c049817f074a) (ReplayFast.packedGroup 6 0xcca0a5c009029504460048110815b0024056407d801201f20cac009127d064e0048852831f00241894135801204d20c6c0090cc5061e0048d368307002454941238012048a0c0c009142505fe0048ab682f7002457a417980122da20bbc009146905d60048b6482df00245bc416d801227420b4c0091635059e0048a9482c30024578415980122dc20abc00914c5054e0048b7682a300245bf414f801227620a4c0091709051e0048a3c82830024539413f801225ca09ec00912fd04c60048980825f00244e7412b80122dea08fc009163d04560048a9e821f0024573410980122b22081c009163903c60048af281d7002451b40e780122632071c00914b1038600489b481af00244cd40c180122a32059c009137902ae0048982812f00244f6409580122c1a048c009132d02260048b12810f002452e4085801228fa035c009170101760048b5480b300244ed404f80122c92024c0091472075458f40438782351c04b403580122a5a015c0090715001e0048006804f00240008b5109e603ba012c009154100460048753093208d40048d1d0529000e621859d0012004c0058269070a39b41bd87df00060ffc283851101321e0436487db0c461f5400880250f660a841b18091004e0a040bd855d040a09d40c9838a804f0a8413286dc804b00241bd8e6d0032059a008c013070a002c13487db1cda0dec3ef832b01321e0406a83f50c461f543e08c370022171416283a311c21e42001c0130c4602647368385001609a43ea87db0f02013c1c2800b04d2188c3ed8019019e000a006c0091a3e2c7c0b68ad480070024087846a80030024000859d1719000600480030026310c026800100be2c82000c009000600340098c43004a2dac03a813d009a05ec199809d0a42042400480011712040c06b8b830886089a012c009000200945c4400d80120032012c1f502a500360938a9a80030024000802516410006004800d000201245be8027018a132400185190a360ae40cb89d7054628ec71e870316e90096004804916fa13c40068027018a000c3c781950326065c0ae89d716a601745c1400d801200040248b7d004e031457b8b2109e2003401289d7039a00ac5b582c916a606740ac402b8086002457b804916fa009c532870f00f228ea012c00915ee0034590804916fa13c400080c5006a0ae40cd8b8316a600945b5804300562992021c00903e6054a012c2c9027d003600480c500020a8c5ba804916fa2c8427880270992000c3c7851906820ae40a689d7004a0c2c1464001801200040068af68003002451d804916fa009c59084f1043217f42fd85a50b42350c0008005010900360048043001228ec0248b7d004e0314264800314ca01e41a8835b15ee00344eb8b2109e208643cd8272801b04dc01a8195001901260a0836701e1010e0f781528057002406281330bda196c21782d51715009e0048b21018a010c4eb802716a6063c01540278012031402189d7022a0024062802714ca2c8402189d700b2132400184431706038c6968af7009201aa02cc16b13e5010e0048b21018a06340c88b530dae2e0a013c009004e275c590814902a5009e06280091642054c0f78af702f200aa006c00d0f15000e00481eb00122c840018af7004e05dc0bc89d70057053c5c1402780122c840438b89008613c45be81470056009a021c009005629940438b891a9217ac2e1804308aa2c846958a3b00f202541a88b7d00b202240a389d681130024590802b14ca021c5c4845502b234aa02cc009005629940438b89008635242f585c3147601e404a83510572009e07880bc800700240158a651642000c51d8079016603840558059117a04bc5c180c10012009c1868b7517e20a8c19b808880b300240158a651642021c5c48197032a2e0c4eb80bf00b22dd401e844f01d502ae05980e101ce065c05540e7801200ac043837914ca2e2400188c106a20e345be40e1801228ec0158a651642021c5c4800309e2038c5be8197025e0c1c18e89d705be14ba059c009010e2e24590800302d602cc27880e316fa2e340978555063a2d4c0c689d6816700240b58b21000602cc0978b830322030635f89d6816700240a981ed16d6021c590802b06f202cc5c680c113ae06440c68b830aaa2d4a060c009028d02ce0048153010e2e24590802b14ca000c5be80c106a204ac4a3820d02f61ac4495829d112d01763d8830f00b902ae0048307010e038c5c18b21000601a40c9815d13ae2d4c3d8805d80ba11bc13287bc810f0024043813115ed021e0048a9b001202ac04382ff03d502ae00480b3147602ec4eb8027164205dc0158a6502a607ac043800301c21c4c1838183033a2d4c64e8009015503862d785a101c102ce0048087005602cc05f40878012054c0048a9b00122e0c04389d7164200ac5328133180617e40bc80bb16fa28ec0f5839509f208640df8b75089e039c5a980ab859207d45b5408780122c840158a65026617ac2d985e70b4205e451d81eb004e01e472987a1060e2dd45f88337010d00ae00481570012050405a89d71476009c0a98b7d164200ac5ba830b015500ae0048141016a275c51d802702a62c840158307015502be00481e6805700240a9802b001205040a981eb17e20cdc51d80b513ae2df4590811f09e2009c0bb8a7d02a902ae0f781f715ee)))) (q (q (ReplayFast.packedGroup 6 0x4624c82e500220064001849900920dd408d84850089012621e851107061302008c049060e126417283850a1e2fc4008404989320134172403d868a144428983810336006200fc0d7022e0c340b340178166015408f400f807a144c000850d018a005c00184e507120e3c5f88019001e007c02480b301ce05b40bf802f02a901260208049023e03440b440498d5a350a00bc03d0a260314000804900ae006403f830d00060e2400b8bf102ed01fe05981d501cd015e1c78002807b002c0018385007a015c03bc0bf0422111c1aa403d8016000c1c28077034a325401e80bf01ca02c203bc00b00060e1405f80e500ee1464600802b00fe0594179803b019a0c9203bc505015d01ce051800280cb07cc015405f9a26000a02ec0bd0005010e0f28065018a010c019840100e6017402f802480e70d14092867900e501765fc839100e5010e0f2805d00ca01dc0218003018619e41c8802480ef0444001404380ca031421e802b03ca040403a8661082e0324222822f0026010c119407581f6000a02fc445088e017a032c0390bd2302c01c844f00bf319c046405d820203fc0528039056e0534041807680b3114c0b98c2080ab0c340b4400d801a043c0bd4053806a059c1848116809b016406c401f829e054c1868148801f03840b0830d02f5002e193815b0031000e001800b045e1dc404c801f00261acc3d9400b8026007c71a801f01320994117800301a61e040058ccd042e0b04292800e804b03146df802a8017000c00f82a1054a1eca001c003004a072400f8901002608bc001827700ea007c2b280250392263c3c04003845e01343b9810100261e042b186ab0016007c01281c9000603dc29e826b18fe0b0415980ad020a1db470186190c36311c455832101d21de40908052809b007c01281c901aa026c026800b8a4a00940e48013045e0154160805d00161e0202ec52500aa0b0407280250392000c07b80130a7a007c117805f04d6002c3bc840d0c6a363c3bd869500ca0764310808f00b9017e29280550582039429e8121011e017c30b805d804a0724009800b00b9017e2928055058214f40728121011e006400980250392000c07b822f075a002c02e8619188e050c1e883cf094a0d24124877a80bb00940e4801f04d6000c07b822f1c060b34168876d053209c40ae82af032901561f9801f002600940e4822f038e2aec06a8780804b026429e801f045e09ac01280c104e215442aa8055022e0b041d38c6701ae30040a0818b0eda0136009800e804f0be400c402189520002005c00b04d6009a007c00b013209ac00580e501aa317435987c1000603dc080804d05d6037c13c8019079a194463288ab00be008430d8791031e0b3400783b2809b26140b187da804f004c00580990006013406a83970a4a14ac206821705322c04080809d07d201742a78551004e03bc5fe83671c22042a02ec09901aa002c29282170326017210bc78319a20b320c9c54b0aa6002c15282a10f6609c41d387910bd2064a10ac1f70055084605785188043310c010405f9886017a03acc4300e9007e621801e802b310c00a40439886010a0fdcc4303f50836621872e8417310c4a14207988622d2102cc4312790806621887a83ff310c48141f598861caa0f6cc43128907ae621894883d3310c41041e79886246a0f1cc4310f90786621890483bf310c4a641dd9886208a0edcc43120d074e62188b8839f310c40f41cd988620220e5cc43104d071662188b08383310c48c41b39886204a0d5cc4310fd06a662187ea822b310c490405794fa00aa02ac5270229014e621801900aa07fc02b8052824f0c9c00c40c786560dac17b8469018d03660cd851302b5028603b802b089212f200cc0130142049c0e280190356249200cc0d9024e006400989588033006406c8127034e073c4ac40d98026049c3ea80a1024e20bc06c81c5057619e449284cb12a5028609380a081b3049c06c80a1911602843ea40d9838a049c0d480d9121906a60098127036624943ea84e5057619e425481a88367004c09381b318ea222a0d9c1c50026049c0d5c901105d058e253800081b303641508162824f049c12681cb024e100411781cd03a606ac1c9834f03661cf439f8923111225446bd81c118561a242998531073e2d020d9c1cd03a606ac3bb81c50f6e132c3e741ab824e16040e28dfd009a06ac0d984cd0846075e07a81e483a707140e18829118e06ac1be8760839b049c33c8e09013207140d981ab024e079407a8423099a1f4a0e5c2690389049e0e5812d024e1dda0e5c1c90d6607120e4c12d0131070e13481c2838f09ac61f41c59886004c49d81c5035608bc43c881d0f8604b4203893905b6093448b41c59bfa310c3e141c199260aac0ee41b38356004c44582691112231c44286790eed06ae0d5822f110d06ae62189371056004c3598954835306b400041a78b3a037202cc50f0a2201620bfc16d067a039a087c00d021e06140bf41a381ba144c062400b9886002a035c1b7005501660b78059061601aa06ecc630005013e6218274802f0754062838f17e2013c28a80dd017602e400b410b88960d1a004c0090215056e004815a81bb002406e40cb8012032a046c0090119005e0048016833f00241bf419d80120af20cdc00908f1029600480a482cb00240b241998012) (ReplayFast.packedGroup 6 0x27c2015c061002e02c405a8a4c802f003408a807700c2119c00b802b01e60d6401f80af00b900fe05b81fd01f100ae006811500c200640154017801a04540308019002e00ae0708ae0802f003403b806108ce03cc00b802b03e2268c01f8993135226244d08049805e128c60e403f88ce1b4401f89e714a21e84529403f8e2616b42d78c030b423074028402b822a2b7c4d68a57141e00bc0c884ea801b01840068108802f02dc03081ef01f100360068019144e005c4c580b113e9005e03b800d0032289c0798a25061a062c59c803f13d602dc4fa400d80ee119c0068017009203840074017801a10cc030807708ce03cc00b4027816e01d200bc07d0166005c0b4806d02190036219806100ee0064233802700f204340b580a503120224027813f0206003404c820e804f006404380b5020500660618019004e126404f8168804f030c00c80bb01ce2caa00cc0c301760d9c00c811d03ee297c0df8a2880330c2421880c3015201dc19d8a2b00ee0c24170836708ce04ec0fb81b70032009c02a807708ce0b841b38309024e00ac031806701be06d40904027818628b40df8a608033009c00c409f888e041204ec4db021901ae057806a8057027c015409b813600aa004c0090055000e001809c804b00ac00180248127000c049802a818f031c015412d98a200aa06dc0db005501fe015800300fd01de00180770055047608e802a814f029c0154129950e00aa092c635005501be015800300dd01a6015800300d1015e001805700550486001858c823f0eec01540558056000c02a40478006011c015411b8056000c69f406180c200aa08ccd010055045e681802a822b13bc0154111842600aa087c4cd0055042e253802a820b000c60d802a8203000c10540fb8006081a07bc003040903be001883281d3000c10040dd80061b6a069c00303fd033600181f4818b0dbc01540c389f200aa05dc4f3005502a6276802a814b11a401540a38006073a050c003106d01ce00187ec8043000c01580770041008e0118072811f000c144408d81a6010a038c29f053a06ec038402b8056023a008c08d0021027e2728128813713940b8402589ca0092049c4e50141023e06e80f6810709dc049407f89ca261203bc4e503590056147801480e7066400a407184ee0292037c4e5026901ae126801480d313945fe406189ca1b5202bc4e517c501562728dbc808f13946d940378ade0052015c59d01ed008e1598014803b03a40bc4003817602bc0728043000603bc0ce400f81e601340078057003a00dc0808660803b03cc02b80fb009a0154030801d01ca02a200ec0f3009a0154011802b035e0072015c0fb01ca099a00ec02b001e03cc01180fb02d600741e38071010500ae0268057001e01840be802301e603ec0b5805507860f140238465009e0464123802b00fe0822011c0f300ae003c02680770cc100761e3808f0e8e01bc0398360801f03cc02b800f0a3a01a2007c0f3020a008c101805701860824035829500760bcc066801d001d01ae00480f680af04140118209040606dc393804d018a027c07980fb00760904179831b014602bc04d4023820a008c026805500ae0134015813b01e603ec01b831b014602a404782671cc60f1a011c057006e0134035805501ca033401180e501e603ec133804a80af03cc026802b03e6015a082c04d01e60184080c03700ef01dc0154061809a00ac0f780f301f601ac09c810102be09040518060820302bc02140fb888e1104061407580ea03e60d2804281b3111c06c40f3809a052c0628447004a01340d140e7809a0312004c0e7001213e4278814880d3086c07b406180d2015a026c04d180202bc030805e81df0184001404d815e0132074c12f061a05d2019c0330485039e004812b09de0542070c1f700ad037e1ce83e307ce0cd4011409b8136000a06cc34500dd034e034800281a306bc03840c383f2146407b4015815e00540b58042802b034c05784010176069c07b8013045e0344061811510ee24a4135801501aa3762061c0b9045e034406c80c303ce1acc43840d9815e100405d822f01a20704359886e8187069c46380f6802b02bc009822f0532030c00a40d7815e02f2069c22f108a071406880130d6622ca068c0d10366070c009881a81a3004c40d80af0172100440b80bb05cd03260a281a0818709c40c140b9815e02e420040bf8066018401140bd807a1002022c3970089000e06180028137026c001406780ce000a034c0690005018e031800281770e1c00140b986fa000a05bc0b9000502d605b8002816302ec00140af825a000a030c0610005027e04f8002815b02d400140a59436072a051c30705e1027618382ec80330c7c00c409b87060062033c0670031026618b8018811f0c5400c406980d20062031c0630031023617e801881070bec00c407f8a8208a203bc1ef00af02fc0014049864e006402b80770092270203bc309061e26fa02bc32700322cb44e1830b165101560dc802a80a3282c4f3813313f9013609b8039033d0126593830d165901160288240807b00641c6800280230c8c00c400b801603e4001400b80161d24015400b802200f4022800b088e06f2022c003007a0e1c0d6403d8022000c0228049071e00f400c80f317e20132024c0bf03ee1472022c0110006144c005838500ed)) (q (ReplayFast.packedGroup 5 0x2c01080f307ea0ff4058813d015605bc042813103360ce421e865701ea01a2007c151012a056407580f100f600bc0408c04801b004c006400182160002006c06b001a072c0078cf703bd003e005810b00d6008400080470106386c03f811b07d6003c63380170a92009a008c0af03c90036005822f002200340d480b903d2029c0164011801602bc006810b07ea00440e6822f0caa06a2008c021002a008c01b80ca801b02bc11780d7002202e400583cd07ea158c00680d5157600640f6820d00be048a00cc00b07f20cac08b811f0c7e0ebc0eb865280230394003400d8016078c0878867024a06aa005c0af001a002c13580030181003601080dd0802100c079800d01de048c633854f0a92012c00f8010801b002c00980a1045e0a14039400b801a034c00580a300d6006c0c6400d8042003405780cd03ca017c02181b500160322006c0cd000f02bc0f2804301fe03f405f40038032001c2a6800318ce01340374003800e002c01080af00061554079822f01ca004c05e806b001a07940388033003a07ec12280f8800702bc0038555011a014c01d80028017001c00c854d002608bc05780b90802061c05e802b0216002c0f58031025a077a018cc67019e0364000400b802600ac085800b03d2043c045802d824a0772005c563002600ac1fa810b03a2002c138802d03c219540f1402d8ac604a409281da8017042c00581ed03a6043c063400b98ce033c07980d1001500ae08080a301d203dc2b180d50252034c13880db01f500a6223811b001d009e22280471c56393c07280cf00d203fc0838243008a017200cc551000d005e20181070ddd003605780ec800b01dc00b8433001a06140028113022a00640a380eb01e605dc01885db180604cc0f88180800b003408a802b004e02d40588a4f0056009c05a800d002e06142198077012e00b4086800503e20164071402780ee00ac079800d002e061408a8027006a00a401f830d0e9a176c60181f10cbe296a01fc02b004e0242014c077001a045400b8185005603cc0138035086607c40148987132a00b4086800500b100a6219874d005217842d9809d00b601044f4403588ce26645348a6b13de01b4285402780c2119c013402b801a005c0c28433022a01dc00c802b006a1b6401685e10b6600fc04e80e113c100fe0068115003200fc07088ac807f00ec047403580320384522402b803200d40ab40178932027c006811500ee018400c802b15c2282456e81f11572005c0248a54802f00640158017006b02b401a402b802e003408a8061016229ec00b80b10932027c0308a7703e2005c058800d00ee01840158a6d0092) (q (ReplayFast.packedGroup 2 0x35c009800d00aa00840818009022210f402b809b004a12640cb800e800b000c08d843d02561124009815901d608540ab8079000e001400180110129004e0108028802300840d8848b0125001e01780210b79000e01e800b001a039403581190aca1a2400980070022017c02e8003036a060c01c80648027) (ReplayFast.packedGroup 0 0x16000406280d68003002c0008003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19846 : (runProg 6 (evenMask 217) (s19846,get4 s19846 0) p19846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h62 h64 h70 h74 h76 h78 h87 h88 h90 h112 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u112 (R u107 Z2274 107) 112) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s19846 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4959 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z6934 u70 70) u88 88),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,(R u112 (R (R (R Z2483 u108 108) u110 110) u111 111) 112),Z3551⟩,⟨⟨(R u65 Z239 65),Z5273,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1497,(R (R (R Z7334 u16 16) u30 30) u88 88),Z1497,Z1497⟩,(R u124 Z2671 124),Z3854⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5662,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u107 Z1828 107),(R Z7574 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2866 u64 64),Z4332⟩,⟨⟨Z1000,(R (R Z6598 u30 30) u64 64),Z1000,Z1000⟩,⟨Z2087,(R (R Z7786 u30 30) u64 64),Z2087,Z2087⟩,Z3211,(R Z4783 u8 8)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5014 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1254,(R (R Z6972 u70 70) u88 88),Z1254,Z1254⟩,(R u113 Z2513 113),Z3619⟩,⟨⟨(R u87 Z334 87),Z5315,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1578,(R (R (R Z7369 u16 16) u30 30) u64 64),Z1578,Z1578⟩,(R u113 Z2725 113),Z3885⟩,⟨⟨(R Z774 u111 111),Z5716,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z1885 u108 108),(R (R Z7656 u30 30) u88 88),(R Z1885 u108 108),(R Z1885 u108 108)⟩,(R u113 Z2937 113),Z4528⟩,⟨⟨(R Z1036 u88 88),Z6779,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2177 u10 10),(R Z7841 u64 64),(R Z2177 u10 10),(R Z2177 u10 10)⟩,Z3317,(R Z4809 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5053 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1388,(R Z7013 u70 70),Z1388,Z1388⟩,(R u113 Z2551 113),Z3683⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z5399,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1617,Z7413,Z1617,Z1617⟩,Z2783,(R Z4020 u8 8)⟩,⟨⟨(R u26 Z894 26),Z5764,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1970,(R Z7688 u30 30),Z1970,Z1970⟩,(R u107 Z3041 107),Z4620⟩,⟨⟨Z1093,(R Z6823 u88 88),Z1093,Z1093⟩,(R u107 Z2234 107),Z3382,(R Z4858 u8 8)⟩⟩,⟨⟨⟨Z173,Z5248,Z173,Z173⟩,⟨(R u26 Z1414 26),(R (R Z7117 u64 64) u88 88),(R u26 Z1414 26),(R u26 Z1414 26)⟩,(R u113 Z2616 113),Z3767⟩,⟨⟨(R u107 Z557 107),Z5473,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1731,Z7476,Z1731,Z1731⟩,(R u87 Z2833 87),(R Z4106 u76 76)⟩,⟨⟨(R u87 Z969 87),Z5849,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z2046 u111 111),Z7759,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z3105,(R (R Z4742 u8 8) u76 76)⟩,⟨⟨(R (R Z1142 u70 70) u88 88),Z6871,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,(R u45 Z2312 45),Z3495,(R Z4890 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4992 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z6940 u70 70),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,(R u49 Z2490 49),Z3569⟩,⟨⟨(R Z270 u8 8),Z5281,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1507,(R Z7343 u16 16),Z1507,Z1507⟩,Z2677,Z3873⟩,⟨⟨(R u78 (R u74 Z703 74) 78),Z5668,(R u78 (R u74 Z703 74) 78),(R u78 (R u74 Z703 74) 78)⟩,⟨Z1849,(R Z7601 u30 30),Z1849,Z1849⟩,Z2871,Z4366⟩,⟨⟨Z1004,(R Z6716 u70 70),Z1004,Z1004⟩,⟨Z2091,(R Z7791 u30 30),Z2091,Z2091⟩,(R Z3236 u64 64),(R Z4791 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5021 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1296,(R (R Z6978 u70 70) u88 88),Z1296,Z1296⟩,(R u113 Z2518 113),Z3641⟩,⟨⟨(R u87 Z342 87),Z5320,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1585,(R Z7384 u16 16),Z1585,Z1585⟩,(R u62 Z2749 62),(R Z3981 u8 8)⟩,⟨⟨(R u112 Z812 112),Z5731,(R u112 Z812 112),(R u112 Z812 112)⟩,⟨Z1890,(R Z7668 u88 88),Z1890,Z1890⟩,(R u124 Z2975 124),Z4556⟩,⟨⟨(R Z1040 u88 88),Z6786,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u43 Z2210 43),(R Z7851 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3337,(R Z4840 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5204,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1393,(R (R Z7033 u64 64) u70 70),Z1393,Z1393⟩,(R u113 Z2555 113),Z3707⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z5448,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1630,(R (R Z7425 u30 30) u88 88),Z1630,Z1630⟩,Z2787,(R Z4046 u8 8)⟩,⟨⟨(R Z930 u90 90),Z5773,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R Z1993 u70 70) u110 110),(R (R Z7704 u30 30) u64 64),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,(R u124 Z3079 124),Z4646⟩,⟨⟨Z1099,Z6829,Z1099,Z1099⟩,(R u43 Z2244 43),Z3434,(R Z4862 u8 8)⟩⟩,⟨⟨⟨Z186,Z5257,Z186,Z186⟩,⟨(R u26 Z1424 26),Z7155,(R u26 Z1424 26),(R u26 Z1424 26)⟩,Z2647,Z3800⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z5481,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1768,(R Z7507 u88 88),Z1768,Z1768⟩,Z2843,Z4196⟩,⟨⟨Z986,(R Z6086 u70 70),Z986,Z986⟩,⟨Z2050,(R Z7771 u30 30),Z2050,Z2050⟩,(R u109 Z3143 109),(R (R Z4747 u8 8) u76 76)⟩,⟨⟨(R Z1146 u70 70),(R Z6887 u70 70),(R Z1146 u70 70),(R Z1146 u70 70)⟩,(R u109 Z2325 109),Z3501,(R Z4926 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5001 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1216,(R (R Z6945 u64 64) u70 70),Z1216,Z1216⟩,(R u49 Z2505 49),Z3591⟩,⟨⟨Z300,Z5288,Z300,Z300⟩,⟨Z1516,(R Z7358 u16 16),Z1516,Z1516⟩,(R u49 Z2694 49),Z3877⟩,⟨⟨(R Z746 u16 16),Z5683,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1858,(R (R Z7634 u30 30) u88 88),Z1858,Z1858⟩,Z2878,Z4488⟩,⟨⟨Z1008,(R (R Z6730 u64 64) u70 70),Z1008,Z1008⟩,⟨(R u112 Z2095 112),(R (R Z7796 u30 30) u64 64),(R u112 Z2095 112),(R u112 Z2095 112)⟩,(R Z3260 u111 111),(R Z4798 u8 8)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5029 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1311 26),(R Z6997 u70 70),(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R u49 Z2525 49),Z3658⟩,⟨⟨(R u87 Z346 87),Z5363,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1607 87),(R (R Z7394 u16 16) u64 64),(R u87 Z1607 87),(R u87 Z1607 87)⟩,Z2757,(R Z3988 u8 8)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5742,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1925 109),(R Z7675 u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u43 Z3011 43),Z4564⟩,⟨⟨(R Z1065 u23 23),(R Z6794 u88 88),(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R u43 Z2218 43),Z3353,(R Z4845 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5212,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1403,Z7068,Z1403,Z1403⟩,(R u49 Z2576 49),Z3713⟩,⟨⟨(R (R (R u74 Z509 74) u76 76) u90 90),Z5458,(R (R (R u74 Z509 74) u76 76) u90 90),(R (R (R u74 Z509 74) u76 76) u90 90)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z7448,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R Z2810 u23 23),(R Z4064 u76 76)⟩,⟨⟨(R Z934 u90 90),Z5792,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z2006,(R Z7736 u30 30),Z2006,Z2006⟩,(R u124 Z3091 124),Z4692⟩,⟨⟨Z1107,(R Z6849 u30 30),Z1107,Z1107⟩,(R u45 Z2300 45),Z3460,(R Z4869 u8 8)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z5261,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u124 Z1448 124),(R (R Z7295 u16 16) u88 88),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R Z2654 u60 60),Z3817⟩,⟨⟨(R Z590 u16 16),Z5490,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1781,(R Z7532 u30 30),Z1781,Z1781⟩,Z2850,Z4226⟩,⟨⟨Z992,Z6334,Z992,Z992⟩,⟨Z2076,(R Z7776 u30 30),Z2076,Z2076⟩,(R u109 Z3151 109),(R Z4772 u8 8)⟩,⟨⟨(R u87 Z1187 87),(R (R Z6917 u16 16) u70 70),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u45 Z2334 45),Z3519,(R Z4933 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5008 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1224 u8 8) u23 23),(R Z6961 u70 70),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,(R u113 Z2509 113),Z3615⟩,⟨⟨Z328,Z5297,Z328,Z328⟩,⟨Z1572,(R (R Z7365 u16 16) u30 30),Z1572,Z1572⟩,(R u113 Z2714 113),Z3881⟩,⟨⟨Z750,Z5709,Z750,Z750⟩,⟨Z1876,(R Z7648 u88 88),Z1876,Z1876⟩,(R Z2889 u88 88),Z4514⟩,⟨⟨Z1025,Z6745,Z1025,Z1025⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7833,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u124 (R u112 Z3296 112) 124),(R Z4804 u8 8)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5038 u76 76),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1360,(R (R Z7004 u30 30) u70 70),Z1360,Z1360⟩,(R u49 Z2529 49),Z3675⟩,⟨⟨Z388,Z5376,Z388,Z388⟩,⟨(R u87 Z1612 87),Z7405,(R u87 Z1612 87),(R u87 Z1612 87)⟩,Z2776,(R Z4008 u8 8)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5757,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1950,(R (R Z7681 u64 64) u88 88),Z1950,Z1950⟩,(R u124 (R u107 Z3031 107) 124),Z4586⟩,⟨⟨(R u87 Z1072 87),(R Z6805 u64 64),(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u43 Z2224 43),Z3373,(R Z4851 u8 8)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5216,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1410,(R Z7086 u30 30),Z1410,Z1410⟩,(R u113 Z2602 113),Z3735⟩,⟨⟨(R u43 Z531 43),Z5465,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7460 u30 30) u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u87 Z2822 87),(R Z4088 u76 76)⟩,⟨⟨(R Z959 u23 23),Z5813,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2021,Z7744,Z2021,Z2021⟩,(R u124 (R Z3101 u108 108) 124),(R (R Z4736 u8 8) u76 76)⟩,⟨⟨Z1126,(R Z6853 u30 30),Z1126,Z1126⟩,(R u45 Z2308 45),Z3467,(R Z4879 u8 8)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5268,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1477,(R Z7303 u16 16),Z1477,Z1477⟩,(R u124 Z2665 124),Z3826⟩,⟨⟨(R u45 Z634 45),Z5653,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u107 Z1815 107),(R (R Z7538 u30 30) u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2859,Z4252⟩,⟨⟨Z996,(R Z6478 u88 88),Z996,Z996⟩,⟨Z2082,(R (R Z7781 u30 30) u64 64),Z2082,Z2082⟩,(R (R u62 (R Z3181 u30 30) 62) u64 64),(R Z4776 u8 8)⟩,⟨⟨(R u87 Z1191 87),(R (R (R Z6923 u16 16) u30 30) u70 70),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u45 (R u43 Z2394 43) 45),Z3545,(R Z4955 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4960 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z6936 u70 70),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,(R u112 (R (R (R Z2484 u108 108) u110 110) u111 111) 112),Z3563⟩,⟨⟨(R Z244 u70 70),Z5276,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1500,(R (R Z7338 u16 16) u88 88),Z1500,Z1500⟩,(R u124 Z2672 124),Z3861⟩,⟨⟨(R u109 Z659 109),Z5664,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1830 107),(R Z7579 u30 30),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2867,Z4340⟩,⟨⟨Z1001,(R (R Z6599 u30 30) u64 64),Z1001,Z1001⟩,⟨Z2088,(R Z7787 u30 30),Z2088,Z2088⟩,(R Z3232 u64 64),(R Z4784 u8 8)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5015 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z1255 26),(R (R (R Z6973 u30 30) u70 70) u88 88),(R u26 Z1255 26),(R u26 Z1255 26)⟩,(R u113 Z2515 113),Z3620⟩,⟨⟨(R u87 Z336 87),Z5317,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1579,(R Z7373 u16 16),Z1579,Z1579⟩,(R u113 Z2726 113),Z3886⟩,⟨⟨(R Z775 u111 111),Z5721,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R Z1887 u108 108),(R (R Z7657 u30 30) u88 88),(R Z1887 u108 108),(R Z1887 u108 108)⟩,Z2942,Z4538⟩,⟨⟨(R Z1037 u88 88),(R Z6781 u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2178 u10 10),Z7843,(R Z2178 u10 10),(R Z2178 u10 10)⟩,Z3318,(R Z4812 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5193,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1389,(R (R Z7021 u64 64) u70 70),Z1389,Z1389⟩,(R u113 Z2552 113),Z3684⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z5414,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u87 Z1618 87),(R Z7414 u30 30),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R Z2784 u126 126),(R Z4026 u8 8)⟩,⟨⟨Z906,Z5767,Z906,Z906⟩,⟨Z1972,Z7690,Z1972,Z1972⟩,(R u107 Z3042 107),Z4624⟩,⟨⟨Z1095,(R Z6824 u88 88),Z1095,Z1095⟩,(R u107 Z2239 107),Z3388,(R Z4859 u8 8)⟩⟩,⟨⟨⟨Z174,Z5250,Z174,Z174⟩,⟨(R u26 Z1416 26),(R Z7139 u30 30),(R u26 Z1416 26),(R u26 Z1416 26)⟩,(R u113 Z2617 113),Z3793⟩,⟨⟨(R u107 Z558 107),Z5474,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1742,(R Z7485 u64 64),Z1742,Z1742⟩,Z2834,(R Z4108 u76 76)⟩,⟨⟨Z970,Z5859,Z970,Z970⟩,⟨(R Z2047 u111 111),(R Z7765 u64 64),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u62 (R u45 Z3108 45) 62),(R (R Z4743 u8 8) u76 76)⟩,⟨⟨(R Z1143 u88 88),(R Z6873 u64 64),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2322 109),Z3496,(R Z4893 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4994 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1200 87),(R Z6941 u70 70),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u49 Z2491 49),Z3575⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z5284,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1510,(R Z7345 u16 16),Z1510,Z1510⟩,Z2681,Z3874⟩,⟨⟨(R u78 (R u74 Z709 74) 78),Z5671,(R u78 (R u74 Z709 74) 78),(R u78 (R u74 Z709 74) 78)⟩,⟨Z1850,(R (R Z7604 u30 30) u64 64),Z1850,Z1850⟩,Z2872,Z4472⟩,⟨⟨Z1005,(R (R Z6719 u70 70) u88 88),Z1005,Z1005⟩,⟨(R u112 Z2092 112),(R Z7792 u30 30),(R u112 Z2092 112),(R u112 Z2092 112)⟩,Z3237,(R Z4792 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5022 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1301 u90 90),(R (R Z6979 u70 70) u88 88),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u113 Z2521 113),Z3652⟩,⟨⟨(R u87 Z343 87),Z5323,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1588,(R Z7388 u16 16),Z1588,Z1588⟩,Z2750,(R Z3982 u8 8)⟩,⟨⟨(R u78 Z817 78),Z5734,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u45 Z1892 45),(R Z7669 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u124 Z2986 124),Z4558⟩,⟨⟨Z1042,Z6788,Z1042,Z1042⟩,(R u43 Z2213 43),Z3339,(R Z4841 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5207,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1394,(R (R Z7036 u64 64) u70 70),Z1394,Z1394⟩,(R u113 Z2556 113),Z3708⟩,⟨⟨(R u65 Z446 65),Z5450,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z7429 u88 88),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,Z2789,(R Z4048 u8 8)⟩,⟨⟨(R Z931 u90 90),Z5775,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z7729 u64 64),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,(R u124 Z3082 124),Z4648⟩,⟨⟨Z1101,Z6844,Z1101,Z1101⟩,(R u43 Z2246 43),Z3436,(R Z4864 u8 8)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5258,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u26 Z1425 26),Z7164,(R u26 Z1425 26),(R u26 Z1425 26)⟩,(R Z2650 u60 60),Z3810⟩,⟨⟨(R (R Z587 u10 10) u16 16),Z5484,(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨Z1774,(R (R Z7511 u64 64) u88 88),Z1774,Z1774⟩,Z2844,Z4212⟩,⟨⟨Z989,(R (R Z6257 u16 16) u30 30),Z989,Z989⟩,⟨Z2052,(R Z7772 u30 30),Z2052,Z2052⟩,(R u109 Z3145 109),(R (R Z4750 u8 8) u76 76)⟩,⟨⟨(R (R Z1147 u70 70) u88 88),(R (R Z6889 u70 70) u88 88),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,(R u109 Z2326 109),Z3505,(R Z4927 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5002 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1219,(R (R Z6950 u30 30) u70 70),Z1219,Z1219⟩,(R u113 Z2506 113),Z3595⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z5291,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1518,(R (R Z7362 u16 16) u30 30),Z1518,Z1518⟩,(R u113 Z2708 113),Z3878⟩,⟨⟨(R Z747 u16 16),Z5686,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1862,(R (R Z7643 u30 30) u88 88),Z1862,Z1862⟩,Z2880,Z4498⟩,⟨⟨Z1017,Z6733,Z1017,Z1017⟩,⟨Z2098,Z7809,Z2098,Z2098⟩,(R Z3261 u111 111),(R Z4801 u8 8)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z5030 u76 76),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u26 Z1316 26),(R (R Z7000 u64 64) u70 70),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u49 Z2526 49),Z3660⟩,⟨⟨Z348,Z5372,Z348,Z348⟩,⟨(R u87 Z1609 87),(R Z7399 u88 88),(R u87 Z1609 87),(R u87 Z1609 87)⟩,Z2764,(R Z3992 u8 8)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5749,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1931 109),(R (R Z7677 u64 64) u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u43 Z3016 43),Z4568⟩,⟨⟨Z1067,Z6796,Z1067,Z1067⟩,(R u43 Z2221 43),Z3357,(R Z4848 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5213,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1404,Z7075,Z1404,Z1404⟩,(R u49 Z2579 49),Z3719⟩,⟨⟨Z512,Z5460,Z512,Z512⟩,⟨(R Z1673 u88 88),(R Z7452 u64 64),(R Z1673 u88 88),(R Z1673 u88 88)⟩,(R Z2811 u23 23),(R Z4076 u76 76)⟩,⟨⟨Z936,Z5795,Z936,Z936⟩,⟨Z2017,(R Z7737 u30 30),Z2017,Z2017⟩,(R u124 Z3093 124),Z4720⟩,⟨⟨Z1108,(R Z6850 u30 30),Z1108,Z1108⟩,(R u45 Z2301 45),Z3462,(R Z4872 u8 8)⟩⟩,⟨⟨⟨(R Z192 u76 76),Z5262,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u124 Z1457 124),(R (R Z7298 u16 16) u30 30),(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u124 Z2659 124),Z3818⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z5495,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨Z1782,(R Z7533 u30 30),Z1782,Z1782⟩,Z2852,Z4228⟩,⟨⟨Z993,(R (R Z6458 u30 30) u88 88),Z993,Z993⟩,⟨(R u112 Z2077 112),(R Z7777 u30 30),(R u112 Z2077 112),(R u112 Z2077 112)⟩,(R Z3153 u126 126),(R Z4773 u8 8)⟩,⟨⟨(R u87 Z1188 87),(R (R Z6919 u16 16) u70 70),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u62 (R u45 Z2335 45) 62),Z3521,(R Z4936 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5011 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1225 u8 8) u23 23),(R (R Z6962 u30 30) u70 70),(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,(R u113 Z2510 113),Z3616⟩,⟨⟨(R u87 Z329 87),Z5299,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1573,(R (R Z7366 u16 16) u30 30),Z1573,Z1573⟩,(R u113 Z2718 113),Z3882⟩,⟨⟨Z753,Z5710,Z753,Z753⟩,⟨Z1879,(R (R Z7653 u30 30) u88 88),Z1879,Z1879⟩,(R Z2890 u88 88),Z4516⟩,⟨⟨Z1029,(R (R Z6770 u16 16) u30 30),Z1029,Z1029⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7834,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u112 Z3298 112),(R Z4805 u8 8)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5041 u76 76),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1365,(R (R Z7005 u30 30) u70 70),Z1365,Z1365⟩,(R u49 Z2532 49),Z3677⟩,⟨⟨Z397,Z5381,Z397,Z397⟩,⟨(R u87 Z1613 87),Z7406,(R u87 Z1613 87),(R u87 Z1613 87)⟩,Z2779,(R Z4010 u8 8)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5760,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1956,(R Z7682 u88 88),Z1956,Z1956⟩,(R u124 (R u107 Z3033 107) 124),Z4588⟩,⟨⟨Z1078,(R Z6819 u88 88),Z1078,Z1078⟩,(R u43 Z2225 43),Z3375,(R Z4852 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5218,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1411,Z7088,Z1411,Z1411⟩,(R u113 Z2605 113),Z3739⟩,⟨⟨(R u107 Z551 107),Z5466,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7465,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u87 Z2823 87),(R Z4090 u76 76)⟩,⟨⟨(R Z962 u23 23),Z5822,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z2026,(R Z7747 u64 64),Z2026,Z2026⟩,(R u124 (R Z3102 u108 108) 124),(R (R Z4739 u8 8) u76 76)⟩,⟨⟨Z1128,(R (R Z6855 u30 30) u64 64),Z1128,Z1128⟩,(R u45 Z2309 45),Z3488,(R Z4882 u8 8)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5269,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1489 u30 30),(R Z7304 u16 16),(R Z1489 u30 30),(R Z1489 u30 30)⟩,Z2667,Z3829⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5655,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u107 Z1818 107),(R Z7563 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2861 u64 64),Z4272⟩,⟨⟨Z997,(R Z6570 u30 30),Z997,Z997⟩,⟨(R u112 Z2083 112),(R Z7782 u30 30),(R u112 Z2083 112),(R u112 Z2083 112)⟩,(R (R u62 (R Z3182 u30 30) 62) u64 64),(R Z4777 u8 8)⟩,⟨⟨(R u87 Z1192 87),(R (R Z6928 u16 16) u70 70),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u45 (R u43 Z2395 43) 45),Z3546,(R Z4956 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4962 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z6937 u30 30) u70 70),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,(R u112 (R (R Z2485 u110 110) u111 111) 112),Z3564⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z5277,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1501,(R (R Z7339 u16 16) u88 88),Z1501,Z1501⟩,Z2673,Z3866⟩,⟨⟨(R u109 Z660 109),Z5665,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1833,Z7593,Z1833,Z1833⟩,Z2868,Z4346⟩,⟨⟨Z1002,(R Z6697 u64 64),Z1002,Z1002⟩,⟨(R u112 Z2089 112),(R Z7788 u30 30),(R u112 Z2089 112),(R u112 Z2089 112)⟩,(R Z3234 u64 64),(R Z4788 u8 8)⟩⟩,⟨⟨⟨Z35,(R Z5017 u76 76),Z35,Z35⟩,⟨Z1292,(R (R Z6975 u70 70) u88 88),Z1292,Z1292⟩,(R u113 Z2516 113),Z3633⟩,⟨⟨(R u87 Z340 87),Z5318,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1582,(R Z7375 u16 16),Z1582,Z1582⟩,Z2734,(R (R Z3974 u8 8) u76 76)⟩,⟨⟨(R u78 Z805 78),Z5724,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R Z1888 u108 108),(R (R (R Z7659 u30 30) u64 64) u88 88),(R Z1888 u108 108),(R Z1888 u108 108)⟩,Z2946,Z4540⟩,⟨⟨(R Z1038 u88 88),Z6783,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u74 Z2201 74),(R Z7845 u64 64),(R u74 Z2201 74),(R u74 Z2201 74)⟩,Z3322,(R Z4838 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5197,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1391,(R Z7024 u70 70),Z1391,Z1391⟩,(R u113 Z2553 113),Z3686⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5444,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1621,Z7419,Z1621,Z1621⟩,(R Z2785 u126 126),(R Z4028 u8 8)⟩,⟨⟨Z921,Z5768,Z921,Z921⟩,⟨Z1981,Z7692,Z1981,Z1981⟩,(R u107 Z3044 107),Z4634⟩,⟨⟨Z1096,(R Z6825 u88 88),Z1096,Z1096⟩,(R u107 Z2240 107),Z3432,(R Z4860 u8 8)⟩⟩,⟨⟨⟨Z179,Z5251,Z179,Z179⟩,⟨Z1419,(R Z7141 u30 30),Z1419,Z1419⟩,Z2626,Z3795⟩,⟨⟨(R Z559 u76 76),Z5477,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1743,(R Z7502 u88 88),Z1743,Z1743⟩,Z2840,(R Z4120 u76 76)⟩,⟨⟨Z971,Z5970,Z971,Z971⟩,⟨(R Z2048 u111 111),(R Z7769 u30 30),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u62 (R u45 Z3115 45) 62),(R (R Z4744 u8 8) u76 76)⟩,⟨⟨(R (R Z1144 u70 70) u88 88),(R Z6880 u64 64),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,(R u109 Z2323 109),Z3498,(R Z4900 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4995 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1212,(R Z6942 u70 70),Z1212,Z1212⟩,(R u49 Z2495 49),Z3579⟩,⟨⟨(R Z272 u14 14),Z5285,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1513,(R (R Z7353 u16 16) u30 30),Z1513,Z1513⟩,(R u49 Z2682 49),Z3875⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u110 110),Z5679,(R (R u78 (R Z721 u70 70) 78) u110 110),(R (R u78 (R Z721 u70 70) 78) u110 110)⟩,⟨Z1853,Z7609,Z1853,Z1853⟩,Z2874,Z4474⟩,⟨⟨Z1006,(R (R Z6722 u30 30) u70 70),Z1006,Z1006⟩,⟨(R u112 Z2093 112),(R (R Z7793 u30 30) u64 64),(R u112 Z2093 112),(R u112 Z2093 112)⟩,Z3239,(R Z4793 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5025 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1302 u90 90),(R (R (R Z6981 u64 64) u70 70) u88 88),(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u49 Z2523 49),Z3653⟩,⟨⟨Z344,Z5326,Z344,Z344⟩,⟨Z1591,(R Z7389 u16 16),Z1591,Z1591⟩,(R u62 Z2751 62),(R Z3983 u8 8)⟩,⟨⟨(R u112 (R u78 Z818 78) 112),Z5737,(R u112 (R u78 Z818 78) 112),(R u112 (R u78 Z818 78) 112)⟩,⟨(R u109 Z1918 109),(R Z7673 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R Z2997 u90 90) u126 126),Z4560⟩,⟨⟨(R Z1063 u23 23),Z6790,(R Z1063 u23 23),(R Z1063 u23 23)⟩,(R u43 Z2214 43),Z3351,(R Z4842 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5210,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1395,(R Z7053 u16 16),Z1395,Z1395⟩,(R u113 Z2557 113),Z3710⟩,⟨⟨(R u78 (R u74 Z492 74) 78),Z5453,(R u78 (R u74 Z492 74) 78),(R u78 (R u74 Z492 74) 78)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z7430 u88 88),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,Z2795,(R Z4056 u76 76)⟩,⟨⟨Z932,Z5778,Z932,Z932⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z7733 u30 30),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,(R u124 Z3085 124),Z4652⟩,⟨⟨Z1102,(R Z6847 u64 64),Z1102,Z1102⟩,(R u43 Z2251 43),Z3437,(R Z4867 u8 8)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5259,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u26 Z1427 26),(R Z7293 u16 16),(R u26 Z1427 26),(R u26 Z1427 26)⟩,Z2651,Z3813⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z5487,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨Z1779,Z7526,Z1779,Z1779⟩,Z2846,Z4216⟩,⟨⟨Z990,(R Z6278 u16 16),Z990,Z990⟩,⟨Z2055,(R Z7773 u30 30),Z2055,Z2055⟩,(R u109 Z3147 109),(R Z4768 u8 8)⟩,⟨⟨(R u87 Z1185 87),(R (R Z6892 u30 30) u70 70),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u109 Z2327 109),Z3506,(R Z4929 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5004 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1222 u8 8) u23 23),(R (R Z6958 u64 64) u70 70),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,(R u113 Z2507 113),Z3613⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z5292,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u78 Z1553 78),(R (R Z7363 u16 16) u30 30),(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u113 Z2712 113),Z3879⟩,⟨⟨(R Z748 u16 16),Z5704,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1867,(R Z7644 u88 88),Z1867,Z1867⟩,Z2883,Z4500⟩,⟨⟨Z1018,Z6734,Z1018,Z1018⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7820,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z3262 u111 111),(R Z4802 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5032 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u26 (R Z1330 u10 10) 26) u30 30),(R (R Z7002 u30 30) u70 70),(R (R u26 (R Z1330 u10 10) 26) u30 30),(R (R u26 (R Z1330 u10 10) 26) u30 30)⟩,(R u49 Z2527 49),Z3671⟩,⟨⟨Z384,Z5374,Z384,Z384⟩,⟨Z1610,Z7401,Z1610,Z1610⟩,Z2770,(R Z4002 u8 8)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5753,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1939,(R Z7678 u88 88),Z1939,Z1939⟩,(R u43 Z3018 43),Z4574⟩,⟨⟨(R u87 Z1070 87),(R Z6797 u30 30),(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u43 Z2222 43),Z3359,(R Z4849 u8 8)⟩⟩,⟨⟨⟨Z141,Z5214,Z141,Z141⟩,⟨Z1407,Z7076,Z1407,Z1407⟩,(R u49 Z2588 49),Z3722⟩,⟨⟨(R u43 Z519 43),Z5463,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1675 u88 88),(R Z7456 u30 30),(R Z1675 u88 88),(R Z1675 u88 88)⟩,(R Z2812 u23 23),(R Z4080 u76 76)⟩,⟨⟨(R Z957 u23 23),Z5801,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z2018,(R (R Z7740 u30 30) u64 64),Z2018,Z2018⟩,(R u124 Z3096 124),(R (R Z4734 u8 8) u76 76)⟩,⟨⟨Z1111,(R Z6851 u30 30),Z1111,Z1111⟩,(R u45 Z2306 45),Z3464,(R Z4875 u8 8)⟩⟩,⟨⟨⟨(R Z193 u76 76),Z5264,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z7299 u16 16),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,(R u124 Z2662 124),Z3820⟩,⟨⟨Z618,Z5498,Z618,Z618⟩,⟨Z1784,(R Z7534 u30 30),Z1784,Z1784⟩,Z2853,Z4238⟩,⟨⟨Z994,(R Z6462 u88 88),Z994,Z994⟩,⟨Z2079,(R Z7778 u30 30),Z2079,Z2079⟩,(R (R u62 Z3179 62) u64 64),(R Z4774 u8 8)⟩,⟨⟨(R u87 Z1189 87),(R (R (R Z6920 u16 16) u70 70) u88 88),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u62 (R u45 Z2337 45) 62),Z3524,(R Z4942 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5012 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z6967 u70 70),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,(R u113 Z2511 113),Z3617⟩,⟨⟨Z331,Z5302,Z331,Z331⟩,⟨Z1575,(R (R Z7367 u16 16) u30 30),Z1575,Z1575⟩,(R u113 Z2719 113),Z3883⟩,⟨⟨(R Z772 u111 111),Z5711,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1882,(R (R Z7654 u30 30) u88 88),Z1882,Z1882⟩,(R Z2891 u88 88),Z4520⟩,⟨⟨Z1030,(R Z6773 u16 16),Z1030,Z1030⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7836 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u124 (R u112 Z3307 112) 124),(R Z4806 u8 8)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5043 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1383,(R (R Z7006 u30 30) u70 70),Z1383,Z1383⟩,(R u113 Z2549 113),Z3680⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z5386,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u87 Z1615 87),(R Z7410 u64 64),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R Z2781 u126 126),(R Z4012 u8 8)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5761,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1962,(R (R Z7684 u64 64) u88 88),Z1962,Z1962⟩,(R u124 (R u107 Z3035 107) 124),Z4605⟩,⟨⟨(R u87 Z1082 87),(R (R Z6820 u30 30) u88 88),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u107 Z2232 107),Z3378,(R Z4853 u8 8)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5221,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1412,(R (R Z7109 u30 30) u88 88),Z1412,Z1412⟩,(R u113 Z2613 113),Z3756⟩,⟨⟨(R u107 Z554 107),Z5469,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7468,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u87 Z2828 87),(R Z4092 u76 76)⟩,⟨⟨(R u87 Z967 87),Z5827,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R Z2043 u111 111),Z7750,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u124 (R Z3103 u108 108) 124),(R (R Z4740 u8 8) u76 76)⟩,⟨⟨Z1130,Z6860,Z1130,Z1130⟩,(R u45 Z2310 45),Z3489,(R Z4885 u8 8)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5270,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1490 u30 30),(R (R Z7320 u16 16) u88 88),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u124 Z2668 124),Z3830⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5656,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u107 Z1819 107),(R Z7568 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2862 u64 64),Z4324⟩,⟨⟨Z998,(R Z6585 u30 30),Z998,Z998⟩,⟨(R u112 Z2084 112),(R Z7783 u30 30),(R u112 Z2084 112),(R u112 Z2084 112)⟩,(R u62 (R Z3183 u30 30) 62),(R Z4778 u8 8)⟩,⟨⟨(R u87 Z1193 87),(R Z6932 u70 70),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u112 Z2481 112),Z3547,(R Z4957 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4965 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z6939 u70 70),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,(R u112 (R (R Z2486 u108 108) u111 111) 112),Z3566⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z5278,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1506,(R (R Z7340 u16 16) u88 88),Z1506,Z1506⟩,(R u124 Z2674 124),Z3868⟩,⟨⟨(R u78 (R u74 Z698 74) 78),Z5666,(R u78 (R u74 Z698 74) 78),(R u78 (R u74 Z698 74) 78)⟩,⟨Z1837,(R Z7599 u30 30),Z1837,Z1837⟩,Z2869,Z4356⟩,⟨⟨Z1003,(R Z6713 u70 70),Z1003,Z1003⟩,⟨(R u112 Z2090 112),(R (R Z7790 u30 30) u64 64),(R u112 Z2090 112),(R u112 Z2090 112)⟩,(R Z3235 u64 64),(R Z4789 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5020 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1293,(R (R Z6976 u70 70) u88 88),Z1293,Z1293⟩,(R u113 Z2517 113),Z3635⟩,⟨⟨Z341,Z5319,Z341,Z341⟩,⟨Z1584,(R Z7379 u16 16),Z1584,Z1584⟩,(R u62 Z2748 62),(R (R Z3976 u8 8) u76 76)⟩,⟨⟨(R u112 (R u78 Z807 78) 112),Z5728,(R u112 (R u78 Z807 78) 112),(R u112 (R u78 Z807 78) 112)⟩,⟨(R Z1889 u108 108),(R Z7667 u88 88),(R Z1889 u108 108),(R Z1889 u108 108)⟩,(R u62 (R u26 Z2965 26) 62),Z4552⟩,⟨⟨Z1039,(R Z6784 u30 30),Z1039,Z1039⟩,⟨(R (R Z2202 u108 108) u110 110),(R Z7847 u64 64),(R (R Z2202 u108 108) u110 110),(R (R Z2202 u108 108) u110 110)⟩,Z3328,(R Z4839 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5198,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1392,(R (R Z7030 u64 64) u70 70),Z1392,Z1392⟩,(R u113 Z2554 113),Z3688⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5445,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1625,(R Z7424 u88 88),Z1625,Z1625⟩,(R Z2786 u126 126),(R Z4036 u8 8)⟩,⟨⟨Z922,Z5770,Z922,Z922⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z7702 u30 30),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,(R u107 Z3045 107),Z4636⟩,⟨⟨Z1098,(R (R Z6828 u64 64) u88 88),Z1098,Z1098⟩,(R (R (R u107 Z2241 107) u108 108) u111 111),Z3433,(R Z4861 u8 8)⟩⟩,⟨⟨⟨Z180,Z5254,Z180,Z180⟩,⟨Z1421,(R (R Z7144 u30 30) u64 64),Z1421,Z1421⟩,Z2628,Z3799⟩,⟨⟨Z573,Z5480,Z573,Z573⟩,⟨Z1754,(R (R Z7503 u30 30) u88 88),Z1754,Z1754⟩,Z2841,Z4194⟩,⟨⟨(R u87 Z979 87),Z6010,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2049,(R Z7770 u30 30),Z2049,Z2049⟩,(R u45 Z3121 45),(R (R Z4745 u8 8) u76 76)⟩,⟨⟨(R (R Z1145 u70 70) u88 88),(R Z6886 u70 70),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,(R u109 Z2324 109),Z3500,(R Z4922 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4998 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1214,(R Z6943 u70 70),Z1214,Z1214⟩,(R u49 Z2497 49),Z3589⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z5286,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1514,(R Z7354 u16 16),Z1514,Z1514⟩,(R u49 Z2688 49),Z3876⟩,⟨⟨Z724,Z5681,Z724,Z724⟩,⟨Z1856,(R Z7629 u64 64),Z1856,Z1856⟩,Z2877,Z4484⟩,⟨⟨Z1007,(R Z6724 u70 70),Z1007,Z1007⟩,⟨Z2094,(R (R Z7795 u30 30) u64 64),Z2094,Z2094⟩,(R Z3258 u111 111),(R Z4795 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5028 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1305 u90 90),(R (R Z6991 u64 64) u70 70),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u49 Z2524 49),Z3656⟩,⟨⟨(R u87 Z345 87),Z5353,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1600 87),(R Z7392 u16 16),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u62 Z2754 62),(R Z3984 u8 8)⟩,⟨⟨(R u112 (R u78 Z819 78) 112),Z5739,(R u112 (R u78 Z819 78) 112),(R u112 (R u78 Z819 78) 112)⟩,⟨(R u109 Z1924 109),(R Z7674 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2999,Z4562⟩,⟨⟨(R Z1064 u23 23),(R Z6792 u64 64),(R Z1064 u23 23),(R Z1064 u23 23)⟩,(R u43 Z2217 43),Z3352,(R Z4843 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5211,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1400,(R Z7065 u16 16),Z1400,Z1400⟩,(R u113 Z2558 113),Z3712⟩,⟨⟨(R u78 (R u74 Z503 74) 78),Z5455,(R u78 (R u74 Z503 74) 78),(R u78 (R u74 Z503 74) 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7433 u64 64) u88 88),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R Z2809 u23 23),(R Z4060 u76 76)⟩,⟨⟨(R Z933 u90 90),Z5785,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1996,(R Z7735 u30 30),Z1996,Z1996⟩,(R u124 Z3089 124),Z4672⟩,⟨⟨Z1105,(R Z6848 u30 30),Z1105,Z1105⟩,(R u45 Z2299 45),Z3439,(R Z4868 u8 8)⟩⟩,⟨⟨⟨Z190,Z5260,Z190,Z190⟩,⟨Z1430,(R Z7294 u16 16),Z1430,Z1430⟩,(R Z2653 u60 60),Z3816⟩,⟨⟨(R Z589 u10 10),Z5488,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1780,(R Z7530 u64 64),Z1780,Z1780⟩,Z2847,Z4224⟩,⟨⟨Z991,Z6330,Z991,Z991⟩,⟨Z2061,(R (R Z7775 u30 30) u64 64),Z2061,Z2061⟩,(R u109 Z3150 109),(R Z4769 u8 8)⟩,⟨⟨(R u87 Z1186 87),(R Z6898 u70 70),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R (R (R u109 Z2328 109) u110 110) u111 111),Z3517,(R Z4930 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5005 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1223 u23 23),(R (R Z6959 u70 70) u88 88),(R Z1223 u23 23),(R Z1223 u23 23)⟩,(R u113 Z2508 113),Z3614⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z5294,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z7364 u16 16) u30 30),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,(R u113 Z2713 113),Z3880⟩,⟨⟨(R Z749 u16 16),Z5708,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1870,(R Z7647 u88 88),Z1870,Z1870⟩,(R Z2888 u88 88),Z4512⟩,⟨⟨Z1019,(R Z6739 u30 30),Z1019,Z1019⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7829 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u124 Z3295 124),(R Z4803 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5035 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u26 (R Z1333 u10 10) 26) u30 30),(R (R Z7003 u30 30) u70 70),(R (R u26 (R Z1333 u10 10) 26) u30 30),(R (R u26 (R Z1333 u10 10) 26) u30 30)⟩,(R u49 Z2528 49),Z3672⟩,⟨⟨Z386,Z5375,Z386,Z386⟩,⟨Z1611,(R Z7402 u30 30),Z1611,Z1611⟩,Z2773,(R Z4004 u8 8)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5754,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1943,(R Z7679 u88 88),Z1943,Z1943⟩,(R u124 (R u107 Z3028 107) 124),Z4576⟩,⟨⟨(R u87 Z1071 87),Z6801,(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u43 Z2223 43),Z3372,(R Z4850 u8 8)⟩⟩,⟨⟨⟨Z161,Z5215,Z161,Z161⟩,⟨Z1408,Z7079,Z1408,Z1408⟩,(R u49 Z2590 49),Z3733⟩,⟨⟨(R u43 Z522 43),Z5464,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1677 u88 88),(R Z7457 u30 30),(R Z1677 u88 88),(R Z1677 u88 88)⟩,Z2815,(R Z4084 u76 76)⟩,⟨⟨(R Z958 u23 23),Z5806,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z2020,Z7743,Z2020,Z2020⟩,(R u124 (R Z3099 u108 108) 124),(R (R Z4735 u8 8) u76 76)⟩,⟨⟨Z1114,(R Z6852 u30 30),Z1114,Z1114⟩,(R u45 Z2307 45),Z3465,(R Z4876 u8 8)⟩⟩,⟨⟨⟨Z194,Z5267,Z194,Z194⟩,⟨Z1466,(R Z7300 u16 16),Z1466,Z1466⟩,(R u124 Z2663 124),Z3825⟩,⟨⟨(R u45 Z631 45),Z5505,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u43 Z1789 43),(R Z7535 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2856,Z4240⟩,⟨⟨Z995,(R Z6477 u88 88),Z995,Z995⟩,⟨(R u112 Z2080 112),(R Z7779 u30 30),(R u112 Z2080 112),(R u112 Z2080 112)⟩,(R (R u62 (R Z3180 u30 30) 62) u64 64),(R Z4775 u8 8)⟩,⟨⟨(R u87 Z1190 87),(R (R Z6922 u16 16) u70 70),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u45 (R u43 Z2393 43) 45),Z3525,(R Z4954 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5013 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1227 u8 8),(R (R Z6970 u64 64) u70 70),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u113 Z2512 113),Z3618⟩,⟨⟨(R u87 Z332 87),Z5309,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1576,(R (R Z7368 u16 16) u30 30),Z1576,Z1576⟩,(R u113 Z2720 113),Z3884⟩,⟨⟨(R Z773 u111 111),Z5713,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R Z1884 u108 108),(R (R Z7655 u30 30) u88 88),(R Z1884 u108 108),(R Z1884 u108 108)⟩,(R u113 Z2928 113),Z4524⟩,⟨⟨Z1031,(R Z6775 u16 16),Z1031,Z1031⟩,⟨Z2176,Z7837,Z2176,Z2176⟩,(R u124 (R u112 Z3309 112) 124),(R Z4807 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5046 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1385,(R (R (R Z7008 u30 30) u64 64) u70 70),Z1385,Z1385⟩,(R u113 Z2550 113),Z3682⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z5393,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u87 Z1616 87),(R Z7411 u88 88),(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R Z2782 u126 126),(R Z4016 u8 8)⟩,⟨⟨Z883,Z5762,Z883,Z883⟩,⟨Z1964,(R (R Z7686 u64 64) u88 88),Z1964,Z1964⟩,(R u107 Z3037 107),Z4607⟩,⟨⟨(R u87 Z1083 87),(R Z6822 u88 88),(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u107 Z2233 107),Z3380,(R Z4855 u8 8)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5247,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1413,(R Z7114 u88 88),Z1413,Z1413⟩,(R u113 Z2614 113),Z3763⟩,⟨⟨(R u107 Z556 107),Z5472,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7471,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u87 Z2831 87),(R Z4096 u76 76)⟩,⟨⟨(R u87 Z968 87),Z5834,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z2044 u111 111),Z7755,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u124 (R Z3104 u108 108) 124),(R (R Z4741 u8 8) u76 76)⟩,⟨⟨Z1139,(R Z6862 u64 64),Z1139,Z1139⟩,(R u45 Z2311 45),Z3491,(R Z4888 u8 8)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5271,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1494,(R Z7328 u16 16),Z1494,Z1494⟩,(R u124 Z2669 124),Z3831⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5659,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u107 Z1827 107),(R (R Z7569 u30 30) u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2864 u64 64),Z4330⟩,⟨⟨Z999,(R (R Z6597 u30 30) u64 64),Z999,Z999⟩,⟨(R u112 Z2086 112),(R Z7784 u30 30),(R u112 Z2086 112),(R u112 Z2086 112)⟩,(R (R u62 (R Z3184 u30 30) 62) u64 64),(R Z4780 u8 8)⟩,⟨⟨(R u87 Z1194 87),(R Z6933 u70 70),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u112 (R (R (R Z2482 u108 108) u110 110) u111 111) 112),Z3550,(R Z4958 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19846 ok19846)
