import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s28563 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6936768500368374268044) (lf 9298239993616737894484) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300559) (lf 6567779561946705330196) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523751535) (lf 7674728343549600366652) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624500363) (lf 14227767363) (lf 13624500363) (lf 13624500363)) (node (lf 33538661720085) (lf 1004403883784994864) (lf 33538661720085) (lf 33538661720085)) (node (lf 974937) (lf 1044928582776586282) (lf 974937) (lf 974937)) (lf 66528305913909)) (node (node (lf 10805764233) (lf 1135001672419213340) (lf 10805764233) (lf 10805764233)) (node (lf 1126004373065121946) (lf 720654015100207116) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 8389369885) (lf 6936804524210208047140) (lf 8389369885) (lf 8389369885)) (lf 2089211)) (node (node (lf 15637815463) (lf 131954818023496) (lf 15637815463) (lf 15637815463)) (node (lf 1613893) (lf 7010609501709550452748) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 8707664940288851722288) (lf 15638257863) (lf 15638257863)) (lf 3326245))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 2886000655) (lf 950363984375562252) (lf 2886000655) (lf 2886000655)) (node (lf 53331750412361) (lf 96766955749396) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788341966) (lf 134153170223166) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 647183) (lf 17046683683) (lf 647183) (lf 647183)) (node (lf 134702591025317) (lf 1071979319478042684) (lf 134702591025317) (lf 134702591025317)) (node (lf 1630359) (lf 936846589766008882) (lf 1630359) (lf 1630359)) (lf 136905641074869)) (node (node (lf 972878685320413320) (lf 1135017065582231580) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953559221) (lf 765699906978791436) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457315920) (lf 130852890460196) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1139548161054703804)) (node (node (lf 1044931881714614408) (lf 136354475212896) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15503843527) (lf 9003074034455920082956) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803303) (lf 107763951239216) (lf 136905372803303) (lf 136905372803303)) (lf 3506497))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 4362477613) (lf 1004407180038225934) (lf 4362477613) (lf 4362477613)) (node (lf 132505178595529) (lf 107762072190996) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510795824) (lf 130857722298476) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436219401) (lf 1008911876090232867) (lf 5436219401) (lf 5436219401)) (node (lf 4362543157) (lf 5239505895649074839560) (lf 4362543157) (lf 4362543157)) (node (lf 16711885001) (lf 1071961175657136190) (lf 16711885001) (lf 16711885001)) (lf 17114800375)) (node (node (lf 10478164998020038557708) (lf 1144046255204073500) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 17114341567) (lf 7674584201973245181964) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 6567833617236861780010) (lf 1990887) (lf 1990887)) (lf 1148553160883421374)) (node (node (lf 33538124898317) (lf 8265006135112823734324) (lf 33538124898317) (lf 33538124898317)) (node (lf 128106595131529) (lf 8781442890692871716878) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 9002839868166017318962) (lf 7449960491) (lf 7449960491)) (lf 3359055))) (node (node (node (lf 13490004103) (lf 136352529055772) (lf 13490004103) (lf 13490004103)) (node (lf 33538930286643) (lf 950362886474530852) (lf 33538930286643) (lf 33538930286643)) (node (lf 102762974726248130400632900) (lf 1098968479770247204) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1085498367650955440)) (node (node (lf 46731190509573) (lf 11543085084) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819341467) (lf 855771899257929736) (lf 12819341467) (lf 12819341467)) (node (lf 1826971) (lf 6936741473815424745508) (lf 1826971) (lf 1826971)) (lf 1121531563521933528)) (node (node (lf 15369347237) (lf 116560312827956) (lf 15369347237) (lf 15369347237)) (node (lf 106115691389089) (lf 7010555458514021908492) (lf 106115691389089) (lf 106115691389089)) (node (lf 7852564517) (lf 104465013653546) (lf 7852564517) (lf 7852564517)) (lf 3522833)) (node (node (lf 103915460059301) (lf 9150539929242110165056) (lf 103915460059301) (lf 103915460059301)) (node (lf 7315529797) (lf 8707800029585975410702) (lf 7315529797) (lf 7315529797)) (node (lf 110016824881924623630630956) (lf 8707709980683172020280) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (node (lf 8707709974640019669132) (lf 1004379691844468744) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405532717199) (lf 8707601874500905631764) (lf 131405532717199) (lf 131405532717199)) (node (lf 110621361578709332567834702) (lf 114361826410556) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 237581) (lf 16107044899) (lf 237581) (lf 237581)) (node (lf 101716973740197) (lf 1071979318672736304) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038938879508502) (lf 801737501433020464) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 112434676543674628493180980)) (node (node (lf 14563942549) (lf 1116991671687872540) (lf 14563942549) (lf 14563942549)) (node (lf 35738221977629) (lf 7674485122781442850828) (lf 35738221977629) (lf 35738221977629)) (node (lf 138553499295956) (lf 101166076067876) (lf 138553499295956) (lf 138553499295956)) (lf 68727329366077)) (node (node (lf 12416589989) (lf 116562057658446) (lf 12416589989) (lf 12416589989)) (node (lf 125908377215173) (lf 9002857861673805905932) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 8560118009296671146032) (lf 16040911015) (lf 16040911015)) (lf 3162419))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 4228177935) (lf 1004417075508805644) (lf 4228177935) (lf 4228177935)) (node (lf 7583965263) (lf 8707664924895688933396) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946257) (lf 130855037943876) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13825597578) (lf 1135014320024813612) (lf 13825597578) (lf 13825597578)) (node (lf 6936804533563976614036) (lf 14966816828) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973385289) (lf 11946688562) (lf 5973385289) (lf 5973385289)) (lf 134705544077493)) (node (node (lf 1270030489893355530) (lf 1144027563506122780) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 16980091061) (lf 846764700271607820) (lf 16980091061) (lf 16980091061)) (node (lf 1013431976714764448) (lf 8560090982201348735014) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1139544861982818492)) (node (node (lf 10994736873683535806474) (lf 138554572243056) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1646665) (lf 9002677718788222386190) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 114361021104176) (lf 15638257865) (lf 15638257865)) (lf 3195205))) (node (node (node (lf 9597689991) (lf 1597468) (lf 9597689991) (lf 9597689991)) (node (lf 12953460909) (lf 1062965520469164052) (lf 12953460909) (lf 12953460909)) (node (lf 123159329751240) (lf 130851816718356) (lf 123159329751240) (lf 123159329751240)) (lf 132507192107217)) (node (node (lf 1225023082331209736) (lf 1080971125838446656) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 12953526453) (lf 7674476113383164837896) (lf 12953526453) (lf 12953526453)) (node (lf 1007709) (lf 13959954512) (lf 1007709) (lf 1007709)) (lf 1144050661371822310)) (node (node (lf 352291) (lf 105564659515436) (lf 352291) (lf 352291)) (node (lf 35738356260913) (lf 8560036924712169029644) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925315) (lf 96768432144426) (lf 1925315) (lf 1925315)) (lf 3285391)) (node (node (lf 26941055082509) (lf 9150512901047276126260) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560226109437932765320) (lf 9002839848374808018958) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 104465550524466) (lf 15906726059) (lf 15906726059)) (lf 3375445))) (node (node (node (lf 1138699) (lf 11543273516) (lf 1138699) (lf 1138699)) (node (lf 33538661834789) (lf 1071979317867429924) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704738771141) (lf 801732003874881574) (lf 134704738771141) (lf 134704738771141)) (lf 16577896691)) (node (node (lf 14295408787) (lf 13825064988) (lf 14295408787) (lf 14295408787)) (node (lf 16845873331) (lf 10738532360) (lf 16845873331) (lf 16845873331)) (node (lf 2056347) (lf 6567833613938326896676) (lf 2056347) (lf 2056347)) (lf 1121531562716496056)) (node (node (lf 8412526040113556504708) (lf 138550545711156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557105825) (lf 9002803818478277361676) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638241477) (lf 8707800044979138199594) (lf 15638241477) (lf 15638241477)) (lf 3293467)) (node (node (lf 130304812884139) (lf 9371954901322555981888) (lf 130304812884139) (lf 130304812884139)) (node (lf 12249124504285802479684) (lf 134149948997646) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 139104396091621) (lf 8560172056890246201400) (lf 139104396091621) (lf 139104396091621)) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 1335431) (lf 1335431)) (node (lf 3288686607) (lf 1071979315988381704) (lf 3288686607) (lf 3288686607)) (node (lf 8781650092566125297806) (lf 6494019607249497178132) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192058063) (lf 129754989428796) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9463480452) (lf 16643981347) (lf 9463480452) (lf 9463480452)) (node (lf 103915996995733) (lf 1062965522482430002) (lf 103915996995733) (lf 103915996995733)) (node (lf 2023641) (lf 882802294725836848) (lf 2023641) (lf 2023641)) (lf 139104664576213)) (node (node (lf 12416458889) (lf 927847081589604380) (lf 12416458889) (lf 12416458889)) (node (lf 68723839311901) (lf 6567707499954620760076) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843423) (lf 103365099356196) (lf 1843423) (lf 1843423)) (lf 14020088513050138345532)) (node (node (lf 15637880997) (lf 138552290541646) (lf 15637880997) (lf 15637880997)) (node (lf 954873085387358340) (lf 104463000387596) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1908841) (lf 7010609521500759752752) (lf 1908841) (lf 1908841)) (lf 3244349))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 11142328850567661928462) (lf 14966423564) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 7584096337) (lf 7674674278363839266836) (lf 7584096337) (lf 7584096337)) (node (lf 62129856716849) (lf 8781713142954398154832) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288457229) (lf 1008913530995081268) (lf 3288457229) (lf 3288457229)) (node (lf 4228325427) (lf 1062965523690389572) (lf 4228325427) (lf 4228325427)) (node (lf 8120901705) (lf 1044936279357980728) (lf 8120901705) (lf 8120901705)) (lf 9150688575524852891828)) (node (node (lf 33537051025429) (lf 1135023662652096540) (lf 33537051025429) (lf 33537051025429)) (node (lf 139101174472877) (lf 1044923083876270092) (lf 139101174472877) (lf 139101174472877)) (node (lf 942181) (lf 103365233573926) (lf 942181) (lf 942181)) (lf 14093884496544365527102)) (node (node (lf 1417261) (lf 139654889193596) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877828) (lf 765699907113009166) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241481) (lf 8781713125362212110384) (lf 15638241481) (lf 15638241481)) (lf 3408201))) (node (node (node (lf 11208351879) (lf 113260637044764) (lf 11208351879) (lf 11208351879)) (node (lf 131954281685164) (lf 122606687879206) (lf 131954281685164) (lf 131954281685164)) (node (lf 131956429430984) (lf 792723705108496420) (lf 131956429430984) (lf 131956429430984)) (lf 132507191877809)) (node (node (lf 10134659219) (lf 1080980471888609364) (lf 10134659219) (lf 10134659219)) (node (lf 16711622837) (lf 6936615357632695353352) (lf 16711622837) (lf 16711622837)) (node (lf 1007643) (lf 1071986464424575084) (lf 1007643) (lf 1007643)) (lf 13872496543863466164280)) (node (node (lf 1400995) (lf 123156845821996) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 6789167508031340363788) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315726437) (lf 8560118005998136262698) (lf 7315726437) (lf 7315726437)) (lf 3514795)) (node (node (lf 59926672416781) (lf 9150666023434607001652) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 8781496933888400261134) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 114361155321906) (lf 15772246187) (lf 15772246187)) (lf 3490133))) (node (node (node (lf 9597722763) (lf 12080144436) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412517) (lf 1004399485067329574) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206549) (lf 1098969579281874982) (lf 134705007206549) (lf 134705007206549)) (lf 9224480056519836713138)) (node (node (lf 954862087049461892) (lf 16643981340) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819259547) (lf 101164197019656) (lf 12819259547) (lf 12819259547)) (node (lf 794717) (lf 9002803831672416895012) (lf 794717) (lf 794717)) (lf 8523833459)) (node (node (lf 15503515783) (lf 116561118134336) (lf 15503515783) (lf 15503515783)) (node (lf 869299194305118368) (lf 8707664920497642422284) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906676901) (lf 9003056036550084984874) (lf 15906676901) (lf 15906676901)) (lf 3473693)) (node (node (lf 130304007577765) (lf 8855365006862502707272) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124504285399777292) (lf 792721505279934484) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1135039063399416036) (lf 114361557975096) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342691)))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 7449485351) (lf 950350790235832332) (lf 7449485351) (lf 7449485351)) (node (lf 5436465225) (lf 6789194534027151147028) (lf 5436465225) (lf 5436465225)) (node (lf 9372026984762366017742) (lf 107764890763326) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 11543879812) (lf 16912449571) (lf 11543879812) (lf 11543879812)) (node (lf 134702322573461) (lf 950373882933149752) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827015) (lf 1071953479075741744) (lf 1827015) (lf 1827015)) (lf 139104933028053)) (node (node (lf 972865490509791368) (lf 1116998268757737500) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 68723570745373) (lf 9002677717688710758412) (lf 68723570745373) (lf 68723570745373)) (node (lf 12986944728738600517712) (lf 114360215797796) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 139104664527069)) (node (node (lf 15637815433) (lf 136353669906516) (lf 15637815433) (lf 15637815433)) (node (lf 5302198343) (lf 8560226075896518934540) (lf 5302198343) (lf 5302198343)) (node (lf 13282160193960349040712) (lf 103365904662576) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375425))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 7583703085) (lf 1004396184921784334) (lf 7583703085) (lf 7583703085)) (node (lf 6510223433) (lf 8707709960891962720276) (lf 6510223433) (lf 6510223433)) (node (lf 62129454063665) (lf 8781713156148537688168) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219407) (lf 1135014320561684532) (lf 5436219407) (lf 5436219407)) (node (lf 11437512784544570687526) (lf 1071984269629177960) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1777877) (lf 1062952876890751036) (lf 1777877) (lf 1777877)) (lf 8523817079)) (node (node (lf 10478164980977407000588) (lf 1135030259721961500) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 532543) (lf 6493992581253686394892) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 9003056034351061729318) (lf 1925349) (lf 1925349)) (lf 140204310388927)) (node (node (lf 59926672416811) (lf 9150593961442522431532) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455614601) (lf 10738581518) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712016073) (lf 134152230699056) (lf 16712016073) (lf 16712016073)) (lf 3391821))) (node (node (node (lf 7305658333200028598407) (lf 123156241842204) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308936883) (lf 129757338665068) (lf 16308936883) (lf 16308936883)) (node (lf 1990867) (lf 855774099891798052) (lf 1990867) (lf 1990867)) (lf 1085498367919587536)) (node (node (lf 7748434236364146507923) (lf 1117024662070427760) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 747685508200841224) (lf 16711688377) (lf 16711688377)) (node (lf 1810635) (lf 91270471270436) (lf 1810635) (lf 1810635)) (lf 136905775554793)) (node (node (lf 10773348923200854310916) (lf 139649520484396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187618913452080) (lf 93467883945996) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852630117) (lf 8560136020396645777450) (lf 7852630117) (lf 7852630117)) (lf 3326217)) (node (node (lf 59927477723149) (lf 8855337980866691924032) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893197963) (lf 104463134605326) (lf 13893197963) (lf 13893197963)) (node (lf 8389533805) (lf 129754318340146) (lf 8389533805) (lf 8389533805)) (lf 3391835))) (node (node (node (lf 10403045515) (lf 13423370312) (lf 10403045515) (lf 10403045515)) (node (lf 64325524332597) (lf 1004407181917274154) (lf 64325524332597) (lf 64325524332597)) (node (lf 9003002018649834406036) (lf 828755800662409258) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727329415221)) (node (node (lf 1237127) (lf 954857684640038940) (lf 1237127) (lf 1237127)) (node (lf 16845791403) (lf 8707800026287440527368) (lf 16845791403) (lf 16845791403)) (node (lf 8389369941) (lf 7674647265562168016932) (lf 8389369941) (lf 8389369941)) (lf 16980599019)) (node (node (lf 11208532105) (lf 138551351017536) (lf 11208532105) (lf 11208532105)) (node (lf 581699) (lf 8560117989505461846028) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 130853293113386) (lf 7449944167) (lf 7449944167)) (lf 3195173)) (node (node (lf 103915460010125) (lf 9150593980134220103758) (lf 103915460010125) (lf 103915460010125)) (node (lf 100948774286038799349235726) (lf 1098966279941685268) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930598572) (lf 129754720993336) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3178861))))) (node (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488486564) (lf 9150666047623862812768) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405666967751) (lf 6789140490831622602772) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211023) (lf 8707746011679214305340) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 14228676692) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524299813) (lf 950362887279837232) (lf 64325524299813) (lf 64325524299813)) (node (lf 729111) (lf 1062942981286101034) (lf 729111) (lf 729111)) (lf 68727329300533)) (node (node (lf 12416458903) (lf 1144008871808172060) (lf 12416458903) (lf 12416458903)) (node (lf 1126003272882405530) (lf 6493893502061884063756) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 15101305045) (lf 7674674287159932289060) (lf 15101305045) (lf 15101305045)) (lf 2056435)) (node (node (lf 12416508041) (lf 136352864600136) (lf 12416508041) (lf 12416508041)) (node (lf 5704851525) (lf 7231970430594467725324) (lf 5704851525) (lf 5704851525)) (node (lf 15638257831) (lf 9002812845468741419056) (lf 15638257831) (lf 15638257831)) (lf 3162411))) (node (node (node (lf 1409359877) (lf 3506553) (lf 1409359877) (lf 1409359877)) (node (lf 7449436199) (lf 1004407179904008204) (lf 7449436199) (lf 7449436199)) (node (lf 5436465225) (lf 6789203541226405904404) (lf 5436465225) (lf 5436465225)) (node (lf 1144045712696983758) (lf 8707800059272789360708) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9597698182) (lf 17046986878) (lf 9597698182) (lf 9597698182)) (node (lf 103915996881045) (lf 12617146428) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023575) (lf 1044932980823097394) (lf 2023575) (lf 2023575)) (lf 139104664461525)) (node (node (lf 1269787) (lf 1144024264971190300) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 792721504743063564) (lf 12953559213) (lf 12953559213)) (node (lf 123709890896033) (lf 134151425392676) (lf 123709890896033) (lf 123709890896033)) (lf 1139548161054572732)) (node (node (lf 1044936279761125512) (lf 138553498501216) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13893165191) (lf 129751768203276) (lf 13893165191) (lf 13893165191)) (node (lf 16175145191) (lf 8560226095687728234544) (lf 16175145191) (lf 16175145191)) (lf 3522881))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 62126769446957) (lf 1071979316391034894) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353743) (lf 114359142055956) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488242360368) (lf 134156257230956) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1225023080049508360) (lf 1008911880586788928) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 8120639541) (lf 720652915320127496) (lf 8120639541) (lf 8120639541)) (node (lf 1777865) (lf 12751994942) (lf 1777865) (lf 1777865)) (lf 16712130791)) (node (node (lf 15101075617) (lf 1135043453861691420) (lf 15101075617) (lf 15101075617)) (node (lf 17047224511) (lf 8707601870102859120652) (lf 17047224511) (lf 17047224511)) (node (lf 1892547) (lf 6789194546121779052586) (lf 1892547) (lf 1892547)) (lf 9408965512754617893054)) (node (node (lf 59927477723179) (lf 9298023803242437673012) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035209) (lf 96766553096206) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 101167015591986) (lf 16040960235) (lf 16040960235)) (lf 3408207))) (node (node (node (lf 1122437) (lf 138551552344092) (lf 1122437) (lf 1122437)) (node (lf 31339638579237) (lf 1004407181514620964) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762089264516544363790356) (lf 11007164452) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1085497268139327664)) (node (node (lf 46732801187861) (lf 12080021532) (lf 46732801187861) (lf 46732801187861)) (node (lf 16845889725) (lf 1044923083607834632) (lf 16845889725) (lf 16845889725)) (node (lf 2056403) (lf 7674611236765148987428) (lf 2056403) (lf 2056403)) (lf 1121531563521933496)) (node (node (lf 12148056197) (lf 123157382692916) (lf 12148056197) (lf 12148056197)) (node (lf 106115691323553) (lf 7231916387398939181068) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778560549) (lf 8560172049193664806954) (lf 6778560549) (lf 6778560549)) (lf 3178773)) (node (node (lf 95119232770189) (lf 8855446067257749012544) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436383245) (lf 114358739402766) (lf 5436383245) (lf 5436383245)) (node (lf 139104396091627) (lf 9002857885863061717048) (lf 139104396091627) (lf 139104396091627)) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488437388) (lf 1004380791356112904) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405532684431) (lf 9002749779680795328532) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735787) (lf 8781695117560772362300) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 368653) (lf 16107462768) (lf 368653) (lf 368653)) (node (lf 101716973740181) (lf 14161412144) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777875) (lf 828759099197292592) (lf 1777875) (lf 1777875)) (lf 139104933028083)) (node (node (lf 12416360585) (lf 1135006070465789980) (lf 12416360585) (lf 12416360585)) (node (lf 68723839311925) (lf 78074720927756) (lf 68723839311925) (lf 68723839311925)) (node (lf 794719) (lf 7674692301558441803812) (lf 794719) (lf 794719)) (lf 14020088513050675347548)) (node (node (lf 11879620745) (lf 123159127523406) (lf 11879620745) (lf 11879620745)) (node (lf 117111478853765) (lf 103363488743436) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 8707691961886615994416) (lf 16577781927) (lf 16577781927)) (lf 3326259))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 7449600039) (lf 1062965519932293132) (lf 7449600039) (lf 7449600039)) (node (lf 6510223433) (lf 9002812830075578630164) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946225) (lf 134153572876356) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13825597574) (lf 878307492533633076) (lf 13825597574) (lf 13825597574)) (node (lf 9002857885867424759972) (lf 1071979319612260414) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120901717) (lf 846777895753318456) (lf 8120901717) (lf 8120901717)) (lf 9298276040563618513108)) (node (node (lf 1269907) (lf 1008922871206674460) (lf 1269907) (lf 1269907)) (node (lf 16980091053) (lf 855771899526365196) (lf 16980091053) (lf 16980091053)) (node (lf 1013431976714698912) (lf 97867675353126) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 2089087)) (node (node (lf 11611234443) (lf 139654083887216) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 81373390077966) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803301) (lf 8707908134668730171440) (lf 136905372803301) (lf 136905372803301)) (lf 3260741))) (node (node (node (lf 11208302727) (lf 107214463729692) (lf 11208302727) (lf 11208302727)) (node (lf 16174686381) (lf 1062972117538930708) (lf 16174686381) (lf 16174686381)) (node (lf 131955422773448) (lf 134150351650836) (lf 131955422773448) (lf 131955422773448)) (lf 132507192107185)) (node (node (lf 3422724115) (lf 1116999922857476160) (lf 3422724115) (lf 3422724115)) (node (lf 12953526453) (lf 76974940848136) (lf 12953526453) (lf 12953526453)) (node (lf 761883) (lf 1062977066146562152) (lf 761883) (lf 761883)) (lf 2039929)) (node (node (lf 417827) (lf 109962706092076) (lf 417827) (lf 417827)) (node (lf 35738356228145) (lf 91268860657676) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925283) (lf 8560090984400371990570) (lf 1925283) (lf 1925283)) (lf 3293443)) (node (node (lf 59926672416805) (lf 8265096207105371308084) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262138234951729288) (lf 101164599672846) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 8560172053591711318066) (lf 16846282987) (lf 16846282987)) (lf 3391829))) (node (node (node (lf 1812045835) (lf 13087637548) (lf 1812045835) (lf 1812045835)) (node (lf 33538661834773) (lf 14161313828) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704738771093) (lf 828753601639153702) (lf 134704738771093) (lf 134704738771093)) (lf 16846332147)) (node (node (lf 12147925125) (lf 14227767324) (lf 12147925125) (lf 12147925125)) (node (lf 12684976283) (lf 93467615510536) (lf 12684976283) (lf 12684976283)) (node (lf 9224371956932425629850) (lf 6789194542823244169252) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1121530463204868280)) (node (node (lf 1368103) (lf 139650057355316) (lf 1368103) (lf 1368103)) (node (lf 106115288670369) (lf 96766418878476) (lf 106115288670369) (lf 106115288670369)) (node (lf 15638241445) (lf 114360618450986) (lf 15638241445) (lf 15638241445)) (lf 3375389)) (node (node (lf 130303739125901) (lf 9298276011418640646208) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249052440094292082700) (lf 738678309751390228) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 132507057823917) (lf 107764488110136) (lf 132507057823917) (lf 132507057823917)) (lf 3162467)))) (node (node (node (node (lf 1597575) (lf 3178869) (lf 1597575) (lf 1597575)) (node (lf 7449485355) (lf 1004380791624548364) (lf 7449485355) (lf 7449485355)) (node (lf 8781650092566125265038) (lf 8707628896098669903892) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 130854501072956) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 94567463469188) (lf 16644333688) (lf 94567463469188) (lf 94567463469188)) (node (lf 134702859460787) (lf 1062972119552196658) (lf 134702859460787) (lf 134702859460787)) (node (lf 1777815) (lf 936845490254381104) (lf 1777815) (lf 1777815)) (lf 139104664576181)) (node (node (lf 14563942537) (lf 954868679756480540) (lf 14563942537) (lf 14563942537)) (node (lf 33538661785629) (lf 6789068428839538032652) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827023) (lf 104464611000356) (lf 1827023) (lf 1827023)) (lf 14020088509751603462204)) (node (node (lf 15637717129) (lf 139651802185806) (lf 15637717129) (lf 15637717129)) (node (lf 1026930679425286276) (lf 7674728317161321299980) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642343) (lf 7231970450385677025328) (lf 66528037642343) (lf 66528037642343)) (lf 3277117))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 122606285078542) (lf 1450033) (lf 1450033)) (node (lf 794705) (lf 8707691946493453205524) (lf 794705) (lf 794705)) (node (lf 62129722695761) (lf 129756331606096) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5435940877) (lf 1116991671687872547) (lf 5435940877) (lf 5435940877)) (node (lf 3825623079) (lf 14966882372) (lf 3825623079) (lf 3825623079)) (node (lf 15101272277) (lf 12349341752) (lf 15101272277) (lf 15101272277)) (lf 9298262528114529304756)) (node (node (lf 33537051025421) (lf 1144030862041055260) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100905971885) (lf 1062937482385784844) (lf 139100905971885) (lf 139100905971885)) (node (lf 942183) (lf 104464745218086) (lf 942183) (lf 942183)) (lf 14093884494345342271550)) (node (node (lf 26941055131685) (lf 8264952087519248678956) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135164195684672269221896) (lf 792721504877281294) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905372803273) (lf 9003074054247129382960) (lf 136905372803273) (lf 136905372803273)) (lf 3424585))) (node (node (node (lf 13355835527) (lf 116559171977244) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 122606956314666) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 801730904363253796) (lf 696403) (lf 696403)) (lf 132507057856721)) (node (node (lf 10403094675) (lf 1117009268907638868) (lf 10403094675) (lf 10403094675)) (node (lf 16711622837) (lf 7674485120582419595272) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608356753915930) (lf 15839002732) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 13872496543863466033208)) (node (node (lf 1466531) (lf 131952938975276) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 6936741460621285212172) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 8707691958588081111082) (lf 7852597349) (lf 7852597349)) (lf 3178761)) (node (node (lf 33538124849165) (lf 9372026952319524274228) (lf 33538124849165) (lf 33538124849165)) (node (lf 647243) (lf 103363622961166) (lf 647243) (lf 647243)) (node (lf 9224444023324234301610) (lf 8781695112063214223410) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539285))) (node (node (node (lf 10403029131) (lf 13087703092) (lf 10403029131) (lf 10403029131)) (node (lf 64324987412501) (lf 1004407181648838694) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 11141382182) (lf 134704470204565) (lf 134704470204565)) (lf 2007157)) (node (node (lf 1237015) (lf 16912449564) (lf 1237015) (lf 1237015)) (node (lf 12819194011) (lf 7674692286165279014920) (lf 12819194011) (lf 12819194011)) (node (lf 8389402717) (lf 96768029491236) (lf 8389402717) (lf 8389402717)) (lf 8523833451)) (node (node (lf 126455045701766) (lf 123158187999296) (lf 126455045701766) (lf 126455045701766)) (node (lf 869299194036617376) (lf 9002812825677532119052) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16443547845) (lf 127554758180906) (lf 16443547845) (lf 16443547845)) (lf 3490077)) (node (node (lf 103915728511117) (lf 8855446071655795523656) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124504285802430476) (lf 801728704534691860) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 9298240007368016167084) (lf 8781695115361749106744) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3211625)))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 4228259855) (lf 1004393985764278284) (lf 4228259855) (lf 4228259855)) (node (lf 6510223439) (lf 6936768486617095995412) (lf 6510223439) (lf 6510223439)) (node (lf 1144046262788374758) (lf 127556100358206) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1171471) (lf 16912769148) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 14966784056) (lf 103916265447589) (lf 103916265447589)) (node (lf 2023647) (lf 1098975076840013872) (lf 2023647) (lf 2023647)) (lf 139104933028021)) (node (node (lf 972878685320429716) (lf 1135012667535654940) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11658630518499183001628) (lf 81373255860236) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 12986944728738600517712) (lf 127554355527716) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 139104664527037)) (node (node (lf 15637880969) (lf 138552693194836) (lf 15637880969) (lf 15637880969)) (node (lf 13893181639) (lf 8707800028486463782924) (lf 13893181639) (lf 13893181639)) (node (lf 13282196222757368004680) (lf 7674701315354766327856) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3408193))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 532529) (lf 1004399483456716814) (lf 532529) (lf 532529)) (node (lf 7583965257) (lf 9002857866071852417044) (lf 7583965257) (lf 7583965257)) (node (lf 13577312605488510992464) (lf 129757942218856) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288440841) (lf 900827140743299136) (lf 3288440841) (lf 3288440841)) (node (lf 11437512784544570687510) (lf 1071986468652433516) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 15101272265) (lf 12617777212) (lf 15101272265) (lf 15101272265)) (lf 991351)) (node (node (lf 10478164998020038606868) (lf 1144037459110920220) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523358271) (lf 6567779557548658819084) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 127554489745446) (lf 1990885) (lf 1990885)) (lf 1148555360443678942)) (node (node (lf 33538124898341) (lf 9372026947921477763116) (lf 33538124898341) (lf 33538124898341)) (node (lf 119311039013061) (lf 90169483231246) (lf 119311039013061) (lf 119311039013061)) (node (lf 9150666052579048063176) (lf 6936804531906789441586) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440973))) (node (node (node (lf 1122313) (lf 123151745310748) (lf 1122313) (lf 1122313)) (node (lf 16308920467) (lf 130856850292846) (lf 16308920467) (lf 16308920467)) (node (lf 1728659) (lf 882795697656070180) (lf 1728659) (lf 1728659)) (lf 1085498367919587504)) (node (node (lf 1220629) (lf 1135039060579942512) (lf 1220629) (lf 1220629)) (node (lf 2039993) (lf 765699906710355976) (lf 2039993) (lf 2039993)) (node (lf 2056413) (lf 6494019616045590200356) (lf 2056413) (lf 2056413)) (lf 136905641238745)) (node (node (lf 10773348927598900822020) (lf 105565196386356) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115691421881) (lf 6567833600744187363340) (lf 106115691421881) (lf 106115691421881)) (node (lf 7315693637) (lf 8707709972986590625834) (lf 7315693637) (lf 7315693637)) (lf 3375377)) (node (node (lf 103915728511147) (lf 8265069192104676802624) (lf 103915728511147) (lf 103915728511147)) (node (lf 15772246155) (lf 7674728318260832927758) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930605) (lf 130853829984306) (lf 68727060930605) (lf 68727060930605)) (lf 3318163))) (node (node (node (lf 11476787339) (lf 13826023502) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 1071979318270083114) (lf 31339638464533) (lf 31339638464533)) (node (lf 9002984002601856041108) (lf 846770199171924010) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727597867093)) (node (node (lf 10805764245) (lf 1008900880973791260) (lf 10805764245) (lf 10805764245)) (node (lf 855787295240175770) (lf 114358336749576) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6241820701) (lf 8707664933691781955620) (lf 6241820701) (lf 6241820701)) (lf 2072827)) (node (node (lf 15637733541) (lf 139650862661696) (lf 15637733541) (lf 15637733541)) (node (lf 1614019) (lf 8707691942095406694412) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 134151828045866) (lf 7047274535) (lf 7047274535)) (lf 3227941)) (node (node (lf 130304812884133) (lf 8855446078252865290324) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465358) (lf 10738630676) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135039063399366828) (lf 130854232637496) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3244397))))) (node (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 8707655931444491223180) (lf 9372026976508780085344) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858267791) (lf 6936714443421567451156) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735143) (lf 107764756545596) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 15033720928) (lf 1155085) (lf 1155085)) (node (lf 64325524299797) (lf 1004406082808283184) (lf 64325524299797) (lf 64325524299797)) (node (lf 974919) (lf 1098971778305130538) (lf 974919) (lf 974919)) (lf 68727329169461)) (node (node (lf 10805747849) (lf 864790088797028380) (lf 10805747849) (lf 10805747849)) (node (lf 1126004372394033306) (lf 6789041407241773760524) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 16980386013) (lf 8707691955289546227748) (lf 16980386013) (lf 16980386013)) (lf 2056427)) (node (node (lf 15637880999) (lf 138551887888456) (lf 15637880999) (lf 15637880999)) (node (lf 6778691653) (lf 7674692288364302270476) (lf 6778691653) (lf 6778691653)) (node (lf 16577847527) (lf 97868346441776) (lf 16577847527) (lf 16577847527)) (lf 3244331))) (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (node (lf 7449600043) (lf 950367282910494732) (lf 7449600043) (lf 7449600043)) (node (lf 62128917192783) (lf 6936777493816350752788) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 114362363281476) (lf 1974385) (lf 1974385))) (node (node (lf 113259295359110) (lf 17047249022) (lf 113259295359110) (lf 113259295359110)) (node (lf 134702859460773) (lf 14161510460) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002143725928598) (lf 1062947379332612146) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 139104664461493)) (node (node (lf 1946378259) (lf 1008919572671741980) (lf 1946378259) (lf 1946378259)) (node (lf 16980123837) (lf 801728703997820940) (lf 16980123837) (lf 16980123837)) (node (lf 123709622460577) (lf 93469628776486) (lf 123709622460577) (lf 123709622460577)) (lf 1139548160517701820)) (node (node (lf 1044936280432230536) (lf 139653010145376) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15503777927) (lf 130851279847436) (lf 15503777927) (lf 15503777927)) (node (lf 136904835915977) (lf 8707800048277673082928) (lf 136904835915977) (lf 136904835915977)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 3539327) (lf 1006706695) (lf 1006706695)) (node (lf 7583703085) (lf 14966439950) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353737) (lf 9003074038853966594068) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312604388730732592) (lf 134156391448686) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1225023082331226124) (lf 1008911876090257472) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 8120705081) (lf 6493884492663606050824) (lf 8120705081) (lf 8120705081)) (node (lf 2040025) (lf 1062957274937262148) (lf 2040025) (lf 2040025)) (lf 17114783987)) (node (node (lf 15033958561) (lf 1144052852273938460) (lf 15033958561) (lf 15033958561)) (node (lf 1581121) (lf 9002749775282748817420) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 6936768498711723900970) (lf 1892515) (lf 1892515)) (lf 3162371)) (node (node (lf 59926403964941) (lf 8855337974269622157364) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443769540) (lf 97866064740366) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 9002857882564526833714) (lf 16846266603) (lf 16846266603)) (lf 3457359))) (node (node (node (lf 13490004101) (lf 139651063988252) (lf 13490004101) (lf 13490004101)) (node (lf 31339638579221) (lf 950373881590972452) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632852) (lf 765703206855852070) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1990771)) (node (node (lf 10182981059645083369476) (lf 12885426204) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12685041835) (lf 1062937482117349384) (lf 12685041835) (lf 12685041835)) (node (lf 1728667) (lf 8707628904894762926116) (lf 1728667) (lf 1728667)) (lf 1121531563521802424)) (node (node (lf 15369412773) (lf 131953475846196) (lf 15369412773) (lf 15369412773)) (node (lf 106115557171377) (lf 7674638245168773726220) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906709733) (lf 107763548586026) (lf 15906709733) (lf 15906709733)) (lf 3277077)) (node (node (lf 130303739125925) (lf 9150593972437638709312) (lf 130303739125925) (lf 130303739125925)) (node (lf 7315529741) (lf 129751902421006) (lf 7315529741) (lf 7315529741)) (node (lf 132507057873069) (lf 103366441533496) (lf 132507057873069) (lf 132507057873069)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 3288686631) (lf 1004393985495842824) (lf 3288686631) (lf 3288686631)) (node (lf 8781650092566125297862) (lf 90169885884436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090831) (lf 127555966140476) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3020136461) (lf 16107044931) (lf 3020136461) (lf 3020136461)) (node (lf 134702591025331) (lf 14966718512) (lf 134702591025331) (lf 134702591025331)) (node (lf 1827033) (lf 846773497706807344) (lf 1827033) (lf 1827033)) (lf 136905641320661)) (node (node (lf 14563844233) (lf 1144013269854748700) (lf 14563844233) (lf 14563844233)) (node (lf 35738221912093) (lf 6272559594774731063308) (lf 35738221912093) (lf 35738221912093)) (node (lf 778319) (lf 8707709969688055742500) (lf 778319) (lf 778319)) (lf 14020088513050675347516)) (node (node (lf 15637815461) (lf 131955220676686) (lf 15637815461) (lf 15637815461)) (node (lf 125908377182341) (lf 7231979437793722482700) (lf 125908377182341) (lf 125908377182341)) (node (lf 15503777959) (lf 9002839867066505691184) (lf 15503777959) (lf 15503777959)) (lf 3359031))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 7449403407) (lf 1071979316256817164) (lf 7449403407) (lf 7449403407)) (node (lf 7583965257) (lf 97866467393556) (lf 7583965257) (lf 7583965257)) (node (lf 62129856913489) (lf 8707908152260916215888) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 113259295359110) (lf 954870335466537012) (lf 113259295359110) (lf 113259295359110)) (node (lf 9002857885867424759956) (lf 14966833214) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288969) (lf 855785095008075832) (lf 6510288969) (lf 6510288969)) (lf 9298276040563618513076)) (node (node (lf 1269899) (lf 1080980466318344220) (lf 1269899) (lf 1269899)) (node (lf 106115557138605) (lf 882793497290637324) (lf 106115557138605) (lf 106115557138605)) (node (lf 1013431976446263456) (lf 101166210285606) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 14093884496544902529118)) (node (node (lf 15772000427) (lf 138555109113976) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 738678309348737038) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145189) (lf 8781695110963702595632) (lf 16175145189) (lf 16175145189)) (lf 3293509))) (node (node (node (lf 13355786375) (lf 107215269134364) (lf 13355786375) (lf 13355786375)) (node (lf 132504104607917) (lf 14161182740) (lf 132504104607917) (lf 132504104607917)) (node (lf 131956429430990) (lf 747687708834709540) (lf 131956429430990) (lf 131956429430990)) (lf 132507192074449)) (node (node (lf 1812127763) (lf 1135014321366990912) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184565) (lf 720654014831771656) (lf 136902151184565) (lf 136902151184565)) (node (lf 1007691) (lf 1071984265401319528) (lf 1007691) (lf 1007691)) (lf 66528306077753)) (node (node (lf 1351843) (lf 113261241024556) (lf 1351843) (lf 1351843)) (node (lf 35738222010417) (lf 6494019602851450667020) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990851) (lf 8707664936990316838954) (lf 1990851) (lf 1990851)) (lf 3318163)) (node (node (lf 33538393350157) (lf 9150593965840568942644) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262142083443769480) (lf 7674692289463813898254) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 107764085456946) (lf 16040943819) (lf 16040943819)) (lf 3424597))) (node (node (node (lf 2885787659) (lf 12080021539) (lf 2885787659) (lf 2885787659)) (node (lf 64325524299827) (lf 14966620196) (lf 64325524299827) (lf 64325524299827)) (node (lf 134705007206597) (lf 1044926383753330726) (lf 134705007206597) (lf 134705007206597)) (lf 16443662515)) (node (node (lf 14295408773) (lf 15033171996) (lf 14295408773) (lf 14295408773)) (node (lf 16845873323) (lf 7010555456314998652936) (lf 16845873323) (lf 16845873323)) (node (lf 1810525) (lf 6936768495413189017636) (lf 1810525) (lf 1810525)) (lf 2056315)) (node (node (lf 319495) (lf 109964048269376) (lf 319495) (lf 319495)) (node (lf 7121298999747529801888) (lf 6789203536828359393292) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16443613413) (lf 8707908131370195288106) (lf 16443613413) (lf 16443613413)) (lf 3391773)) (node (node (lf 103915728511141) (lf 9372081002112122585152) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124497688330010636) (lf 747685509006147604) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 139104396091565) (lf 8560226100085774745656) (lf 139104396091565) (lf 139104396091565)) (lf 3195235)))) (node (node (node (node (lf 1204363) (lf 3195253) (lf 1204363) (lf 1204363)) (node (lf 4228259879) (lf 122606285062156) (lf 4228259879) (lf 4228259879)) (node (lf 8781650092016033906830) (lf 93468420816916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485263) (lf 134153036005436) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11543879818) (lf 16643981379) (lf 11543879818) (lf 11543879818)) (node (lf 99517816152213) (lf 14161428530) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023635) (lf 1044931881311469616) (lf 2023635) (lf 2023635)) (lf 134706483601589)) (node (node (lf 14564139169) (lf 1008911876090232860) (lf 14564139169) (lf 14564139169)) (node (lf 68723570810925) (lf 6936642381429482881036) (lf 68723570810925) (lf 68723570810925)) (node (lf 2089183) (lf 107763145932836) (lf 2089183) (lf 2089183)) (lf 139105067245805)) (node (node (lf 12416589961) (lf 123159530176596) (lf 12416589961) (lf 12416589961)) (node (lf 8412670170696942895236) (lf 8707745985290935238668) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642313) (lf 8707709976285125509168) (lf 66528037642313) (lf 66528037642313)) (lf 3326269))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 4362477613) (lf 1004392886386851854) (lf 4362477613) (lf 4362477613)) (node (lf 925777) (lf 9002839851673342902292) (lf 925777) (lf 925777)) (node (lf 62129722695729) (lf 130855843250256) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288457225) (lf 1116991671687995444) (lf 3288457225) (lf 3288457225)) (node (lf 4228325415) (lf 1062965524495695952) (lf 4228325415) (lf 4228325415)) (node (lf 14564368585) (lf 855787294031331388) (lf 14564368585) (lf 14564368585)) (lf 9298276040562678857908)) (node (node (lf 33537050976269) (lf 1080987063388209180) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135012671898681516) (lf 10738565132) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 106994141370981130044981282) (lf 8560172046994641551398) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 115457101795695841518534718)) (node (node (lf 33538393350187) (lf 9297969755648862617644) (lf 33538393350187) (lf 33538393350187)) (node (lf 99135754527527676485861384) (lf 846764700405825550) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16712081641) (lf 129754184122416) (lf 16712081641) (lf 16712081641)) (lf 3457353))) (node (node (node (lf 11208417415) (lf 116561319460892) (lf 11208417415) (lf 11208417415)) (node (lf 11289920812058490978322) (lf 122607358967856) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1745107) (lf 828752502127525924) (lf 1745107) (lf 1745107)) (lf 132507057660081)) (node (node (lf 12013707411) (lf 1135023667417153620) (lf 12013707411) (lf 12013707411)) (node (lf 1581241) (lf 78074452492296) (lf 1581241) (lf 1581241)) (node (lf 1827037) (lf 15973220462) (lf 1827037) (lf 1827037)) (lf 13872496543862660726840)) (node (node (lf 1351717) (lf 136350985551916) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702576) (lf 7674611223571009454092) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258181) (lf 101166478721066) (lf 7047258181) (lf 7047258181)) (lf 3211529)) (node (node (lf 59927477723173) (lf 9298276004821570879540) (lf 59927477723173) (lf 59927477723173)) (node (lf 876619) (lf 7674701296663068655630) (lf 876619) (lf 876619)) (node (lf 1941613) (lf 127555295051826) (lf 1941613) (lf 1941613)) (lf 3424599))) (node (node (node (lf 11476770955) (lf 12886237248) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286629) (lf 1071979318001647654) (lf 33538930286629) (lf 33538930286629)) (node (lf 9003002018649834406084) (lf 792727003643379754) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727597867123)) (node (node (lf 188423) (lf 17046683676) (lf 188423) (lf 188423)) (node (lf 16845889707) (lf 103363220307976) (lf 16845889707) (lf 16845889707)) (node (lf 6510321693) (lf 6789203550022498926628) (lf 6510321693) (lf 6510321693)) (lf 17114833147)) (node (node (lf 11879637157) (lf 131954281152576) (lf 11879637157) (lf 11879637157)) (node (lf 869298094524989600) (lf 97865930522636) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16443547813) (lf 9003074050948594499626) (lf 16443547813) (lf 16443547813)) (lf 3522845)) (node (node (lf 130304812916909) (lf 9372026963314640552008) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695823) (lf 828750302298963988) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152620) (lf 127555697705016) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3309929)))) (node (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 7449485327) (lf 950356287794053132) (lf 7449485327) (lf 7449485327)) (node (lf 7583965263) (lf 8707655917696434176020) (lf 7583965263) (lf 7583965263)) (node (lf 1080995317913796814) (lf 129755123646526) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 122891) (lf 16912449603) (lf 122891) (lf 122891)) (node (lf 103916265447573) (lf 1004407183125233724) (lf 103916265447573) (lf 103916265447573)) (node (lf 1826967) (lf 11812470832) (lf 1826967) (lf 1826967)) (lf 136905641205973)) (node (node (lf 972878684649324680) (lf 1144019866924613660) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11658900736126696718380) (lf 738678309214519308) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1585320401457348696) (lf 9003074047650059616292) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 139104664395965)) (node (node (lf 828759099600830600) (lf 139652204838996) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15503794375) (lf 114358605185036) (lf 15503794375) (lf 15503794375)) (node (lf 13282196226605860044872) (lf 104465416306736) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3440961))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 7583834161) (lf 1004400582968360974) (lf 7583834161) (lf 7583834161)) (node (lf 7584096337) (lf 103364025614356) (lf 7584096337) (lf 7584096337)) (node (lf 13577312605488510992432) (lf 130857453863016) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5435924489) (lf 927847087293972544) (lf 5435924489) (lf 5435924489)) (node (lf 11437512784544570589206) (lf 15839518828) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 16711950553) (lf 882809991307231294) (lf 16711950553) (lf 16711950553)) (lf 1040503)) (node (node (lf 10478164998020038606860) (lf 1117024657037197340) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523358271) (lf 6789140486433576091660) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 129753513033766) (lf 1876163) (lf 1876163)) (lf 1148555360443547838)) (node (node (lf 24741897609229) (lf 7379562419573154644020) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 6936768483318561112078) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 7674674294856513683506) (lf 7449976939) (lf 7449976939)) (lf 3457357))) (node (node (node (lf 1188989884648439812) (lf 123158389325852) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1089970077883973778) (lf 1826976) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1744981) (lf 936838893184614436) (lf 1744981) (lf 1744981)) (lf 8892402629997261095088)) (node (node (lf 46731190509587) (lf 1135043458626453624) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819341491) (lf 792721504474628104) (lf 12819341491) (lf 12819341491)) (node (lf 1810587) (lf 6567806592340562624548) (lf 1810587) (lf 1810587)) (lf 136905641238713)) (node (node (lf 12148121765) (lf 109963242962996) (lf 12148121765) (lf 12148121765)) (node (lf 106115691421857) (lf 6789194529629104635916) (lf 106115691421857) (lf 106115691421857)) (node (lf 7315693605) (lf 9002857878166480322602) (lf 7315693605) (lf 7315693605)) (lf 3457297)) (node (node (lf 97318390292621) (lf 8855365002464456196160) (lf 97318390292621) (lf 97318390292621)) (node (lf 1053955576127045770) (lf 9002893891570336563214) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194605) (lf 134152364916786) (lf 7584194605) (lf 7584194605)) (lf 3375457))) (node (node (node (lf 13624270987) (lf 14227767331) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864357) (lf 14161362986) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 882798996190953514) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727597867061)) (node (node (lf 10134659209) (lf 1080958476085461020) (lf 10134659209) (lf 10134659209)) (node (lf 1126004373065187498) (lf 129751499767816) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1024093) (lf 9002812838871671652388) (lf 1024093) (lf 1024093)) (lf 17114816755)) (node (node (lf 12416589991) (lf 116561655005256) (lf 12416589991) (lf 12416589991)) (node (lf 1630403) (lf 9002839847275296391180) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 6789203556619568693296) (lf 16040927463) (lf 16040927463)) (lf 3260709)) (node (node (lf 130303739076749) (lf 9150593983432754987092) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929432590) (lf 6272631656766815633428) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 134152767569976) (lf 1957999) (lf 1957999)) (lf 3260781))))) (node (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486540) (lf 9298276029010826690656) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967695) (lf 7674584206371291693076) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735119) (lf 8560226102284798001212) (lf 8523735119) (lf 8523735119))) (node (node (lf 3020136461) (lf 15033983072) (lf 3020136461) (lf 3020136461)) (node (lf 64324987297813) (lf 1062965522348212272) (lf 64324987297813) (lf 64324987297813)) (node (lf 974871) (lf 11409817642) (lf 974871) (lf 974871)) (lf 112434676557187077582389300)) (node (node (lf 12416458901) (lf 900818886352863260) (lf 12416458901) (lf 12416458901)) (node (lf 1548349) (lf 6936615359831718608908) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 9002839860469435924516) (lf 16980353237) (lf 16980353237)) (lf 2072701)) (node (node (lf 15637733513) (lf 139651399532616) (lf 15637733513) (lf 15637733513)) (node (lf 97926681115941660810297348) (lf 8707709956493916209164) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 6936804530807277813808) (lf 16040911047) (lf 16040911047)) (lf 3457327))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 7449436175) (lf 950373879980359692) (lf 7449436175) (lf 7449436175)) (node (lf 6510223439) (lf 7674647256766074994708) (lf 6510223439) (lf 6510223439)) (node (lf 62129856946281) (lf 129755526299716) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113259295359110) (lf 1080971124496269356) (lf 113259295359110) (lf 113259295359110)) (node (lf 134702322458773) (lf 12617244732) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288981) (lf 1098976176351641650) (lf 6510288981) (lf 6510288981)) (lf 139104664330421)) (node (node (lf 1946378251) (lf 1117005965339246620) (lf 1946378251) (lf 1946378251)) (node (lf 12685058221) (lf 828750301762093068) (lf 12685058221) (lf 12685058221)) (node (lf 1013431976714764496) (lf 96768163708966) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 9335178535360133824700)) (node (node (lf 1044936280432214152) (lf 136355548954736) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8486430125394151096454) (lf 134149814779916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016103) (lf 8781587024572645507120) (lf 16712016103) (lf 16712016103)) (lf 3178821))) (node (node (node (lf 2617319431) (lf 1335324) (lf 2617319431) (lf 2617319431)) (node (lf 7583834161) (lf 1004399483859370004) (lf 7583834161) (lf 7583834161)) (node (lf 1080987069898670280) (lf 129752305074196) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507192107241)) (node (node (lf 1225023082331226120) (lf 1008913531800387648) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 66524816023605) (lf 6936606350433440595976) (lf 66524816023605) (lf 66524816023605)) (node (lf 761931) (lf 13154648132) (lf 761931) (lf 761931)) (lf 17114783975)) (node (node (lf 303139) (lf 98967589650476) (lf 303139) (lf 303139)) (node (lf 35738356260921) (lf 90169349013516) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990891) (lf 8707655929791062081578) (lf 1990891) (lf 1990891)) (lf 3195139)) (node (node (lf 33538393350181) (lf 9150485879449511854132) (lf 33538393350181) (lf 33538393350181)) (node (lf 7969930299079227113608) (lf 7010591488410552565774) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 103366038880306) (lf 15906726091) (lf 15906726091)) (lf 3490127))) (node (node (node (lf 1646729) (lf 11543085091) (lf 1646729) (lf 1646729)) (node (lf 64325255864371) (lf 1004417077119418404) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726246480931749908) (lf 792724804620124198) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 7852679219)) (node (node (lf 12147925139) (lf 13422362652) (lf 12147925139) (lf 12147925139)) (node (lf 12685041819) (lf 1098966279136378888) (lf 12685041819) (lf 12685041819)) (node (lf 2056395) (lf 93469494558756) (lf 2056395) (lf 2056395)) (lf 9187586568371679461560)) (node (node (lf 99517413499013) (lf 136351522422836) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557171361) (lf 8707655913298387664908) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443580645) (lf 8560226092389193351210) (lf 16443580645) (lf 16443580645)) (lf 3293461)) (node (node (lf 103915460059277) (lf 9298167925027583557696) (lf 103915460059277) (lf 103915460059277)) (node (lf 7315431437) (lf 130851414065166) (lf 7315431437) (lf 7315431437)) (node (lf 139104127639725) (lf 104465953177656) (lf 139104127639725) (lf 139104127639725)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (node (lf 4228259883) (lf 1004399483054063624) (lf 4228259883) (lf 4228259883)) (node (lf 8191291231262545068174) (lf 91269397528596) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735783) (lf 9003074060844199149628) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 94567463469188) (lf 16107724912) (lf 94567463469188) (lf 94567463469188)) (node (lf 103915996995749) (lf 950373882530496562) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777863) (lf 855780696961564720) (lf 1777863) (lf 1777863)) (lf 136905641320629)) (node (node (lf 14564139157) (lf 900825483422728220) (lf 14564139157) (lf 14564139157)) (node (lf 68723839311917) (lf 6493920523659648335884) (lf 68723839311917) (lf 68723839311917)) (node (lf 1040479) (lf 9002857874867945439268) (lf 1040479) (lf 1040479)) (lf 14020088513050675216444)) (node (node (lf 12416491657) (lf 136353267253326) (lf 12416491657) (lf 12416491657)) (node (lf 1026937276696404162) (lf 7674701295563557027852) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9076870068535266164902) (lf 101166881374256) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424567))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 7449600015) (lf 14161117196) (lf 7449600015) (lf 7449600015)) (node (lf 663625) (lf 6936804515414115024916) (lf 663625) (lf 663625)) (node (lf 62129856913457) (lf 8781695128555888640080) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1006739465) (lf 1008905283517022260) (lf 1006739465) (lf 1006739465)) (node (lf 9002857885867424645268) (lf 950373883738456132) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120967257) (lf 936849888300892216) (lf 8120967257) (lf 8120967257)) (lf 9298276040563618382004)) (node (node (lf 15944730714125) (lf 1117009263874179100) (lf 15944730714125) (lf 15944730714125)) (node (lf 139101174472885) (lf 936836692819181580) (lf 139101174472885) (lf 139101174472885)) (node (lf 843877) (lf 9002857875967457067046) (lf 843877) (lf 843877)) (lf 14093884496544902398014)) (node (node (lf 1053936882281627786) (lf 139654620758136) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 57729259970569) (lf 747685508603494414) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016101) (lf 127555160834096) (lf 16712016101) (lf 16712016101)) (lf 3342661))) (node (node (node (lf 10134610055) (lf 109964249595932) (lf 10134610055) (lf 10134610055)) (node (lf 16174817457) (lf 14966489108) (lf 16174817457) (lf 16174817457)) (node (lf 1080987069898670280) (lf 765702107344224292) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507192074417)) (node (node (lf 3422740499) (lf 1117002671837872200) (lf 3422740499) (lf 3422740499)) (node (lf 1515701) (lf 6493893499862860808200) (lf 1515701) (lf 1515701)) (node (lf 614427) (lf 15570567272) (lf 614427) (lf 614427)) (lf 13872496543863466164312)) (node (node (lf 1368227) (lf 116559775957036) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 6567806579146423091212) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8929278100447367282850) (lf 97867943788586) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935)) (node (node (lf 59927477755949) (lf 9298167918430513791028) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262142083443753096) (lf 8560136005003482988558) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 8560226096787239862322) (lf 16040943787) (lf 16040943787)) (lf 3473749))) (node (node (node (lf 2885804043) (lf 12080930868) (lf 2885804043) (lf 2885804043)) (node (lf 29140480991253) (lf 1004396186532397094) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330671253) (lf 1062940782262845478) (lf 121510330671253) (lf 121510330671253)) (lf 16577880243)) (node (node (lf 14295670933) (lf 16107044892) (lf 14295670933) (lf 14295670933)) (node (lf 12819259563) (lf 96766150443016) (lf 12819259563) (lf 12819259563)) (node (lf 6510321749) (lf 8707655926492527198244) (lf 6510321749) (lf 6510321749)) (lf 8523849851)) (node (node (lf 843815) (lf 113262583201856) (lf 843815) (lf 843815)) (node (lf 869299194305118384) (lf 8560090967907697573900) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676933) (lf 8781695107665167712298) (lf 15906676933) (lf 15906676933)) (lf 3440925)) (node (node (lf 97318390243469) (lf 8265069196502723313736) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124504285802479628) (lf 765699907515662356) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 139104127590573) (lf 9002947957855609290808) (lf 139104127590573) (lf 139104127590573)) (lf 3309923)))) (node (node (node (node (lf 1335435) (lf 3309941) (lf 1335435) (lf 1335435)) (node (lf 3288653839) (lf 950349690724188172) (lf 3288653839) (lf 3288653839)) (node (lf 1712209) (lf 6567833605142233874452) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 7674728344649111994430) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 94567463469188) (lf 16644595832) (lf 94567463469188) (lf 94567463469188)) (node (lf 134702322573477) (lf 14966734898) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728663) (lf 1062946279820984368) (lf 1728663) (lf 1728663)) (lf 139104933028069)) (node (node (lf 828750302433935496) (lf 1080969471201902620) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 68723570810909) (lf 8707529812508821061644) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 8707800041680603316260) (lf 1843297) (lf 1843297)) (lf 139105067245757)) (node (node (lf 15637881009) (lf 131955623329876) (lf 15637881009) (lf 15637881009)) (node (lf 1026937276495052932) (lf 107761535320076) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282196226605860044900) (lf 9002857881465015205936) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 401453) (lf 1004393985898496014) (lf 401453) (lf 401453)) (node (lf 62128917192777) (lf 101165002326036) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722499121) (lf 134154378182736) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5435940873) (lf 1116999922052169780) (lf 5435940873) (lf 5435940873)) (node (lf 11437260579666500304918) (lf 1071979320820219984) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 16711885013) (lf 1044938478381236284) (lf 16711885013) (lf 16711885013)) (lf 2023543)) (node (node (lf 10478020865789331144716) (lf 1117015860944044060) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564735) (lf 6272631652368769122316) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 114360350015526) (lf 1892581) (lf 1892581)) (lf 140204578889919)) (node (node (lf 26941055131661) (lf 8855392013067104190508) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614661) (lf 1098966279539032078) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145161) (lf 130853695766576) (lf 16175145161) (lf 16175145161)) (lf 3375437))) (node (node (node (lf 13356032135) (lf 123151745048604) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 122608164274236) (lf 12148170899) (lf 12148170899)) (node (lf 1728707) (lf 846766900637040676) (lf 1728707) (lf 1728707)) (lf 132506789224625)) (node (node (lf 12013723795) (lf 1135030264486920288) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 738678308946083848) (lf 16711688377) (lf 16711688377)) (node (lf 1810643) (lf 16375873652) (lf 1810643) (lf 1810643)) (lf 13872496542763149099064)) (node (node (lf 10773132750418740527108) (lf 138550008840236) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1441187619047669808) (lf 8707628891700623392780) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258149) (lf 7674692304856976687146) (lf 7047258149) (lf 7047258149)) (lf 3293449)) (node (node (lf 59926403915789) (lf 9372062981116543303732) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772278987) (lf 8781505941087655018510) (lf 15772278987) (lf 15772278987)) (node (lf 8389501035) (lf 9003074055346641010738) (lf 8389501035) (lf 8389501035)) (lf 3359067))) (node (node (node (lf 13624254603) (lf 13087801408) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286613) (lf 14966636582) (lf 33538930286613) (lf 33538930286613)) (node (lf 8117540287063797563540) (lf 801734202898137130) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 66528306159701)) (node (node (lf 1237139) (lf 900814488306286620) (lf 1237139) (lf 1237139)) (node (lf 12013887643) (lf 107761266884616) (lf 12013887643) (lf 12013887643)) (node (lf 761941) (lf 6936777502612443775012) (lf 761941) (lf 761941)) (lf 16980599027)) (node (node (lf 12416508069) (lf 136352327729216) (lf 12416508069) (lf 12416508069)) (node (lf 565315) (lf 7231952416195958210572) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 129753781469226) (lf 15369543845) (lf 15369543845)) (lf 3178789)) (node (node (lf 130304007577741) (lf 8855446074954330406990) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465414) (lf 1062937482922655764) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135039063399415980) (lf 9003074058645175894072) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3342697)))) (node (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228210727) (lf 950362884863918092) (lf 4228210727) (lf 4228210727)) (node (lf 663631) (lf 9002803822876323872788) (lf 663631) (lf 663631)) (node (lf 1144046262788374734) (lf 130854635290686) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 122887) (lf 16913031292) (lf 122887) (lf 122887)) (node (lf 134702859493557) (lf 1062965523153518652) (lf 134702859493557) (lf 134702859493557)) (node (lf 2023623) (lf 828760198708920370) (lf 2023623) (lf 2023623)) (lf 136905641205941)) (node (node (lf 972878685320429704) (lf 1080973869248479260) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11658900734476825231388) (lf 747685508469276684) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1585320401457348688) (lf 129753378816036) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1139548161054703836)) (node (node (lf 1044936280432230564) (lf 131956428636256) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 13490512007) (lf 127552744914956) (lf 13490512007) (lf 13490512007)) (node (lf 13282196226605860028488) (lf 8707746005082144538672) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3473729))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 925745) (lf 1004403881503293454) (lf 925745) (lf 925745)) (node (lf 123709085573321) (lf 104463537258516) (lf 123709085573321) (lf 123709085573321)) (node (lf 111225344864161882050265136) (lf 134155988795496) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5436219405) (lf 954870336271843392) (lf 5436219405) (lf 5436219405)) (node (lf 1515577) (lf 15973736558) (lf 1515577) (lf 1515577)) (node (lf 1843417) (lf 936853186835775550) (lf 1843417) (lf 1843417)) (lf 16712130803)) (node (node (lf 85837127663780156267462668) (lf 1135039055815114780) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1040447) (lf 6936714439023520940044) (lf 1040447) (lf 1040447)) (node (lf 1925351) (lf 134151559610406) (lf 1925351) (lf 1925351)) (lf 1148555359906676926)) (node (node (lf 59926403964965) (lf 7822284277342989189172) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 7674638246268285353998) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 8707691962986127622194) (lf 7315742763) (lf 7315742763)) (lf 3490125))) (node (node (node (lf 1122439) (lf 131954482479132) (lf 1122439) (lf 1122439)) (node (lf 1482805) (lf 950356289404665892) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 1062939682751217700) (lf 64327135043605) (lf 64327135043605)) (lf 1085498367919390896)) (node (node (lf 29139004465157) (lf 1144050657881211000) (lf 29139004465157) (lf 29139004465157)) (node (lf 12819341483) (lf 846764700003172360) (lf 12819341483) (lf 12819341483)) (node (lf 2056415) (lf 6789167521225479897124) (lf 2056415) (lf 2056415)) (lf 136905641107641)) (node (node (lf 11611185285) (lf 113261777895476) (lf 11611185285) (lf 11611185285)) (node (lf 106115691389105) (lf 6936768482219049484300) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852564549) (lf 103365502009386) (lf 7852564549) (lf 7852564549)) (lf 3490065)) (node (node (lf 130304007577771) (lf 9371873836529263165504) (lf 130304007577771) (lf 130304007577771)) (node (lf 7315480589) (lf 8560226076996030562318) (lf 7315480589) (lf 7315480589)) (node (lf 8389500973) (lf 7010609525898806263864) (lf 8389500973) (lf 8389500973)) (lf 3408225))) (node (node (node (lf 11476885643) (lf 14228414548) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864341) (lf 14966669354) (lf 64325255864341) (lf 64325255864341)) (node (lf 729159) (lf 936842191719497770) (lf 729159) (lf 729159)) (lf 66528306045013)) (node (node (lf 12416376981) (lf 1116987273641295900) (lf 12416376981) (lf 12416376981)) (node (lf 1126004373065187482) (lf 130851011411976) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 761885) (lf 97867541135396) (lf 761885) (lf 761885)) (lf 17114816747)) (node (node (lf 11879637129) (lf 123158724870216) (lf 11879637129) (lf 11879637129)) (node (lf 1663171) (lf 101164465455116) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 8560090987698906873904) (lf 16577798375) (lf 16577798375)) (lf 3309861)) (node (node (lf 130304812884109) (lf 9298167936022699835476) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967755) (lf 6493992585651732906004) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574799) (lf 104466221613116) (lf 69826572574799) (lf 69826572574799)) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p28563 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4ea7a9c4551ea53ec622984ab01c61a0427d84649f5f022420f80c49f5b1fa47d5c7a306b13ea619d83529f4f0ce41a74f938a163d847938f92901720344054ee989263ba27d2c6c30b421b827bac50b1ee93e8e169869b1f431c847d086e49ea71a647a9447988aa141c23c4fa18bd2178c7a54f9f888239827bacf751ec11e1e40687869f1b115423c482d9f1a20b27cecf090f353e6e7bf86d29e2f143c78b4f998ce61c8a7cbc08902713e56348854e9f270b1c7c8c30906a53d7e28584f30dde3d7a7c7c0e309f61a0477b4f8d905e20727c5c7730fce20d27b5c5151ed53e2626d84dd05fd3e1e229867b08c93e0e2888f829f0b101c0544f83897e14a27c0cee306a93dfe2ce881c9efb1a043694f7b8d723c027bcc453070611823c6c83b0f193dde36286c70a9d3dd679383569ee7144422284bb0a4d3dc61348c548f471e943d14f6f84760d5a7b6c8410f8b20343e24f6b8dea1cf27b4c6a70a0e1c8a7b3c33906a53d9604a808916693d8e0448b329ec312bc27a851c9ebf1cbc791851c819f0ae415e80cf04a911e607784789ebb12c42ca86d48a3312b421b85189eb7393c00f4a5b85fa296a7acc5ab1eae153a7a2c3251e893d3628786bd1e993d5e2f186f90e3d3d5625684390a353d4e28384789ea320ec41c8f189e9f18043214ec388aa3b0a7a6c33f0e5d1e3e410878e9e971b0c35f854e9e931bbc1888f149e8f14147a2c6fb0e453c5619d8f151e313b8e77188388dfb1bfc37e854e9e87116437e86709e83115423c434d995a0d346474f3f88aa11d23f2c7e70fc93cf628287229e7708ec1aa4ef38b563bca79cc5fd0c853cde0448b8a9e6b371c6888c3d04c6041c6f24f338d1e1a7c2a74f31847a0d5a797c6c10a2a1a2c34b86f51e5d3bde2298ef69e5f1cec307c60b0c1e153a796c4c502353c4e2878f129e57394c794c3531e4f1f943f387a09e4b13042d986e89dff3bfc3e54f238fba3c8641d88389e3f16cc3314f1d86223b7a78dc6ef1e33143c35e833b0e5d3c5e3978f15907220ec3cc83529e2713cc76f8f01105a120441787df0a393c4635e833b1e013c3e35e8f009df3144477c4f0d847a0d52785c39b07993c26417882c8fa320c43e684648f631f443f388350e1d0ed61da87cb105e1ec23e6c8210f993c1e27d8f029e0b02240a04f0388a6129c232859f1ca53c0628786ef1dbe1cbc4168eff905e20f277ec7010d823bee28a83410e793be625e8eea9def11943e688210ede04ea77ac57d0e7539be737882c9de71b0428a85a10a9e1bfc305873a9de313443874eef8ce61c3a776c68b0d2e153a3b6c82f0ed93bae28285289dd3128c3724ee780b6031a772c7e50fce208a771c83b0f313b8628a86c10e793b7e377870e87b70f6c2754edd896e1b920acc02d02b13b6e03a85fa8b1b16342c584a49db3173c30d4ed7806e025a76ac075011d3b4e2b984730d693ab62c18eac9da31c6c2b685f89d9f15f40d140998ada1c8a04ac095000a026240cc5890b9e20640b94ecd89460472765c5730d593b26051804f09493a2624784911d113b1e3be831d0f27200c3c94ec58afa186a761c50308f13b0626085b90dcd3afe03d81ae9d7b393c04b4ebb8006028a146c153051a19b412e47ad8fb61eb275cc71b06693ade2bd859a9d67189c75947ab8c4e1eaa75ac37708be0e1a759c5bd0bc13ac625a84a49cfb00fc23980f08dd700fc73e46e38dc612443754eaf825a04ac00f4ead80a205ca3a2c74500013aae02881af0a7e05ca3a3c74700013aa62b885f2902f15e431785968fff205441487f28ff3053401e82a302d11e2641387888e9b1d3440b47ab8b7a15e42f085350ff2209c3f547218e42136c394439786f60e5a3a4c0cb0f561d243b280e48e9f1d3c3ff47f18a6a1d3c3f84ea78be23a962e285c709d53a8e0a685750cda05a4003825c9d4319b43564e9f8b9206ba3b3c37b008215dc1c9474d8e9a1d9a3c1c8270f05206600681ae8ff71fec3bdc8190ef517ee2e781ae8bef17dc29c85fa815715bc38f40a9815200340554e9d8cda0a5c3584e9b885e10d420f89f09d3338fc72186271c893a5e2dd818d0aca082274ac08109d53a4e33685670d553a462c485c30c453a3e35c86d51d1b0d5c745c81f10421e72744c5110a4a1cec273840c8f6b20343da4e878a22115425984a49d0b144425e85289cc3144c7304e8380ea07740474e818b9e187273fc303079f1c14381854e87930f3c24783c89cfb0dec2398573072d172e2e685cb09d539ee261811c9cf3130c08f459f8fbe167641787ca8a5f167c297859c9cef13ec23181391ceb1f34410876e9ce713d409c851b1ce31db4737c82f0fbd39b61e983ea99230f6420a4c5b98b606246484e6b963a06245914e69829a053c0d147c78a2a129439b84ea8ea31d443e34e6782862392731c4bb087e0e6c72f8e63079a0f5c2be85b70c35399616780ef0239398e288843f1cc30e6c2094e5f8736144421f840e9cbb1c0439f46218a0614144cd461f8df61c9a17ec6210a7e187a090c5d109d5045e0908493022d0bee17e84e905f5396e2b385ba9cb3091c21a80890189395e2f385ef0a9d395624f849100ce0f2a729c50b094e13bc28e4e5189e210cc1f54e4f80e601dc2754e4d8a9614e401e81689c97035412e4e49828e0562723c0370121) (q (ReplayFast.packedGroup 6 0x42de3d78780a16b185c30a854ea1673d0479f871f01da39ca410c38301c620821d3c3a709494056230901507e542c627b8e6d202a1182857c2cf023d3ee62828fb8a15b159c72d90ab8a821ab2854c383172e429e2b9838ea14b16dc22283cca147208c850c7e51fc5427e33586aca13b0e6c206509b80be03e408c4fe185863f82805c76d1e12402a84cc4cd07dd425e3ed87b31ec141562ec905507d142563f2851e9fd717a47f550938922128c08c509180760e42847c4c505b6422408dc4a3023542362da8fd09eb3131416d8f58a1170e647815089898a16d4843c2db0dd1421606d908389de129c2158383202542062da82db0dc5406680c8464a0ff01440b9507d8df60ca4393507b8dea41e6360873aa0ef0e0c231507581122e4a839c48f09420472838c6bd201941be2d7854e9e73026c05a8f39082941b626282db023941ae2bb83969d270aa474982aea0d3128c08f50678f8a1f8a832c41b1e05418e1cd844ca0c3170c2fa4eab89663aaa82fc4bb088a14b281fc089207d41762da86e2a0b715f430e43b5870613dc1da8462a0b33e6c232505787de4156266870aa0a70e0406d8476a0a30fbc827c7bd0ee141362dc85af0725412e37d871ea0871bbc35c9042a08f176482350498e021cf2823c0891745411637d84ea9f7719cc7dd50438bfe1cb2820c5050a4d40fe27f876d0f7204e481ec4cf07d540ee7d886811f3540e6266872ca06f0f5c306840ca06b1bbc819c6b90e590be617c84eaa06301ec2fd502f8e8a1dda816c6b90a1d40ae3038732a053172c20483dca04f1ae47af502587320fe2811c5970faa1fca810c0350721407e0388096a03b12f4293501b8dde1c2a2cfc4ef0cf6394c2cf8460a03316743ef8fe2a02f3db41fb50158f7a1f3a809c4630b3a1f7c28d50118ea2203a807c6b9201b1bbc287500b9f661c3a804c5d90c813bde26085b91dee0f2a35ac57307251abe35a853b0d5d401e25e852ca00b146c2cf8464a00716240b950018baa1c827ffc6f50e7d000600087d69ffb18043994ffb8ad20e4a7b0cf610d9d3fb628184b30a4d3fa61e983f89f5301042bb81689ec312141d84f558dea1cea78ecfed0e753c0e1e983f69def127c3734ef3807e0e4a3aac601067e1cca3a3c7470ea93ace1cd83c49d57140c2944e77806a39ce2b783929ccb19cc385483b806200d423b404d809a1292417c0db08f50e2622a838890531314779482789f63bda3a4c2670e9120862298e76903f142c739481989de3c0a40ac2c51f5120361428fe89007142c7aa41598ac60562400c5011e391fde2858f608fdf054475547ed8aa23aca3f3c15110311cbe25c8e648a43142c2904255829609520d4c14903510e1e1bb838687f314341fc446588a61192230c45308c1119e22984668a3f142c28f450f8a1e1cba398c50f0e611cb6287872c8e6b143c39a43fd8a1a0ff21fbc50d07ed0fee28683fa82b7051c0ad4157828e055a3afc7e70ebd1dce3f387728fab20a43ea474790521d1a3f5c82910291ea641487a88ef320a43bc47bd901a1ef23aec80d0eb9122641084888fb7208440f4769905e1da23dcc82f0f71134e41d84d28f2f1e5c3fb47af8f2e1eba094c7db02511d5e3ed87568ecb200c3b24535904e14d23a2c8270e891f6641388008a6b1fac29a47d78fde14d23eac7ed0a69134e3eb84d28ed31f6426944898faa1222094c7690251146628585188a37142c28d4ff98cda3fde06b825c8e67143c3994ef58a2a3bd2775c5151dd53ab60a78eac9d7f054475f4edb82a23b6a74ec5751d393a8e14b8ea29cbb145472e4c918a2632420b4c14d02d10e3e1bd838e872b0dec1ca467188b219c206cc45b01b105ce0a781728a57144429545298a2214a2293c5110a4d11f622a847c88ef115423b447b88aa11ea1eec37f07b90e461bd839087270dec1c9440f8a26103a296c5110a590e9e1be83a6835f05440d744118a261042206c5130819104e2898412882b144c20a47438a2a1d0a39dc5150e751cfe28a873e84bb054c12e4e4b82a6392a39ec5150e791d0628a87409feb1bd47704f438d8a3d0a7f9c0f702313d6637286e31f4a1afc7ac4ff189823fbe2d986e09deb1b1c77a4fed8d461a443074feb8bc63dda394c5e90d4a1ca27f4c27f050e34023e5c6850f953f9e28884c1088a14b27f2c6851fc91f4641a87bf8fce1efa3e5c4530a020c5c3e8451d8952142c28e87df105e1f2c7bc47d18e1e038c3e84ef38d820b4c37286e90d1e3bca7f2c501062e3bda7f1c50b0a393f8635d86d29fbf0cfc7af463f8dc21c7c2c885d50c7d3f7677183509fb71be437b854e8f6720843d947a59f960d3a3bac7a50ee93f6619c83569faf14147b94fd58daa206c41cc83b0a1e20e43974fd38a223baa7e8c69b1f9f0b4c3714479897211e2231c45308c53f36044813c88eb0f4c1f7438988ea0e242fa4fcb8eda1e6a7e4c5c31eed3f1e04480c89f8b1f043ad4f9789fe3e5a7e1c645103e20844044fc181b63d4e25b8f529f7f1ba42c084a49def038c77b4fbd8d821b923a5c0e30275000600087db0e9511e635384788bf705442fd4fbb88a6036c2324f0589fe3c123b0c7a50ec11f0641d87c09f731bec194869b0e453ede28786b91f6d3a7e0a88e9e9f6f18043218733100b3c844024fb58f1a1e627d9c4d10992) (ReplayFast.packedGroup 6 0x2b2243c4c50dd10ae613b827b1a1d0ade15c8487056d47660128e489d7f17240ef8ebea2a715e42ab915323af00a472451d5877e1d9a611d1d518460a0467a51d584d609a46014cf98c0e1cc2618c66d04b9301e6038c311a0609bc6de4c27805e460a603cc07184e09ec67c4c0784c6099460349f193e209ec1328cfa93e334141378dbe8857106c21589f0a3a7170c2f851d197f6318c13d8cb29887310c68c827b1be1473e25b85070d323cfa8e6c6110742103280ac4a92029472e2b2856d0dc145b6256916ca37f12b429047ab8aa21eaa8d4c4b10b2a425a1fbd1a50e5a1204242851b20ce0fda8d2c84110861f143f283f708fe146a668cb5f19da075c6ca43c1806a15a41e08392999b17242b881e50be932666688c990c6a333204bc1e30072025a7e4c85f0b2a213a39fcf6b0d8a3fd419291a50e4246fc39f853d0dea1c9428386b10a9200648d58fc8a34b46fc39f85490a7a0c948d485f5049246928e4c1df22c5471e40587e2a38b141c1cb51c3875216ea8e0c009002e023a8dfc151064a054c17d51bd8ade15cc390473f864a1cfc8d251bba376366467981d316d546ee8dd8d1103922e2a8ddc1c7039a2d1a8dcc0751d773aec04851b5800e024289dc61321cf1124331473f84921cfa7e4c1af22c51cfe873873f064a44ec8b18fc8a2771bd419291b8a1cf44ec39f86f51ed60c9487385390d8a45bc0d7801505aa09741b886a502ca0abc08281a29a1746d468581bd170946d60e081bb1681355e6ab8b5503a6338a39fc3251ed61bd439f91b51eed42fe8dd90bf16a606fc59f50bf838a42fa8ddcb871a1a06f46ad51b7a36e07040e98ce4a36f2d5c0dd8b42a2770c9437a873f227646d62e185cf22c61c9289dc3251ed61b1c36286f51eee46d472b87250e421374352913aa36b1bd47b5849101561cfc19291b50fce1d0c16a817f0006003c8db91b98d4a458c39151b79ed6128c24880f1023946d619291a4a36701e405151b18032002c04b51af9f121c928d6c2cb06dd46ae164824906dd40162539004a3530c948d3c24f234b0b541b751a38ec21fa28d0c1431fa542fe0eb8ce09f930c947b584910dea1cfc7fa90bf0e4a02ac7e4519f9b0a363c133826504c636e4610912519e502ae28386a301563cfa5a2cb451a3a0744678519d84e2312a8cdccf3168e074468f519984c6318a887d10f0da9465e031919580be007a66eccdd232a36040d98cfaa32b06e40df8ce8a32700540784cdd9a9a35040e58cdca323393c80b808e9b8337048c88cfd04fe30028c8c27d04f630aa6e0cdc118460a1c67a4f8f89563e3a83fc03701e1132e27f808d027d05062c4907e826f04dc2658140a31f12bc7f1518d8a0e17a4351871ea31716dc880518989e210c428d51878076460a8c2c0b51771460e0388090a30301d4048517f8cc6101c32d517d829e05340d0517b8d76259a8bcc03d008211da8bbc5430a9218728bac5390c391d0e0b986c70b121d0a78ec7251e3a1c8a4dac5d90bba26d28b9c319027945c625a9100a2df0bec17f812d035d45b6279851aa2d7054c0a882faa2d319b48b3c56d0d59459672b8724a2c7136c26e8300a2c33f6c84f515f8b1a05ca8aec7b70f8244f25eac41f17a9405e01b803b08ed1cd6303839907a6405c39a4f1d8dea3fac78e515b8aca068288ac0392229456603880a6a2af1c2c0459098a2ab36a405d8b9c9df71c0477d51538b3245463cb8780a29f124c25083caa29b1a0466b514b8a8e1ac28a4c6bd1ebd451e3428818a03313bc80c51458da620b43894465894e13ec21980890a36207c3ef84cf0f7216741f7900108c9450e3ab87f4a283101c226513f805e024289ec3d307f544ee0b9800f04ba0bfa81dc4ab207544e62f6872497030c4c5c050a58976429289bc12b04b942fe7b586f50d8a1c8c85f8724a26b022485851338bda1c827cdcf9b08c1405627b838320292ede05a8bb68f631ec423251319c6e37441388d18a25f177c388512d8cfa19ec4e55127a24e44bc8968d4503a62d32897c1b30392071c5a9512d837606f45af5127a24e33b459c81c119b5449e8938b37039a3382895c1b30396071c6ad5129837606fc6ca5127836e06d459f5125807a448e2ba8168a24316547db511f8bda080a88ec03f072d446e2648fe29e473c8c28d45818b0215fc252511989de1192873c56721cd445e0dd81c71a9120e641c851aa22b15c40fe8168a2271a0427b9058a2231b4c887cee50a3544363378e4aa2170e0c8585109888614aa883c1eb1d3d4416124820aa20706b42a74b0196022b3405d8bb2a2030e6c22083cca1ff10f428f50fda1b60f1287dc6a50e4143e61c18b96907320e43ee50e58866439287bc67b0da543d626085b3078943ce2c18172a1e30afc82e50ef8d9a2e7a800c673200143b60508fae9e9f08fc7a750eb80f6007a3f7c07b0fdd43a634d86e2a1cf159439050e58112207a871c5790a69438637787ca9d53172475450df89b2149a86ec075035d436e01a8396a1b30dfc27550d7849e0dba86ac33706dd434e277851aa1a3184c20650cf8b5e1b8a7efc6bd1fbd43362c88642a19715f437e4f4d8dde3d32864c57d0ace153a863c5d1010206ba862c03902d1430e35c86d2a18316a42d8854ea17f15b435850bd8ada170c2a750bb8b721ba285cc4cf07dd))) (q (q (ReplayFast.packedGroup 6 0x104420a839b08a1480e0258172a2af3c243dc84fd0bbe455a8a5c539229547fe0a682a8871312d41c44f9d90161e7a386c3511f3a1c32808c60323fe40443204a6f847a1ae4300833d14dd480621a860323fe404451a51ff8c0644f28fecf9d06a947ee001800501453f0e25d843f1e153ed67e186d485770d5c7da82baa3f31c4484cc4c9213147de33e91f58bb21c328f9c7bf101d47c667791071a8d35d66a986cd1ae947be1be8457094947b62ee86409fe712e40748ff2a3d336bc3298db4a3cf37ac6fc83e716fd095e12b80d89b272da422f8b0e81b303dc06c411b8922046a60dcd931b2e117c60d4059873e01628f2c3cd078e3df62b4839690a712ac7be476988a613dc3b446d790a6215400f46d18da2120436b51e1885a16541da51df8e663db489e51ab9136227c00f51a181f2018408c4f9b896213dc1c186811f3545be03382cf022d44a62ff841d0c8141de27b90769f9b13fc7e643b589520ed254ec2d71539291e2e48a46948b0b245225125865a46aa3aac6bd0ea940162779004885710c421542b984fe0ae2883c1b32251167e253859e869b14541a6432f865e3472239c57308e5025e03a8096a1eb12f47de4159828e0562809c4a709de404a50ac4b31429434625f91a0854f0a9c892506f8a0a4072814c3291ed1402612c8f429fcb12ac3e544378a3210dc3f1880b0c893b1e0a18eaa9d6311547584eb389d601f48144de1855e0aa433686aa94e310cc1f98a7121a51f2e7f284d10f950d3622b837d098a1b042524349869a0d1c1a48c8a9a3b1a6c39048b99172347413c82831a0934766f08e0f04fa3432454c8a71152177446d48b99bee347413a8e0e915b3acc456867b11713ace340867d11a91ec634287b0914f17642ef88a69d2320f4784870a9c5f12cc2818f3e9aaf0cb41ba4d0b86f6153429e84b908ee3cfc07786ac96f703f42524aad80ce2ab25a8ce2d1b4618ac7174abf9b8230d41318c0a9573186c20a44e989d21c92556c37b06fa130c1e54aaba29e39e2550cd0b1aad2a7612785b5034929fe127837482ab055485f81d5236d0bce17984ea94f729e46a981cb1a8529e60d981bf1b1529d637d872494e712e423b4a718f7a1f8a534cb5d16f606e45a84a6386fe0df48684a598bda0ccc3904a5786f60df487a4a53896e11da523c1df0be929160ae8249034d290e5f9827117d5290634d84c505a63ef251fc383117d28de193815d055517168e985f10b8a1cea51ac4352011288e2208eb2943717f42c8865a942b140c23b447388e60e52389c5a720dd1c3638684c90e25284e25f8eea941f00ec506c56f072d08a6505831b148a25241148a5514ae28340da81cf14a629dc52c4a0d94aa295c0e68a148933016c064422989c2137c11491e70932283453883630a2602a45194a0d8a2602a45204499893208a45098a0d044e29e45078a709427126411491ef148d283653d8aa1044206ec53444998452291418d894909322afc1138a7e8933144c28a824f05f908a6522831b04be137c55c8a1b04523afc2e491ef22de06bc12c800d003201d424c8a0d14c62a745208aab1446074c1168a7302e614dc12785f323c21c1c7634a0d84522aa455c8e91063647bc2e484df22de09640d78019093201d451f8a308933063424c422995522af48f88aad1d220c6c0ec81d5045228d450981751db628dc1158a42845308bc1148a691db62832534ca6902ea29d2556cab915593a4618d8515067e256255dc173034512662e481510932126c0ba85710b1e153a55cc51514ba2ade1b18342950b054c0a8830294ef01d48834a6f86ae3b8c3994a47955229fc0e18abc948b29741a28a0a947f074c5364a3d83ae2af251dc7570efd28e629f85f4945b25c41c1896c941f0d8c529444f84b219c218dca1b064e113c04281b104be05748828249059208045168a39148a0c6c10e8abe863729b48f0877d0f262a1418d80af141d0c6e1a2831b026a29540828a469473477c03d91f7033928b68f691e5033d286e5058a5c9423199c3434a0b8a220512227c327089d282650d82151445113e51d91f3089e0574504805b0466282c8f291e90341282e8f98abe941308cc504444fa3e628ec119815d089e282610191f10a2614545048e91141628e41068a36941708445374a0994f60844521444fa3e628ec22781eb145a282c5044a0da3ca286a505c5130a2a3a4450d8217142601ec8fa444fa3e628ec119815d0a26144410580751416284455d91f71486283431286350c6e2ae455b83c3089d283610b8a750466144c05081870cb62632505c0750a26479451e8a0d042e02a45054a3da3ca47dc53b8217042a29041778a3d0a2a0acc1a182cb147d47de28991f5809202b28f9ca3b0a2608740548a44a3e3144c0544a898c5e2a062bc859894b711cc88e4a3b951a28ec0ee8a3094772a3451d8aad0a261454538824d06c602a452d8a7f044e2912538c515068528ee0ae84e109be0cdc18091f10a2a0cfc19c897b05922a0415a8a7123be479451d822f151147c60ef81dd0a2a0cfc19c910512f547be28985150c960bf28f6c5130a2a191c17e51eb8c4a474a8f2c5130a2a173c8f251e98a2614542e7857d0c45479e19b8300a1a7129c86951e58b12188a537c21714dd478e31282fca3c300a40ab51df8a26477603d91db80a2) (ReplayFast.packedGroup 6 0x43fa7b1c0951ec54d3e160834ea69b13cc28f5119894e4462230c4a708c141de2549076a343130c8d04f39816e3ce28c8c455232142ce28390b2a33f097c8cf473588321cd284bc4b1212d208625488208b4b1694370534b852e4d2633686b2a68f01ec96251bf887246fa9a2c5fb06094d0e2da86e8a68315d4359533f8dde0c2c99ec2c11e292cfe0e88b3ea6771b0c37453398fba147a99bc713034d4cd601e8168a66715b43594bbf8dde1c42584cb0901762efa998c45b08b20972409c8130d0d4cbe3778730a65b016c77b532b8bb61c42994d09510854c9e009801906fa028c20753258b561b8a94ac41b25294c8e033914e8ffb12bc3fe53218b0a1b2298fc2cf00ce16dc8a7c4c3229e047286cc45721b14c760e08d48a63704140d25319810a126298bcce71a3e07145a353158a7a1534358531389e63b7a988c4590d6147fe0a991fea61f018473d530d9cde1c42230c4ef08c14c2e126920ea6131ea43f9525b848a496a8f6c24523d94c1e33d86cea60b1a0495b4f7f8d023ec47bf86d0a6071a9483e44378b2a10da81dc2c30d7640ea7adc49701f23d6a980c3130995444e25580e30586444a97fc6731fc1469627891a4a4f33d0c3075069892241a292bc33324ad446e09a83eca1473d0423e84b50ecd0d4e78b92fb06a5428606a803d01e1396e77a92791cb61c7a239c03f08e5206e0eb8c968ffb206c88d88228f271e4c3fe447788ee1ad47a05065873246fc3ee87c120c93f5685087a084af1ae412b86d50992428a12bc6b91fa9039e0738256a2373c843f2911aa5fb0b3c0d152fb8f361db47d952f9a38e190a97bc2c514dd4bd63398ec2a5e7038400052f1869232aa1a3c34706963232977c34919694bb68de8396a5d70c3496852e9873210641d952e7862e47da972c56f0ada3cfa971c67d1fc13e2e7c58710a5c319cc23d52df8a7e17ca96dd2db10454b768078eff1f0d4b6e3f292c08f6313e43d852d98baa29a40e281d11a8543de25590f6a5af19ec8a6505589fa415296ac3551f9604f2656c34319594b4e012815a924324c41c18920a237446c81642578256095a409c53510254b4627f92c6a59f0d0c66152cd864e32ea965c2cf19654b260548bb8a58f021c09e52c580a2028a855c3832156422a961d0170121442688486130886136426d840d093e1cea8fcc5d90a02022421a813d106f1dc43ba87bd106e47e2845c4192115413e1e9904f07d54b0625792be9f0f13e47c352bf89e63f8a888c4af22213eae7d588248807100c2524ecb88ee3b2c7a052bd8bbe022c84c92a8a57713f438884cd07d14ad64058832a51f0e0494747518ea21e828a6c42d2569242e8a6890aa57302248288fcca4cf0e041e450aba156499a95bc38324cd4ad627b83830b2a3d82959c2cf24ad4ac60ae820aa4cf12ac27b8460873f03e41cf520d8f921f3c79087bd24ce143a577cb6b15de02bc5e1518b80ce462a1e8c3d124194abe2b7838e9ec312c47b052ad9f3a0d42955c6bb22894aa627e830f225d37266e48c3f04de344a953c6731d194a9635286930a9d4a8e2218feca5431ef41f4529f81b60aba94ec4bb253710fc29352918ece4a441c94f6188c21f3c2ce87b5103a3d82746ce8d0da54a662e883dca52f091c1ac4e6d883e39b2403c80714693b0e2598ec2a52b1214781529389760e6c21f83c6a52315bc10150578f723c2482b5011886a08fc808528f81b62852946c4b3202e4942945c08b174549be7ed926ea067134481950fd887e0e6c25d90fd1f854a262c881a2a50f10d404592858bba0fba884c613088644247448526a507183c39d52818c062f9a93fc3d10136397a93ec1b31a2149ee35d82c50da549e62b285baa4ef0abc2b68de0a4eb19ec387527386860c02938c6f5227149be39287230d22395a855c7c50f9d36ee29b90aa9a03378c1408d069847308c6808dbb04de30ba936c1730742162420a523f8a6e48fa8f7c5430a9a1b248f7526b8b0216ea934c19d1d5a069a55cc54306fa15241bf8ab8a0b312ac82c5267899a0faa932c1df0bed498e02480a2949f29b4527826f152d498616a824906e941ae020906aa4bf192439d525da37a0e3a92dc5dd0c89496601e9224a4af0574157525580e2028a929c3a3094949162ca9244a4a312cc76186b51429493e1df883b072549362ee82452497022c5b34eb19e421d521cfc39f1d6149260a6815104010fce0d390c124150fb61f684c707e5491e1358dc2a417069c0ce85831cb514a61a0920b0a51491611f8fb6a487490c2b784eb0e0a17c27fdc3bd1ff50a2e06a828b04b93e1e2558f86a48715bc2e385f0a48317242f8523f8a7e17c28c2cae9230a327291ec24d06e948ee29c85470d5948e691591669d231bbc74852378a72151c3555235833e480c0d352338ae648c601d8396a44348ac9104e919d22403a917c48d09d548b63369206a45714ec2a385f0a34b0f4c20d8607234a1cca914c607014244f2913c41b0a4148962b88168a44706ac18052218ada1aaa90fcd5f1a92071c673436186c232ea90ec6f50e49486e1b18de6a4330d0472e521781422fa290ac24d06dd484e2f2854ea27744ec32d4d7586820dc26b6cd751ad948462ef808b07dd483e1a0836ea0c70f2c83183c8a41b026c20a520b89224122904c56f2239481e2ba86aca40b)) (q (ReplayFast.packedGroup 6 0x6c404a540183624fec04a93f8a7ff0a9489153fd82f2045a9fdd3fb03a2071463a53fb990606dc64b53f996462ccc0dc8b20a7ef0b146594e8b9d1649ea9fac23b1d1942de0778ec28ac7158c1c390b702b13db67b69076a7e70cc489c53f18d823ef437a907b0d161ba439285c30e2520e62628838a7df022c2ef83eca4230f4c90853a18c0e4e84869483985b6047a263c4af0d7213342638838a25f140418c912ea7ab08dc9ea53ed858a0ce411d8f74a03319ec80c4f6d8f921f048454f038d8241223e8cf6d1e050be63e8871085ef0bdc17c53eb89a204f294dc50309664a6a812c00d0121108e21190249cdb13fc0448e6ca52b1bbc94a53e98a0e13aa9f3c4bf0a0a149c34c91cf1ea603b485c8ffb0dc54f963b5876d1e421f7c28784811fc54f8e26282d302394f8635b936e876b1b8c9b785910769442e258867b22154f7e36186bf1cad4f76031811ca7b71a847c653d985f60c040958c30a347468c28f53d782860b2c1908d74a2e7021c8b9406582ba01929eac08701914cb633993128b9b0e0499643dd8b9a0f723afc75f0f414f4e2b486e0a7a314dc2be86b30dc14f3e07b8f2ca79b13041e653cb880e0bf27e2c3d31f8a0fe25efcbe30ca22f9a569cad317bd4f2635c873297b7127c24782d30dd12b4e56983af17b54f1e7098d5f278b088c6984f7b89f219ec7bd50b99d56041c7614fc1811242e440f4e7980ce39e21dac11b20d2036c02d83b48e971af419d83570f321e6c3d08f210eda1f9478d8f1912ae13449e289550e96251c34d8fc1129e394c7a389509f830cec1ab87991e423c6c4ab93c512aa1af43cd876d1e3213443a58479128d1d2e184874b06a63f044a753c586760d5c3cc8f211e321bb478d89570d7a1e743ed879b0b3a3dd44a8850514de254c7eb894b096249ec3398f470e46251c1838fb106a6253c06d8ec29e8f0ca47a34f15858a3c52039c07301213e9e1608fa6a787098c6eb48b7a5a622da1f4c95d070625821d8c3e90c4e0ec296fc199022d1d463a883509eb74b4c4b348b79eb625a2456c8ad116d4b4e96989ad0d0a2662969c67d0d02266a883cb23015e2b7251fca3f11753d6e33d8960809b03e40264d0d838a336a680c53725bd15862b092d2916f234c45b868511b9338607b8f5a90a71ae4429404381d6010a394c3290e5130be617912b220e3512617cced1a1a06e4670480d9c2a1b347064743985e2034680473f86821cfa032c249148a067c025874280c301840329223803e3abc91150fb8bd243ea9e0c60d21391d2e27d874aa77f131416d90baa613008c2a983af08be0e1c984859a822b045408184a4a4bf15740eb91d69fd7141492f47298dea14149b587250e521a4c7f59282a77b1f047908f03090a1cb29ddc6b90a3126de2ef85d9136d4cae280831926554ee635986e6a76f0c6496853b5866248529d9cfeb0c963d527d1c4c51f453e461608f909d633ac43ee53b1860e3d9a68ec5ed1a39409e25790269fab3f541aa48018ce6200292fd25f20dd3d9e1628f66a75f0b1481c53ad847a44829d5c6bd06760d4a92fc6f50d82497c797871ea7531b049af53a78fd21e8c81c53a585b63b029d1c2d31e594e861fe87dc8aff1c8c37186e50afe3f6a9cfce111a2206fc6af539d8a0a4e6e2f693998df60cac3925397811a2e2a977c7e50fed20ee41d8476a36f15943714347a5de0d241a38caa9b8b1b043a04d0f877a0e3a67ec4bf0a5931860d885f4985709bc1398c608b7f01b4135c5bf035109a61358dc5236e0a0c1348c2a84d74e5c1358d0f04e633da135c26b050a33f29cbcc01180a09b460551b79b8a30941388c3a9b8b0a1c140826f1b8942fe85f91b703b2070c59b40e5819603929cac55702b5446606d9118a09f050c7c1474d89fe3b0c71780db0702413c09b46898196117c33380e50e9a1a229c9d39304f609bc6e15393986e098c616539197f609bc654538fa0c611429c6d38d271e30341358cfea71f0a041348c2ca71b344461e826f1b8d4e2e57a83af1c090a6614c8e4aa713130425e8450a70f159c36c86aca70b0f5c20a53838c5e18d472053818d76443a9bdc2d526f54dfe44f8873112e0b0c9bf510f895e443a9bfc4af09e6146c3f087db0daa1b4433e917aa6fb1db43ef851ea6f70c8c1ba537989e24ca29bbd3692347468c0624eef9dde3b0a28cc4af0b2a146477286cea31b116c22a80f09fb308ec7ec4f958a0e46347ca871ea6eb109c9a64cd19f62038c3e98775026d2cfe6688b3e9f1b12e47c643fd8f823c841fe52f581b64bd2992c6c30d7e153c7769324a6e7184c83d52959e421f0430392950e594dc620684110746028a9b7c4c50dc94db63598a530d59300e60182731a0d33469b68cd1038e07245c34cd1a6da2d9c0e98cd0a6db07540eb81cb16bd2cfe9b68b3f167207646684b3f839e2cfa9b6ccef16860734686536b8dea3cf21b6c32306d934761998d1ca6d313c4219851e87f70f4c20f80a107f63f167e28faea6cf312c6fe827b1a454d9622a84590d654d8e2dc936180ce3f0a81cc3391e610ff61fe83fb090a40e29afc7010e754d760f29224a6b7013c029810f09494ca69948754986b0b5c53f4c2f985e30d41418c02a6b3038c1898b14a6af0b6424353558a0e1a647a2535386763e0478d53518d8242227d6c2471f5a) (ReplayFast.packedGroup 6 0xf149e6857321b52b6e7f68ec31c5e00fc7fd4ad98b661314243849f0dc60f141e686990d2e436a56bce711f992b361e184508243048418242998cda0a62508c6c30b421ba23fac6c30d7e1fd23ffc4a31caa019c3758e7a8feb198c85e86608c17182c2e947eb896e1ba23d7c6c11b8a432c39e47a9807e0e423acc10f01fe12923a9c44121391d2628386f51e391d162228fec8d1308ec05083991f891a1e0508fc48b3708ec30383fa8537159432385f2851f170c32585f4808f4dc405440238e8a318c0238cc70d0e0a6c01181b9193a01040d8857702d20a3c0e28175012a2c9c59282b3163d0a6e0238023038a06e40e187450baa06c414d941b0312323214dcc631cd60a6c862857718b5011e01181c503721d140d88687008e166c631829b03122c8c6378c948b371d14631859b008e1a1c01181b903621a2464a8cb1282a1fe4151853b02ea31b472582b319451a262cd8687004607140dc85d50d1206349fc4689836215ac3fc80270ab600e486293ff031a097c1478bf1193632242ef86888b37011c01181c503721fd42cd8add031a2b8a2cdc19328062cc2299c4b91e7d011e3a2804718c5052608d8486808f011c1d78023038a17540d89401031602545614047804607143a281b1008e008401381490fd614cc58e901f04422eb2299c1490fd607140c582210ea505260e281b918a22b740bc87af0442319a023c687004607140dc87450362011c299857b0e9231445918c67007205dc9ff8c8b1936052412f827f04ce43145f8859b19111d26023857b0a661a1c01181c503621fd40c4817518d62c7c01c93ff18e2052412f827f04ce43145f68c690b3714ec72540478d0e156c01181c503721d140d88759008e1d246288b230f5e319c01c875302ee4ffc6458c9b0d9a4c242cd8bf10fe60a8c3d447498eb2011c01181c503621fd40ba8b1f0e922eba3fac74518c51d6601181c50e8a06c411087590fea05d404a8b1c8feb025458f47eb8fd62b640ba8ad68fd705fc0c58c4c8f5f06c46288b23176600cc80f4047804607140dc87450442011c3a98c9d0316318a3a9c1b115ae2b0c56687498072407a023c0472286156ca0e46878046070c65d41498d9a156c2ef85dd0d0e1ffc29740238e8a313c0a48c79004631ec0e7818918e9008e0a48c79004631f42ad8745189e17540d8829b031e06240c88adb27f631d464087af27f21fd45fb41498e8a313c2ea874918f6073c63a817518ca1d4c75e81488ea71d14627874918f6073c63a818d190205d4632857b004631f40c58adb0ea60afc2ea8c851dee09e43f587090d9a1c844ea4749804631f42ad875307521d1462785d503621d243ac8149031a062c0ba8c8519022b6c63286cd0af6504c2cd930916421fd63f98bef00721ea23acc5d528011d263a482a300562fba011c745189e06c42bb804102d21d6463c802315b6062c0bc8c7518ca073c6528c7a80471d6463c8745189e01040d8857702d2008c64293ff052e31ec63b81cf18ea05d4a0b47598e8a313c02081b10aee05a40c4829b18ea073c63d40238e8a313c02081b10aee1d4c1d485d50eb231940ba817b27f631d464093f9039e18d43668c7b0a5e1fe43fa8bef0eae008c57247598ab21d146278041036215dc0b487530752011c5088bef004601743ac8797056631dc1478c7b039e31d40c68c810d9a3ada508c745189e06c40208577142205a23a9c745189e1d4c5d84a11852a2842652c28f14211d4e6528745189e0634640817518ca15ec3a98adb0aa2062463c85d5198a31ec75a87eb190a3af614b8a11856631da3f5c25f075e154436687092612166c5f787f3052a1fac5088c769d6b17543a28c4f0ea632940c4818d190215440ba8c650af6331463d8adb075e31e40a48c8504f21b3437189c6998b2b6c1d7802718f206c43a48149190a045c366803d0116166c59087f30f531ea4662474985460a945f78c851d6a0a94642845f051e0a6c63b874918f132960d88745189e17549fd93f9007231d40e78c7b27fe32142ac875315b632943fc82a30ad615dc6408c7d075e18d466287ad0fea2fdca05852e998b009c1d7838708ba03c400a8ed6994b1d14627875315b62fbc3d78bb18ece31f23d7c02303621d1462785d527f64fe401c8c75039e31ec9ff8c850ab2117c5d887ad0f5e1fd43ac8bf718f21d245728c77075e0a3c6408c6f8ad643125fbc17703223194640857b075e18d42cc4bb1804606c43a28c4f0baa4fec9fc803918ea073c63d93ff190a156475a83af0bbe32042b5816904be0a3c3448c768ea71d1462785d5036200cc5d893fb18ea4fe40bc8c65042e1d4a5d8c7450316313a596c7170e3a3af2572c05d008a1d4e80f8bb08e8b06fc643414983620a9c2ba9123218a00840208033165a4fec572818d02ea50446418bf7198a5034637814900da0ddc023805d0ea61d140658ea319492cb69fc8b33165a2b0c0c681750ab62cc458f83af283f15ec023805d0eb21e5ca0ec5dd0b31506e6278c5f0386315aa0cc45f198d50460e2941095cb2b940e28adaa287450c02e541785663192a0ac05b022d504e641941187ce31f2a07c71b247617e2a06cccb075e3312a05c6cd18f1502666b8ccf0d9a32caa03d403280b2cd464e81b7190d4db62a385f888d31fe415293ff0d664db42349178a807)))) (q (q (q (ReplayFast.packedGroup 6 0xd2c44f84f31e46410a1a5c6b9095e212427a851b221e1f743f087e31e421f6c40587330d9e18ec321834b0ce6175443b83250e411da64478475095e1aec42484f50a361f843ed910f0ed20b1439f887688eb165423a88788ed3227c25786cb06f64dfc36786730cf61436626888288eb1644556412f818604bc43b82c50a1a227c3b48329208a048c42486fb0a0a04bc43b887b08ea3f5c89c88790e4a21ac2ea830d203111d623a88a5025e21dc0618a6f111d1da6288850d113e2124097887710e60c2406186cb06f6002c22b801900261da498a8a151d56041c0828de515e202941958b2d17961f0e0578b7e88eb143444f812f10ee030c43d837b0032004c25f8a132082029420b8475142a041c3a5c0a1179511d644f87690e961aec822812310921bec28286cb0a9a14f444186b1095613ec194927b20b21c9440e88250baa1db43dc87a30f8604d423a47c397a604f405883588ed3411409188490df614141bd8e2f0e463d1c44183071f1e21ca3a5c37b0ce638bc7a388830d0221ca286c0c30d961c1c68380c3025e21dc162850c8c330cf47bd450d825e21dc44180c310920c4433d84ab0e0e1534365853d0d5600642a1801324f620943d180ad02e62fa419c8d3f042e0d42097c619025e220c06186cb0e0e341a097c45d1092030c365887b001615242a680190a7a14343a58879025e223c048808921a2227c2f891790d5619ec5d0474ba15619ec30cd0d1113d14362fe921914ad04be0a1905e818721ec44b80c30e963bf445288490c323adc833887921a2227c3778ec71106181c84587c30f7213fc1e9850d07063db43b4812f07d5186606188970e963bf4452887b0a92150c44786190bfe223c2a4853d21a2209a3a5c897018621ec2a485430e963e6c30c88a510921d2c44785ff06f6002c00e8b31113e3bdc8e78fb910e603c48654b3190ee091c377831106762cc2413c5f122f239023a5d351114a212443b8eb709fe21e416d905d0ce641d444f8ef71df241147dc939d0e9612a40918873061a209a83ac3111e21419e20b8143200d4116288837f08ae14148224f9b912e15242a186c10c3a4d7a75ec4f91d79030e06188869d7b0c2c75e4f1d86760c4478d88450f463cea601c00b003202425f0c3fd2671295e30388a487ef12b484587c11e39030e44b887b018602841fb85fd10f6109c44f913d20ce4dd21fbc89f21e64ea445243b189e20f4c1fb40c38762145c43d837b06fa295c22484c10b660f2c02d80a10e0e109c77b84f1094e212428d80890fd21d840614a57884e295c383837b0016006477b88790706024483a8848876321ec213851706f60df42268c0317c21c1c44788771dee3e6c12383b121a6229443c87e30bfe13041e2880b21992f8628b844d00260064052887b084e152429e85f101422f8444791798bb2227a601c51710f6109c77e888f180622928bbc23b07f545262328089060e04da8a1c3e7173943ce21384f30a3e4a543ee50db895a4522815c33b2055432e0718c48a17f130c1bd837d00ce0f1a46dc67b0286335a468c8d10cf6236a832c2c506ad0ec621290d30fc21ecc3ef87b909de12b41cc83d307060ec483250519a3e2e8c0de8d76a0330f4c20c84ff25a202348284ffb9abe36640dc8e109fa319ec45f4fc5942a0a9c7174dc189820b5c85d4c0390f615242a186250bfe18642268e34957f2afc6e0826704e2300a7cdd17720f53c763ee922682ab055485f4f0584f6327a77bc37b0016007400c80131106473c8d54ebd8d0a3c4275bc44514ad3ad67908f1a9ce30cf48164e6b8d42313272dc4af01b640626f9c4af2031341e2818d0a989b12e46264abf9b822afc132826f1a0d37160a28b34998b138c26f84a489ab135426b85808ff716f42ae85e10ff64762274c4dd09d132c637d91ae994b180c4ef4ca38a0e3cfa645c325064617da644c5eb2425158613e8560990b12f43704c419c0a310409a8b96990315d49a54c7d895216549834ac381622b0a240d2bf0902403263dc5b50cb527c64f88c3298f3084c6f94c77833a43cc0d34c758bfe4ef2638c23d166131be19f91a498d73e743204c678d321c8a571cc6b12ae2b8c637874b92920ea428288e1097e1d2c4a980950112319c4aa86bb058a2dfc08382cf1636251c7cd894f1d8649443488b1f000e09745a3826f16e9319e84682db128e0b045bf474b91c225241d48625048e1d2c4aa93e718ce253c16080950112251c1c18fd1172e16bc1c7474b848e10ec31288e10a0a12c435d8595058a1b547da874b104a17544ac87a30dea4a5c183872498cf0b6c6334c6fa1a2255a571c95715c61894868894911c2091c044809518db09445b54c6b92ae12fc7e94c698dea396a633c2511b1d31960508b0a902710ec632455f8abe204a632c33d27592b5e56b936898b702249b48e71026d313e19c8f90989b03bc23d4bf79f222fc63d08bef8fca4da25f6c4bd26852ece3cd876d1e0924063508ec28e97254c123874a91ef12fc7e988f7012a417c59a85f719a6022447e85d912012ec63398f8c975f0b1c4294bad895619ec9554b319f021cc247bcf6511ed2c9e221852c964b1bbc39ac6bd067e1cd256ec4bd1ee611142d98f250a061b8c24f8adc96431ea48108116963f45e48914ae592a625542ca894a95c7254c7eb894a95bb) (ReplayFast.packedGroup 6 0x39d483b528d8092101c724c07b014d35a62ab8e48947314dc51c46718d1619c2641c0231666320c0de8c5e9a2f35a45cd81bd1a2d49ce2b881fb0ff1496e27a937d026d0be626784d105f20fba928cc2715e948be3548f40a427084c6435211875e158a8f6cd9917a6085c69851e59a12099467f51dba5ca17c234ec4b70d3946be1be80ad08ee184c20a5179873a045234ed1790d3a1b828d2c4af0cfa4b6c7f051798ad2159c79f4a5386f60d3407d8a52900713d4401515b992a3cea8a1d1fd0e2143267538571040142f636084bd21ea159c3744f798d5e3852765c4b91d953c06028915e956b050469847378ae2456a171c2e30e6e2ad2687c5691a1d3a5e1df90209d13116422b90c89d0f064c08e4e45864e2522719c45520d50b8e1f182e29b2b067c0d38d8b8096400a6a9c45908ae42f26a2c5570af6166261dc64d2281302e3258c078b861872202c71b08092dde245922e968706d45c34b0d8362073c0dc8b530ff22c3259bcb3716862d340e18b5e968707640e28d44966f2d9c6a381c11b2929a696c8a69036e354a55bd2d91b152ac655881c903a206dc6724ab1955e2d0c0d98b56955f06e40e58b368f8f09f49e1473986223c0239bc3e7155d10162b6936485e314dc29c861a85c70f9455840118152144c1b187391f0a10041a1870126be125400891b309d6148c0a2401186c60514024805100220d8c1a187391f0a4d7c36286c7092a1c0417886cb0152100423b82e323f6144c2218523087e3a2412882f300e60b845bb82090346395c08382cf24a21abc45b840488ef004c00c80a2880b39146bd82231a7d0bc639c82e306c6051425f82f5156e0d0c1b180a90a2610140a28523092a12fc20084a305e6110c128843f1f0a0b8c8fd87c70d8e1b1439b91b305e201cc17080110026014402f8b770346082408382cf1cae11dc4b386af04d12dde0f881610ba63dda55bc7391f0a0d8c9af834285730ae416e8abe93e312a47bc49d98986019c7854739956e0b8c8fd80a90a260d8c0a291db22123fb425f82510a4e4d8426c84db07221ce439d840b094a05040808115034607bc0f889d913e11ce624f873908190bd616d82f50dd12bde4ec8b971c4a0f9471349f19c4a2e5c05e8af693b3276471983e3174527661f091428e8701ec05142e386c602a4171814522120d0a15cc74318160ae4602827d18752716097814485c745e48fd836304a206640cb818d1d0e07d40f982dd05c60c9c1708145097e3a5c291850301e241cc8f28391138a301c21a89d9058227c41f283e116ed276621789d8938b27141f48e24938b10d421789c4a2f3003c00a80a29d2f0d8c1a18363028a12fc054851323b646bc2758e8907b2028a744c04f00a63a243e34c0b8e860ae413a827918151f1e3e384010a4d3a1e1b1818d032e066412880a9028a12fc743811d092e013c8d980a300e201ec03e82090aca45e48d24e8786c6051425f818d04a202a4743807100f601e403e82090aca45e48d284e323b649ca743c36301f6051425f80a91d0e03bc74b91db06853a5e051805306c6051425f819904a247ec0548513094a160417a91ed09b2148c048840d23ca1ce476c8e96a3db0bd412891fb23d9480651d805c9d0f028c029800f04a247ec28980f1231a3a1c281858105ea47b62938513080210fc17980911d2d476e271849509ae0d8c0a284bf0e7646be7c28526a34b0514289919d09b6148c282840d093e1714939519d89d61bec75351798aca3e148878526a2730ea4739510f8a0a474a17ac6c106850bce17a82f29b27364c5b150f3871e429c9e95035a16a41ea791c4f3095e3c8c81a50cd8cf64ada57cc3af15f1432e11d823f119142ce1d78386a15701c420391daa0cf19448a04257895e095a7c9c23f1f252ab627e8aaca0b301ec931460b8dfe182a2b1c02d0ac5410e0e491d68a3b13c428e4ea983ca3aa2642c6c119090a6e2e1829aa0330f5c9e050118cd24e1a782c37f1e092ae655c80ac9f37020494c4a6394c602b21f9d33707e53e4e050920094e313c45384f8f897242ca7c5c43523d93dee21a925a9eeb02848084f05a64e02b277bc50522713ade281928c9d27067c08881a09c83190c8e390d299971b0c2c184868fd714dc2a086c30b4e1fac3594c9988664dda419c4ff1066133c2668f8b1f9920ce27f808907de4ae43de84d110661c4264ac7a10fca43fa637c30d258d3136017901e97d3308414c8d8497bf072c0e88b1c966309bc1398d22963317247684b13a33a3032588cb131632099c5884b2d8aba4762556c41f2421295e64c8a570c5618bc6654a57992e189c64a487b973a38cc0eb8d188f2709bc78245e18ab217843c9831c90d725e442ac9710cf625da413c2410ed30c341aa463b87ce3812286c15d059e067223ac15d1d250d2e1bd86730cfa19ec4258c4d10a904be25f9040818702845e940ad90f604bc443834b084e11d445280c30d7602b444f873f10ee2124162833909ea3e4c7ba911110e608d43398a5910d502b643d812f110e0d2c2138475114a004c00c80c3095e13cc28d87e10fb64b8c439850d10ee02b431d450da5c621cc35d837b058a49ec87b86730a1918ee1a092190bfa0b2c190836f01422f7a23ac0c30d7604bc4438c6f10f50d2e43d812f110e223c21280c3095e11d43b488a50bfe)) (q (ReplayFast.packedGroup 6 0xdb44cd912d1dfa0b644ce93690fba1f7c790942b20e2253c19b920f86464852896c99b0e160db44cc84af25824cac3ef82cb064250ac4a7824d241e3f7c4ce470b86da13fc385873f136d3d8e27f921f164b133c94349b7932e4b6c4ce470b86da4da43ef876d0e16265c4cd8961062e4c1a385c36d086613fc385899726522672385c32105960db49b487df1e121ee4219808909fe3bf44cb899b13321764a1584af21320fbc4a7870b099e057494f436d936e0db44ca814320be33f42218f63164940f619192609ec70d0490c8d758ca227f616a8372939716d40ae923486db0db44dbd0d113290db64cd836d287a265c2ec82d9011226dc19183750a53334c0fb8b3486db0b54294943d1396266c4cb8d750bb226641b683371ec50db61b689fc9ec7176427f899d116e3a426bac9970bb209244fe4a0180ce31da4ffd181040527f62fb8f62939750f44e549fb81f2047a4e5c32106ea022412485f7012a26dc5d18a010bba255a294c2d5287a4f5c3808341139614a46ba84dd06461cf490c86c50236464c72585fb2079272e35789fb13fe27f44e5912d0bb20c5c1618df71916378a9ebd3d7132950f60a18994a8772fbc4214b25933626744be8b25131140960019024a87310fc29645c58d82472c2e249b78bee02544db8ba2a86f08fca1ac089193150ce902844ca8633c847a6542f862e20ce2ec843510654a7e339929f21c950b6218934ca8573c243b693b709a244ba5afc36316bd50a626c84e70e45509e16a8a7ea50b023494254258dc61afc35954238afa1ba2a10c087166950766cc83631bfd491621d92449e6312bc798541b89ea43faa0bc08704824b52772cee524f51436167832702ba092c2868e93020a11d2414c87f110620a2a08c99d12c24cfc4cd4fad85820c247d65095a12a1e829f4d1bb272f29dc66d50c384ee0a148615393882a02b2995c99b133246944b053258c8a1c2436747f58fea1b8a249c4a309260b442da86e6a2e745cc98ec4d126551da61218768a6033ac48c452db887a4ca293ec087026d487e043831302793cc68c48f271e6147c613d900aa2574ef465c511786824492874c095272d4366339859119091cc619e87309fe3082c10092e52481370e7cd82f29b1b0bac6becf9b09d509a60a9814d04d135865c58e11038a357a692ceed0e41306660c8d8d04e635f267dc0ad0a2643625a2d41320fd2cee25c91908d9319a436447c7968a2cec0e587c6968b098c1338b4499d334946e18cff04fa377259dcb3b19d2074467d4d3399ae0a1c5fd4d25a5b634241388dfc8bd317a48e78f4b007e3fc47394cef8df60c0a5a1cb431b324c745b54b439686357c0e68b5899cb3394699820f1a49339610682151ac1336e90f8cdb24fa366266dd117036a33ca206c37d06fe10340564c2f985e43a466d81b5039e339266dccef0386336a874cc2f225607548f84f9f881a3cfe81890c7081d0b3616690e89ab7196c3f3819e87ef17f44be83f713112d5e27b89f08def141c37b86910e452d4e1928a74968706dc0da8b8a966f2cdc5a98b57036e2d0a5abcb531ab607345ab4b53839e07440dc8b529813321c64e821117712ffe6048bfe9ceb11549f4401b8012006c0784a7b81c63ec473a930094f329ec53c4ec5898a2844776932526dd271e7cf89c696f704348c68b7a99eb003c00180f099d735f467a81cb1b7d29e653c8cea98a312e458f4bdf9e961b9259cc42d07060fb240dc81b17be317c0e48b329037314440d8b2295632ac459c4d418066064c89186e2963f141c7d48b1f194511f6283847c961f07446a04ab7956e06dc0e28c1c956f2c3c0dc8b1694d329a455b4d47963e3cfa686c1b303922d6266fd41119e52d362e186471d892ce66a38b3903ae343259ccb39037e2d3253dca7b19bd34161078d1299bf337c0dc8d0498132ff40dc8c08a3cb4e4c8f28c0ca82b019c2dc81a6a8270054003808ea82335240de8b6aa81b36d4a05c1d716d5464e0029192a8032d1c67981b719cd4fee0e88d04a6cf4d9c9fd827d04fe30329fdcc37050e34229fcc27d1a254f762b587f8a7a715d48625155a2aa2bea6a1c1bf183929e653c8d4297fb304c60881cb17f94f360438cd0a78708cc06080b516114f06119919b039607245d153bd99a60da46da5379887a4de29d6c0ef022d4e1e30183faa6ff001c618537d8df607dc0ee872109d20c0c8dacc311ee300548da4caf9d5603c264fcf71193d32862578fe098bb3174657826319414dde3428cd6a61f03e498753758e023bd29a5c2851fc1409e19f90269fdf10d42ec82f89e5f3cbc7f7519785aa465c08b53438fc21f6c3ef859d095a11841d786cea673117c2678138a66f0b6c99b51498866434c07187df0eda452299bc145022d4c9e3ef93689e3f110478f503d8e020c126a3cab119de351c0de8b668f7f02243b987bf207a3f3298ac3550f321e84240cf210fca120215dc23b06720aea984c23b067a3e0480753078a0210d404485d905f23f32971c5950876190a3d2c7a518dd4b6e13182671a454b660d790c7025a13aa968d3fb27f14b1e2d88e5499e34b1c9688d8304c633c2968c27d04ce33a2963cd8d19d609c46be52b9859e4f727f7c4c10d823fba95bc4950b963d2a16bc2d70e261b8a805c50120154aae7178ef31d854a662219006a52b) (ReplayFast.packedGroup 6 0x3ebe1848fae9f7b1bbc18882309f5f0b049d54c718c020cf43778c70939b0c9c4ab42318c020cf46384131826227341188fbd22121d7e184898f05820ce411d80a1069e1d7c7d74fbd82620c240718231134e091c04481370e1b1db438649cd84622734966813101c63fa440c8fbd0ce6402e19591329fd304c418492cd0462394c86c89a6826304c411889669e8f0e6420c87c11fd1313e72987e90f46313a4e6c231139a0c2416092870612038c5038685047647ca4e6c131046213ec4e689d5094e0c448d74c658d0a402a44ac33922b516c632a8250826304c42d884bf208208c444a856118ca1bd41948ef7134d319609885b1046212fc82086f50a0a0ca439285d51e8e19cc20b8089202a260c94e8f75131d225637a850506521c9444a89a70caa08ec6cc48958dea14141948725068a18941238d9904a207dc79b45b1846216c4448c311135916c62d88891064e08c42d8823b134e092c6cc48918b6208f4845879b0eda3c2419c8327046226b427d845d059e057444a84d11f664b5406d8085055249dc448489582ba0b3c19387110e1e17543398a37055e036c09b8085112308241778dfe8b6304c411885b1221202540548955131e021c63245b1826208c42d8460f88be0fc22d8c9a70ac225544d6908b0e161e6a2b0c30d06222b8a24cd2b906661bd421092710bda43ec26c84e90c1e16c49af41338706260a098d21f256208c41a284fb259a129c7f187e90f461d8419c82cf02ba051411d8357193a092c4d3843d0262126425390e48263269c21e88951122318c25384fb1fc61fa43b087df0b3a0494093813302620314064881908c60114013902f0ac14b3611889a0a5731a4c804521f846213ec90f89a09e771fa43d183391e754ac61188fbd9f7a0c344aa4fbd89f626842538955046a3ef2956c5370b5a48d2944c0eb2571487e25391af867208ec7ea5143864e37fa385c76d1e121c2a7aacf550bce3dda118d3510461447e1fd895e950b024410444e989d22a125d9c11119750e9e00780f7074d10861bf91ae846308c42108bb2a00b19cc4f84bb3a00a3c0c19b896501c60c2411d8bb3269d401616990f5217a223c445868f0d824d7c4c6c5fd216a08ec1fd898c8843108411847cba3964012210c2470d821084380873b0bfa3c0c19b84c505b643d4374859126ea1f2c383906f0a0a1a2c20b864310221e8c413835515c60c249cc886f10e6395a3e5c2471e060cdc36087010e7639fc1aa879f101617f436086e90b221f2a802c5050d2e1c7a4e7c5412285108652082d3217a43d434784208f9710d43214421848e1b049af85fd1e060cdc210889b113e42d431ec3fb1321108612385fd0c7908c611889cf200a10843e550058462273c80250858dfa41e2802ca41094e13ec11d8fbd062226a27decfe30fd23e8e3d18fa29f4f0b6c7de49cf8462129c262834509f63f8c3f1880b028a273c123843d243e3fd483d85fd0c86164417a49cf894e13ec7f187e9148210f412382d30ec2273c183830d0622255c7d386731032126606d81350932045a7d3c6c102ba290416993a5055e42144c249cf894e13ec88f42318462267a386c79b1f4d08c6118845d0e1a41ec7fa83450476131436089cf04a20b6c17a93bf06561b942be85af03320634228937d0d164cdc782801b206a395c7408208939f0d140a28c9c8e1b08ec4e789630e1a268a118ca41046210a618889a2846329044d18345028a422c3cd876d1e121c2c9668950818f02842148231018e190c0b5805b2511108616d907b098a3ef4339868b0d2e1b04445888f12ca42d4071898d200a10849df8980a53f3f8c3f487a31f2225923e5c4a70f954a1e19c8f2aa43f129c27d8fe30fd21e8c73f908a8e1b1a1419c82c10bb21c3290ac0e305821a148f9c35920161e6a8a3c0e3228d18f6188863c8c7f41bc20b907b0bfa3fd419b85050dea12f436090f50c7e0afc95651438a8e1872896c3272561447e7f190d98fd21e8c845c23d1f470ce41aa47cb93521f2c4b24e7f86120c444b449cf86120c444e749d98d360b4487a48818862190231ec3550bb21e6c3cf8f09101647d486c863c8c1708f42ec91428b633ddc0d6860a82df1c1c9ce8ae2800305bc00044838ebe0312129c99704a6266215dc6032115094e5af825325ee2672129cb5f110239fc441887f0d760b149d7879d0fb63d744be843f13b216442d886d10daa19cc24182bb04a63d0c86090b507ae427273fcb5f048e4e1c4c44c6f8672176433e870c98d731ac1a8488196be22044ca4b81895e4c025afc02b12e1220616293a70fed21f67c591f3250d1f5e11f93868f2b1e6c3b693068e17140498e8c6e805700ac475437187ae174a1b6c14306e100ae385887f110644b4192802b098a0b645088fa31d8a3e8429c85e309d20db412681ad223e39fc1038c3100720e1e00a809086db0db4385912d064a00ac441887f1f4625840448095129e08dc1898b5f16510db6385912d064a00ac16c873f133a21fc441833f1f46258404493b5012a2e044a7402b86da44b439f899d064a220443e834513321fdc3f487610fc21f6c3ef87b90eda1f7479086b9095e10cc0448707067e40b4263873309a21bcc37890991ca218148728fcd0baa156c01587d70fe24d2c39087ad0f2a19cc1c3831d0d9e0ebc9ea512d8e16))) (q (q (ReplayFast.packedGroup 6 0x3c242af47878442357a39cc2211a61157e8fa86730bb2157c3884685881e02b22afd2bb1f660e0441744a98bb222021a4cf271f210bd625280570339031e0448820805b1a1438380c705ea0d24016896701c60cf42548fbb0abd1a1606382f5005a3fa478e89d48abf4e744d3413195c609048d740c7805a0d24342873904760c9c2af82f5026213ec4d68505273a269c3008755107a2104422859d0eba1e1c40587a320720afc0ae80c7131e022421a8e590c82032404d85d500b6398c30f900513051dbe06d81368e730c4489982f48d0b0bd41a484fb047646bc11d83490ac24d4c17a455f867a0bd2254cae322b63f2c4134467870638121a4c4a90692119c72987df0f721f74790802d02620c244eb833d062222d445984fb0d0a1af478c87550e66133437986f113a217f4302823b0abe04d47288c990706026c4e3468593ea2722254c02d13410d2617a84a90e720d14098834308ce1a1412582cf028a0d2239cce530fba3c840168755134d1a16186802d12a912a616784a88b9b110480c91cd254912a6254802d08ce0c344dc830702620d140a2834304960d1a254c02d04760bd419e84670622281c37d830d13720c1c0988a030eaa180421a8841108a0fec044875d10161e8c4fc80c50192190432183570136016c2ea8591057e1c940ae84d90346481493685890006003476c8a8488cf0bd427d823b01122812199c4c323150bd60168131135d00b6016846705ea173425483330e0e4e7407190d8866712a418480e31d7a0224199898505b62b72254c45d10e621bc04486851fae41bc282895d07d2105c22184a912be42c43398f588d0b13ec4b490751e9219cc87845cd88ce04c401682f5068a0b6c844905d0ce6051408d80db1e0e258c19d82c11959124e5f6905d0d6e19cc39c42f588ce00b424982d315ba423422e85cd130a0cec044838305a613145088add068a16d482e82f5214e272c04a8b8c8b9b13ec1698bed20ba1adc339833d0e71124e233802d211a0b4c1a2849306221732249c33d211a0b4c1a284930b9b268c72987df0b3a2f6a249c2d309f6124c2538f131ebe19cc9f04493a11a0d1419d89a320e20c4483a883d26a619cc3b68f090466124c5118bbf01b6175409b808503a244b44a84467805a04c4233908d0e0e1a147eb939d15c61584046896b0b9a261a342c9a508ce42348a4896a88cf228c1698cbd09f626c473f896b01c61a14044813706661dbc4c387cd1fce11142d984670222499a65ec9a51362451c4b54bdba112417425186732232288e0a293a2914726c451188a312d5288e18880e3228e269456e8c59130d228e511808915ba261c1c184a9085e131450888a5114616d482e8bdb0ce63ccc8588993088640da511c3111446269265ac6c30d7e322262cc0890665313e2da87fe93e310bc1c1920d13e128de0eb8b289447129c79d92be940b0cec96a8f5106a927d635e902a93a708ec19d86bd1f0240aa4e5c24b139526ee10182ef146d1da625490e08e1b16cc51145cd81c60cce94a813685e308ec98a4231861a0c444ab402d826208c401682f11f7226ac7f4896485e308c4016813106663eec7dc83330c021bec19e850520de0d141a18e551c3e0c1c17e87230e4a0fd433985d51e6900b601684fb0b9a129c098823105e2404c16982310d36097c2e68131005a0bc472987df0eda1f74790833d0e0e13ec35e8f190e66223444484d10de61bc4302855f01b64bac92b89528b9b00b44cf42f185e2274c6278a0485e32814169833904761a6c25384fb1ca63f543ef87e9061a1d844dd925701b602242199083207e03242e689f4805b04c401682f11d621c320b3c33d047a059a386cfbb12c50bc611e84fb134a129c19c870d1fa9059e3aa82c11fb900b60168e530fba3c8411881310eaa0d141a18e530fd21e8c169869b06721da44ac8145087a32fc228925701b6059a016c23102622694169869b08ba0d14194833d047a18041a18145196a323c660830d04a20bc492b815d223a316465e8159005a1d543bf88410eae1d7404484351cb20e0c064809f00b93b8e3aa8ee3211543661848ae322b609043b6879b06764d3a809c33b253d3ef62dc93bf05b61ffa79ac41712be022480a843f12b9395612387071caa0cac6cc937d1e6d395612384fb235d0cce7dc83330e1b0c244b543338df6091c7dc85051df21c1c4b580e306660cac9cc87231b3230f40f8868b1c963cd2199c0e3048e1c348ad4167934a404c1c085b91caa4e92075c0eb0666059c157470b9f663c62118c70b13521c2c09889b11f7a25a473f82309f7b04c487d870b13620b4c12384fb068a0cec8d7834302ba1174300875510821d743c3880b018e26449b189851c3e0bc41c783831c313eee07191f2946f057451b8fbb05511c2e38581311e3a26aa385cfbd02621c2c18890d912d51c2e098834506860c4419c908b0f361c2c8a189588463038c11851f3861208c28d7c33b0ac22b8c1aa94171ea31e642688f50a2b7158493e8ae298cb038c632455f9ca61f7c2ce84a70abd43ee87d813122b5157e40c855f08c5456e1a2833b028a4b3a758ceb11ca543ee09890fb026226c287dc31121f644ce11d9352a1f70c443ca8a051e76394a86cc24724291e561888795211540be0a7814d033908c611e833d04624bec1aa4fe981c6) (ReplayFast.packedGroup 6 0x182e36588b687e32c0488380b515850d5628184b30416080c03a92c28277182c0778a150a063e343398355027600b4162823b067a227444c8381005a1ae41ab87990f361e74790876d0f721f6c81687330da2134426484cd0de2022497587ab07e1182e1aa89691cfe00b409d933d13f2205209dc13b06aa26c22cdc66d1d95147e72792c282630cec01682c50d72158409884c91e2d04ee1aa813b1fda105c3a2910913221a244c2449381622b5209dc13b13520d5601683110a0208ec19c8f6701120d5223fd27b104a1e8c7b343eb8612124a09dc13b0a3e091c0778a150702140c7c68673005a1aec162859b130a13fc21a8089067240e4746879b0f3e11fc3dc875d0d0e0fac72c927f1321166e16286bb048e19cc25883391d19147e0168503096639fc162849288470b1401643f794de00b2118cfa91f8900b6118802c869f022427f8423069d0a4e050898e84630fdc121847904620c244b342318462090c14992a30ebe259a149c2310a0612cc12189a712ce0b04249429185220a4c76143f78486224428f8243134e08c412183f722121d1411d8fed131e18f420b86868a3f090c41989ac87ef08c42818243135a26bc1fb8bb1140904ee19c831102750a7614e829f1d85124e044843509fe4a5c211c79b0f421db43df9053026d0d5621192d4827708f4280860b06aa13443cd876d1e1204ec97a91f488471e6c26885010eda3c243b78eee86e318340d6837086a7109c3038be084630d4c118849306762fdc28f43f792ce4cfc4d643538b360d140a2802d09720d4c28a870107ee141c9cd9191166a090c043895487ef00b425c8231092613d41fb824326d22b5c4e48c5b13a226b212cc3d3084508c61218345046200b423c81450676268412189ad06224c5465d8241064e2552118c59b068a00b42498231064e05141a9842101de0b3c0ae824b023647fc95682a904b21882118c0ef08f20d141188795028a45ba3cac4f504861e5411a83391faa12b44c1479584862552016c243005a2662385c2111abd1a765f883548c7f4ecc32a8a628c7b263c1cc89828b37090c4d7455f86fa0dfc9c943538486269c1a984930a3e13d41608c952071147e121896687ef090c1fb4493848626821fbc309062227521a9c24306a6269c016824304a611e444884790972090c28f89ac86a7090c016825308f2281c18885011102280a121c02d04860d4c1fb83fb0d32157c27f8fed08860b6c19e84930b3626422afcfed0886271c2af46218e024a0a2afc0a9068a4d4416d896b13260d0c19c82c101422f1a1fdcadb21721b8a1fbc3f7067a13fc2cd898905b6110c249862120390fde4ce91090e0241e44c485fd22ed0d4e12183530a064f6c1fd83f727ce20821fbc503111e222c360870107ee1a7439d868d13190fee1fd879527ce140c9ed89b11cfe3b8a1fdc3f70d1a1b0428187010e7617f444a869d1d0a294c1fd889b216a091c31e43fb9fda105c28193db1e060cdc44a8e7f097a14042af83fa8bd34efc22543fb8f363c321fbd0b921e90d4e1218353005a265c12383f7133a0cec7dc896106124cf426884c901124b521fbc24710fe220c25e86c120f61bd452087cb0bfa2584184863f0d1642d41fd898886a700b44cd8795132d0c3636084bd2396443a121c80104860d4c1864349a39e1a641bd84b71f4a141c7ab83491ea50d4e34c9080869317a437d8f94861b2004121802d211a26544b082c106120c3445a899c861b21fc441907b26e63cbc1fb4243900200b44138349136e3d4c06d89b904863ebc4b242438df63d4c8e7803f06f6036c34c8507096e3ebc4378243060e0c34393894725ca179c7398f4b2749090e7a980db1f5e21bc19d86bd0df6473c01f837b0d32141c25b870b06a6090c15f89470656413439386e725ca20a24dcc4f5112a25ac7d689aa936f22547a980db12c63ebc4d248958d3212dc7d34349904e22544ca899d06760d2244ac8271fea0cdc4ca834989ea265c4b084310691209e23c88269053179c7a54827904e290427a89b6904f11e44ca4801805a20a444a89b9104e39fc9a8880112d226c416088b5867622d2400d351098a3304400896a93734d4465e4895905226e473f84f5112a33061608b8d867222d244ac89512c926e61a2814512c60b0416d8cb290530d140a2802d171a26e44144cbf8622266a414c82913362654a1d8f1a905320a44ce4b8d868a051401689b913360c445c649b985a6131435080ef1cd6045c08d89b8997b258c4d18cada67e269264cd42b0fbd2fb630993a8904325944d5933f1351147e27a882086930d2428f4bdb85f644dc18049c78d420b4c77489c6904f13d44b0941127523c0c3098337104e26225c6c997067208f41aa87a10fca266ca168994950b02545b54a238eda3c247788fcc940b140483a470b86761c2c1aa480186224da44e48c5b0fbe0e0406d8f09100211ea178c33d05e127e63cd84d10eda3f324fac23b1409275e9b48c5b15ae27244e8c7df01b613441c08f0925c21c3a4e4c08926d22b5c3ef84cf0f7239424e3c6a101de39ac16993e307821b8a4dcc3c10dcd22d6794936891670bf4050928091473cec9b4488181123fbc8fc470b8f321e6c790876d0e15209e4138f90905f11549728ea6904f106c84a40d981d20362410c4310a3e1f7c2afc76d0f72)) (q (ReplayFast.packedGroup 6 0x50c8038417011a177c3af82f9099511fe21490d1136211fc01580e3135e12ac3d884d114f511fe7638429805a25ea1b0cde506c237fa20dd41d19190fee25c859b1e810d6622a851e856f08445e941278c02181c4ee40df879e106a000c001024e0fec1ac8951134a221c4b1888506622aa426286bd26aa09244ca92611b32038c15b833f0622037c11f8c5913161c644cf8f1f12fd0fee000812706b225444d289a10d720cc44b182c3222600ac37d850727e6267c12482d5047e361a1acc001024e00b44b943118c0e107c05091de824f1c1c016851115c6141409384bd1df243444ad887710ea4f9c4b880e3056f1bec19593990e462a9461e85ef0bce041c07d8f4b1f7e3bb2093d0d10e0e2b8c016895b273a0cac01690d112f625dc15b896d12f625d4300812712de08fc1a1833f058636446ef819726c10ade4ba823f12ee10ec19f9120824f0fd405080a905fa2f42000c00112a200044ab802d1292050c76388f7128e25643b4894e824b00b4763894881eb140476f400180020c4419189631346269428086ef067e41c441e8f091dbe1c44339867d13420b6406f923d0bb2267a06fd41d047e42044cf4001862200b44f389c113d21404377833f20e220f441f876d1e121e3c76f8711005a279c4f486bd067e230446286790d063f342eb8089024a049c09b80df04e609fc07a8001056d0c461ac8311005a25e44bd895b12ee1af4280833f201a20f47848c651dbe25c433983fa86230c441acc323028632ea188c02d12f225ec188895a86a3140433e8f0e8623140433e833f1e1d0c260b092ac82db384c0b3cab517a5033e339867b1f1a094a016c81506b21cac1a2802d058a0d0c19e816d06b2033c19e872b068a0d0c188802d058a258c184816712a208d41a887991e423c6426884c90f49059e4b18167133e1cac1a28343067a0cac125823b1b210c4601682c506b2033c4d1850106223c446f3867d059e258a211cd8504de33ca1acc359019e0d140a282cf27ee00b21acc3590612033c4b143598852033c1a2814506b20ca4167842319550d6611d802d019e0b141ac879d0fb61e6c2ce87990f1a10a41a28145134a258c35d833901ea3ec44ca847f12a2120e04a942088ff221c44281b1065632343a48cab032a267c0cb818915be3d7465b8c57004a017451d87028853033c214802d019e0d140a282c5259600b406789a312c614047b3867d0f36033c51189a282d705ac15b43f7865617b430f43eb82ba3a4a15ec107263505b61678de681eb05b407a4243858a3cc209dc3e71c2103d607a82bc8263110c09740cf805a0b1406783f70905033e24180cf0e0e04c40d883eb0906108c09d824304a6223444480cf0e0e08ec23f43eb819e1c1c1f5813b273a2b8c2b0860f1fae0fa47eb85050e0e1bec9ce8ae3012a02345cb90a7255e1c7a241c23b06721a242b080cf0cee1a24067870715c6120c01684ab0df614141f5834512d6284c4e286d5010e19cc54285b10e3d1a2619c80cf065600b424184ab0d124dac33986d58d760b1474646898d12120c067939d09f600b425585050d760b1474683570ce61e6c83e876d0f72175404486d507de4ce41f646d5886a26aa344c0cf065600b424184ab07d6090c344936b22f60b14953468987d625aa33bc70715c6183e04383290a1b02545c544838d12033a23fc089067613ec01684ab0d723a3474783570cee1e643cd8f210eda1ee478c93c909a213343d5860f1f2d033e067848308fe00b497b89a8819f11fc19e8483005a1ae439583eb0276090c1a2899b113222744b48343095608ec162813106ae3a3419387990cee19fc3c68f21205a4f2437986050fe21e2c067816b059e143412592f089073c7423fc48308fe209c11d83eb12d200b425586bb058a0ce41ab879d0f3e1f6c3ae86d50b22220c4d48f5d130a0b3c9b080a90e962642441d10921da2642413c827090521fe35d82c50da520de40e927a88ff11fc18889b088ff26c4241847f005920ce1938c89049605740d582028da73eac369447f8cf612ac23f4827805a12ac33d86bb058a0ce49fa44838276209c65f813b0486094c88480891312107c09d824304a644244c4802d0476120c7b34827827626721f5c3eb011213fc18489f487d70fac184802d069e1a2625f813b0486094c7eb904112fa105c221868913110fae184802d069e097c09d82430d5e00b4129860b133a4424054921713110d3e0448cd08277209c016813b08f20b1428184b3069e29bc1f5434f904e091c09d86fb08f212cc28180ab069e0c1c18485610e4a1bdc43788731eaa17f485a911e87d70fac4b544838142120a413c13b08f2209c7eb896506120d3e281802d058a12cc11d85270672105c1a7482782761bec7c78673106611e419c8826906704ec37d84790e0e12cc28184550a224a8c9ce8f8f15c6158458f8b3b011a20a637d8b8b168e1c6c5d181bf1b1a2d62413c02d12ca26047c884b11d15106e88183008763106c1d848258c163d6a274c6fb09d120860e88aae8aab15548594815a7da00b2381c0251ad1113e381844e8ce31afc338480183d22c6214bc29724591e562ab90428edf00ac48942438d96090a032c2c900c901868b5806087e740bc1f9475f89fa20da368c4f917591a1e24e8ce088d315d4234463d8ada503a310c4192215) (ReplayFast.packedGroup 6 0x383470983af1501134e0578bd288cf2bd40378d1103ae2bd41d480290a2e0f9470483bd1c1a02bc5e990671c26189c8a943df9abe0f7c5e9826b05490f7e10b81791a610eae3ca87810f2e02c45448bd31c2609ae32491408253088c0bf8d30819b419c0bf8738818700a428b80af17a6419c75f8cbb1c26357c008878280932e2c014851700921d2a035c6250052145c1f28e090cae1944709806b07ea1122035c5bd1c1a15e42a88af500522a8c55383e71c0a1d9c68881d7165a1fec8a987770efe1e0427883df22da12b41d587d90f2e1f743f086090b2e1ae4377848909a60334035812880d3145c228806c80930f941f18e111cee3812014c0291b32030c3b88049171609ac613802f17a602440d5870a8093119c0148d990c1e382405d80b115ea2f4c0248069035211047088e490c920a946af40698052366406180b117a602ec57a84670c1e38243b880690c92384c341d0590f49119e06180291b3208fc49a40c388ce02545c580291b32183c70480c30e221c1c0458ae288cf09ac0148d990c1e382423384450d062e2c0178091035632ec94881051c0a3adc3c74683805236643078e0908ce110c135808501622f4c0248e491abe081c32482a488cf00a46cc860f1c12119c0148d990c1e38241358aa515521a245c5802f012206ac65d92910a4604140a18e051c9e3adc37d8683048e247c1c1892c8d1300a46cc860f1c121a240588bd3080209ac0248cbb0a4602145528aa9236613ac37d926303564324103489b81762e2a135caf504d6226c5c5416d82da357a233ccbb0a46119a44dc0291b3202d45e980711d751de611d823f122d19e63078e0884d72bd4014806f81763662034c0851c2209ac105402980d219e43b880951716226c0378f730a063f5c1d486250b6e06540c5817f1c1a379456e8d111a6200a46a287f30ef24e5412f827d1ef1226e33c809517161dc40348af500de111405e8e0880df19e404a8b8b0ee201a444d8e110caa01ba44dc679012a2e2c3b8806907ca3824061c44301851e0e1128dfe8cf3092c034c0690ee20924216c145197501a603487110a0a413c128426b8ece18ea0d4c3e71c0a0efc036c3e51c1101a60d8806903be07dc0f88d5f17163444036826b08ce1414281923f00ce06a4506856f0006443c709822302e634c20d4ce052526056460587771c261e0c2e081a884d7357c5528aa90d1209ac57a842d1c0a39cc95780031d5602bc2818bd3002246cc18086fb248510b603681590eee1e0c0d480af0b822f4c1f18e13080e3822135cd5f02fe34c41108bd3278e101c037cfed0cf23822034ce11085a2274233850300d207bc835889a80d3230457a8d5f1c2206c46888209165a1ddc3c1826b00d201bc0488bd3000600ec9499158913b10b470881dd1716119c1f288f688cf4a74061442d9c221a2446288b50a062274104842d2122247c233892c913b140c0ee8b8b113a2bd405e88f79c12148c65d48b59c22231434488b5085a23ba462c1ef0ece226e31d8b8a885b230457a8d5f1c2206c46888209165a10b43bb8e130f0609ac034806f01222f4c01d8407113523066af818b02fe08246988c27116f08845e948b5835607745c584bf1f06149c45a8af5015e2f4c7c292c50022384c698822b845637fa45ac10510762276810863a913738241f08e048e731ce45e94899847e25d244ac3a9089119e61f283e30cf122462038e809117092c04a4885812201d438548838362024a414c2191a61209e1168e12902b141490e413b9c0a04ec5c547d3897650e23c5c6010f1510b60fb8e110c4e38340c093c4883b107421689ee8f63065c0ca818902fa383457a8d111a62155c8ec91511a891e961098d5e8f3702844b7460f817e02e4060860e818723a405480c28f1f239c1c188ea826704cc4cc478b9282180c49447758706248a3b9c1bd171505b61068211042605b23b8c8fb012a022c5c547699f2623a23afc9190cf61dba3a5c4511c111c462fb85d71c211b564c2838313351a2674d844b1c111a0e48d89170ede243c2ec83830cf338449578e048cef13f45df461f8bb225e2307cbd324a22e2a2ebc5d711fa177c49f45d78bb2177457142a58426384a151c2a50546428a0d9cbff17fa06cc6a1413f89f63e1c3e987cd0eea20c409f84d124e916c665c8a3718ad166e0d882508ac302345c3451f88e23a92265c2e5233d13260e493fa87f714ec9b642f9a83a32ea000c00109920fea055c4b90055000605589a305f21bbc000912f286220aa23fcfa91a8d0fee00080ab011a06c404a8dc48157000423f80aa86a32c845cb413d8b8e4272055c2f9000200b40558351027a256c4b8808701c604dc3b887bd1016132c4ba82450bba2ce489483fb12d9132e0168fd718b225b21fdd36312dd0d469f3813d83620cd40d890e88157000417c80ab005a256c4bb93cd12e102ae0d88087027a143401681b1097e2c7c043895b0a06115428886fb0156025426589750bba2e8c38d85f5217233a41738ea4827b00b44bb895b0a060cd44bc85010dde0d4433e870f066e20d43b98137027a036c09183fb1d963b0c33582fe899712cc37d80ab08aa14142888fd7254620a495544c9800206c419290e888ff050c23f44838bbe2e8a23fc1b109050be64b58001134a10a486889b10a0211fc763802b01c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x384c0368093220901b6034802f03c63664709821d00d900a60348d99005e01bc01441299b3201be0a08bd31b1601ba014c069005200b46888e111b32072c4a4820b005e384c049c21d01262f4a037c0b515e901a668881e300d204a45c5802f02fe088457a406980de00bc0c08e0d1c22384c31381e3005200b417c89e30aba2e2c0eb9153075201a22aec1dd01290be6014802d049602544a482a583ae2e2a0f1ce11005e078c15282f91b3218d40bd8e0c85f30a940ba802e854b078c708802f054a366431a8e0d0e163ab45e942a583c63844017818102fe383457a86271c260a941248095171608860578220854b3444017817f15ea357c70881bf03023834381877f0eae078c3138e130c6638240128625005200b44a4820921562f4c04f860883c7078c6af802f00de36641098e130e1608860a08bd2843f0894a0e41e39abe00a4016802f03c605d40bc8d991ff62bd44a4870b040e2f4c15290ab03d7030470441e39c22357c014802d005e34440df89490412080c0bf824b0aba278a0d4c669240d024e028925480931a0c56f402f9a6200bc6cc804901262e2c10b8bd320b21d2a049cd991a62024c10b8bd30c76366469886750341059e0d881ae8127366410b809317a5012601780491b3100be017806f849202540d4406b9a6208cc10f82f8805f00a40168d311c2200bc6cc806b1716074410b894917a6081c3a580bf1c124a3432c406b805e3664698806f02ce01ac0f18c4d0c1d059e0378167005e2ecc0cf406f82ce00bc6cc8d31034201ac0f1806e805f00bc0d4cb8b011200a2017c167005200b470881a9031600bc7418d111abe06fc4608948835334c40f581ef0072407c0d441eb9c1a34c468881a30442189c3198e131c1204a483381ea8443222c3a781bf04421ec45e9918727151c2e3858d988c77078c818865882cf00a40168e1102ce366431d8b8b03a2252410581930e9702ec57a463b82ce34c431d809700d701ac6cc463b9c2234c46cc821717a600a40168d110396252410180938c762bd40cd80931bc918ee10c8e1301823824326874a82cf00a479b863b0c4a059c3a7cd5f03ba09420b3cd3102ce06a60d48bd28c770664708888b0aba18ea0d4c1a9104d1d2e2be88908d072ca40578bb48cf30ea42284675842e309c5e946598432384a2b0c5df0ac1195e22486588c77278c01689348b2f15ec67b8265180915ee131827b184914867058d59044e2f3a269c57b0aae165c8a891d688cf173c82d43df9b8211040568f4a8787044c08084a487731a3476e43b38a824f421d5c7eb0dc50ade24a84e30e7509ae83583bd1fd908b61d4844a84570ea41c941eb8f0e2f4a0d4c1291abe22dc0948d5f02cf32ec008821f1bfd04a62e780b0819b08b45e98ebf278d02c60ee90dc8133078c76d4093842a37fc17782b31b8d01be10c8e132062183a036c7ef17a501ae1068d5e809307ac6af402980923824219802880930124035816d1716022c037806d0052145c024806b0caa11441dc844d082e08cc2ea88fd012617f43208bef101d024e2fb8e13012610549c284d909ce02642fa40939d7e04a46af406f80da00a428b804900d6077c6af80cd0252384a024cd990cf201b4024806b0ae23664049871100de384a049c06d009201ac6cc80290a2e07941ef406f82f220a2024cd9900da01ac68880491c1201bc5c591bb07c638141e08e771c1a0ea431c879522a61e047098797016235140b340499a223664036806b0052145c0498b8b00920ea41e18e0d0aae0eaa024c02900da01ac0498b8b1b3201243248e1301621a0c5e940c3a0d63da47d4406d95ea030c704806d017a2e2a036c06d02da01aa061caf500da01ac0b680c3171505b60fb809480df36640358a7702d901b657a8d991136366403580290cf209ac57a406b9c220adc5c5806d056e2e2c708806b00de34448ea863a80df00a4037806b056e2e2c70881a90a2e195c706841708a218943288e130af216f40eb81470aa2016c92f915307ce1ddc3c084ad1c0a1d3c3cb8521006a1ad43f685970fc238543d9867507660de429a406b856e2e2c57a84d300de00a428b90671c2601ac0378175197634c4008822a80d70adc5c5806f1c2200a4233806b00d1119e15b8b8b1c22119c31d460f842e2f4a037c2b717163844036806f15ea0adc5c58e111b3200a428b80b107ce06a45e98e0508a211241e0917e80df0adc0378b8a856f0adc7088029012a0774460855d812a07bc68881dd1abe06c428b8af5086600947048b2d0efe1d5c2ae8bd3008a089c70986510c1311441d4805c8abb02540d881ef1a222cb43c087970aba07746af918720ce381470986090446114469883a90302183c70642b7856e309c5e9802f110a366215bcd990e96025c01c82b71abd0a961528d98856f0adc048474b95ea38446cc8d1103962cb43c087970052145c04a820300ea024401d8e0507c238243a58e130ee2383431a938b1a8a02d469890ab17a51dc661d80b517a51d2e57a81cb165a1e043cb855d043208746988bd31d5a38349c5860e83d7083469840939b3200bc0f58ed50126357c15bc071056d07ae28b81eb1abe084c709864922820ada39cd1c723111c46324906084d7366428b80b517a609ac7098689842629dc6af46578cae2b32307c6271501182631286570ca2) (ReplayFast.packedGroup 6 0x1f3c3e087b504b202bc974432d990e31cc1068c9c85370ca414d429d8bfa1a1214dc0cb0e020c9c04a829d053e41e414d88f302b6238214ece67064e02541968321060e238447885df01160b143688b7f053a1cda196c3210f29032e2aa88f50aaa1b4c065832d060e1b548038eab082e00ac3af861911ce0e0c16c83b50ce62d5c3e787cd0f7a20c49f78675064623f230cc75f065a032c36a8eab1df21b4c49082d916420c8c04a85f715c6175c30c475f81961b54369875f0dde4a64473873511d11b4e2aa80cb060e1d8c37786d5200e1f4c20b86d30cea20ac63a88e88da71b4c477476381961b543afcef911e51b560a1832c8da70cb4065905f06ce2b7233bc5d9202918660458b948bff457455645558a2e0c1c00083210659120e016895a865b0cb406584831f721e1a298c0890bb22ce2241c32d005a25ec1968517060e0004065832d090613fc183802d12f222044ba448389fe00b44bc802d05a62b74385842f0e7a28b418387bf106a1bbc016912f1c890cb647a8531065a032c241906f0e0e4f9c195876f09ee245c04a8ae3011617743ec8ba3087e4abc87c890e8a63120c196870706560254571808b09270904636432d91ea032c2418ef91cce032c241906f08860cb2241c8f5090623cc472830718e223ba241c8e50196120c2218fed092624cc29889230eea10bc71290a72101124e24988f28a63110c94c84bd15ba16cc0888f0a89270c1c899448391ea0cb618389d311d107ae2498aca82b7022c24140cb81963b1c0f5832d0e0e056c065814300560c8448486af26ed0d465fd941919ad0cb60ad80cb21a226b20adc0cb21a20cb4357802b11b6056a196c32101950a8e04484170956417c2218291904a1b54858899082b7032c1488517060e00040a1832d02b50a4606581430056434414886af12150a4619682cb012a2b8c045814321a20a4482f892106a10a462fb85d7174507ae3c180ca82b70254a108ae28197032c4bb80cb01cb00b447840cb83d625ec0f580cb02b6039212ac0890ed61edc09b928f1cd9056e28b830708f2000425f8e671fa5039606581eb01ca056a10fc95b19a21cda0adc517060e00043b789050d020cac3b78949012a022c5d3871b1746177448b8fd72152243a072c329019707ac183821f1d56032c28b80011ccd032e10f8eab1fda140c22e81eb097e0a8c14880ef142a48bc927825f064e252404a8e67011a2d1c58d8acb16ea009406580e50ec61d943c4877d04aa14c40ad421f8aaa07ac28b83070002087c48d455583d60c9c2ff83271292023404a894912f221542aa45ff812a252448d808b0ebe15562ef8ba7174648dc76841eb805a23d40f585550bfe11e4383850308aa12fc28886fb06563e3c8c88b1f15c61c6c0458b47174606fc2ee8b590fd60bac95186768bff1c1c2818fed097e144422286fb06564644571808b0fd617745d1871b217238bc5d38b7f077a43ba2aac7710f2907ae01681eb0aaa24cc49187750bfe10bc255832b0652240c486808b0d02405485885dd125204c44a045ff805a248c49984ab128a19ec866859d106d15560f585550e0e0c1c1958329012a2b8c39b82410d7200b404585ff174e1a0447145ff895600b433990a70da62e5c1638383120d155639b83070c3215520f5c1eb005a23d20f5c1eb0a0a3f5c94e873709ee1c1c016832b15c61fac2ff88e88f67175c3d947eb805a23ba0f5c30703d51f9e01688e88fb3245c2ff89108f6717dc94547b1820e37d23d2c943005a27aa3cac55512f10a7e36084bd190a0a7c3744787860e145c00047838a2e0c1c19080008ee31bbc1838f148bff0f4c2ff887c8eaf0d0c182474f86562b8a3a5c25124991cf628193da8e6f25c401688ea8e1725b401688e68d1323fc04a86892495033e36580ce8e070b0c47146e19856329c1438c52824f049c652468d991e2cac05d8ae08d13091447f4685867231aa341c7b91e124aea33bc2ed1af919d62ec86768cb32024322463b84b60c1210fc001120a1dbc161821e8c1f4aa411a91fc8c13366c5b080bd15d9155601688f2843f1bbc429882d043d14fe05c80bf158110b605e8b02843f13e493a41eb805a4c24479406b885a00a60f5823300d600a429f8ebf1abe0504709821f197514fe0f58af500522f4c057816d171507ae6cc8af5005207ac70980bb0d122e2a0f5c1eb028201aa0f5caf517a602d46cc40cd83621f9a035c0291a6201ac0f5864b019907ae6988d990cb22bd40358d99005219240f540cd819a384a035c53f0aaa00a475f806b1abd155657a8d990aaa07aa2aec1b120c1155601487371b3214fc698855522fa069415f86590052170c20380ad27963ddc380873d066e0d822aacd99005219642e1840720b514fe5e98d31104e34c48f682490a7e00a4124828f0ae20b540d1453f97a600a44138565051d10ae29b853f0bf1107601385548397072c42c4419885627cc20c89f685f3145417942219dda2f7a10ec4310839078e25b868d0dc1072e01688c283030df41bf868481271724049412988023e6a04cca611506072450f40938df64b62037c6fb1ce901b658a8b8308be2e22034c56d236d00be2f78f54805300bc0f1802902ea36640bc8af500d2026444d4069805200bc0f181751b32384c10e934717a500a60178069025200a40348d99005e)) (q (ReplayFast.packedGroup 6 0xab2157c241055d0aae12082aa85530904154433584820cd2202c241080917a6065936a84530904114447584661f1a22dc24108e90e9e22d83a68bbb00c45bd41218e0a04821dac49b256d0dae5868820843f087c6f0433b819637fa194c2db189d0c9e0658d98864317f47c542f1887a08fc14f42a381363b9c934429f8c8619042c885d5034e4c6410542919b3232ec1b5806b1bca50740bf82b51a610906194821f8196087c14f8290843f090414f821f06420a8a120c29f064e255c17883070676090434e42f1853e0c1c193832112ae246c35e833f010e13d49b487dd0fbe3c843b693eb0a1d0a7e14f80cb043e0bc41da829f05e2087c065832113d10a7e19082f1053e0c1c2ee824126a517760658915067e41c4a15883c8baf217401688c6885310a447a42f1843e0bc419385d7005a0d6c48145d786420c9c178821f12920a4c48e42f1860e0bc42798307064e0c844a485df177e0cfc24044fda3364f04a0593bc89274f04a06919a8907337c6869400890320ac2408834884b2d640eb8ce685230c8414843b5805a24ea1ccc973005a23b214fc29f07310a8e4f6802d128909462538fde843f0944016821f054508d6168869f219d087e10f935104a200b4479802d060e23bc84587a10fca50b210fc251005a087c11a832711fd0946190825126a20ed21fccc1d1b3e117c6d94251876a0c9c065814504a2252478182df280d0f4e21286031c810ed610f8e448733032c1e942358732032c1da802d0d9608d41e9c32711f50ed63658235139a4b043f487a327620e663658321046a3912148c9e7005a24e210fc321043e1e9411ac291043e08d41cc84af005a0c1c162887f06723cac3398fd5126213b47c64399843e0a4401680cb12710a4610f832112f1087e148821f0642032c48c893706b74da4737936908661f7c3dc92bc869f032c0a24291869e0c1c148434f843e0a8e06588ec85234b043ef87b909e6177c045843321320a4210fc321019600b410f89e5052750ac993421f843e0c8401680cb12e504fe280813e85234c3496042598046334a12ac1b71aed087e64c92c0827f506c3ef876d1e1245ca097cb7f1b1e07446fc40cb81960c8c09740cb827e04bc0a180cb068227f4065812f1df61b1490c83410286413c26e84db1d8e0d9408d91931c964d1209fc321025f032c09f8255025e12f438086c10f9641bc83c8f0307320cac17082df05ba02541288711208a19c4558814d206a17a2097c4bf025e144412a8505019609643808307027e410410f8359005a25dc4ba8089052225bc21f8c690e1616545cf4291825e09641838255097e410410f8089082e1d3438d8259025e00b412a8505027e25d425f851101961c04183821f06b20e64195874a843f00b44bb8089043d0966194825584aa1e5409784ff060e220212ac13f025e00b44ba413f825e032c884829107a609541da834f1d8e050c015905f027e02a4357882504b204cc14987a917b904fe12a812f1d8e00ac065910907a6050c82f8cfd082e12ac14883b50c160d6c071834f060e022409f82a286b7257c1f4913484b3259c0718258869f095406584bd0d823c0c1ad93a884b302a4357882505262ea212ac12f01960954016935112ed0956065812f060e0d3c39b8745221200b44b7870b04aa1f043cd8258869f0f4c0978307069e120a1e9c321052204bc14fc02d1c890a46065829f1dfa0a7c06583d3025e0fe490c85fd22120a444b3898f1d8e050c015905f01c63db44c143f9864a0a7a148c12f011a032c14f83d30362442490c8ec7028600ac357882520be33f404a84ab082e192414885df17410f4e190829f825e02340d880cb221200b404a829d81521e6c585429b832a1ba2097c0cb025e0a7c14e829a86b70d741ad90070c9a1ba214ec3231dfa23fa14dc12f0732032c14d829f0e020c1c1e988e311ca23cc47888ef058241e421a82470bb20a721e9c29f0536238c06591090e020c1c47288f111d20b0483c841f04760ce405085fd0ea244f21dac70706622b8a14fc29f025e0c8c470429f825e0a7c1ccc7070e9d0a7e14d8307053e0e6448b890512360b0c35d84fd0cfa17647ba91450da22444258876f2536243a1ccc779058a23cc4778c6f11c50a7e14d83350196442405488e511d208ec050824b178504be0658399053e04bc0d8873f19163bf42eb893d0d120da4669439983620a6c19a80cb053e04bc380808b0362025447288f111de090425e86c120f217743e5825120c22d9a14fc29f025e06c404a80cb03621cfc3d9429f83620a6c19a812f012a022c14f8917120a0914161825116ba493438d90b916d21a043b7429f811606c40978095092504be09780cb22120a7c77e873f2432249c4a185fd083e02842ff429f819604bc0d8829b066a442405688471fd623c2097c0cb025e3bec248910924320d0414f8d750a590a7e04580a90362025414d836711d21c0c0508b04825f2394065910903620a6c1838345066a3f5c162812f082e0d14120870b11d20e641e9833901421d441fc429b86520ed425e80cb0536401c14f86c11d0a136c39d864d0b8a3aac68788f311de17642dc878f1c4d0ed61da829b1d5623ac47988f111de4b5c47387d30ed1155666383e719a50ed614d8eab0196442482f88eb11e623c447488e70f1e12ac86686210f92) (ReplayFast.packedGroup 6 0x2e441b18b6a813f022404a802b24ba31041c1894b046e093c5b5409d80c209e439f89af00c20174120802b094e13d47f187df0f721f7479082791126225c1a986bd067e10cc044898f0a1e133484c8e510baa04cc5a9872109b2173202ec05d0e7e018202ec02b094e13d47f187df0b3a017413c809d134e3ec44b2409d8056017406484a709ea3f8c3ef859d1f6210f43f1880b0eda1f74790887110da25aca1b86b90c0208fc7a7809f013a1cb42c984d10de61bc41f740c984f213d4274405d89ea00ac253827900c21cfc7f187dd1e42017406489a71356439426887b2819310f401584f5094e3f8c3ef805d103219cc030873f0f72090406480dd059603ac0ae82490eca1754079c4f51f81037627a827909d200ac253842712b1032627a84a71fc61f7c3dc876d010e2c9409c405d89ea00ac253827900c21cfc7f187df0b3a1f843ed87b90fba3c8402e89a7111222344d586bb067e10cc0448385205a1ccc26386f30de2181472887d508be0e0c3f985990d9d0176030873f005613d413c82cb01b613a402e86bb01920374070c2cb02ba092423140dd89ea09e4274802b01ba03842538fe30fc6202c3f487610599032627a84e9087a036c12085170f9a114428c867308be0abc8358e01026a2e4c92b809480bb13d413c80610e7e00ac2538fe309d210f416580dd01c2036c3f487610fc20904229850b010e0914064805b0d7610dc1d48e7b01e612241bc92db1142017221bc4370f990b364ac886710d20b32274d2db135d118e9878a00884f13d47f187dd1e42180481990e4859b10f47a7859500b909e6030802b059a0c9484684c505b2109c0718278884f0b34030832505b2423439f802b094e13d47f187df0b3a118c2f6900b049a13a4339846110e625ac1f484270f8e257a231c2cd00c20b642628a11211a1d2a13cc2791032006c3b8800b0ec50f569b793df0e410b36030802b22920b3213cc819186e09e461e42cd80c20c9439f802b09ea0c843da82cc86430c844b242cd85b2131434d82cd055e3ba47434251847e4be47f140618056018412f80e304a2209440c425184a200ac03080e3103219cc84042b58056451c0304251805613d403080e3228e20649698efd0f91018603089690056129c27a8fe30fc21f6c030825112d60d0477e86af12ce20948bd8efb1be643dc710849109461b1c06d82bf056a04749018d3e86434b6c4b5406184820b2c1ea834121ae0f54030802b094e13d44d48fe30fc6202c231824912ae0c8490c446387aa116e1a0824123590fbe32086430aa21de423183e702710f5601584a700c20f4c31284f51fc61f7c1e887b907de06c41ea43ef92ae021c11b824f15090f5619983d513090f4e27a87c887a326c41a9899080c30b2c120806107a20d0486b43d180c20b2c01584a709ea3f8c3f4876107a23f7c4d78df30cf6167c35d80db0702093c98f898708724d0c9ea86d112b10f4616584c51422272c01584a709ea3f8c3ef8f090eda04fc18c93b709a21c3c2da86731f9d04fe7ef895880c300ac25384f507de3bf47f187e90ec21f843ed870106820b2c03089a71be619ec2cf86bb01b60e043678591264601944c0895308724d0c9ea40618056129c27a83ef1dfa3f8c3f1880b0fc21f6c3ef87b90596116c09f823f07a23bf4380834101ce0b2c12084a7015a01841e98df30cf6167c35d80db07021f4c36743d3847e263c1e98591148904fe09f84a709ea3f8c3f087db12aa37cc33d859f0d76036c1c087be88b704fc01584a709ea3bf47f187e10fb61f7c3dc870106821e8429889831be6036c22d47a192aa1e844a547d38b22453a1f7c4f50056129c7f187df0fc6202c3dc87cb047e0fbc3e692db0fa60f461cd83d08fa702a4459899287df00ac25384f51fc61f7c3e587b90a610f4621e84f501121764254943507de17f41e847cd930e4b6c4c047c788821f1a3e5cfdf13551f264d492db1361116e22d80648f8f3c942d987f48f7f1b3c2c893228cff090465d4385870a19fc230474599120dc43a247bd89721cbc94491948f6b036c23244378a32400421b432986524efa3bec441098616cc56c9101022233222f0c2410bda1df21eac089005a1ed428e83831ca229c44e483d50bc11ede16d8ec48f6b038c84147b3867e40b23d4c3170f0d1e8635d8c7c8f134efc19490808f0f13d44eb47839e124cb2213c42701424e823bec15d049626ea1a9c0a106a51de606e92f28ee319cc7d0476b81b6116c91a476982a60534155476593fe082a3b1c01d06f6473c078475fa33232a23a8ccb319520acc639474f8c4e369a3a6cae9193a02ec59a474ba0ba16d412792350aea05a46a080030e8f05cc54e474582c2153a39dd1a512ad0946128802a8e6f18443068d2487cb4d341f2813680bb08fca1a869d013e02743a3805c8e230b441574705856a2d2a381cb9f16fe1b345d346d5901a3792369c0a1084e13d4043823723451b460ae92ad043d1a762198fc6845f36441178bbc824f189409343ab8b4e0eaa344c0cb1c190dae0e8836a8d0b090475c4675a49e3a5a338c0cb1bc9106616d9414843b087420c457b84ea15ea326c241000109ae135876686e31c141b8463d84824aca1b6c0cb06d91866120863c8c1700ac39b41e38d7e078a301c47918a10ee635f83b88bff032c77b42ad8482))) (q (q (ReplayFast.packedGroup 6 0x19cc4ca833313e225fa0b0c04b21a21aec188898b0a260cc416a899f1ffa1804922823f086a21044bf8fb70eba202c26180670492164414f906316d6057c0b091c506b241aa09cc101009643444764101809604dc080805d08f213d402e8507273613a41908f4526d219cc3f087db1941040609b804b066223d408088ef0bda4e6c39084ed0a0e19cc1a9802b11d2147419988e6820323c45c088f481eb10cc21a842f13e502d619f8310813b2bbc0f580b501762c2a032c3e11d21012e12482d501ea05ac04e8065224a0b541248d57046a012c09c825108ca0904229815d0636115425c80ef0c7a0aa434a82ef0402409463b8101227e47bc8af88330b460faa128c3d3134505ae032804b138e1192032c2d500ca04dc02582d502d60eac4d1823504920b54191804b00ba13d41dc83d30b6a114c91a889f0e8a0f4211ac04b11e505ae02589a3009604dc479824905aa0c8c1b7833706ea13d44d889ad12d212bc16187fd231e379412b90c31fc21f742c88c3704da1e340b582bc826f092409c412b8a82169c36193b881eb050c26840e18b4e4cea06fd247186d0376a1286e880970b54032804a8193017c4fd409d85aa0196065824902860dd2025c06504920b5419180c902ba012c2da8c35148a48d40898a10809703240ae809d00ca3bf40258249138e106401589a50a1641c441e87b9133e14c44bf40c9813a012c0328efd06f10276032804b00ba271c0258065013a0b5402e84b70b6a1ba435b905d065219cc9078337019212047af80f5095a0c5c4ae40c980ba12dc77e87a912d50276032804b01923bf4191824904f202740a6816101ba017425b8efd0646140412482d50dde12049f28321062e0d845df80f50baa19cc13f8137010a081c0d68f4b1d821b9c3e68591095a10e43e5860104a1037624489ab047e106a04ecefd0646092416a84190a02027486d87cc81930c8c12482d521a9027628083210912261c4d58803047e1f7c6c38ced04fa47c2032c0c900ca012c06e809d1342012c03280c901ba08d404e833702ba0904280824905aa038418480df01de18f4154867305de080c2ea8e911349037e2a880de81c301940ae831b04920b540958455097203bc31e80e10d52482c02f810122be49ac1f5412b80ca057412482d50256037c29b876a813b0cdc0ae824104920b5402e84b901de038415482ef0406175404e89af21b6260a11ac06504824982095c21f01b6268406fc02b25ba0ad204ec4af0fee02743ef40dda24a0192064d11700cb0194025837900ca012c166805d09721ea2032c50f04920c8c16a834126f60a4402580c900ca00ac4b18fe51341032612482d500ba0c8c9bd850f06820a44032c4b922d61154380851500ca05840af80c901ba037c26e812b1a1603ac02f80f9034a015c11a84a4819312e422a825b019216a406f425ba2d6145426e812b1a1603ac1cf82358d8a3ddc0d68bda81bf0bfc11a8301035a45ac28a8f770e82037c2c485870786069206fc30105fe45ac06f8e8104b603ac07c925281bb145493585bb09460372064c2ff019208d600e854d04b9032618081ad05fe45ac28a854f1eee096c1cf80ea80cb12e4064404b84920b5403282a3055609040ae82f10b6a417411a8a45033e1a84347804b0056400c16a905d0ce609242da819f08a6196c33085d50bca105c1ef84f910ba332c64444f989f2434c3ef859d1e12118480d877485e30a8c47688f5204e23c2155c2a300ca0aac16a905d241e0cdc84483290d6e23b447a8f5f095a239a155c8ed11e2469447142a38a1e0192117c2af01aa0aaa032c06511ea23b428c88ee80cb3bf412482d506460d0438088ed11de23c425792c1087a08fc35d91a50fc21fa43f188e30fb61d84405806502ba164417882a3264a08ba09cc34105aa04e2287c3230a1d0de61bc800089d313a44d34593a436363a2a8c0db043d146627992da8a1f0b54985450b867e2692268c0cb06e9131e183864c891326c418b896a85230c8c1a08701052111964d1805d11e50ad64d889a5056a23d2231c5e71cae3d2c2d243ef895e0fbc7f04453802e00240489248886f0c8c7a291c90e41109e1ce83a108950fbe977882287d33ddc824438d8cde0a2a1bcc31712c50b364b5902712cd0b2e18b8000852300640068005002a03aa064c2cb01920a42165d2c31fe103267c49163186206ac00380910eca15b4064429189723e24148847b01da392c915876485230a441c6803b01910a4604887650ade032213cc477157104e6191836e826708cc14840f38e5e128c77d40eba2d6488a06ec57d0e810326100820b035a17c204fc6952011027604484330f7213d40798f090f72426473287b901b611ec1c0911b0d050186629826518a9017604e802b094e13d47f187df0b3a1ee43ee8f2100c2017413c873f013e3ec435d896b06a60cfc219808912be40b439984c7213217f472885d507d22d4c26c8752813f45244b3409d8056129c27a8fe30fbe1674030805d059602742f093b4813b0274030873f00560174120846501b60224219809512b22e74369809f0882264a04ec2cb00c2017427a809d0d7200ac2538fe30fc21f6c3ee8f21019229642f693b5049a19cc19b86cf14361cca064c4f506a60904030805d0056022404a8b3508662e7423280db013e11044a6833f046e) (ReplayFast.packedGroup 6 0x14f494990fd184e191c57b4065864621dc016808f10c604dc0168065073e0de41d584af081a105c772851a80cb026c0568613011e031c2fe8137005a0de41d5854d0a7a1aac1bd839f10ca38ac791833d00c9026e1bc8137095e00b404d85fd04f2217c11e8739095109e60168278813700b40478863018e023c1918379075604dc29e85490be200b42a686ab0016007400c801321961b5c1bd867b1c56390c2af809b081a105c1f391a2826f0de4063808f11a62374253835311b2462411e87e3101612a42fe813686a70de406388d3094e023c46e854d0a7a1aac056837f06a64afc3ee8f2107621d4c467851d210622b406d863c8763031c05685fd0c26237c377873086a7031c04788dd0a9214f407985f90bbe0c3c1a988ad048238421d5c08f09de13cc46a439f811e031c005801d0032004c43188610cf61b5a1bcc3230bad0d8632a840c86a7031c047854d0a7a1aac721434d811e031c46888d885e3006c079854d018e14f404786ab0a9200645d18e43115a090470881c1035e35da13cc08f10c5046e1bd8af6811f2124016887705e2006c00585490032023c08d8278866335246db82251b390bc619882f110ba0074009800b00321b5c39f884d1ca61fa43d180c710c210849d7885e866302b488480c7065e17a433982f10016007400c801310be218436b914d109d0bc639f82f0865f141494e411b835e02b41bf837d02350ca600d84fd01e5091668e80f282373c1423b811b0829061e1b48c8282371924328801b01e6002c29e8207156209040b440c79806031c17f811b05b2006c2a4853d0196134477c85f90246062c0c69069090d046e17f824505b2031c08d830714fe1cfc13c411b818e19fc17f824505b2031c005854d003a09743b1811b022e4d5c0c38750848b002c00e8019002646ac17f801b01e6091418c80c719760bfc00d80f3018e300c0058549003214f41208169035e17e4641424585fe006c07980c70a9214f4194832f10be17cc2ed824522550ca617f801b01e60c54194884a865f217405684c506f61c34427843905fe0b6400d80c7065e090461a432f815a002c2a6801d0a7a0974425816917da21948b68ce90f061f7a18dc02d10910bfe1788848818f031c0a1801b01e6300c1bd800b05fe473c192802b065e1d8c18d885d1162021c9ac432f8036152429e832f211a17d217fc0c70286300c17f832986f639ac191c8870637017442442ff8a7a006c2a485f901e6002c0b4812306d213f2063c0c70289048e2a48019035e0552063cc03015a0dfc2a4837d0032150c29e80130196028c78284151cbe110c291861b069a1b045298103090e031c52085f1024606340ae81af040d048e1bf845702aa0be482440c78e0233ec09180c710910bc60168876818f00b445588bf018e22ea165c4c51d9a121a103cb37040e03ca104c2f11ff635240e18db482ab08240aa80f2857312bc77292c0827f1bd46334133a722318a079c13f01e62384016894905b22384016894901e601749aa89571dfa0b2c17f8947062e0cdc0998fa909ea2564838883d10861db478487e526262efc33982b901b60f9217fc8e1005a2524079805d26aa255c1658947062e3bf44ac81331f520cfc2408de727f24c4a165c8e1005a252407989c700b904ce07988e1005a252477e813311c200b44a4805d027f0c6c4a8413381e6271c07991cf12ae12dc47081330f52251a099c9570636238416589b2824b1c245f240f392aa23840798133128e40ec0928950826703cc470802d129201744aa89470e76141c37d83251f320fba079c95506362384016894901e6255c23c832281e71aec470802d12920c6c120832905fe0cc4119824f12a212bc09f92bf12a603cc3f087e3087a019c3ed880b02662b94992433191c200b44a4831b08b6254409fc4af027d0ca6470802d12920c6c22e832380ba254218dc8e1005a0c6c7b288e086430b147ec431b82862522092c2ff024a238217fc02b129200b447c429f84660a7c15142f19ff606d40e78d76859b4e7c1668d1f0386339a166c1bb03aa35da15ac1e721b9085e5288a55042e28ca155c2ab1b4636ac3148dac85570aac319862d1b610aae3a78da485472d4431886371c710a7e31786391c610a465368a3d146109b613681d503a62cca136cb1d03b2317a134c1d91b69096e13e8cd684af1bbc1d84251838a3522126c2fd0ba509266458cd2846b318c66981d7166908861068d2c83d721bc439801e82d704b40d58cee82c3308c2bd827704c23002080c6c32845038e05088e88097141c937401b80964344080804b26aa3bf419882d5003609342f6939b2016114c276867301c605844d288870d7a1cdc05a898a82c317b432f865b0b6611241b88ec5026f11dc2af40e38056017472987df0b3a118447a878f06a610cc3be88e88037040477e804b05aa006c34d87690096040419882d504f20f5200dc10100964d540158efd207a0cc416a827902c20d8c0b588ed133e006c4d28963000208fc09b80e304c22fa20b5c05d086613c447a932911dd006e1ea88af003609a20b0c4c50df60cc416a836f22d610dc9ec8697035a077c7a5822116a632c43748ff909a904e67ed9164826f0cfc11f85928203040402590d1134204e402590d1026e142c4d286bb0df6022427f8311131605849cd900b0a0e)) (q (ReplayFast.packedGroup 6 0x10de0058cb4805f002c0174425801649e2210c00b1d89106e0058f4a85af002c16b44158016465a1dac00b07691036005903487e7002c64443ef80161eba1f5c00b0e910f9600593f087bf002c34343d580161ca21e9c00b1f290f4600583f2879f002c38943c380163aba1d8c00b22c10eae00590c0873f002c85a437f80163f6a1bec00b1e650dee0058eec86f3002c7bb436b80161bf21b2c00b079d0d860058e5686bb002c2a7401f8016007a1a5d051262e06fc21242f59c0e07645cc42e1803646ec07940698196008c034833503f605148e841e388a203d4621406183c61e4c03041e397e62fd41318bea821b15b49a4406980460cd40fd81f505ea01a408681a680d3078c17a8023066a07ec12082e1069601a406e434b84821abc8868ce885c3008c19a81fb03ea078c12082f50dd21abc67480d501e200c40d341e380160d7425b82f500460cd40fd81e903ea090400c86e303c601a4374849b1e96392c2e182e106950d76011833503f60904915923906a7392c67442e186ba0b841a9435f828a0d34659435d99e6363c1318d8486a70d4c6f3820f1aa90d4e19482631bb6084c6a7434d828a1d7a17ad22b05e90ca667382131a410bd600582411c961594011833503f607a40fa8019247e0f3c194830519d2459c99986d90db6002c27084e501da3abc07c804d05e90ca61208e4b00460cd40fd82e106510d2e12084050a3e4cca194c24119d2459c99986db08e220bc191ca9b14da098c54b42a599e6363c13e8db884b732cc12d8c62839329b451881c9151909b61b4801b030203ca124c589181508e60058d010be6152c2e19084837708e40dd8772847334440e08b4683ab07546888b4703b2347a0eac1d5054a38420eac1d503a62e8a11ac26d0b61008e11a824904720b5400d80f306e60b7c0114235846a0c8c120809706ca006c0c6818b04723ea406580f31556022c07a8451165d0c8e11c801b01e6008c124431b86360c8c132836b18210c8e5878b4e86372adc0dc81c504ca2d6a158ca690562099418d42ff85fe0c8c6df82731bed0c8e17f827f04ca375a158cd8116e206dc6a64249849208e611c82351916090400d836705624ef46fc8323188e0a9c3fc8e430a76099c7258dd88647090400d80f304fe09947218dd927a60b9412a8ba28563006c1b4836706ba08e40798329012a0ac41914329803603cc0e281d109963522158cb6b172206e41588b5905ca2dd2191cb7f03a2363a18dcab718250bfe6228c2904ce30ca11cc01b048203cc4b28c8b0472006c1208325136a4ef2178c4710a1108d600d8095191608d20c3c01b01e6061c558428f94ca299c275427986ce206a130c36519d108f6678847519d613245be82711679080e21a841f086627da0f5c0cb1e79026e16d809a835f17b40794181990e318c0de8b3482c3318c654827119ad053e32a81548033006443a802d108d048e048815482372cc458940c782c2165a05ac151029a492489380f2811f080c61780f280330064047801b2382053400d80f302a2120a04dc5b5033d023e1b28369029e054c3a84019a2d621bc0a8814d02a6026c1af808f003202b613a826119fd026e00d80f302a2053466d408f803603cc0a8814d02a634446e38cdb04c60d7c6f2408d8d7a02d2037c53722e90196005815121d500766c78d55037237e200cc01b01e634246f281bb1aa9004e005872100d2141425e857e80172124032808d0a0e0dec299867308f2023c27a82ff0e7e01bc11e800b003a006400988a5111e07ac35c82c32776444443c8417217d023e032808d08f2023417f873f21a2006c07988b106260002037c06f011e0904046809b0016006404880ad00ca4a8c29e80c701e605a41928145190501be047808d00ca02b4289837f05d601ba047c0190a92023c0d780c780ca0234283939a811f002c00c808d0122023c2f6824b040d023e0058019012203cc063808f1685031e0058019011a0244032860302a90236063808d001600640488145166a0c6c044884c818f0604046823d00ca031c68385d7023600b4431834b0571046e046800b0032024429e85490be2233446490471099023608d801b01e6152429e85f92362048c46b885d0bbe02345d1412380ca0dec0658fc50245046e005801d0032004c8d5801b0a9214f413c91b10bf213cc11e84af003603cc08d84170a361f7c1a5915684f3006c8d8801b01e60c6400585490a7a17e413c81690482158213cc01b024608d600d80f306520da411a423d818e225a04dc0650a0e0dec38d8532811f14f4147836080cb08f404d802d0a9a031c29e808f0d56150c1cf886100ca16ec7e48e3e80cb0194056843f217d026e047809b119a006c03280cb015a0dfc2a4837d0a7a09e42218f9f0bf246c4127820684f3026c04788cd0036152429e85f311520bc204dc09b04f208f400d80f3069a176c2a4853d011e17cc00d82f1a3620bc213cc09b018e3f44465423d80ca060605684431e09026e29e808f0a92026c2f880650a9a031c35580ad06f608f446481810bb24a4c87e90cb033236ca11ec53d011e15242f8854d018e1aac00d88a71c85060606388cb117e22ec96b88c8826f3bfc866409b813602b403284430a9a031c29e808f0d560dec2a48e2b1c6e0f8472185f9003628fa04dc0ad00ca110c206818106f6) (ReplayFast.packedGroup 6 0x7a40ff819f1c5219245cb80bf1c49067e1098d6482b3067c120806902e2155c0a381af03d20a4c1bb81590f021e5c2168579102e2a2436583af22ce19943f885c115d6353c13181831aa910b60ac877f0f5a067c1208069050e1bac0b881af03fe0a4c24886cb0d5e11742b1841d085912460ac87810f2e067c03482870dd605c431281ff052614bc1d7842d875a1244324842d03062bea248c2931bb62bfc13181831bf511ae034824108d642220cfc1fb02e216440fa819f050e07ec0b8859103ea09c608581a0843305648eb8b6282e308642ef8171052612441388e3e892308642ef8dd482e308642ef828700d207a40ff81f505261bac0b884e104c635fc6a584910c92084c6e944e19b1237a45bc8d5107c637b43248c788923373c5b783e31b9511ae0d78019086e17d20b8c40504320a1c03481af03d2090400c801b09c2124402b805502e20fcc33484a50dbe11ac3574491803607a410c84e1080a178424884a322bd178610c8069035e09040b990891b75138628a84df09c21d5a2efc1fb0526177c0c28ce88bbf01a4329828703fe0a4c3758185085b17842f78dd0843308642ef842c8bc317841318b7507c637322f0cdeb07c62dfa2efc0690036191c0f48439819617b2216c0690c8e07a40fa8d491a4e088c6db4219843207d46d7421984320a1c0ff8293085a34a45a482711a721bac1f18d34885b08641438069091207a4149842d07c608346a582710bc910b60ff8b9e8433086403486531a6e01a4323865303d238d41118d6a843301a40fa85d5043247a46d142199a7601a40f4820d0432359c3248d6e884747941494257923a246c48a8257122102e605c80b315890aae05b82aa81832c24060842c850f07ec00d80cb028a16ea108c2930bf21784107814199ce30541438d7a81ff10e42288cc880d303fc0f481fb03ea0a4c03484230bf6177c60a8213041a08446248c0f02822eaa2fdc29303ea07ec07f842303d2339c109820d0422348466c81411775177e14981f503f603fc21181e904de353c109820d0422376c6958141178901a603482410bbe1c6c2b682db1d4117e66798c21050e36e22efc01b0196051407f81fb0bbd10e6065843907310a2e3708a4317f1043e643820f193903fe034810f020e03fc0f481f5051610146048c8714ba3274780820d18e50a2e034810706560a2c2fbc1fb0ba50a2e915828a80d30a4c19580688beb19a48b345f384463362201c513080517be1318df08bdb05142f644238846308224ec48d093a04622f6d21319a917ae66a8c87044631ca2f3c10702c117966b18a5b1ae1174e0b082928237046c67f85d31bb917867108d13050e30fa2efc2930bb734cc63145d79b7a340c1388dee8ba70a1c61645cd886610d44cf4439887a10e44c045bb82660a4a2a6c8e5207625da231c0e9003d0a4e120829300360fea149c2410196258c231832512d20a4c471446384820fee4ad831f805a238a18ec31f005a0c72155d3c3161202bc5b2412182421532035c06b03163662151ca2f039a2a2a14fc2ab053e18d4151431383c218ea11ccb75163609cc5d3408791de017623180950036017404383130632259423c89a8810f118c04a805d003612e4043878713520c94a018b8a836306c41fd416b836208e2079c16b01e5002e00580f288ff06c423f4309861203ca232c46501e516ce3b280f281d703ac079401b803603ca215c1b1085516c60d8874a812706c404940c38362030a2d2c1b12669167e0d8860286e30dc40794231836208c21fbc3f701e5166631e80f286ab0d540794499893203ca21bc43701e514a629480f2805f00bc079459783623a7a2c9c1b1168915fe0d88d5a8af706c479f456183623e7a2afc1b1147115460d893dc8a9f06c49e9454d83624b622a5c1b11a8115260d8941287e70fcc079454383624ffa234c1b108d114f60d886848a6706c430c453183623ea228fc1b1218914669cc80f28a1f06c4863450d8362448a285c5ff01e5142693880f28a0306c491244ff8362496227ec1b1206113e60d885fa89e706c48cf42a783620a9a277c1b11dad13a60d88ea286c30d8407944d58bce03ca268c1b11c9907ee0fd80f283fb07f407941f183e203ca0afc15f01e505a60d8816883eb07d407941ed83da03ca0ffc1ff01e507e60fc80f286570cac07941e783ce03ca0f7c1ef01e507ce0f980f283ef07dc07941e983d203ca0f2c1e501e507860f080f283bf077c07941dd83ba03ca0d6c1ad01e5076e0ed80f282bb057407944cb8bca03ca125c24b01e513260d885f6895306c42fc420b841603ca102c20501e5129e2f780f2891317ac0794201840203ca19ac1b1066906ae0d580f288c71fac4ba43898a0612cc0658f530d32473c37b848103d61c8401f86f91ce6118c1c44139827203ca240c0cb237a1a8c717447b861e183a04ac99f08f6434449f801b01e617dc04a815a88f7267c23d90d1135111ee4cf801b01e60c64043801b0196143223bc01b0129117e00d80f308f6117a23ac33920c9117e01583f988ea0fe40e681cf172a2e8422f8b1687f30fe40ec8d9288eb306c03681d11872380c22f8e0e8097173c1ae400b8016012a09cc00b0271118e005846288cb002c3a243e980160fa2230c00b0f7903ae00580ea88b7002c3db445780161cda229c00b2109)))) (q (q (q (ReplayFast.packedGroup 6 0x110c065801b0a1e500c7f68561091e0e8c1cd90410e8610442e784f9000a0e44023864b15ed011ea018663095215c48dd4037888600dc00d850f0ac2123c0a18b26806f110c01b864f0256067c03d84d9008d00de09884432212032c0278053006e01ec8fd85b3169a07a201bc44303ea04c40278053019603042d98005041644fc01b835502f6123c25085b5023a0afc2c8928911ca25dc3058f7f12b503062219109169a04aa029c15902e1013e2218097009e143c0c9856107461d0c05c404f818201ec051804f00a5030604b8443032602e60608afb01fa02e2029c13102a201ec051926300a642942d185b50322057423284bf08b2028c02992630ad6144476481a9255633d408e417b8886067c10881ff02f6110c03d80a300a640dc0b391fb03f6032c26c93710c9e16cc1358212842307fc0bd807b23f6498c0fd8fc30422140c1c88212826f04dc807421388862bda108c17b00f6498c0ff84430146014c81b816723f607ec8848185019614440a882110b661974308840908ca1164179823b0c110846221817b00f6028c029903702ce092a0ffc17b00f6110c0518053206e059c9a3926303be07940ff81e983d2011a0ffd109169a06820fdd1b902f70d148848429221206140fd839b02f600b41a2844303fe3fb409585fd279220f42ce88f311d6433438541ff83fe039205cc0b9159d07fe0fd849f211107ee22181f5881e07a626c819f897e149a0c2c345067a10a20bdc443208204ac247857b02dd030615580c082e3032ca018b3e82b317242b284a88257104c208848f21bd037607f83350046048415380dd057e150c01985b50256069207ec0fd27862bea095c2bf02f60b2a07fc0ff01ba0afc120854f05260a9c38d812b09d2143c158412b8e3a1c5c38d80ff01ba09042a782a709d20afc14982b102560bac2758a9304ca292a095ca9104ca2922090c0ff01ba09042a78543054e048414b923b0a660afc002829302ce0ac2090c0dd052604ac19282c112ed03fe07f81208257037416182928243175406e82410a9e0a4c153857509d20c6a07fc2e501ba09042a782a7052603fc0e880e881ff0afc279829281d32dd41328b1a81bb04ac19a80e90482153c06e80ff02ee1c5c38e81211b6a09042a780e901ba03fc0bb87170e3a04845b581c51a9209042a780dd01d203fc0bb87170e3a04845468a8b0a1e13aa090c15905ca056416f81211c3a085469e412182e204840e88a19042a28820b8c1d11411056609781d104a904be5ac81b9174504ae07f83670482153c0748b3519a6074464e40ff8482153c074812e81fb4f0c29f40e981fa150c019800301d103f638d84c881d31c6c299853d08561d1a06ec4dd01ba1c6c0d8846881bb037417582410a9e29a41b392d081bb09042a782eb01960514968404b8afa012a052c3ff07b9026e175812081071c7c283859280fb0afc67440718526006c8d2897680c3090405f806105b603746188299279d018605f829305b6018407b8f2d01aa043403082db017e03dc79680e901a620e473c801526a21314064824b01fe01a4120857502f201c4052807d268204ac3348217074d01f612080190e3a42241da865a80e301a4120801900e21084306865a80e3090400d93410cd60d0c1894061817e03fc03e808300c2131416d80c9049601a4120801900e1020e12584c505b603240fc809b034e309c89f807724d901f612580ff00d2032c03e81f90832439a03ec0bf098a0b6c064824b01fe01a4120801900c201c60d3820500c606ac00f406182be0b6c1208c31017e131406482410032007c00d80dd010606ac1e19351049603fc034830906860184182807100fa0d9410286c3015247341d08611082e163c9fe84df0686090406d85dd01fa239419c868c81fb0c1c263808924b5020e00c83492326423a030c24b06121314064824100320a4c9b283c303560c1426f84e7010607e404d8061034e03f48af40dd81fe02fc034815903da15d40af84c50192052406e8a57010d0376262824100320cac1e1848701ba11c41da4159817e043414940ff8b6a16e405f80fe821b1d7c65940ff8196006c07f40d78a2a172c83c40bf80360d3a034c0cb0036051405f8171048230c406b801900d206bc8b486cb0cda0fcc08684b7080a056431281fb03fe2cd46678c6314ba134c2c68c7282e305c40ac80bf03d207ec0fa82110482392c2a09235020e09c40b98051181105c616e80be82b302fc16e8159030a07d40f480690c8e3394198415983f601a405f8241003205641f9801b03ea07a432382930cda10e415241598b4601a20a3c1110bb502fe034819f03fe07ec05f8649050e05640a386eb042505660ac828703fe07ec03484cb091202fc0b88219075a07a419443ad8482006414986470c9216242128623168e44c40c183e31a2a48248b88ef2843302fc143806903f607fc375819f0c92084e5a38d1507c634620cfc171017e07a40fd832882e302fc0fd81f519e5056605f81e903f607d466c8ce7041a33ca05fc159050e041c05f85f682b307ec05f814799d20a4a05fc24100d20a1c37581710aae051c0d781e903fe07d405f82190eee11ac8b3866502b235246d08db70b820ddc8714159848201a40d781f50dd611ac357845d0c9205642b18da082b336841d68da8817f01a40ac82870dd6) (ReplayFast.packedGroup 6 0x75c03d412396822e6c0df8b5482030a7c04340fb80fe3a52070cc63198e2ba49088cce81371bec16f82e50135031e26282db01c1004e28284bd01960384009868b02710096012920123b103166ae82231a5d02e62e18378815b37e40ec8b7e814b34846bc81bd174901ee67181c51681012e03392fc80730b5401c404780ea220a01cc34106d9004677e82db097a1b0401c804b0246004438090790c2a054430b837d02d6032c85e86e9073e054c2dc83b921e6011c1fd807b2326391c57b40478d8212f4091803926a21c0483c8011217a0e7c1dc86e90b72054430a861706fa05ac084936502a6012c02386730196105c2018407014a02b418f823712ca26f44e189bf011219da056c0cb00f6464c7238049015a327a052c0fb07f601ee0638c22809706240d84011824612f406580110a0a0b6c1f2401180221b049a88039097a1c0483c806f139e08cc06582db277e1ba4070818d0096301c0aa80851d36038c062875b0f82239c47782bb11d10046360935102a200e4380907900de273c03d8ee1002200b43cd93bf08963a6c5f1407b897a3aac29686b308960b4485d404783320a6a01cc15102464d4425e80cb0202042401c84db09ba140c7709079008e1a3c34f839f00f60304047807505de391c16982a880f71b0464082a10dd2119c1814047897a1b04023813f0072140c080810909b641e40ac84d726a2032c28a80a5040e3a0403d80b8827f064c0dd40b98172148c1f8407b881601ec76440a58072140c080810902a2011c64084db09ba032c04b8302808f0404084803909b641e428184bd02b2054406580c1011e01d489f902502e6068436e819c8073040425e80cb0a4e011c01c80c1011e01d49d480a505b100e69d484bd0d8200e437480470a4e3a1409f81030805080628a8200827f12f436080390dd20544150810101964d440848047027e081c2ba8515139e1acc100c70106b104fe7cd82d8807305442ba8047097a149c080812326a2032c28a83ef0b4e114c1b5813f040e00e47278090827f119c1ff82f8808f040408481510246032c22c82b7027e159c744804b26ca0ab4023815c827f12f436090868213032c40a410182d604fc25e93510556149c22585c50dea032c084812302a21a2c36091cb02723bd4213838924660f2c742907b022204020b5c4bd0d82472c0a8812326a21714345840c827f12f4155935102d6032c084813f0566080216cc2f91e050ace28a85c51b863fd209fc701055604fc25e86c10dd24d4483c8ef5180d0aae9a884db061a41e209fc4bd26a2032c155813f0b890aae25e852702a2042409193510b8a063c36e907b0d160d84835844b0b0e0f2a0b5c2b7097a05440918d5305b60402084c4bd0d82472c9a8816b0aba41ea04cc109013207340e98a5e82a343d4642812301960aac0c885a70b5e114c0a882ad8b9e170c0474151824632142d783ef21ea064415585e926a212f406583cf1e860bbc0a842aba1ea065c64241518b8a023a091c01913b24d4425e80cb02a2053400480170b8a048a112c5cf0cb5085e16c82170036271c2d8420380be007a0e3c2e3144a28ac1f08a268377063c37441b1831a1ba2084c1c7013103a600d808b061211dc084836716fe06ec00d8203021209040b48007064a06c4939829308ee09740744109803611dc0848b43049e006c0118109061211dc11283631685089600d82030aba042423b8b59174a08945c841bb82120c2423b801b037611dc08484830035080e2b8810908ee006c241801b0ae20424184847703770da40dd41098212050c18441098b920c2423b801b02120d9c192880106d212a42b8831282130aac10185c9003615c42548309234e05ec002935d05aa11dc04582ef02f602040068a31145e2dfc5ba82f30e320ab407d810922be0acc5a542ab8406093c23b82e0838f28740e38a16840711dc66682e10036132439f855f08ee3afc155808b1db250cc1018b9c8637342469186cd1a350c4e8dd829305ca33a2184c01b08ee0c1e0458b34860b03bc53942f78196131c4764203882e080c73080f48563062c1e442ab8992171ca14856d18c10a96065850514e90a1e0a180cb284d095636a825503b207046b6414f829e04aa12acb590387070c5d141bb83762d6211bc31f120905ee2e4817a815702ac12783fa842f131450840ab852602ac1fd801b0413082466d40ab87f60b541fd824f07f6006c12a8531052608dc13482870a1a05a429b85390b5a059c006807502e606940558105042d02ae00d83f90156117a143c3fb003609541348293046e00e410c42698b2e00149ae425587f6006ca0183fb00360a4c8dd42199b3209a45b542178036093c6468b2303b2325a104c209222a2d0a10ac07502cd084e0d7824b18f5084627890fe81af1bfc06b420b84960c220c3c18702a907fe0c7854a83f714f403441f580320ec2025c151009507a62658370827f141c09f40f3865603ca0dacab1040905ee0b3801a82e31da400c415382a619b41ae41598b0a0eca098c78b010d04ae5a1820081fb02a420f8be281832cfc10540539f360bda027c36507b60d72023ca7d008e06d40e18a86808f2a0c0dc8a9e806f00dc023817b08863fb44b84047866600dc884842908ba00dc0bd844322122394044896d145a10bc1a1833f1c2e42445c74037806e)) (q (ReplayFast.packedGroup 6 0x6c02780311b7607840ed80fb246901b6120803d0036013c16f81e103b6412472e90111b2a00f400d804f04820b7c8249011094600c435784b908aa19cc0f081e703b601ec03a81bb00d901d601e82e503c216ea036c03d035a0b7c72e801b009e09040188dbb00da187435790490d8a07840f384550946404425c81db00f63b2c27684d9057e1adc24f85150ce6032c74981531e02103c20b9111073101b6120803d0036013c16f90492022076c0d6801907d215cc9638069019644ea023c06d1c7a38ec3158dae807b00f404d853d009d00f6023829305ca00f4027809704c100f617682eb0482143c01e85430aea00140b3854700621ab4358871d16ee11fa01ec50f05da0bac0238241019a1c740188b77007a01d4058914b202e220a01ec0cd00621c7428782ed05d60b9412082911cea452c0b391930526293c01e8080819b0cd404dc023049e011e04d80cd0a7a026c06e80470925026e066804e808f03340278047048200c48a582b4808f1154068871d008e405c246809a81a30cd4066c0e9006203340908493019a0904192923b0569033604b82e50526033413c823c819b025c1728293019a01d427740cd957e0d9c1454097809e0b54027801b064a0b9416f829301a20dcc091809702a2154432d80cd0579034602780c9849e008a027c241009e078406484d1025a0cd2064c04f03c2022c02782e50526025c11c409592324c143b7404f85ca0a4c027811a80f71454083810b04e23c041f8406da70636d431386351b6d00f61498a9514d609bc5264039844a081a015c1430056006c00c80390b4a05a40028007082900e607480cb0286006c23b82348057050c03d802b05aa00f40658caf06ea03440c584bf023d00ae01c8517050e025406480cb00f615d42b8856b003614c411885370056500c16a872100da034c0ad89d481a7022c381406d8e4201b434082551db23a62036c08b00da4d6418a8942819301ec2ba853b0a72006416b407b81d214e400d80cb00f60854166407b8036032c0ea4061889e0d7202fc12f0431013e2f38ce88063131414982db0062013c3718ee9023a064c9b3404f809e017c03d806104820cd40ff871b018f500c249407b80be00c416d8293048241b407b8061186203748f2405f8062017c027834e80bf0b6c96f8148809f008c01882db0526090484790890b6a1afc027801b064a0da406e8217266615fc0da8a7903661524132825d19b9013e018834f211d00c6027805f006201ec1278335049501f6082810c80f7008c02f8031027d017e02782db052609049b786e30d7e06341a940318482032c34c8cf500be034c17380f1007a00c47de807b2112008c063845100f9031e02f86990482034c67a80f1007a00c403d90891f7a032c07a407d85b605aa03dc0c705b61b6455d405f809e1c7416d86990e2e056412086970e36031c00c837b0526032c3758fbd00be06342da80c9088e087403e807b051e3b8406b82dd151e098c54c40c98a260f5c2758451038d01f67de804f0196111c10e807b10f6076c126407b8482174403d806080bf3ef4027871d05b61a64262871702b21a5c38d80c7048200641bd80cb0dd2125424d83b509d617441eb805f088e0874195807b8b4a01ea02fc0cb0cad013e06382db01fe013c03e80c90db2069c01e87ff00bd032612082db0dc616e400c80c7009e16bc1bf8f8f2326420403e80cb1c8e114407a915480fb013c07f86bf0482392c06382db0526019c031805f21021b8c0c9807d0331017e24d84950482006406586d90d321c741bd871b01e2034c2e5865b08a20402027c0ff0d7e0904725849b092a031c16d801904e60414031805f07860a5436c9235268215d4238804f01910a5616d82930dc6064c674427381fe0b6c065906904e64204091801b028909ce16d80ff0db2069c1538060827f0cd403040ff85b603fc26286e52112048c03040ff898a0b6c3728241277e11cc8e79089019603fc031813f08a203c401180f501aa05aa07fc241277e131416d86e508e6473c67a832b01fe31da10dc6910d460d720ebc2952141032607684b9019107468ee81a0825b059c2cf9192810304b472784eb01020d2a0e7c455262103ee065801b052603ec0a2825a81f7073c12085671da64d9484f86af1d4211c407d81d081db03b423140fb85260c8c0e780690036032c12580fb069a01a472391e683a309042b38ea1039e1abc22e8ed3215a0ea40e882930196006c1a641d19a12158c6f541cf85264d9c2b380690482108c750871d0a3107361c6909281f7393c07d8204838b10c41cc41bf85820b0c48c41bb819600b4478839905721e520a9c0cb13ca01c43d2415185fe05440e88153183105460a88b10836324bc01689e083330a4c065845101ea175a0b5c2930196051462e41598482164c0f9414b81562592097d3c102b204bc5d1814b039e2e945c584fd05be2c2c10d8b9082b307440e68e11046603747218293036e35dc1728dd904ce37e40c780bb15f9052e9e08233025e2e8c31585bd039e2e2c120829301ba14c45d38b970ab20ddc0ac81690ad60b945cf8b750af2052c133866716fe408c29a818f0d021e9c20e8aca82b30a4c01e82e50471054e0a9827f04ca360a0a9cc1f04ce305a0a8c15116e609945be415184fe09cc5b6412380460cd203dcd170246) (ReplayFast.packedGroup 6 0x427404040d18df603fa034c01b018e145488480690966140c044870106b20a72034c0c70102006c884801110ea25dc044896f12e201a43108978818f006c47240bf8dea40a400c812281631fa4056c7a306410296a01808b0195021624092aa80d3141409681470c7e01a2040c01b0e1501d600d859a80d701ac1418281189501ae6918075050a303202fc15d0e21015e15180ec80570b4c243401d8102031a00dc0e9003a015c00d40298dc61ba4361837c803b11dc015801d00be062c014815306c6006c59a81d90382334c0a88c86804f01b405f862701e9007602f802b06c63aac074906b0316009c00e405f81d2017a015c01b0056093c05882c928060292015c02b08ee04ec00d82c9016208cc035817502a602b40688ea9010900ae01582c906d9054e074805f0276058c0b2818b005203a45a991c5004d02b6074801b0062062c074801b00660bbc018817502760a240148085810a02b4045870482a3093c754413b814a006c0c580290a62009a00ec01d0275053e00e814e8073007401c4099803a0262062c01d0189052600e92ec80d700740354147803a14220a1c01d05e902d600e80b4801700740054139803a04e2075c01d01d5050600e8456827f007436a4133803a1482024c01d0091030e00e80c2825f00745a1412d803a4872095c01d040d048e00e83ea824300749c640c1803a030208fc01d068d044e00e925c8223007445c410f803a2a82086c01d0255042e00e87228203007439340ff803a1c9207dc01d179903d600e8e1281e300740aa408f803a023a076c01d1549039e00e830081c300746cb40dd803a378a06cc01d1709035e00e8ac681ab007457940d3803a2c1a068c01d05f5033600e8ad0819700745c540c9803a382205fc01d1c1902ee00e8bd2816300741b740a5803a006c02f8501000a05ec104409b803a082204bc01d1975017e00e805f003500ce00e80331ac1021670e81d91721020e6b581c1173901561d284a500aa163a040c01d27d1009e00d818d02ea03a401381d92515009e5cb8ba3173e2b2c5a5855b075e009ca0f4029803a00a203ec01d15e901ee00e8d9880eb0074688407181ce080a036c01d1c2101a600e8505243a1bd40f580690116500c05a935907aa02aa034c01d054e46ec00e82a7272d013607c804d0239015ea01803c809f0074390403d803a0752019c0331aee07645ac40338382070a018c01d00bd008e25c901707bd0076011801d0062006c1b480e900ad00c61a7801d804600f459a8c87003a0604631806919a616fc3c2877b24bd00760118b35003a2ba405d8c9d03da008c018803d04820cd4a0282590a62063438d84ff03121b8c23e8351281206c2018c03d00360324a024023809e00cc0118031003a0a4c120940306561abc22e806d026601c4375909f0ace0382038c24100621abc25c803300460a4c0658a5d02660bc41ac406d848246d4027c023007a500c0f9804f05ba043c661404f8066008c2e94033a80607e2011c477069d00760118105003a013c149825b003a013c0198023020a0a4c065807106bd008e149801d009e479403a806d009e008c0f98d8f007a355416e820f1bcd01d6149801d009e4794011806d03e600f403a8ce719e60b746824075804601b40f9829304f6308401e8c15003a013c8f282dd041e30fa036d40300450076011804f007a09040fc818b222a007401181f9048244540c5854f00da064c01e829304fe01f403d8075037235ca03dc241004644540c581f90a9e00cc0278293184201ec279407d8526008c0fc8241222a062c2a7806d04fe099c0198c471bb201ee19a82e9010501d6149802303f2090488a818b0a9e01b413f82670a3e14e429b8033007a00640dc8635182a353c19a82e903ae0f4c0434023804600f45ac807503162dac1068179169501d6011804f16fe0a4c5a3827b1636041459a4033807a11dc01980e9030d00ce23b801b031600cc03a406d807a35ec72181b91b71013e088803d032a060c1964023807a02140118069009e08140ca804f052601b403e91e480db008c065806d020a00f40428069009e0814149824b00ce078a036c06d004601a4027824100f6035473e855480f74744149407185260a648e8406d809e0a4c036810b028d01b6027829326ce041412d4023809e021401e848304da013c01e8085069607ec042804f007a120c0bf834b0046192c052806d037a17ca011c04f007a02141a584830526065401181fb00da4d9c0de810518c501b601e8ce7052635ec0a0827d02163552027c085031600f4149818f00da01c46438105182a09fc1328d7b1a9e0414018811300ce3a74027829680e3062c042803300ea01c405f8c9c80eb0904280805680e308340db8179017e31ca036c03d1b1e35540db8069040a05e41104057807a04bc6da825116d5013e283883a807b00f4195804e808f196c0238086809f01c4120803d003600c402786af1b7601b4364807b00ae01d40cd82eb05ca036422a81ab00d2079c0ed8019020e39f407683f126b62af451883e7156501c616f803d006201b417281e10526372400d833905ee01c44bc4057848200f400d8031009e1abc25c8dbb00da1b2403d845505ca07840f381db0526060c0b980f900a2015c1f884a5020e293a03ac03d00f607840ed82711d2601d203dc241007a))) (q (q (ReplayFast.packedGroup 6 0x51c03fd2d7229a061c33985e880f30394922862504a600b40b4818f01724b5c0c34077800200940088147002201ec0c787551082202c03b80810022063c3aa884110161804312802d0306023451a8123065e061a03bc3a90022063c3008625005a060c21d8641030205ec0898e18800301dc04080250966140c312802d0002039435d8595096201e47178a15060a19cc0a886cf05861f6c042807f1dd631a43d8408581ca020425886bb0b2a19cc367881d1e124b9c0c340018a2e00b400893e70e7a00040c3831702a101e603b876707020204012802d086a01e40c3847902a212040428ef307264dfc09040798b2a189403c909701071eec418905480f3140c01680cf0cfa054203bc02500f201dc380802d0302061c25985030c4a022407d8f93086a048c21f8b9b25ca474c09e85f080f30094281802d00f101de0128503005a01dc03c407f907e1d540c7407b867e063a03cc625253a02a40bf812705fa2f9a03bc4b30a0600b400885e90dea3bac94e80e50d4e03ec054817f02a202ec58582c3026a2f2c0838baa80e71f5c09140678ce6013a022c033005a02f40524025833e00b4312818304221fa43b0869d00b602240a287df0f7206dc033802501ca332422893890b724e3c1c083ed0baa060409681c9166900960cf802d0c4a060ca1a8089028a08443f1880b036e019c012808108a24b8c2ca8c93165e089c7bd81dd18fd00960cf802d0c4a060c10887e90ec21a74a1a804502fe02240a287e10fb61f7c3dc876d036e13d41d4807302a250bc1618ca1038e3d8c0c393810ce6154c25a8ca3004a141c00f8201163901ce1cd83a9033e12bc022805b0112051410887e310161f7c2ce81b709ea0b3c8b793ad01b6182c40c8385028200940ae8b1d18aa391c1ec86cd1e71019e0cf9379031d0166019837f00b1002e019800a80b30d8408040478262021a00fd06b0ece12d40208577238a053401e803308f2019c8518691003e0624023401f807a010483587670aee471403390a30d2211e425a814d0066007c023c11d261e03dc7fb807a803f00f40208e3320d61d9c2bb91c500ce01e400f84df01fd007e01e814d008215dc719906b0ece471403390a300f201fc00f812d02561a447a980470b9e4c8402c4047807a01042bb8e3320d61d9c8e2806700f206440234059a2f2086a00fd183020605dc851819100f23d4c0a68059070e11e425a801f00e601dc0c98e7503ea0e746628585008d01fe01e804120d61d9c2bb91c500ce428c0a6803323423fcc08b828d00f703cc00f4065825601941f84079a1461a440a6803309aa07c40fe871506c20eac1ce807b093a46847f99093022e0fc400f817700f23acc2c7407ba1461a440a6803306c20e7423c84d5075607940fe81f100fe308403d8d4916d604d404181771b1e09dc0d94083951a06946938115044616146db407f806606bc11f808680eb145436384a480cf01042bb91c50dd601d201ec035007a019c35a403d809e019c73b403383aa00f4019808b2806026201ec033007a09a404d403da80605d401e40758df6042a02bc01d01c900f6019808b00ae024c0974033a80602940df803d010600f403a8655006500f603a808b0df600f432a80fe807b1bec03f81bf0116030c0808575007a14c402086a7072d00f60c680d3031602940e5803d0102076406c40c3837e01fc0c58afb0df6063475f80c3028501fe03a81bf011603d437d940301fe195403f80c881eb500c07a4143839600f404080af15a5034e0a18e2c80ff165c03f86fb0a1e022c14780d303a628a404941bf837e10bc04041d5811603420dfc1bf0b9a107c219833302c5056e219815a837f3f5c03a408b8116500c0df41cb831a0ac20e4c507007605220dfc505028a2cd20a0d0d3103e1f7c26787b9250900f65c98ac917320f240df4039887e0202018cae7176e326a00ec031003a0724840869b003216d4109866302821e242244031803a00e4840869b01561a640f78f7120fe30c4090401d8392420434d801d0b6a500c01e818b03120a9c165401d803a153c01841c9a1021a6c00c85e308b5071e257851b0fbe16747d8860a838b130c04041c38aca1684030c37d0836018207dc4b30a22140c1ac40d995f2388a069ca2703a60a3a05ec1870632031a038c06300e102de05b80bd01a5035606a80d901f504c6098802d024d036605b80af01b107061e5808082c7058c0168924837f0ebc0404099821a072404c8092837b0304920810c83770e6c040404b8b22165402580808373004407241678b2216549b08080827712ec04041238fce059205cc1090bd215b47b580b91ffd0256494802d02cd00de01b813b09ba136c091401b803602520dbc01b038906d600d81be8367006c11b41b18036095a0cfc01b0731066e00d854c8333006c0e541938036282a0c7c01b0851061e00d8794824f006c0934183803622620c0c01b0c3d05fe00d879a82f7006c5164179803621aa0bac01b0451051600d814482d7006c45e4169803621d20b3c01b13bd059600d896e82c7006c4ed415b803624520acc01b1239055600d897282a7006c4ba41518036256a0a3c01b0685048e88481228277110c0cf412380360d0c073410f81f2118201cc245003206bc2da845b049600e207ac14f021d03b6033808081cb039400d897681d3) (ReplayFast.packedGroup 6 0x2c03a85850081001e29180ab0a223b0c08d9331022a19bc12e8015000e0244506805301e1012605580f7009214ec2b9807c8093040c01c8099015202ac0448eab1fa648c4357806b009100ee07281a30152038c01d84a301f2400c9af8041808e2f9a01dc087023a00fc375831b027e00ec05590b7141a0e5c0a4806f030e049474c403b84ea0a0c5e440378022011c17e80a901c601ec0a38bd68063008c01b80310496031c0a2819f01320ce404380950486039416d811720d201e201bc0230baa026401b8a0f141a000c00280a30076027201bc037008217540118099007705142948ae9015e2ee201bc023006e027c02084010076419c0ef81450bd500ee289856f003e05f4028803b2366015201dc46d08de00ea02ac4552339010601180a1006e026c04c801f008206848c38091001a0f6493640418046028422a8037013e144c2b7809b0132022400f810d016a02740de8129080e1bec73a800b03420f0c2c58054806f008c04c844d0caa026c00f8037008207440a74041804602642268655230e00de0a29184806b125c01b40238046051401a403ba6ce0abc0554035808200ec03280350006017c051824b07e1017e02f8065804619e202fc0052272092c0184041a272008c018824b0cf100de24590af231900c600f80408047007c01b8041004600c40438417070217542b7822b018600fc7a98ec301ca19cc11f8082806f00c40438023082e0e0411980370baa15bc11580c3007e3d4c76180e50ce6020a01bc2a5004500c60b780238046021c1258023010e00dc00f8041091208ac0018005007600d4053809c80470194011841700be00c2041c5952352196202fc573018619cc01f81870702017c48080e52352020a02fc0ab0616031a018c03100ca00fc0038233082e007c76180c30a76017c055807d84ba046a02fc03f030e007c157805f057e039425885950bb21aec7da4065845615cc05e84b30a063d042b78187003e42e42ec811101de02aa018c625003e00c42b780418182023c01d9180804718940c3801f00461764036856f006308ac01d81bc8047008c3128187082e0e0411980270bb201b42b785f123a6077c11580310b2a039400881130d0618044034031807e00d4002800301464e14099819720e5009e312822c8047091c0118327006201f4013822b0006001401d80cb015e028c05d40278c4a14dc29c856f0ad2009c344861b0b2a06e2018c5250a460f0433a81950ae604fc09a4023830e00c401a822b0ade008a018c187004615bc1158003000a00ec051804880471764036401f82ba007c0c380ab008215dc835822b01da025c28180df03120b6c072867d0046428c0838031230e1d32011c15d01be0b6c0c4906b012e140c2bb8041045603b4045801f029a1bac84f812d0a56046403b802324720192096ce330aee010411580970a22022c0ae80df05b6007c0d4906b0a06045404a852681bf025c135809702ba15dc020822b20d6022c06f86eb025a04d637180e4825b057400f8187015619f436585770082022c835822b012e037c375812d1bf9037e28180ed0156428c08e84a301ee30c4374812d01be19c204bc14502ba02ac00f80c7030e0c2c04b4131813e021a097c077010d0006000841f006e0592000c00102b5006e000801a825b00040da412b800206c2071c00101c5049e000892a82430004499411380020562087c0011275042e000885a81af000442b40c78002031a03cc67900f201140e086eb0dcd02fe0a28cc880cb426c08c80f700c9022e0e284b9017d0216042808b0381029609d81bb0149033601b8086802f005c0048091016902ce06b80b3019904061258c0704923b3a07ed403060d02ae00081b28127024c043403d815600f4040404da7924cbc02640fb8496021a052c0811efa0292009c033002503d60e6906881e700cc1fb40d980661352069c033035d033e01984a681870ea41c740bf87520e5205ec3a9072102061e6808081570f1404040a5878e0202050c38b0101027e220808081370ef40404099877e020204ac3b70101024e2db8080811716a4040408987760202042c39d010101e62608080805b05ac016885080d300cc09c405d861e0292017c033005e04b202bd1f7256a28d2022c5b901010006016804507ea000402b80a100ba01a422280fc80bb01141fa800100ae02a40c7805d00e6111439a808080ef1114040405d828e028403d8bd4801f003c0874057805a01141fa817f028a4b22000c00100b901160008045010d013602b8186808b01140408333024501160008077008a013404380370129013602283a9000200b40348086808b00b40aa8077031e0004016815302464d4403c80ab008a0224167802d02d24d440ae820b011603bc25c8455059e082c0ae824b0c2614540f48379013e01341ae8c77074201c404292551921022e0c380e50c16396c10f40898066126203cc0e5005a066c8d2860b017e061a03bc07700f10216125815d00e206ac08640798e56051c19f8145198501de0008087006e048a039c6ed0dde061c019850a804b107c914400180ee0394000862504a612ac27d86bb004a00b403c8081010a0cbc0394085830e05e40448181086a3e4c0919057103a059c3674079804a01dc07280010c4a094c042807900fe01ea042c07701ca00043128253004a)) (q (ReplayFast.packedGroup 6 0x424820802f0d261a9406c839f0062009c0764003800201740ae800d030e11e416780251f72000c2828033000e069c0ce8583007a003c02f80cf2605001e076800100ba0b3c00a86730b3204140a3811e8003009400681871f72039423c805d000e16642f480db0002016c0768051001100060068187000e00942f48fb901ca11e40018185028e006c29d85410002003c039805f1c35006e0068187004a001c2f4805d030a3ee407280030036033c027401b8bd20b3c0a3815d045e05c423c8505097e14441cb8059010a006c70d86fb209603ac01180f9003e1602003c05d004a00340c38fb902ba11e416780030ce61a4c3528007002a03b40078000802b009400681871f72039423c80550013019c090400781ca001c07680770c15001e08485d50a0a001c2a28e6900be014c007802c800f01a401786170201000e012800d030e141400584bf00ba00cc004806302be000c00885e9021202e4017904101ca175406c83370bfa001c00e88110f463dbc15f82c701561a4c021816d0061000e0c280250066000c002c2bf05b60394000814700e60112001c05d004a00340c280150156000c00280a300c60024012800d030e141402e803301a2033c00980e5058e2bc46c78bcb03ee1f0a00ac15f0042097c0a3833b063a1e443bd81571a250036006803300560132006c18f00521c1c012803300220394006806d002a02ac01b8057058e19f407080dd007e05f4062401580520034036802500220394383800b097e0174019832703ee005428190b70d5201bc18286730092171c1c0800700f203a407680a900c10056167802900da00440728707006a04fc2c880151f462042007c03901490036012830b01560ce402e815d059e004407280290e0e002c01986bb058a3dbc6fc879d0f3e00ec3ed880b008243dc00a80ed0b22012c7348173001a003c305403d808e00f407180a91781013602688051e3501166f38e1b032e3672012c145033e0094664806b038a01940dd805d000e03b40e08339008a01c4072400180ea000203cc0830001015e02b800080df01bc000406b80d60002013c027000101de03f800080e7059c000406580ca0002023c0470001017e02f80008097012c000407184860002033c813000100fe01f8000807700ec0004055a29a0002029cf75000100de01b8000806b00d4000403180620002028d1e10001008e0118000809b28d40004049a3d60002020cf5d000100f68f180008067091c000402b8c020002014c5d90001009621e8000803b1904000401b8b2a000200ac6450001002e21a8001801601f40898001011a0592000c001003a04c400580cd02aa46fc3f087db0fbe16743ee8f21095a01f4089801501ca3d340c38033000e00945af801b0a3a01448414025897211e465192ff029500060058000803b01f40058113005205940bf860707fa1f7401281550256489c00e84af01c90096005807d022600943e2884100e601ec67c4015801603340aa91bf0fba3c8403e8113003a0052014c0cd017d00567a6818680170054217800b047636a402e80fa802b002c00a802b0052107c0b181bb038a024c07680808053071404980150056002c014816303760104064803d030e0c3c07d4041801608ec6d44029802a01f4015810f067a00a2005c01500fa00ac087833d082e002c09881630053181c188848500f1002e00a807d0056043c02080e5003a061c19e823b001601341ab400b80560104072801d030e005403e810f067a1bbc44a847b098a066415f805302960124005802880a700ac00a801d030e01f4656404d9d6a1e62020c02b002a01f4087833d04761ae42588041024e0134807818708f2141c0a58053058e4a9a026c0ad1089010602a801500fa00ac087833d026e061c019838309ee105c08580d71ce2013426686f100822d5c7b087cf0f564a82020c04100cd015600a807d0056043c19e8137030e00cc41e883f0b3a1f6c5ab9077175e014633980db0b32052a015c07d031e0cf4066807d01c602a40a38bd8803f138c27280e6802b145c04380e5003a061c1ad8015003e05740a5830b1719007e00a8517010e039400e818706b60b0403b40158a2e021c072801d030e005418588a2802b145c04380e5003a061c1ad80fb0296145c04380e5003a061c1ad8017003e06ac0d682d30056069c005c00b002900ae00b8070803f005c0a58517010e039400e818706b6023c00f80550a2e021c072801d030e0d6c00b808f00a200aa043c0b126d101f603e814501fa031c11d80fb193901f600880e5019a048c06380cd0152038c20f823b08ea2f8c3cc8f47025d01e63e8804c80bb00cc02e818680ef05740a5406181aa02dc0594015802a018203ac0a901c601ec0a3804723c62f5a000c001010d01ce0398086809b0134043406f8c4a476a035c6250cf10196312844c808f1894023405f8c4a470a00ec01d010d01560e1808680a703cc0434051886e021a024c1e9010d01060698086807f1894932403b8c4a48fa01bc625247100d63129220806318941e840238c4a291a00fc4cb010d00562d08086801716ac04340078062008c01c80770a22026c04a80990112007c01b803b059e02ac003803f020e1bac01a875901ea0582003c019007201dc28880950132022405480e3009204640038573039e045433486b10d5a) (ReplayFast.packedGroup 2 0x638003000202ac00c8025001a061c2828033030a001437d80ff019e004c07282c7028e379a001c00101560064012800d030e141400580330022042405c802f01ca175419b85fd058e00747ce8f6e8003009400681870a0a12fc02e82cf02ba000400b80030bd2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28563 : (runProg 6 (evenMask 217) (s28563,get4 s28563 0) p28563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h23 h27 h38 h64 h72 h76 h78 h79 h84 h87 h93 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28563 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1142,Z5858,Z1142,Z1142⟩,⟨Z2026,Z7191,Z2026,Z2026⟩,⟨(R u23 Z2796 23),Z7776,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4231 u15 15) u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1324,Z6456,Z1324,Z1324⟩,⟨(R u43 Z2213 43),(R Z7327 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2962⟩,⟨⟨(R u76 Z596 76),(R Z5100 u78 78),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u93 Z1516 93),(R Z6885 u16 16),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2339 45),Z7444,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u84 Z1022 84),(R (R Z5281 u15 15) u79 79),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1731,Z7001,Z1731,Z1731⟩,⟨(R u113 Z2604 113),Z7639,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3496⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨(R u23 Z1160 23),Z6070,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2054,(R (R Z7237 u64 64) u128 128),Z2054,Z2054⟩,⟨(R Z2838 u87 87),(R (R Z7817 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R (R Z4249 u15 15) u79 79),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1348,Z6592,Z1348,Z1348⟩,⟨(R u107 Z2239 107),(R Z7347 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2988⟩,⟨⟨(R u76 Z617 76),(R Z5163 u78 78),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u93 Z1546 93),(R Z6919 u16 16),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7487 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u84 Z1038 84),(R (R Z5304 u15 15) u79 79),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u107 Z1827 107),Z7032,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2659,(R (R Z7672 u64 64) u128 128),Z2659,Z2659⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u8 Z1215 8),Z6140,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2081,(R (R Z7277 u64 64) u128 128),Z2081,Z2081⟩,⟨(R Z2864 u64 64),(R (R Z7850 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u8 Z372 8),Z4569,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u27 Z1414 27),Z6713,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u107 Z2276 107),(R Z7374 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R Z697 u16 16),(R Z5189 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u93 Z1602 93),Z6940,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2512 113),Z7567,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3262 u128 128)⟩,⟨⟨Z1103,Z5612,Z1103,Z1103⟩,⟨Z1879,Z7115,Z1879,Z1879⟩,⟨(R u49 Z2694 49),Z7695,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4180 u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1308,Z6314,Z1308,Z1308⟩,⟨Z2176,(R Z7305 u16 16),Z2176,Z2176⟩,(R Z2891 u128 128)⟩,⟨⟨Z477,(R (R (R Z5058 u15 15) u78 78) u79 79),Z477,Z477⟩,⟨(R u93 Z1495 93),(R Z6771 u16 16),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),Z7414,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u84 Z922 84),(R (R Z5241 u15 15) u79 79),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1657,Z6974,Z1657,Z1657⟩,⟨(R u49 Z2531 49),(R (R Z7611 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3399⟩,⟨⟨Z1126,Z5776,Z1126,Z1126⟩,⟨(R u38 Z1955 38),Z7159,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨Z2756,Z7737,Z2756,Z2756⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1146,Z5956,Z1146,Z1146⟩,⟨Z2038,Z7198,Z2038,Z2038⟩,⟨Z2808,(R (R Z7786 u64 64) u128 128),Z2808,Z2808⟩⟩,⟨⟨(R u38 (R u8 Z262 8) 38),(R (R Z4237 u15 15) u79 79),(R u38 (R u8 Z262 8) 38),(R u38 (R u8 Z262 8) 38)⟩,⟨Z1335,Z6484,Z1335,Z1335⟩,⟨(R u43 Z2225 43),(R Z7332 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2971⟩,⟨⟨(R u76 Z604 76),(R Z5124 u78 78),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1531,Z6895,Z1531,Z1531⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z7452 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3176⟩,⟨⟨(R u84 Z1026 84),(R (R Z5292 u15 15) u79 79),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1771,Z7007,Z1771,Z1771⟩,⟨(R u113 Z2614 113),Z7647,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1165 23),Z6080,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u8 Z2059 8),Z7244,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2843,(R (R Z7831 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z4364,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1354,(R (R Z6600 u64 64) u128 128),Z1354,Z1354⟩,⟨(R u43 Z2244 43),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2992⟩,⟨⟨(R (R Z639 u15 15) u29 29),(R Z5177 u78 78),(R (R Z639 u15 15) u29 29),(R (R Z639 u15 15) u29 29)⟩,⟨(R u93 Z1552 93),(R Z6923 u16 16),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R Z2484 u128 128),Z7517,(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z1067 u29 29),(R (R Z5308 u15 15) u79 79),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1837,Z7051,Z1837,Z1837⟩,⟨(R u84 Z2664 84),(R (R Z7677 u64 64) u128 128),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4124 u15 15) u78 78) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1238 84),Z6218,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R Z2097 u72 72) u102 102),(R (R Z7291 u64 64) u128 128),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,Z2869⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4576,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u84 Z1450 84),Z6725,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2300 45),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3047 u91 91)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5212 u15 15) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1627,Z6954,Z1627,Z1627⟩,⟨(R u113 Z2516 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3324⟩,⟨⟨Z1107,Z5635,Z1107,Z1107⟩,⟨Z1886,Z7135,Z1886,Z1886⟩,⟨(R u113 Z2714 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3707⟩⟩,⟨⟨⟨Z194,(R (R Z4195 u15 15) u79 79),Z194,Z194⟩,⟨Z1312,Z6340,Z1312,Z1312⟩,⟨Z2195,(R Z7309 u16 16),Z2195,Z2195⟩,(R u113 Z2921 113)⟩,⟨⟨(R u76 Z489 76),(R (R (R Z5066 u15 15) u78 78) u79 79),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1499 93),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2327 109),Z7423,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3103 u128 128)⟩,⟨⟨Z934,(R (R Z5245 u15 15) u79 79),Z934,Z934⟩,⟨Z1665,Z6980,Z1665,Z1665⟩,⟨(R u113 Z2551 113),Z7619,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3447⟩,⟨⟨Z1130,Z5782,Z1130,Z1130⟩,⟨(R u38 Z1964 38),(R (R Z7172 u64 64) u128 128),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨Z2771,Z7749,Z2771,Z2771⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1151 23),Z6020,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2046,Z7215,Z2046,Z2046⟩,⟨Z2819,(R (R Z7793 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z4241 u15 15) u79 79),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1339,Z6518,Z1339,Z1339⟩,⟨(R u107 Z2229 107),(R Z7336 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2978⟩,⟨⟨(R u76 Z608 76),(R Z5150 u78 78),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1535,Z6906,Z1535,Z1535⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7460 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u84 Z1030 84),(R (R Z5296 u15 15) u79 79),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1779 u102 102),(R (R Z7015 u64 64) u128 128),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2628,Z7652,Z2628,Z2628⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1173 23),(R (R Z6100 u64 64) u128 128),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u38 Z2063 38),Z7251,(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨Z2850,Z7837,Z2850,Z2850⟩⟩,⟨⟨(R u8 Z356 8),Z4452,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u27 Z1361 27),Z6638,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u43 Z2250 43),(R Z7357 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2996⟩,⟨⟨Z677,(R Z5181 u78 78),Z677,Z677⟩,⟨Z1560,(R Z6927 u16 16),Z1560,Z1560⟩,⟨(R u49 Z2492 49),(R (R Z7538 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1095,(R (R Z5312 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1858,(R Z7055 u16 16),Z1858,Z1858⟩,⟨(R u84 Z2670 84),Z7682,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4162 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z6240 u16 16),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z7295 u16 16),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,Z2876⟩,⟨⟨(R u65 Z434 65),Z4680,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1454 84),Z6739,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2311 45),(R Z7392 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5217 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1647 u64 64),Z6961,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2523 49),Z7592,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3337⟩,⟨⟨Z1111,Z5647,Z1111,Z1111⟩,⟨Z1890,Z7142,Z1890,Z1890⟩,⟨(R u113 Z2726 113),(R (R Z7722 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4203 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1316,Z6356,Z1316,Z1316⟩,⟨Z2200,(R Z7318 u16 16),Z2200,Z2200⟩,Z2942⟩,⟨⟨(R Z510 u78 78),(R (R (R Z5070 u15 15) u78 78) u79 79),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1504 93),(R (R Z6847 u64 64) u128 128),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 (R u38 Z2331 38) 45),Z7432,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u84 Z972 84),(R (R Z5271 u15 15) u79 79),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1674 u128 128),Z6988,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2555 113),Z7625,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3455⟩,⟨⟨Z1134,Z5798,Z1134,Z1134⟩,⟨(R u38 Z1968 38),(R Z7176 u16 16),(R u38 Z1968 38),(R u38 Z1968 38)⟩,⟨(R Z2781 u102 102),(R (R Z7758 u64 64) u128 128),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1155 23),Z6046,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u38 Z2050 38),Z7228,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2834,(R (R Z7802 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R Z4245 u15 15) u79 79),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1343,Z6546,Z1343,Z1343⟩,⟨(R u107 Z2235 107),(R Z7340 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2984⟩,⟨⟨(R u76 Z613 76),(R Z5154 u78 78),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1539,Z6915,Z1539,Z1539⟩,⟨(R Z2456 u64 64),(R (R Z7478 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3201⟩,⟨⟨(R u84 Z1034 84),(R (R Z5300 u15 15) u79 79),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u43 Z1789 43),Z7022,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2651 u20 20),(R (R Z7659 u64 64) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1205 23),Z6120,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u8 Z2067 8),Z7261,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2859,Z7843,Z2859,Z2859⟩⟩,⟨⟨(R u8 Z363 8),Z4464,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u27 Z1382 27),Z6680,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7366 u16 16),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z693 u16 16),(R Z5185 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u27 (R u23 Z1577 23) 27),Z6934,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u113 Z2507 113),Z7559,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3255⟩,⟨⟨Z1099,Z5500,Z1099,Z1099⟩,⟨Z1870,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1870,Z1870⟩,⟨(R u84 Z2674 84),(R (R Z7687 u64 64) u128 128),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3672⟩⟩,⟨⟨⟨Z139,(R Z4170 u78 78),Z139,Z139⟩,⟨(R u93 Z1287 93),(R Z6280 u16 16),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7299 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2887 u128 128)⟩,⟨⟨Z455,Z4712,Z455,Z455⟩,⟨(R u76 Z1458 76),(R Z6765 u16 16),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2315 109),(R (R Z7410 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3080⟩,⟨⟨(R Z906 u20 20),(R (R Z5221 u15 15) u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z6970 u64 64) u128 128),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),Z7600,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3359⟩,⟨⟨Z1115,Z5757,Z1115,Z1115⟩,⟨(R u109 Z1931 109),(R (R Z7151 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u38 Z2748 38),(R (R Z7729 u64 64) u128 128),(R u38 Z2748 38),(R u38 Z2748 38)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4220 u15 15) u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1320,Z6420,Z1320,Z1320⟩,⟨Z2204,(R Z7322 u16 16),Z2204,Z2204⟩,Z2953⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5096 u78 78),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u93 Z1510 93),Z6870,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2335 45),Z7438,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u84 Z1018 84),(R (R Z5275 u15 15) u79 79),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6996,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z7631 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3489⟩,⟨⟨Z1138,Z5844,Z1138,Z1138⟩,⟨Z2018,(R Z7186 u16 16),Z2018,Z2018⟩,⟨(R Z2785 u102 102),(R (R Z7765 u64 64) u128 128),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1143,Z5863,Z1143,Z1143⟩,⟨Z2028,Z7192,Z2028,Z2028⟩,⟨(R u23 Z2797 23),Z7778,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z244,(R (R Z4232 u15 15) u79 79),Z244,Z244⟩,⟨Z1325,Z6458,Z1325,Z1325⟩,⟨(R u43 Z2214 43),(R Z7328 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2964⟩,⟨⟨(R u76 Z597 76),(R Z5101 u78 78),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u93 Z1517 93),Z6889,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2356 109),Z7447,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u84 Z1023 84),(R (R Z5282 u15 15) u79 79),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u38 Z1742 38),Z7002,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2605 113),Z7641,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z1161 23),Z6072,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u8 Z2056 8),Z7238,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2839 u87 87),Z7819,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (R Z4250 u15 15) u79 79),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1350,(R (R Z6597 u64 64) u128 128),Z1350,Z1350⟩,⟨(R u107 Z2240 107),(R Z7348 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2989⟩,⟨⟨Z618,(R Z5164 u78 78),Z618,Z618⟩,⟨(R u93 Z1547 93),(R Z6920 u16 16),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨Z2476,(R (R Z7488 u64 64) u128 128),Z2476,Z2476⟩,(R Z3207 u128 128)⟩,⟨⟨(R u84 Z1039 84),(R (R Z5305 u15 15) u79 79),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u107 Z1828 107),(R (R Z7033 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u84 Z2661 84),Z7673,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3619⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,⟨Z1216,Z6160,Z1216,Z1216⟩,⟨Z2083,(R (R Z7282 u64 64) u128 128),Z2083,Z2083⟩,⟨(R Z2865 u64 64),(R (R Z7851 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4570,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u27 Z1417 27),(R Z6715 u16 16),(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u76 Z822 76),(R Z5190 u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u91 91),Z6942,(R (R (R Z1623 u79 79) u87 87) u91 91),(R (R (R Z1623 u79 79) u87 87) u91 91)⟩,⟨(R u113 Z2513 113),Z7568,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3263⟩,⟨⟨Z1104,Z5615,Z1104,Z1104⟩,⟨Z1882,(R (R Z7117 u64 64) u128 128),Z1882,Z1882⟩,⟨(R u113 Z2708 113),(R (R Z7696 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4184 u78 78),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1309,Z6320,Z1309,Z1309⟩,⟨Z2177,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2177,Z2177⟩,(R Z2892 u128 128)⟩,⟨⟨Z478,(R (R (R Z5060 u15 15) u78 78) u79 79),Z478,Z478⟩,⟨(R u93 Z1496 93),(R Z6774 u16 16),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),Z7417,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u84 Z923 84),(R (R Z5242 u15 15) u79 79),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1659,Z6975,Z1659,Z1659⟩,⟨(R u49 Z2532 49),Z7613,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3412⟩,⟨⟨Z1127,Z5779,Z1127,Z1127⟩,⟨(R u38 Z1956 38),(R (R Z7162 u64 64) u128 128),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨Z2762,Z7739,Z2762,Z2762⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1147,Z5960,Z1147,Z1147⟩,⟨Z2041,Z7200,Z2041,Z2041⟩,⟨Z2815,Z7788,Z2815,Z2815⟩⟩,⟨⟨(R u38 (R u8 Z263 8) 38),(R (R Z4238 u15 15) u79 79),(R u38 (R u8 Z263 8) 38),(R u38 (R u8 Z263 8) 38)⟩,⟨Z1336,(R (R Z6490 u64 64) u128 128),Z1336,Z1336⟩,⟨(R u107 Z2226 107),(R Z7333 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2973⟩,⟨⟨(R u76 Z605 76),(R Z5125 u78 78),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1532,(R (R Z6900 u64 64) u128 128),Z1532,Z1532⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7455,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u84 Z1027 84),(R (R Z5293 u15 15) u79 79),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1772,(R (R Z7008 u64 64) u128 128),Z1772,Z1772⟩,⟨(R u113 Z2616 113),Z7648,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1166 23),Z6086,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u38 Z2060 38),Z7246,(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨Z2844,(R (R Z7832 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z4432,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1355,Z6620,Z1355,Z1355⟩,⟨(R u43 Z2245 43),(R Z7353 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2993⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5178 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1554 93),(R Z6924 u16 16),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R Z2485 u128 128),(R (R Z7521 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3211⟩,⟨⟨(R u93 Z1076 93),(R (R Z5309 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,(R (R Z7052 u64 64) u128 128),Z1847,Z1847⟩,⟨Z2665,Z7678,Z2665,Z2665⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4140 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1240 84),Z6220,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R (R Z2098 u72 72) u102 102),(R (R Z7292 u64 64) u128 128),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,Z2870⟩,⟨⟨(R u1 Z414 1),Z4580,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1451 76),(R (R Z6730 u64 64) u128 128),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2301 45),(R Z7388 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3052⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5213 u15 15) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1630,(R (R Z6958 u64 64) u128 128),Z1630,Z1630⟩,⟨(R u113 Z2517 113),Z7583,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3325⟩,⟨⟨Z1108,Z5638,Z1108,Z1108⟩,⟨Z1887,(R (R Z7136 u64 64) u128 128),Z1887,Z1887⟩,⟨(R u113 Z2718 113),Z7713,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4196 u15 15) u79 79),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1313,(R (R Z6346 u64 64) u128 128),Z1313,Z1313⟩,⟨Z2197,(R Z7310 u16 16),Z2197,Z2197⟩,(R u113 Z2924 113)⟩,⟨⟨(R u76 Z499 76),(R (R (R Z5067 u15 15) u78 78) u79 79),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1500 93),(R (R Z6817 u64 64) u128 128),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2328 109),Z7424,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3104 u128 128)⟩,⟨⟨Z936,(R (R Z5246 u15 15) u79 79),Z936,Z936⟩,⟨Z1668,(R (R Z6981 u64 64) u128 128),Z1668,Z1668⟩,⟨(R u113 Z2552 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3451⟩,⟨⟨Z1131,Z5786,Z1131,Z1131⟩,⟨(R u38 Z1965 38),(R Z7173 u16 16),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨Z2773,(R (R Z7753 u64 64) u128 128),Z2773,Z2773⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3842,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1152 23),Z6032,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2047,Z7223,Z2047,Z2047⟩,⟨Z2821,(R (R Z7795 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4242 u15 15) u79 79),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1340,Z6520,Z1340,Z1340⟩,⟨(R u107 Z2230 107),(R Z7337 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2979⟩,⟨⟨(R u76 Z609 76),(R Z5151 u78 78),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1536,Z6907,Z1536,Z1536⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7467 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u84 Z1031 84),(R (R Z5297 u15 15) u79 79),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1780 u102 102),Z7016,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2633,Z7653,Z2633,Z2633⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1201,(R Z6108 u16 16),Z1201,Z1201⟩,⟨(R u38 (R u8 Z2064 8) 38),Z7253,(R u38 (R u8 Z2064 8) 38),(R u38 (R u8 Z2064 8) 38)⟩,⟨Z2852,(R (R Z7839 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u8 Z357 8),Z4457,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u27 Z1362 27),(R (R Z6652 u64 64) u128 128),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2269 107),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2997⟩,⟨⟨Z679,(R Z5182 u78 78),Z679,Z679⟩,⟨Z1563,(R Z6928 u16 16),Z1563,Z1563⟩,⟨(R u49 Z2496 49),(R (R Z7545 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3236 u64 64)⟩,⟨⟨Z1096,Z5438,Z1096,Z1096⟩,⟨Z1859,(R Z7056 u16 16),Z1859,Z1859⟩,⟨Z2671,Z7683,Z2671,Z2671⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4166 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,(R Z6244 u16 16),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7296 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2878⟩,⟨⟨(R u65 Z437 65),Z4684,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u76 Z1455 76),Z6742,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2312 45),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5218 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6962,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),Z7593,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3351⟩,⟨⟨Z1112,Z5649,Z1112,Z1112⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (R Z7144 u64 64) u128 128),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z2731,Z7724,Z2731,Z2731⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4204 u15 15) u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1317,Z6372,Z1317,Z1317⟩,⟨Z2201,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2201,Z2201⟩,Z2946⟩,⟨⟨Z512,(R (R (R Z5071 u15 15) u78 78) u79 79),Z512,Z512⟩,⟨(R u93 Z1506 93),Z6850,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2332 45),(R (R Z7433 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u45 Z3119 45)⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R Z5272 u15 15) u79 79),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R Z1676 u128 128),Z6990,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2556 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3456⟩,⟨⟨Z1135,Z5807,Z1135,Z1135⟩,⟨(R u38 Z1969 38),(R Z7177 u16 16),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨Z2782,Z7760,Z2782,Z2782⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1156 23),Z6048,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u38 Z2051 38),Z7229,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨(R Z2835 u87 87),(R (R Z7811 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z300,(R (R Z4246 u15 15) u79 79),Z300,Z300⟩,⟨Z1344,(R (R Z6568 u64 64) u128 128),Z1344,Z1344⟩,⟨(R u107 Z2236 107),(R Z7341 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2985⟩,⟨⟨(R u76 Z614 76),(R Z5155 u78 78),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R Z1540 u29 29),(R (R Z6916 u64 64) u128 128),(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R Z2457 u16 16),(R (R Z7482 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3202⟩,⟨⟨(R u84 Z1035 84),(R (R Z5301 u15 15) u79 79),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u107 Z1815 107),Z7023,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2652 u20 20),Z7661,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 (R u8 Z1209 8) 23),Z6124,(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨(R u8 Z2068 8),Z7263,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2861 u64 64),(R (R Z7845 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u8 Z365 8),Z4556,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u27 Z1383 27),Z6692,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u107 Z2273 107),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨(R Z694 u16 16),(R Z5186 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u27 Z1579 27),Z6935,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2508 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3258 u128 128)⟩,⟨⟨Z1100,Z5505,Z1100,Z1100⟩,⟨Z1874,(R (R Z7081 u64 64) u128 128),Z1874,Z1874⟩,⟨Z2675,Z7688,Z2675,Z2675⟩,Z3674⟩⟩,⟨⟨⟨Z141,(R Z4171 u78 78),Z141,Z141⟩,⟨(R u93 Z1299 93),(R Z6284 u16 16),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7300 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2888 u128 128)⟩,⟨⟨Z459,Z4716,Z459,Z459⟩,⟨(R u84 (R u76 Z1459 76) 84),(R Z6766 u16 16),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u109 Z2316 109),Z7411,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3092⟩,⟨⟨(R Z907 u20 20),(R (R Z5237 u15 15) u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1652,Z6971,Z1652,Z1652⟩,⟨(R u49 Z2528 49),Z7601,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3392⟩,⟨⟨Z1123,Z5769,Z1123,Z1123⟩,⟨(R u109 Z1936 109),Z7152,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2749,(R (R Z7731 u64 64) u128 128),Z2749,Z2749⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4228 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1321,Z6440,Z1321,Z1321⟩,⟨Z2205,(R Z7323 u16 16),Z2205,Z2205⟩,Z2958⟩,⟨⟨(R u76 Z592 76),(R Z5097 u78 78),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u93 Z1513 93),(R (R Z6873 u64 64) u128 128),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2336 45),Z7440,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u84 Z1019 84),(R (R Z5276 u15 15) u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6997,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z7632 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3491⟩,⟨⟨Z1139,Z5853,Z1139,Z1139⟩,⟨Z2020,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2020,Z2020⟩,⟨(R Z2786 u102 102),(R (R Z7767 u64 64) u128 128),(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1144,Z5865,Z1144,Z1144⟩,⟨Z2029,Z7193,Z2029,Z2029⟩,⟨(R u23 Z2805 23),(R (R Z7781 u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z247,(R (R Z4234 u15 15) u79 79),Z247,Z247⟩,⟨Z1326,Z6460,Z1326,Z1326⟩,⟨(R u43 Z2222 43),(R Z7330 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2965⟩,⟨⟨(R u76 Z602 76),(R Z5117 u78 78),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u93 Z1518 93),Z6891,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2358 109),Z7449,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u84 Z1024 84),(R (R Z5283 u15 15) u79 79),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u38 Z1748 38),Z7003,(R u38 Z1748 38),(R u38 Z1748 38)⟩,⟨(R u113 Z2612 113),(R (R Z7642 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1163 23),Z6074,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2057,Z7239,Z2057,Z2057⟩,⟨Z2840,(R (R Z7822 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R Z4252 u15 15) u79 79),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1351,(R (R Z6598 u64 64) u128 128),Z1351,Z1351⟩,⟨(R u107 Z2241 107),(R Z7349 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2990⟩,⟨⟨(R u45 Z625 45),(R Z5173 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u93 Z1549 93),(R Z6921 u16 16),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨Z2479,(R (R Z7500 u64 64) u128 128),Z2479,Z2479⟩,(R Z3208 u128 128)⟩,⟨⟨(R u84 Z1040 84),(R (R Z5306 u15 15) u79 79),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u107 Z1830 107),(R (R Z7035 u64 64) u128 128),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2662,Z7674,Z2662,Z2662⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u8 Z1217 8),(R (R Z6168 u64 64) u128 128),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2092,Z7288,Z2092,Z2092⟩,⟨(R Z2866 u64 64),(R (R Z7852 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4571,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u27 Z1420 27),Z6719,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z7379 u16 16),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u79 79),(R Z5192 u78 78),(R (R (R Z827 u72 72) u78 78) u79 79),(R (R (R Z827 u72 72) u78 78) u79 79)⟩,⟨Z1625,Z6944,Z1625,Z1625⟩,⟨(R u113 Z2514 113),Z7569,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3317⟩,⟨⟨Z1105,Z5621,Z1105,Z1105⟩,⟨Z1884,(R (R Z7127 u64 64) u128 128),Z1884,Z1884⟩,⟨(R u113 Z2712 113),Z7703,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4188 u78 78),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1310,Z6326,Z1310,Z1310⟩,⟨Z2178,(R Z7307 u16 16),Z2178,Z2178⟩,Z2893⟩,⟨⟨(R Z483 u12 12),(R (R (R Z5063 u15 15) u78 78) u79 79),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1497 93),(R Z6775 u16 16),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),Z7419,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u84 Z924 84),(R (R Z5243 u15 15) u79 79),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1662,Z6976,Z1662,Z1662⟩,⟨(R u113 Z2549 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3417⟩,⟨⟨Z1128,Z5780,Z1128,Z1128⟩,⟨(R u38 Z1959 38),(R (R Z7169 u64 64) u128 128),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨Z2764,(R (R Z7740 u64 64) u128 128),Z2764,Z2764⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1149 23),Z5976,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2043,(R (R Z7201 u64 64) u128 128),Z2043,Z2043⟩,⟨Z2816,(R (R Z7790 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4239 u15 15) u79 79),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1337,(R (R Z6492 u64 64) u128 128),Z1337,Z1337⟩,⟨(R u107 Z2227 107),(R Z7334 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2975⟩,⟨⟨(R u76 Z606 76),(R Z5126 u78 78),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1533,Z6904,Z1533,Z1533⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7457,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u84 Z1028 84),(R (R Z5294 u15 15) u79 79),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1777,Z7009,Z1777,Z1777⟩,⟨(R u113 Z2617 113),Z7650,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1167 23),Z6092,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u38 Z2061 38),(R (R Z7247 u64 64) u128 128),(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨Z2846,Z7833,Z2846,Z2846⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4448,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1356,(R (R Z6628 u64 64) u128 128),Z1356,Z1356⟩,⟨(R u43 Z2247 43),(R Z7354 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2994⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5179 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1556,(R Z6925 u16 16),Z1556,Z1556⟩,⟨(R Z2486 u128 128),(R (R Z7530 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u93 Z1077 93),(R (R Z5310 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1849,(R Z7053 u16 16),Z1849,Z1849⟩,⟨(R u84 Z2667 84),Z7679,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4152 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1242,(R (R Z6230 u64 64) u128 128),Z1242,Z1242⟩,⟨(R (R Z2099 u72 72) u102 102),(R Z7293 u16 16),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,Z2872⟩,⟨⟨(R u1 Z417 1),Z4584,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1452,(R Z6732 u16 16),Z1452,Z1452⟩,⟨(R u45 Z2309 45),(R Z7389 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3067⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5215 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1636,Z6959,Z1636,Z1636⟩,⟨(R u113 Z2518 113),Z7584,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3326⟩,⟨⟨Z1109,Z5644,Z1109,Z1109⟩,⟨Z1888,Z7139,Z1888,Z1888⟩,⟨(R u113 Z2719 113),(R (R Z7717 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4201 u15 15) u79 79),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1314,(R (R Z6348 u64 64) u128 128),Z1314,Z1314⟩,⟨Z2198,(R Z7315 u16 16),Z2198,Z2198⟩,(R u113 Z2928 113)⟩,⟨⟨(R u76 Z500 76),(R (R (R Z5068 u15 15) u78 78) u79 79),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1501 93),Z6821,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨Z2329,Z7425,Z2329,Z2329⟩,Z3105⟩,⟨⟨(R u27 (R u23 Z953 23) 27),(R (R Z5268 u15 15) u79 79),(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨Z1672,Z6982,Z1672,Z1672⟩,⟨(R u113 Z2553 113),Z7623,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3452⟩,⟨⟨Z1132,Z5788,Z1132,Z1132⟩,⟨(R u38 Z1966 38),(R Z7174 u16 16),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨Z2775,Z7754,Z2775,Z2775⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3843,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1153 23),(R Z6040 u16 16),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2048,(R (R Z7226 u64 64) u128 128),Z2048,Z2048⟩,⟨Z2827,(R (R Z7796 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (R Z4243 u15 15) u79 79),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1341,(R (R Z6530 u64 64) u128 128),Z1341,Z1341⟩,⟨(R u107 Z2233 107),(R Z7338 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2982⟩,⟨⟨(R u76 Z610 76),(R Z5152 u78 78),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1537,Z6908,Z1537,Z1537⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7473 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3189⟩,⟨⟨(R u84 Z1032 84),(R (R Z5298 u15 15) u79 79),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1781,Z7018,Z1781,Z1781⟩,⟨Z2645,Z7656,Z2645,Z2645⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1203 23),Z6112,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u38 (R u8 Z2065 8) 38),Z7255,(R u38 (R u8 Z2065 8) 38),(R u38 (R u8 Z2065 8) 38)⟩,⟨Z2853,(R (R Z7841 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u8 Z359 8),Z4459,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u27 Z1365 27),Z6658,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2270 107),(R Z7362 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2998⟩,⟨⟨Z688,(R Z5183 u78 78),Z688,Z688⟩,⟨(R Z1571 u78 78),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2505 49),Z7547,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3237⟩,⟨⟨Z1097,Z5441,Z1097,Z1097⟩,⟨Z1863,(R Z7059 u16 16),Z1863,Z1863⟩,⟨(R u84 Z2672 84),(R (R Z7684 u64 64) u128 128),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4168 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1279 u29 29),(R Z6248 u16 16),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7297 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2882⟩,⟨⟨(R u65 Z440 65),Z4688,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 (R u76 Z1456 76) 84),(R (R Z6747 u64 64) u128 128),(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u109 Z2313 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3077 u64 64)⟩,⟨⟨Z883,(R (R Z5219 u15 15) u79 79),Z883,Z883⟩,⟨(R (R Z1649 u16 16) u64 64),Z6965,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z7596 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3352⟩,⟨⟨Z1113,Z5650,Z1113,Z1113⟩,⟨(R u45 (R u38 Z1898 38) 45),Z7146,(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,⟨Z2734,(R (R Z7726 u64 64) u128 128),Z2734,Z2734⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4214 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1318,Z6392,Z1318,Z1318⟩,⟨Z2202,(R Z7320 u16 16),Z2202,Z2202⟩,Z2947⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R (R Z5072 u15 15) u78 78) u79 79),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u93 Z1507 93),(R (R Z6855 u64 64) u128 128),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2333 45),Z7434,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u84 Z1016 84),(R (R Z5273 u15 15) u79 79),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1677 u128 128),(R (R Z6991 u64 64) u128 128),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2557 113),Z7628,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3458⟩,⟨⟨Z1136,Z5813,Z1136,Z1136⟩,⟨Z1996,(R Z7178 u16 16),Z1996,Z1996⟩,⟨(R Z2783 u102 102),(R (R Z7762 u64 64) u128 128),(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1158 23),Z6054,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u38 Z2052 38),Z7234,(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨(R Z2836 u87 87),(R (R Z7814 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u23 (R u8 Z303 8) 23),(R (R Z4247 u15 15) u79 79),(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨Z1345,Z6572,Z1345,Z1345⟩,⟨(R u107 Z2237 107),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2986⟩,⟨⟨(R u76 Z615 76),(R Z5156 u78 78),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R Z1541 u29 29),(R Z6917 u16 16),(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7484,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3203⟩,⟨⟨(R u84 Z1036 84),(R (R Z5302 u15 15) u79 79),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u107 Z1818 107),(R (R Z7026 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2653 u20 20),(R (R Z7666 u64 64) u128 128),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1210 23),Z6128,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u8 Z2069 8),(R (R Z7264 u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2862 u64 64),(R (R Z7847 u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u8 Z366 8),Z4562,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u27 Z1385 27),(R (R Z6700 u64 64) u128 128),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u107 Z2274 107),(R Z7370 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R Z695 u16 16),(R Z5187 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u23 Z1581 23),Z6936,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2509 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1101,Z5608,Z1101,Z1101⟩,⟨Z1875,Z7109,Z1875,Z1875⟩,⟨(R u49 Z2682 49),Z7691,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3675⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4172 u78 78),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1304 u91 91),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2155,(R Z7301 u16 16),Z2155,Z2155⟩,Z2889⟩,⟨⟨Z466,Z4724,Z466,Z466⟩,⟨(R u93 Z1493 93),(R Z6767 u16 16),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z7412,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3093⟩,⟨⟨(R u84 Z920 84),(R (R Z5238 u15 15) u79 79),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1654,Z6972,Z1654,Z1654⟩,⟨(R u49 Z2529 49),Z7603,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3395⟩,⟨⟨Z1124,Z5770,Z1124,Z1124⟩,⟨(R Z1939 u102 102),Z7156,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u38 Z2750 38),(R (R Z7732 u64 64) u128 128),(R u38 Z2750 38),(R u38 Z2750 38)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4229 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1322,(R (R Z6446 u64 64) u128 128),Z1322,Z1322⟩,⟨Z2206,(R Z7325 u16 16),Z2206,Z2206⟩,Z2959⟩,⟨⟨(R u76 Z593 76),(R Z5098 u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1514 93),(R (R Z6880 u64 64) u128 128),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 (R u38 Z2337 38) 45),Z7442,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u84 Z1020 84),(R (R Z5279 u15 15) u79 79),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6999,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2602 113),Z7633,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3493⟩,⟨⟨Z1140,Z5854,Z1140,Z1140⟩,⟨Z2021,Z7189,Z2021,Z2021⟩,⟨Z2787,(R (R Z7768 u64 64) u128 128),Z2787,Z2787⟩,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1145,Z5866,Z1145,Z1145⟩,⟨Z2032,Z7196,Z2032,Z2032⟩,⟨(R u23 Z2807 23),Z7782,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z4236 u15 15) u79 79),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1327,Z6478,Z1327,Z1327⟩,⟨(R u43 Z2224 43),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2968⟩,⟨⟨(R u76 Z603 76),(R Z5118 u78 78),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1519,Z6892,Z1519,Z1519⟩,⟨(R u109 Z2361 109),Z7451,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3158⟩,⟨⟨(R u84 Z1025 84),(R (R Z5284 u15 15) u79 79),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1755,Z7005,Z1755,Z1755⟩,⟨(R u113 Z2613 113),Z7643,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1164 23),Z6078,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u8 Z2058 8),Z7242,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2841,(R (R Z7829 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4356,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1353,(R (R Z6599 u64 64) u128 128),Z1353,Z1353⟩,⟨(R u43 Z2243 43),(R Z7351 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2991⟩,⟨⟨(R u45 Z627 45),(R Z5175 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u93 Z1550 93),(R Z6922 u16 16),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R Z2482 u128 128),(R (R Z7511 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3209⟩,⟨⟨(R u84 Z1041 84),(R (R Z5307 u15 15) u79 79),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1833,(R (R Z7036 u64 64) u128 128),Z1833,Z1833⟩,⟨(R u84 Z2663 84),Z7675,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4122 u15 15) u78 78) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1221 8),Z6188,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2096 u102 102),(R (R Z7289 u64 64) u128 128),(R Z2096 u102 102),(R Z2096 u102 102)⟩,Z2867⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4572,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1426,Z6722,Z1426,Z1426⟩,⟨(R u45 Z2299 45),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5209 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1626,(R (R Z6945 u64 64) u128 128),Z1626,Z1626⟩,⟨(R u113 Z2515 113),Z7574,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3319⟩,⟨⟨Z1106,Z5622,Z1106,Z1106⟩,⟨Z1885,Z7129,Z1885,Z1885⟩,⟨(R u113 Z2713 113),(R (R Z7704 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z4193 u15 15) u79 79),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1311,Z6328,Z1311,Z1311⟩,⟨Z2180,(R Z7308 u16 16),Z2180,Z2180⟩,(R u49 Z2902 49)⟩,⟨⟨(R u76 Z488 76),(R (R (R Z5064 u15 15) u78 78) u79 79),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1498 93),(R Z6777 u16 16),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),(R (R Z7422 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3102⟩,⟨⟨Z926,(R (R Z5244 u15 15) u79 79),Z926,Z926⟩,⟨Z1663,Z6978,Z1663,Z1663⟩,⟨(R u113 Z2550 113),Z7618,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3418⟩,⟨⟨Z1129,Z5781,Z1129,Z1129⟩,⟨(R u38 Z1962 38),(R (R Z7171 u64 64) u128 128),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨Z2769,(R (R Z7747 u64 64) u128 128),Z2769,Z2769⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1150 23),Z5984,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2044,(R (R Z7214 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2818,Z7792,Z2818,Z2818⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4240 u15 15) u79 79),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1338,Z6510,Z1338,Z1338⟩,⟨(R u107 Z2228 107),(R Z7335 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2976⟩,⟨⟨(R u76 Z607 76),(R Z5148 u78 78),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1534,Z6905,Z1534,Z1534⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7459,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u84 Z1029 84),(R (R Z5295 u15 15) u79 79),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1778 u102 102),Z7010,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2626,(R (R Z7651 u64 64) u128 128),Z2626,Z2626⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1168 23),(R (R Z6098 u64 64) u128 128),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u38 (R u8 Z2062 8) 38),Z7248,(R u38 (R u8 Z2062 8) 38),(R u38 (R u8 Z2062 8) 38)⟩,⟨Z2847,Z7834,Z2847,Z2847⟩⟩,⟨⟨(R u8 Z354 8),Z4450,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1359,Z6630,Z1359,Z1359⟩,⟨(R u43 Z2248 43),(R Z7356 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2995⟩,⟨⟨Z676,(R Z5180 u78 78),Z676,Z676⟩,⟨Z1558,(R Z6926 u16 16),Z1558,Z1558⟩,⟨(R u49 Z2490 49),Z7537,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z1091 u87 87),(R (R Z5311 u15 15) u79 79),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1853,(R Z7054 u16 16),Z1853,Z1853⟩,⟨(R u84 Z2669 84),(R (R Z7681 u64 64) u128 128),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4156 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1245 84),(R (R Z6232 u64 64) u128 128),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z2100 u72 72),(R Z7294 u16 16),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2873⟩,⟨⟨(R u1 Z420 1),Z4612,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z6736,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u45 Z2310 45),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5216 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1646 u16 16),Z6960,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2521 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3328⟩,⟨⟨Z1110,Z5645,Z1110,Z1110⟩,⟨Z1889,Z7140,Z1889,Z1889⟩,⟨(R u113 Z2720 113),Z7718,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4202 u15 15) u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1315,Z6352,Z1315,Z1315⟩,⟨Z2199,(R Z7316 u16 16),Z2199,Z2199⟩,(R u113 Z2934 113)⟩,⟨⟨(R u76 Z501 76),(R (R (R Z5069 u15 15) u78 78) u79 79),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1503 93),(R (R Z6828 u64 64) u128 128),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2330 45),Z7430,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u27 (R u23 Z954 23) 27),(R (R Z5270 u15 15) u79 79),(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨(R Z1673 u128 128),Z6987,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2554 113),Z7624,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3454⟩,⟨⟨Z1133,Z5797,Z1133,Z1133⟩,⟨(R u38 Z1967 38),(R Z7175 u16 16),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨Z2778,Z7757,Z2778,Z2778⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3848,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1154 23),Z6042,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2049,Z7227,Z2049,Z2049⟩,⟨Z2830,Z7797,Z2830,Z2830⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4244 u15 15) u79 79),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1342,(R (R Z6532 u64 64) u128 128),Z1342,Z1342⟩,⟨(R u107 Z2234 107),(R Z7339 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2983⟩,⟨⟨(R u76 Z612 76),(R Z5153 u78 78),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1538,Z6913,Z1538,Z1538⟩,⟨Z2435,Z7475,Z2435,Z2435⟩,Z3191⟩,⟨⟨(R u84 Z1033 84),(R (R Z5299 u15 15) u79 79),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1782 u102 102),(R (R Z7021 u64 64) u128 128),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2650 u20 20),Z7658,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 (R u8 Z1204 8) 23),Z6116,(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨Z2066,(R (R Z7256 u64 64) u128 128),Z2066,Z2066⟩,⟨Z2856,(R (R Z7842 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u8 Z360 8),Z4460,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u27 Z1381 27),Z6664,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u107 Z2271 107),(R Z7365 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2999⟩,⟨⟨(R Z692 u16 16),(R Z5184 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1572,Z6933,Z1572,Z1572⟩,⟨(R u113 Z2506 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3250⟩,⟨⟨Z1098,Z5495,Z1098,Z1098⟩,⟨Z1864,(R Z7066 u16 16),Z1864,Z1864⟩,⟨(R u84 Z2673 84),(R (R Z7686 u64 64) u128 128),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4169 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),(R Z6260 u16 16),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7298 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2885⟩,⟨⟨(R u65 Z446 65),Z4704,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1457 84),(R Z6764 u16 16),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2314 109),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z904 u20 20),(R (R Z5220 u15 15) u79 79),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6967,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z7599,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3357⟩,⟨⟨Z1114,Z5651,Z1114,Z1114⟩,⟨(R u109 Z1930 109),Z7149,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u38 Z2742 38),Z7728,(R u38 Z2742 38),(R u38 Z2742 38)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4216 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1319,(R (R Z6400 u64 64) u128 128),Z1319,Z1319⟩,⟨Z2203,(R Z7321 u16 16),Z2203,Z2203⟩,Z2949⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z5093 u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u93 Z1509 93),(R (R Z6868 u64 64) u128 128),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 (R u38 Z2334 38) 45),Z7435,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u84 Z1017 84),(R (R Z5274 u15 15) u79 79),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6994,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2558 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3488⟩,⟨⟨Z1137,Z5843,Z1137,Z1137⟩,⟨Z2017,(R Z7184 u16 16),Z2017,Z2017⟩,⟨(R Z2784 u102 102),Z7764,(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1159 23),Z6066,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u38 (R u8 Z2053 8) 38),Z7236,(R u38 (R u8 Z2053 8) 38),(R u38 (R u8 Z2053 8) 38)⟩,⟨(R Z2837 u87 87),(R (R Z7816 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u23 (R u8 Z306 8) 23),(R (R Z4248 u15 15) u79 79),(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨Z1346,Z6586,Z1346,Z1346⟩,⟨(R u107 Z2238 107),(R Z7343 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2987⟩,⟨⟨(R u76 Z616 76),(R Z5161 u78 78),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R Z1544 u29 29),(R Z6918 u16 16),(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7485 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u84 Z1037 84),(R (R Z5303 u15 15) u79 79),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u107 Z1819 107),(R (R Z7030 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2654 u20 20),Z7669,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 (R u8 Z1211 8) 23),Z6132,(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨Z2080,(R (R Z7271 u64 64) u128 128),Z2080,Z2080⟩,⟨Z2863,(R (R Z7848 u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨(R u8 Z369 8),Z4568,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1413,(R (R Z6708 u64 64) u128 128),Z1413,Z1413⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z7371 u16 16),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z696,(R Z5188 u78 78),Z696,Z696⟩,⟨(R u27 (R u23 Z1590 23) 27),Z6937,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u113 Z2511 113),(R (R Z7566 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3261 u128 128)⟩,⟨⟨Z1102,Z5611,Z1102,Z1102⟩,⟨Z1876,Z7112,Z1876,Z1876⟩,⟨(R u49 Z2688 49),Z7693,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),(R Z4176 u78 78),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1307,Z6302,Z1307,Z1307⟩,⟨Z2175,(R Z7303 u16 16),Z2175,Z2175⟩,(R Z2890 u128 128)⟩,⟨⟨Z476,Z4728,Z476,Z476⟩,⟨(R u93 Z1494 93),(R Z6770 u16 16),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),Z7413,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3094⟩,⟨⟨(R u84 Z921 84),(R (R Z5240 u15 15) u79 79),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1656,Z6973,Z1656,Z1656⟩,⟨(R u49 Z2530 49),(R (R Z7604 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3397⟩,⟨⟨Z1125,Z5773,Z1125,Z1125⟩,⟨(R u38 Z1953 38),Z7158,(R u38 Z1953 38),(R u38 Z1953 38)⟩,⟨(R u38 Z2754 38),Z7733,(R u38 Z2754 38),(R u38 Z2754 38)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4230 u15 15) u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1323,(R (R Z6448 u64 64) u128 128),Z1323,Z1323⟩,⟨(R u43 Z2212 43),(R Z7326 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2960⟩,⟨⟨(R u76 Z594 76),(R Z5099 u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1515 93),(R (R Z6882 u64 64) u128 128),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (R Z7443 u64 64) u128 128),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u84 Z1021 84),(R (R Z5280 u15 15) u79 79),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7000 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2603 113),Z7638,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3495⟩,⟨⟨Z1141,Z5855,Z1141,Z1141⟩,⟨Z2025,Z7190,Z2025,Z2025⟩,⟨Z2795,(R (R Z7775 u64 64) u128 128),Z2795,Z2795⟩,Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28563 ok28563)
