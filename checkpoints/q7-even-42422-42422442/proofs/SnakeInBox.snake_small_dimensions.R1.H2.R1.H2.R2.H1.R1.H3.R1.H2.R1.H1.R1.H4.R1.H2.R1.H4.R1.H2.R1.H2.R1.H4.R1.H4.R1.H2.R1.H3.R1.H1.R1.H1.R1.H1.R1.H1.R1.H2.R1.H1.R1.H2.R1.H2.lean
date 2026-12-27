import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s17996 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109963377180726) (lf 57349) (lf 57349)) (node (lf 1482805) (lf 103365234393126) (lf 1482805) (lf 1482805)) (lf 2056413) (lf 1148553160883421374)) (node (node (lf 11476885643) (lf 1004400585250062384) (lf 11476885643) (lf 11476885643)) (node (lf 4362592287) (lf 846773497975144484) (lf 4362592287) (lf 4362592287)) (lf 16443547813) (lf 3457359)) (node (node (lf 10330573028832560971784) (lf 765699906978791436) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 5302231115) (lf 855780690384846896) (lf 5302231115) (lf 5302231115)) (lf 1135039063399416036) (lf 100065759117336)) (node (node (lf 57727112241161) (lf 792721504877281294) (lf 57727112241161) (lf 57727112241161)) (lf 132506252353743) (lf 1135043461982863588) (lf 123157382692916))) (node (node (node (lf 4630683653) (lf 136353133035596) (lf 4630683653) (lf 4630683653)) (node (lf 134702322573461) (lf 103365905481776) (lf 134702322573461) (lf 134702322573461)) (lf 16980386013) (lf 3408153)) (node (node (lf 113260302033034) (lf 1099008065611399276) (lf 113260302033034) (lf 113260302033034)) (node (lf 139650796011678) (lf 11006312484) (lf 139650796011678) (lf 139650796011678)) (lf 66528037642281) (lf 3440993)) (node (node (lf 10551960982613777399830) (lf 7674584201973245181964) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 121510062301381) (lf 8781695110963702595632) (lf 121510062301381) (lf 121510062301381)) (lf 1144045712696983758) (lf 105563317338136)) (node (node (lf 128104447402121) (lf 936836693356052500) (lf 128104447402121) (lf 128104447402121)) (lf 1531287651155116052) (lf 17114783927) (lf 136352327729216))) (node (node (node (lf 4765048839) (lf 9372080996614564446262) (lf 4765048839) (lf 4765048839)) (node (lf 1107986125593821334) (lf 107764757299268) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 123709622460577) (lf 3326247)) (node (node (lf 12013707411) (lf 1044923083607834632) (lf 12013707411) (lf 12013707411)) (node (lf 106115489988768) (lf 1044926379994841126) (lf 106115489988768) (lf 106115489988768)) (lf 8855486620552901755048) (lf 3375473)) (node (node (lf 105563922088088) (lf 7010555458514021908492) (lf 105563922088088) (lf 105563922088088)) (node (lf 100949364644899552838074382) (lf 12751192120) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 132507192107217) (lf 105563719991326)) (node (node (lf 3288686605) (lf 93468420816916) (lf 3288686605) (lf 3288686605)) (lf 2023647) (lf 2056315) (lf 136353267253326))) (node (node (node (lf 92919001325701) (lf 1004407179904008204) (lf 92919001325701) (lf 92919001325701)) (node (lf 66524816023577) (lf 15839002732) (lf 66524816023577) (lf 66524816023577)) (lf 1876069) (lf 3195205)) (node (node (lf 10268893331) (lf 107761266884616) (lf 10268893331) (lf 10268893331)) (node (lf 57729259970569) (lf 1098971775351849002) (lf 57729259970569) (lf 57729259970569)) (lf 9224444023324234301610) (lf 3375485)) (node (node (lf 10847144912192706764806) (lf 7231979437793722482700) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6510223439) (lf 129755123646526) (lf 6510223439) (lf 6510223439)) (lf 2007157) (lf 123156577386536)) (node (node (lf 4362477609) (lf 9003074038853966594068) (lf 4362477609) (lf 4362477609)) (lf 15101272265) (lf 139104664527037) (lf 136350046027806)))) (node (node (node (node (lf 1138821) (lf 136351656640566) (lf 1138821) (lf 1138821)) (node (lf 29140480991253) (lf 1098969579281874982) (lf 29140480991253) (lf 29140480991253)) (lf 2056395) (lf 3482023)) (node (node (lf 9463480452) (lf 1062972119552196658) (lf 9463480452) (lf 9463480452)) (node (lf 69823350956063) (lf 8707655926492527198244) (lf 69823350956063) (lf 69823350956063)) (lf 7449927719) (lf 3473749)) (node (node (lf 119307817394313) (lf 103364831576076) (lf 119307817394313) (lf 119307817394313)) (node (lf 13758980235) (lf 11811618864) (lf 13758980235) (lf 13758980235)) (lf 1135039063399366860) (lf 113259898847256)) (node (node (lf 31338833158153) (lf 7010555459613533536270) (lf 31338833158153) (lf 31338833158153)) (lf 132506252353737) (lf 1135043461982748852) (lf 105565330604086))) (node (node (node (lf 11074084997) (lf 138552290541646) (lf 11074084997) (lf 11074084997)) (node (lf 134702322458773) (lf 97867272749106) (lf 134702322458773) (lf 134702322458773)) (lf 1040479) (lf 3522841)) (node (node (lf 5435940877) (lf 7010393326728413020168) (lf 5435940877) (lf 5435940877)) (node (lf 175926223028280) (lf 8707718976887310499876) (lf 175926223028280) (lf 175926223028280)) (lf 108807751488355205487591464) (lf 3539297)) (node (node (lf 88521357615247) (lf 6494019602851450667020) (lf 88521357615247) (lf 88521357615247)) (node (lf 130305886822541) (lf 134152230699056) (lf 130305886822541) (lf 130305886822541)) (lf 62129856946225) (lf 138548666662936)) (node (node (lf 128104984289417) (lf 10738630676) (lf 128104984289417) (lf 128104984289417)) (lf 581655) (lf 66528306077753) (lf 113263120072776))) (node (node (node (lf 11208351879) (lf 8265069196502723313736) (lf 11208351879) (lf 11208351879)) (node (lf 31339772813337) (lf 134153036365940) (lf 31339772813337) (lf 31339772813337)) (lf 1013431976714698912) (lf 3522871)) (node (node (lf 3556974613) (lf 6125057697579801018376) (lf 3556974613) (lf 3556974613)) (node (lf 125358017413317) (lf 792726996664057898) (lf 125358017413317) (lf 125358017413317)) (lf 7315742763) (lf 3482023)) (node (node (lf 123158188531864) (lf 9002803818478277361676) (lf 123158188531864) (lf 123158188531864)) (node (lf 8191291231262545068174) (lf 16375513144) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507057856689) (lf 123155906297886)) (node (node (lf 7315218445) (lf 96766955749396) (lf 7315218445) (lf 7315218445)) (lf 2023575) (lf 17114833147) (lf 138553498501216))) (node (node (node (lf 900812293645844612) (lf 1098994316951322636) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4228210715) (lf 8560036937906308562980) (lf 4228210715) (lf 4228210715)) (lf 7852630117) (lf 3293511)) (node (node (lf 10671546515) (lf 720657313635139596) (lf 10671546515) (lf 10671546515)) (node (lf 99135754527527676485877768) (lf 12617859114) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 68727060930637) (lf 3506557)) (node (node (lf 1035927981128999046) (lf 9002893890470824935436) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5436448841) (lf 8781695128555888640080) (lf 5436448841) (lf 5436448841)) (lf 68727597867061) (lf 1572928)) (node (node (lf 12886352040) (lf 765702107344224292) (lf 12886352040) (lf 12886352040)) (lf 14564270233) (lf 1139548161054703804) (lf 109962437656616)))) (node (node (node (node (lf 1204363) (lf 113262583201856) (lf 1204363) (lf 1204363)) (node (lf 64325255864357) (lf 103365502828586) (lf 64325255864357) (lf 64325255864357)) (lf 1810525) (lf 3211529)) (node (node (lf 112159649513604) (lf 1827004) (lf 112159649513604) (lf 112159649513604)) (node (lf 69823216672799) (lf 7010564478907416199204) (lf 69823216672799) (lf 69823216672799)) (lf 15638257831) (lf 3424599)) (node (node (lf 972865490711134344) (lf 1098966279404814348) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 59928820162629) (lf 104465416306736) (lf 59928820162629) (lf 59928820162629)) (lf 13503521126143666995278) (lf 138548666662936)) (node (node (lf 57728186064937) (lf 134149948997646) (lf 57728186064937) (lf 57728186064937)) (lf 1080987069898670284) (lf 8523800631) (lf 123157516910646))) (node (node (node (lf 13221601413) (lf 136355548954736) (lf 13221601413) (lf 13221601413)) (node (lf 34638441930803) (lf 1062947379332612146) (lf 34638441930803) (lf 34638441930803)) (lf 2089183) (lf 3473695)) (node (node (lf 5435924489) (lf 720657313366704136) (lf 5435924489) (lf 5435924489)) (node (lf 106115691421873) (lf 114360215797796) (lf 106115691421873) (lf 106115691421873)) (lf 136905372803301) (lf 3309929)) (node (node (lf 8191210140627843104918) (lf 7010528436916257636364) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8707854109071898132620) (lf 855787295239290930) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129722695761) (lf 9150395792063801491480)) (node (node (lf 1044931881915941000) (lf 846766899831537684) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1827033) (lf 13872496543862660726840) (lf 139651399532616))) (node (node (node (lf 1122313) (lf 8855365009061525962828) (lf 1122313) (lf 1122313)) (node (lf 31339772715033) (lf 1062957274937262148) (lf 31339772715033) (lf 31339772715033)) (lf 1594336947366314084) (lf 3506491)) (node (node (lf 810731505810817156) (lf 6494001586253917896712) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1630279) (lf 8707655929791062081578) (lf 1630279) (lf 1630279)) (lf 16846266603) (lf 3375481)) (node (node (lf 98967322140804) (lf 8707664920497642422284) (lf 98967322140804) (lf 98967322140804)) (node (lf 44535523156041) (lf 13960183888) (lf 44535523156041) (lf 44535523156041)) (lf 1085498367919587504) (lf 139648580960286)) (node (node (lf 7315169293) (lf 97866467393556) (lf 7315169293) (lf 7315169293)) (lf 729161) (lf 17114816747) (lf 138555109113976))) (node (node (node (lf 2885787659) (lf 1062965520469164052) (lf 2885787659) (lf 2885787659)) (node (lf 1414197356559417370) (lf 765702100364902436) (lf 1414197356559417370) (lf 1414197356559417370)) (lf 15906709733) (lf 3457353)) (node (node (lf 1253401) (lf 6567707499954620760076) (lf 1253401) (lf 1253401)) (node (lf 128107132035269) (lf 107763548586026) (lf 128107132035269) (lf 128107132035269)) (lf 110016824881924623630630988) (lf 3441023)) (node (node (lf 31338833174565) (lf 127552744914956) (lf 31338833174565) (lf 31338833174565)) (node (lf 62128917192777) (lf 8781713156148537688168) (lf 62128917192777) (lf 62128917192777)) (lf 112434676557187077582389300) (lf 1835104)) (node (node (lf 3691421747) (lf 936838893184614436) (lf 3691421747) (lf 3691421747)) (lf 761883) (lf 14093884496544902529118) (lf 9150404808059149271080)))) (node (node (node (node (lf 1409359877) (lf 131954818023496) (lf 1409359877) (lf 1409359877)) (node (lf 103915996995733) (lf 1098971778305130538) (lf 103915996995733) (lf 103915996995733)) (lf 761933) (lf 3440913)) (node (node (lf 113810124955787) (lf 950373883738456132) (lf 113810124955787) (lf 113810124955787)) (node (lf 140200551833759) (lf 103365099323428) (lf 140200551833759) (lf 140200551833759)) (lf 15503777959) (lf 3473755)) (node (node (lf 10671579283) (lf 6567779557548658819084) (lf 10671579283) (lf 10671579283)) (node (lf 100344237589254090412032012) (lf 8707800048277673082928) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 140203773485263) (lf 6641584554839210524696)) (node (node (lf 92919941079177) (lf 792721505279934484) (lf 92919941079177) (lf 92919941079177)) (lf 1728659) (lf 16712130743) (lf 109964048269376))) (node (node (node (lf 1105927) (lf 139654889193596) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407757334) (lf 127554087092280) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 12986944728738600517712) (lf 3309861)) (node (node (lf 1225023082331209736) (lf 792721504474628104) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 869299194305052832) (lf 6567806593440074252326) (lf 869299194305052832) (lf 869299194305052832)) (lf 136905372803241) (lf 3195245)) (node (node (lf 106113677910169) (lf 9002776796880513089548) (lf 106113677910169) (lf 106113677910169)) (node (lf 100949364644900102929465414) (lf 9003074055346641010738) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13577312605488510795824) (lf 92369580261406)) (node (node (lf 15704875146) (lf 6567806583544469602324) (lf 15704875146) (lf 15704875146)) (lf 1728711) (lf 136905708437720) (lf 136353133035596))) (node (node (node (lf 40134926082057) (lf 950349690724188172) (lf 40134926082057) (lf 40134926082057)) (node (lf 66524816023605) (lf 1062977066146562152) (lf 66524816023605) (lf 66524816023605)) (lf 1925351) (lf 3506497)) (node (node (lf 2080579607) (lf 936823494652919816) (lf 2080579607) (lf 2080579607)) (node (lf 1035941177416278150) (lf 7010564482205951082538) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16040943819) (lf 3473785)) (node (node (lf 1368103) (lf 9395699724) (lf 1368103) (lf 1368103)) (node (lf 53331750412361) (lf 16376103028) (lf 53331750412361) (lf 53331750412361)) (lf 16443662515) (lf 105564391079976)) (node (node (lf 7583703081) (lf 9932570644) (lf 7583703081) (lf 7583703081)) (lf 6510288921) (lf 1711436586065690716) (lf 98966650126366))) (node (node (node (lf 11476770955) (lf 950356289404665892) (lf 11476770955) (lf 11476770955)) (node (lf 16913006781) (lf 8707628904894762926116) (lf 16913006781) (lf 16913006781)) (lf 16443613413) (lf 3490125)) (node (node (lf 10330573011789929414664) (lf 9002677717688710758412) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8560262142083443769540) (lf 801737494453698608) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139104396091621) (lf 86871619387416)) (node (node (lf 26940786663433) (lf 720657313769357326) (lf 26940786663433) (lf 26940786663433)) (lf 114912858317001) (lf 139104933028069) (lf 2080894)) (node (node (lf 133053122248883) (lf 765703206855852070) (lf 133053122248883) (lf 133053122248883)) (lf 12765696389844770045978) (lf 115457101795695841518534718) (lf 109963242962996))))) (node (node (node (node (node (lf 155655) (lf 112162400469046) (lf 155655) (lf 155655)) (node (lf 31339638579237) (lf 936839992696242214) (lf 31339638579237) (lf 31339638579237)) (lf 1810587) (lf 9408965512754617893054)) (node (node (lf 13624500363) (lf 116010288349232) (lf 13624500363) (lf 13624500363)) (node (lf 8523358271) (lf 7010555471708161441828) (lf 8523358271) (lf 8523358271)) (lf 15369543845) (lf 3539279)) (node (node (lf 88520954929289) (lf 792721504743063564) (lf 88520954929289) (lf 88520954929289)) (node (lf 7181295691) (lf 1044931877552980016) (lf 7181295691) (lf 7181295691)) (lf 1080994218402152652) (lf 105563317338136)) (node (node (lf 31339370061861) (lf 1098966279539032078) (lf 31339370061861) (lf 31339370061861)) (lf 123709085556937) (lf 1135043461982863540) (lf 131953475846196))) (node (node (node (lf 4630814725) (lf 138552156323916) (lf 4630814725) (lf 4630814725)) (node (lf 103915996881045) (lf 1062946279820984368) (lf 103915996881045) (lf 103915996881045)) (lf 16980353229) (lf 3424537)) (node (node (lf 113260302033030) (lf 15839420524) (lf 113260302033030) (lf 113260302033030)) (node (lf 1581121) (lf 1062952877159186468) (lf 1581121) (lf 1581121)) (lf 108807751488355205487820840) (lf 3473761)) (node (node (lf 10551960982613777399822) (lf 8707601870102859120652) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 130306155323589) (lf 8781713125362212110384) (lf 130306155323589) (lf 130306155323589)) (lf 1974385) (lf 109961363914776)) (node (node (lf 97318121808009) (lf 1044923084413141012) (lf 97318121808009) (lf 97318121808009)) (lf 974937) (lf 16577781943) (lf 138551351017536))) (node (node (node (lf 9597689991) (lf 7600977402648716738632) (lf 9597689991) (lf 9597689991)) (node (lf 1107989974220062870) (lf 114361827065936) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1013431976714764496) (lf 3162419)) (node (node (lf 12013723795) (lf 1062937482117349384) (lf 12013723795) (lf 12013723795)) (node (lf 1613893) (lf 11140530214) (lf 1613893) (lf 1613893)) (lf 9150666052579047833768) (lf 3408241)) (node (node (lf 123156108132504) (lf 7231916387398939181068) (lf 123156108132504) (lf 123156108132504)) (node (lf 131405666967695) (lf 13959299128) (lf 131405666967695) (lf 131405666967695)) (lf 132507192107185) (lf 109961766567966)) (node (node (lf 7315267627) (lf 6567833605142233874452) (lf 7315267627) (lf 7315267627)) (lf 1826967) (lf 8523849851) (lf 138552290541646))) (node (node (node (lf 110512261243017) (lf 950367282910494732) (lf 110512261243017) (lf 110512261243017)) (node (lf 66524279021593) (lf 16375873652) (lf 66524279021593) (lf 66524279021593)) (lf 7315726437) (lf 3260741)) (node (node (lf 10671562903) (lf 114358336749576) (lf 10671562903) (lf 10671562903)) (node (lf 57729796874249) (lf 11408965674) (lf 57729796874249) (lf 57729796874249)) (lf 1941613) (lf 3391869)) (node (node (lf 100066833784966) (lf 8707718963693170966540) (lf 100066833784966) (lf 100066833784966)) (node (lf 7583965263) (lf 134153170223166) (lf 7583965263) (lf 7583965263)) (lf 68727597867123) (lf 139649252048936)) (node (node (lf 62126769446953) (lf 129752305074196) (lf 62126769446953) (lf 62126769446953)) (lf 16711950553) (lf 139104664395965) (lf 139648580960286)))) (node (node (node (node (lf 1204357) (lf 138550679928886) (lf 1204357) (lf 1204357)) (node (lf 64324987412517) (lf 792727003643379754) (lf 64324987412517) (lf 64324987412517)) (lf 1663131) (lf 3514795)) (node (node (lf 112159649513604) (lf 129756532932664) (lf 112159649513604) (lf 112159649513604)) (node (lf 4228309023) (lf 9002803831672416895012) (lf 4228309023) (lf 4228309023)) (lf 16040927463) (lf 3490133)) (node (node (lf 720660063086346376) (lf 882793497290637324) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15772278987) (lf 1062952877964492848) (lf 15772278987) (lf 15772278987)) (lf 1957999) (lf 123155503644696)) (node (node (lf 57728185999397) (lf 7231916388498450808846) (lf 57728185999397) (lf 57728185999397)) (lf 8855446076609906966728) (lf 2023543) (lf 109963377180726))) (node (node (node (lf 13221568645) (lf 131956428636256) (lf 13221568645) (lf 13221568645)) (node (lf 1098981675319574692) (lf 103366039699506) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 778271) (lf 3359007)) (node (node (lf 3288457225) (lf 7674476113383164837896) (lf 3288457225) (lf 3288457225)) (node (lf 175926223028272) (lf 104464611000356) (lf 175926223028272) (lf 175926223028272)) (lf 108807751488355205353373736) (lf 3195235)) (node (node (lf 105014166282395) (lf 6567806579146423091212) (lf 105014166282395) (lf 105014166282395)) (node (lf 8707854109071898132676) (lf 1062947375842525234) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129856913489) (lf 139648178307096)) (node (node (lf 1044931881915957412) (lf 6493992585651732906004) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 974871) (lf 13872496543863466164312) (lf 131954818023496))) (node (node (node (lf 13355835527) (lf 8855365006862502707272) (lf 13355835527) (lf 13355835527)) (node (lf 66524279136309) (lf 1540256) (lf 66524279136309) (lf 66524279136309)) (lf 1013431976446263456) (lf 3178809)) (node (node (lf 10182836929063844724740) (lf 6493992579054663139336) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 112163609419908) (lf 846773498377797674) (lf 112163609419908) (lf 112163609419908)) (lf 7449960491) (lf 3506545)) (node (node (lf 3557105701) (lf 96766418878476) (lf 3557105701) (lf 3557105701)) (node (lf 8781650092566125297806) (lf 12752224318) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507057660081) (lf 131951999451166)) (node (node (lf 3288637453) (lf 801722101290909716) (lf 3288637453) (lf 3288637453)) (lf 9076798002143725928598) (lf 16980599027) (lf 136355548954736))) (node (node (node (lf 900812294652502150) (lf 14161117196) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3422904347) (lf 91270471270436) (lf 3422904347) (lf 3422904347)) (lf 7315693637) (lf 3375433)) (node (node (lf 10671546503) (lf 6051198665889813790732) (lf 10671546503) (lf 10671546503)) (node (lf 99135754527527676485861384) (lf 8707718980185845383210) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 8389533805) (lf 3359103)) (node (node (lf 126456052375686) (lf 107761535320076) (lf 126456052375686) (lf 126456052375686)) (node (lf 62128917192781) (lf 8781713142954398154832) (lf 62128917192781) (lf 62128917192781)) (lf 8121131109) (lf 1638472)) (node (node (lf 16107577512) (lf 792723705108496420) (lf 16107577512) (lf 16107577512)) (lf 16711884953) (lf 1139548161054572732) (lf 123156577386536)))) (node (node (node (node (lf 80273610948740) (lf 138551351017536) (lf 80273610948740) (lf 80273610948740)) (node (lf 64325255864341) (lf 882798996190953514) (lf 64325255864341) (lf 64325255864341)) (lf 794717) (lf 3293449)) (node (node (lf 13691363460) (lf 1062972120357503038) (lf 13691363460) (lf 13691363460)) (node (lf 106115691372703) (lf 8707664933691781955620) (lf 106115691372703) (lf 106115691372703)) (lf 16040911047) (lf 3473751)) (node (node (lf 972865490711117960) (lf 10738565132) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 44535388872717) (lf 8707746005082144538672) (lf 44535388872717) (lf 44535388872717)) (lf 140203907735787) (lf 139648178307096)) (node (node (lf 57727649128457) (lf 738678309751390228) (lf 57727649128457) (lf 57727649128457)) (lf 1080987069898670280) (lf 16712130803) (lf 136351656640566))) (node (node (node (lf 11074183301) (lf 138554572243056) (lf 11074183301) (lf 11074183301)) (node (lf 31339772796967) (lf 11946688562) (lf 31339772796967) (lf 31339772796967)) (lf 1826975) (lf 3490079)) (node (node (lf 5436219405) (lf 738678308946083848) (lf 5436219405) (lf 5436219405)) (node (lf 106115691421857) (lf 9003074047650059616292) (lf 106115691421857) (lf 106115691421857)) (lf 132506789388489) (lf 3342697)) (node (node (lf 8191210140627843104910) (lf 7231889365801174908940) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8707854107422429315212) (lf 936852088532107314) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129722695729) (lf 9150404799263056248856)) (node (node (lf 1400875) (lf 9002749779680795328532) (lf 1400875) (lf 1400875)) (lf 1777863) (lf 136905775554793) (lf 113263388508236))) (node (node (node (lf 2751668233) (lf 8855446073854818779212) (lf 2751668233) (lf 2751668233)) (node (lf 66524279136297) (lf 13154648132) (lf 66524279136297) (lf 66524279136297)) (lf 1892581) (lf 3350935)) (node (node (lf 98966248267922) (lf 8560036922513145774088) (lf 98966248267922) (lf 98966248267922)) (node (lf 5302198343) (lf 9002803834970951778346) (lf 5302198343) (lf 5302198343)) (lf 15906726091) (lf 3408249)) (node (node (lf 125356406538405) (lf 97865930522636) (lf 125356406538405) (lf 125356406538405)) (node (lf 53331750412365) (lf 15570796648) (lf 53331750412365) (lf 53331750412365)) (lf 1085498367650955440) (lf 1376296)) (node (node (lf 1450033) (lf 103364025581588) (lf 1450033) (lf 1450033)) (lf 991321) (lf 2072701) (lf 139654620758136))) (node (node (node (lf 2885804043) (lf 116009483894820) (lf 2885804043) (lf 2885804043)) (node (lf 139101174472885) (lf 846770199440212004) (lf 139101174472885) (lf 139101174472885)) (lf 16443580645) (lf 3539273)) (node (node (lf 31337759301653) (lf 666609714423037964) (lf 31337759301653) (lf 31337759301653)) (node (lf 114912455598217) (lf 8707800044979138199594) (lf 114912455598217) (lf 114912455598217)) (lf 139104396091627) (lf 3473791)) (node (node (lf 22542605918217) (lf 9003074034455920082956) (lf 22542605918217) (lf 22542605918217)) (lf 6510223433) (lf 139104933028083) (lf 1966192)) (node (node (lf 11289920813158069854226) (lf 1062939682751217700) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 1007691) (lf 14093884496544902398014) (lf 9150666016837537234984)))) (node (node (node (node (lf 2483101701) (lf 136352864600136) (lf 2483101701) (lf 2483101701)) (node (lf 134702859460787) (lf 11409817642) (lf 134702859460787) (lf 134702859460787)) (lf 1024093) (lf 3522833)) (node (node (lf 113810124955783) (lf 1062965523690389572) (lf 113810124955783) (lf 113810124955783)) (node (lf 105565935550622) (lf 1044925280483213348) (lf 105565935550622) (lf 105565935550622)) (lf 1908841) (lf 3318163)) (node (node (lf 10671579275) (lf 738667308461096972) (lf 10671579275) (lf 10671579275)) (node (lf 100344827939109294114947084) (lf 8781587024572645507120) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140203773452495) (lf 7379454317788934766616)) (node (node (lf 128104447402149) (lf 801728704534691860) (lf 128104447402149) (lf 128104447402149)) (lf 7852302357) (lf 17114783987) (lf 112163071557696))) (node (node (node (lf 1006706695) (lf 9150404814656219037748) (lf 1006706695) (lf 1006706695)) (node (lf 855784546461073558) (lf 129753110380600) (lf 855784546461073558) (lf 855784546461073558)) (lf 1585320401457348696) (lf 3162407)) (node (node (lf 1204243) (lf 801728703729385480) (lf 1204243) (lf 1204243)) (node (lf 106115624304816) (lf 792724797640802342) (lf 106115624304816) (lf 106115624304816)) (lf 136904835670185) (lf 3162479)) (node (node (lf 123705863954585) (lf 6567833600744187363340) (lf 123705863954585) (lf 123705863954585)) (node (lf 100948774286038799349235726) (lf 134152364916786) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13577312605488242360368) (lf 1294366)) (node (node (lf 15704875146) (lf 765693304271880212) (lf 15704875146) (lf 15704875146)) (lf 2023635) (lf 1121531563521933528) (lf 138552156323916))) (node (node (node (lf 79791760605869319544422404) (lf 1004392886252634124) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339638497305) (lf 1099005863165591656) (lf 31339638497305) (lf 31339638497305)) (lf 1990887) (lf 3522881)) (node (node (lf 3691192343) (lf 9127264264) (lf 3691192343) (lf 3691192343)) (node (lf 1646665) (lf 8707664936990316838954) (lf 1646665) (lf 1646665)) (lf 16040943787) (lf 3506553)) (node (node (lf 1324087979945549830) (lf 936852085981970444) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 62127843434569) (lf 107764890763326) (lf 62127843434569) (lf 62127843434569)) (lf 16577880243) (lf 109962437656616)) (node (node (lf 532529) (lf 1098981673104474132) (lf 532529) (lf 532529)) (lf 8120901705) (lf 14020088513050675347548) (lf 100066161770526))) (node (node (node (lf 13624254603) (lf 1004399484933111844) (lf 13624254603) (lf 13624254603)) (node (lf 16912982196) (lf 9002776810074652622884) (lf 16912982196) (lf 16912982196)) (lf 15906676933) (lf 3359055)) (node (node (lf 10330573028832560988180) (lf 81373255860236) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 7969930299079227113608) (lf 8707664940288851722288) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507057823949) (lf 92369177608216)) (node (node (lf 57727649128487) (lf 738678309348737038) (lf 57727649128487) (lf 57727649128487)) (lf 123709085573325) (lf 139104933028021) (lf 105565196386356)) (node (node (lf 1089971177462849682) (lf 792724804620124198) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1827037) (lf 1148555360443678942) (lf 123157382692916))))) (node (node (node (node (node (lf 1161938600137375748) (lf 123157516910646) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 31339638579221) (lf 1044926383753330726) (lf 31339638579221) (lf 31339638579221)) (lf 2056415) (lf 3162371)) (node (node (lf 1155085) (lf 122607358115888) (lf 1155085) (lf 1155085)) (node (lf 35738356211743) (lf 7674638258362913259556) (lf 35738356211743) (lf 35738356211743)) (lf 7449944167) (lf 3375445)) (node (node (lf 88520954912905) (lf 801728703997820940) (lf 88520954912905) (lf 88520954912905)) (node (lf 13893214411) (lf 1062946276330897456) (lf 13893214411) (lf 13893214411)) (lf 1135039063399416012) (lf 109961363914776)) (node (node (lf 26940786647049) (lf 10738581518) (lf 26940786647049) (lf 26940786647049)) (lf 132505178579145) (lf 1117027414004498612) (lf 138550545711156))) (node (node (node (lf 9463472261) (lf 139651667968076) (lf 9463472261) (lf 9463472261)) (node (lf 134702859460773) (lf 1098975076840013872) (lf 134702859460773) (lf 134702859460773)) (lf 794719) (lf 3473689)) (node (node (lf 1006739465) (lf 5460866824533992112136) (lf 1006739465) (lf 1006739465)) (node (lf 1441187619047669808) (lf 1098981674178215972) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 108807456308923179341512744) (lf 3490145)) (node (node (lf 10551960982613777367054) (lf 9002749775282748817420) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 114912724033677) (lf 9003074054247129382960) (lf 114912724033677) (lf 114912724033677)) (lf 62129856946281) (lf 123155503644696)) (node (node (lf 128104984289445) (lf 1062937482922655764) (lf 128104984289445) (lf 128104984289445)) (lf 729111) (lf 2039929) (lf 139650862661696))) (node (node (node (lf 11208302727) (lf 8265060189303468556360) (lf 11208302727) (lf 11208302727)) (node (lf 35737953558581) (lf 127555966599272) (lf 35737953558581) (lf 35737953558581)) (lf 8302034753247350751392) (lf 3359031)) (node (node (lf 1220629) (lf 1098966279136378888) (lf 1220629) (lf 1220629)) (node (lf 5167980613) (lf 12617826342) (lf 5167980613) (lf 5167980613)) (lf 9150666052578913616040) (lf 3441009)) (node (node (lf 1008911880453079192) (lf 7674638245168773726220) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 131405532684431) (lf 1099008059235991608) (lf 131405532684431) (lf 131405532684431)) (lf 132507191877809) (lf 112160789856286)) (node (node (lf 2885984269) (lf 792714902036152340) (lf 2885984269) (lf 2885984269)) (lf 2023623) (lf 1024123) (lf 139651802185806))) (node (node (node (lf 756688309476966532) (lf 950373879980359692) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 94300641405253634983526424) (lf 6494001601647080685604) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 7047258181) (lf 3293509)) (node (node (lf 10268893319) (lf 7010402336126691033100) (lf 10268893319) (lf 10268893319)) (node (lf 99135754527527676485877828) (lf 936852087995236394) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129722712141) (lf 3416479)) (node (node (lf 126456052383911) (lf 104463000387596) (lf 126456052383911) (lf 126456052383911)) (node (lf 53331750395977) (lf 129755526299716) (lf 53331750395977) (lf 53331750395977)) (lf 8121131123) (lf 1474612)) (node (node (lf 7583834161) (lf 134150351650836) (lf 7583834161) (lf 7583834161)) (lf 15101272217) (lf 139104127525053) (lf 9150395795362336374814)))) (node (node (node (node (lf 1138823) (lf 139650191573046) (lf 1138823) (lf 1138823)) (node (lf 64324987412501) (lf 801734202898137130) (lf 64324987412501) (lf 64324987412501)) (lf 2056347) (lf 3547567)) (node (node (lf 112159649513604) (lf 129757338239032) (lf 112159649513604) (lf 112159649513604)) (node (lf 8523341879) (lf 96768029491236) (lf 8523341879) (lf 8523341879)) (lf 16577798375) (lf 3359063)) (node (node (lf 972865490711134356) (lf 1044923083876270092) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15772246155) (lf 12617908272) (lf 15772246155) (lf 15772246155)) (lf 62129856929871) (lf 131951596797976)) (node (node (lf 57727112224777) (lf 12617629710) (lf 57727112224777) (lf 57727112224777)) (lf 1008921229322191048) (lf 8523817079) (lf 112162400469046))) (node (node (node (lf 10000375941) (lf 136354475212896) (lf 10000375941) (lf 10000375941)) (node (lf 1098981675319574676) (lf 936846589766008882) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1843423) (lf 3408159)) (node (node (lf 5435940873) (lf 76974940848136) (lf 5435940873) (lf 5435940873)) (node (lf 1441187619047669808) (lf 107763145932836) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 136905372803303) (lf 3178857)) (node (node (lf 105014166282383) (lf 765688906225369100) (lf 105014166282383) (lf 105014166282383)) (node (lf 8117504253868195217548) (lf 1098976173398360114) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129856913457) (lf 6715425574329711493144)) (node (node (lf 1044928033423917192) (lf 6567779561946705330196) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 12618104422856315682838) (lf 13872496543863466033208) (lf 136352864600136))) (node (node (node (lf 11208417415) (lf 8855446071655795523656) (lf 11208417415) (lf 11208417415)) (node (lf 35737953558553) (lf 1062953976402378814) (lf 35737953558553) (lf 35737953558553)) (lf 843877) (lf 3359035)) (node (node (lf 99516071190675) (lf 8560027915313891016712) (lf 99516071190675) (lf 99516071190675)) (node (lf 125357748953220) (lf 7010555475006696325162) (lf 125357748953220) (lf 125357748953220)) (lf 109412288176133265261412394) (lf 3195253)) (node (node (lf 10773348927599102173188) (lf 801717703244398604) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8781650092016033906830) (lf 13154877508) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132506789224625) (lf 136350046027806)) (node (node (lf 7315267621) (lf 8707664924895688933396) (lf 7315267621) (lf 7315267621)) (lf 1777753) (lf 16980599019) (lf 138554572243056))) (node (node (node (lf 900812294652502148) (lf 14161133582) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1414197357364789274) (lf 6494019616045590200356) (lf 1414197357364789274) (lf 1414197357364789274)) (lf 7852564517) (lf 3408201)) (node (node (lf 12282224791) (lf 6272559594774731063308) (lf 12282224791) (lf 12282224791)) (node (lf 128107132035271) (lf 104465013653546) (lf 128107132035271) (lf 128107132035271)) (lf 7584194637) (lf 3383707)) (node (node (lf 1384489) (lf 8707800028486463782924) (lf 1384489) (lf 1384489)) (node (lf 6510223437) (lf 129756331606096) (lf 6510223437) (lf 6510223437)) (lf 8121131061) (lf 1671244)) (node (node (lf 16107700401) (lf 801730904363253796) (lf 16107700401) (lf 16107700401)) (lf 761931) (lf 1139548160517701820) (lf 138549740404776)))) (node (node (node (node (lf 1089541) (lf 112163608428616) (lf 1089541) (lf 1089541)) (node (lf 64324987297813) (lf 1044928582776586282) (lf 64324987297813) (lf 64324987297813)) (lf 6510321741) (lf 3326217)) (node (node (lf 1171471) (lf 14161526846) (lf 1171471) (lf 1171471)) (node (lf 140200686117047) (lf 9002812838871671652388) (lf 140200686117047) (lf 140200686117047)) (lf 16040911015) (lf 3490135)) (node (node (lf 1269787) (lf 6272631652368769122316) (lf 1269787) (lf 1269787)) (node (lf 59928820162573) (lf 107763951239216) (lf 59928820162573) (lf 59928820162573)) (lf 140203907735783) (lf 9150296712871999160344)) (node (node (lf 57728185999369) (lf 747685509006147604) (lf 57728185999369) (lf 57728185999369)) (lf 1080987069898653896) (lf 17114800375) (lf 138550679928886))) (node (node (node (lf 13221666949) (lf 138555109113976) (lf 13221666949) (lf 13221666949)) (node (lf 34638441930791) (lf 12617777208) (lf 34638441930791) (lf 34638441930791)) (lf 1843297) (lf 3522847)) (node (node (lf 1225023082331226124) (lf 747685508200841224) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 106115691323553) (lf 129753378816036) (lf 106115691323553) (lf 106115691323553)) (lf 136904835899561) (lf 3457387)) (node (node (lf 8191210140627843072142) (lf 7674611223571009454092) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8707854109071898083468) (lf 12617924658) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129722499121) (lf 9150449835259330035736)) (node (node (lf 1400970) (lf 90169885884436) (lf 1400970) (lf 1400970)) (lf 2023641) (lf 1121531563521933528) (lf 123158993305676))) (node (node (node (lf 4899151881) (lf 8855446074954330406990) (lf 4899151881) (lf 4899151881)) (node (lf 66524279136281) (lf 1044949473497514064) (lf 66524279136281) (lf 66524279136281)) (lf 1925349) (lf 3375425)) (node (node (lf 98966046916740) (lf 8560081958509419560968) (lf 98966046916740) (lf 98966046916740)) (node (lf 12027736546106405347334) (lf 96768432144426) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 15906726059) (lf 3424633)) (node (node (lf 125355601207428) (lf 1062926485121597452) (lf 125355601207428) (lf 125355601207428)) (node (lf 62127843434573) (lf 15839232108) (lf 62127843434573) (lf 62127843434573)) (lf 1085497268139327664) (lf 98967321215016)) (node (node (lf 4362477609) (lf 1062930883168108564) (lf 4362477609) (lf 4362477609)) (lf 729113) (lf 14020088513050675347548) (lf 139654889193596))) (node (node (node (lf 9597722763) (lf 122606553661476) (lf 9597722763) (lf 9597722763)) (node (lf 12886450356) (lf 7010528450110397169700) (lf 12886450356) (lf 12886450356)) (lf 15638241477) (lf 3391821)) (node (node (lf 31337759285257) (lf 7231790286609372577804) (lf 31337759285257) (lf 31337759285257)) (node (lf 128107668971721) (lf 9003074050948594499626) (lf 128107668971721) (lf 128107668971721)) (lf 132507057873101) (lf 3506559)) (node (node (lf 57727112241189) (lf 129751768203276) (lf 57727112241189) (lf 57727112241189)) (lf 7583965257) (lf 136905641320629) (lf 2031736)) (node (node (lf 133602945179827) (lf 1098968479770247204) (lf 133602945179827) (lf 133602945179827)) (lf 614427) (lf 14093884496544365527102) (lf 9298239969427482083368)))) (node (node (node (node (lf 4630585349) (lf 138551887888456) (lf 4630585349) (lf 4630585349)) (node (lf 99517816152213) (lf 801737501433020464) (lf 99517816152213) (lf 99517816152213)) (lf 8389369933) (lf 3195157)) (node (node (lf 86871016292486) (lf 14161576004) (lf 86871016292486) (lf 86871016292486)) (node (lf 1144019871287656606) (lf 1062939679261130788) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 66528037642343) (lf 3375457)) (node (node (lf 1302559) (lf 846766899294666764) (lf 1302559) (lf 1302559)) (node (lf 100344827939109294114897932) (lf 114361021104176) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1144046262788374758) (lf 98966247473176)) (node (node (lf 97318121824393) (lf 87970862792724) (lf 97318121824393) (lf 97318121824393)) (lf 1531287651155116100) (lf 16577880247) (lf 113262583201856))) (node (node (node (lf 2617319431) (lf 9150449850652492824628) (lf 2617319431) (lf 2617319431)) (node (lf 1107989974220161190) (lf 134151156957240) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1585320401457348688) (lf 3211559)) (node (node (lf 3422724115) (lf 87970057486344) (lf 3422724115) (lf 3422724115)) (node (lf 106115624304800) (lf 8560081975002093977638) (lf 106115624304800) (lf 106115624304800)) (lf 9150666052579048063176) (lf 3285391)) (node (node (lf 123708011454623) (lf 792710503989641228) (lf 123708011454623) (lf 123708011454623)) (node (lf 100949364644900102929465358) (lf 134153036005432) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13577312604388730732592) (lf 98966650126366)) (node (node (lf 15704875146) (lf 8707628896098669903892) (lf 15704875146) (lf 15704875146)) (lf 1728663) (lf 136905708339416) (lf 139651667968076))) (node (node (node (lf 92919001325703) (lf 116007872430092) (lf 92919001325703) (lf 92919001325703)) (node (lf 66524279119897) (lf 15570567272) (lf 66524279119897) (lf 66524279119897)) (lf 1990891) (lf 3547567)) (node (node (lf 2080563219) (lf 12617580552) (lf 2080563219) (lf 2080563219)) (node (lf 57729796874309) (lf 9002812842170206535722) (lf 57729796874309) (lf 57729796874309)) (lf 16846250155) (lf 3187075)) (node (node (lf 1324114369164148775) (lf 1062952875548573708) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 5436465225) (lf 8707800055974254477374) (lf 5436465225) (lf 5436465225)) (lf 16846315699) (lf 112161460944936)) (node (node (lf 7583834161) (lf 12617678868) (lf 7583834161) (lf 7583834161)) (lf 5973286937) (lf 139105067245757) (lf 105563719991326))) (node (node (node (lf 10403045515) (lf 1062965521542905892) (lf 10403045515) (lf 10403045515)) (node (lf 1564735) (lf 6567833613938326896676) (lf 1564735) (lf 1564735)) (lf 15906676901) (lf 3408207)) (node (node (lf 84628054252196339615170568) (lf 738678309214519308) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8560262138234951729288) (lf 9002812845468741419056) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104396091597) (lf 1245208)) (node (node (lf 31338833174537) (lf 747685508603494414) (lf 31338833174537) (lf 31338833174537)) (lf 132505178595533) (lf 136905641205941) (lf 112162266251316)) (node (node (lf 133052988022930) (lf 801732003874881574) (lf 133052988022930) (lf 133052988022930)) (lf 1810643) (lf 1148555360443547838) (lf 136351522422836))))) (node (node (node (node (node (lf 1106053) (lf 131953610063926) (lf 1106053) (lf 1106053)) (node (lf 64325255864371) (lf 1062940782262845478) (lf 64325255864371) (lf 64325255864371)) (lf 2056403) (lf 3195139)) (node (node (lf 630797) (lf 1098994319367241776) (lf 630797) (lf 630797)) (node (lf 69823350956087) (lf 8560081973902582349860) (lf 69823350956087) (lf 69823350956087)) (lf 7047274535) (lf 3391829)) (node (node (lf 119307817394325) (lf 87970325921804) (lf 119307817394325) (lf 119307817394325)) (node (lf 15772262603) (lf 1098975073886732336) (lf 15772262603) (lf 15772262603)) (lf 1135037413930598604) (lf 112160387203096)) (node (node (lf 57727649128485) (lf 7231889366900686536718) (lf 57727649128485) (lf 57727649128485)) (lf 132506252353741) (lf 1135041812513980596) (lf 139650057355316))) (node (node (node (lf 10000343173) (lf 136353267253326) (lf 10000343173) (lf 10000343173)) (node (lf 134702859460757) (lf 11812470832) (lf 134702859460757) (lf 134702859460757)) (lf 778319) (lf 3490073)) (node (node (lf 3288457229) (lf 720652915320127496) (lf 3288457229) (lf 3288457229)) (node (lf 1441187619047669808) (lf 12617809956) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 108807751456828358694338600) (lf 3514795)) (node (node (lf 86441664369572064459407374) (lf 90169349013516) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 130306155323533) (lf 129754184122416) (lf 130306155323533) (lf 130306155323533)) (lf 62129856946257) (lf 136349643374616)) (node (node (lf 128104447385737) (lf 1098966279941685268) (lf 128104447385737) (lf 128104447385737)) (lf 974919) (lf 66528440295481) (lf 112163608428616))) (node (node (node (lf 13355786375) (lf 8855355999663247949896) (lf 13355786375) (lf 13355786375)) (node (lf 31339772813353) (lf 129754989854828) (lf 31339772813353) (lf 31339772813353)) (lf 1013431976714764448) (lf 3424567)) (node (node (lf 3556941843) (lf 10738532360) (lf 3556941843) (lf 3556941843)) (node (lf 11953940561512800755716) (lf 6567833617236861780010) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7449976939) (lf 3457393)) (node (node (lf 123158188531870) (lf 8707655913298387664908) (lf 123158188531870) (lf 123158188531870)) (node (lf 8781650092566125297862) (lf 15838576696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507057856721) (lf 113260301500446)) (node (node (lf 7315218469) (lf 8707655917696434176020) (lf 7315218469) (lf 7315218469)) (lf 1630359) (lf 1040507) (lf 136354475212896))) (node (node (node (lf 900803497552822404) (lf 1062965519932293132) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4228276267) (lf 747687701855387684) (lf 4228276267) (lf 4228276267)) (lf 7047258149) (lf 3342661)) (node (node (lf 12282175639) (lf 7231763265011608305676) (lf 12282175639) (lf 12282175639)) (node (lf 99135164195684672269221896) (lf 1062952877561839658) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 62129722662989) (lf 3441021)) (node (node (lf 126455112851590) (lf 7674728317161321299980) (lf 126455112851590) (lf 126455112851590)) (node (lf 62127843418185) (lf 8707908152260916215888) (lf 62127843418185) (lf 62127843418185)) (lf 8389599349) (lf 1490998)) (node (node (lf 132504104607913) (lf 747687708834709540) (lf 132504104607913) (lf 132504104607913)) (lf 16711885001) (lf 1139548161054703836) (lf 100066832859176)))) (node (node (node (node (lf 1204359) (lf 112163071557696) (lf 1204359) (lf 1204359)) (node (lf 31339638464533) (lf 93469226237994) (lf 31339638464533) (lf 31339638464533)) (lf 9224371956932425629850) (lf 3178761)) (node (node (lf 13691363466) (lf 1728700) (lf 13691363466) (lf 13691363466)) (node (lf 8523341855) (lf 801730897383931940) (lf 8523341855) (lf 8523341855)) (lf 15638257863) (lf 3408215)) (node (node (lf 972861642219094152) (lf 1062937482385784844) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1679437) (lf 8707718983484380266544) (lf 1679437) (lf 1679437)) (lf 69826572574799) (lf 136349643374616)) (node (node (lf 31339370061833) (lf 104463134605326) (lf 31339370061833) (lf 31339370061833)) (lf 1080978823360118984) (lf 8121147447) (lf 113261912113206))) (node (node (node (lf 11074117765) (lf 138553498501216) (lf 11074117765) (lf 11074117765)) (node (lf 1499191) (lf 1044932980823097394) (lf 1499191) (lf 1499191)) (lf 1827023) (lf 3440927)) (node (node (lf 3288440841) (lf 720654014831771656) (lf 3288440841) (lf 3288440841)) (node (lf 175926222979120) (lf 8707800041680603316260) (lf 175926222979120) (lf 175926222979120)) (lf 136904835915945) (lf 3211625)) (node (node (lf 8191075032088930599054) (lf 846770197829599244) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8707800064226900869260) (lf 11945836594) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129856716849) (lf 7379508360984463310872)) (node (node (lf 1044931881915957384) (lf 738671706507608084) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1777875) (lf 113643491687329514818043960) (lf 138551887888456))) (node (node (node (lf 13356032135) (lf 8265069198701746569292) (lf 13356032135) (lf 13356032135)) (node (lf 66524816023607) (lf 12751994942) (lf 66524816023607) (lf 66524816023607)) (lf 942183) (lf 3391803)) (node (node (lf 99516071190661) (lf 90169080578056) (lf 99516071190661) (lf 99516071190661)) (node (lf 125358017388676) (lf 7231916403891613597738) (lf 125358017388676) (lf 125358017388676)) (lf 16040960235) (lf 3277173)) (node (node (lf 125906229469349) (lf 7010564465713276665868) (lf 125906229469349) (lf 125906229469349)) (node (lf 1712209) (lf 1062963873886077008) (lf 1712209) (lf 1712209)) (lf 1085498367919587536) (lf 138549069316126)) (node (node (lf 7315267597) (lf 9002812830075578630164) (lf 7315267597) (lf 7315267597)) (lf 794713) (lf 17114816755) (lf 139654083887216))) (node (node (node (lf 1006739467) (lf 950356288330924052) (lf 1006739467) (lf 1006739467)) (node (lf 1414197357364723738) (lf 6567806592340562624548) (lf 1414197357364723738) (lf 1414197357364723738)) (lf 6778560549) (lf 3424585)) (node (node (lf 12282159239) (lf 6493920523659648335884) (lf 12282159239) (lf 12282159239)) (node (lf 128106595147913) (lf 8707746001783609655338) (lf 128106595147913) (lf 128106595147913)) (lf 8389501005) (lf 3408255)) (node (node (lf 26940786663461) (lf 114358605185036) (lf 26940786663461) (lf 26940786663461)) (node (lf 7583965261) (lf 134154378182736) (lf 7583965261) (lf 7583965261)) (lf 8389566517) (lf 1687630)) (node (node (lf 1466419) (lf 90170691354660) (lf 1466419) (lf 1466419)) (lf 1007709) (lf 1139544861982818492) (lf 139649252048936)))) (node (node (node (node (lf 872488965) (lf 123158724870216) (lf 872488965) (lf 872488965)) (node (lf 103915996995749) (lf 1062942981286101034) (lf 103915996995749) (lf 103915996995749)) (lf 8389402717) (lf 3375377)) (node (node (lf 5301854223) (lf 14966833214) (lf 5301854223) (lf 5301854223)) (node (lf 140200686117023) (lf 97867541135396) (lf 140200686117023) (lf 140200686117023)) (lf 16577781927) (lf 3391835)) (node (node (lf 253979) (lf 6493992581253686394892) (lf 253979) (lf 253979)) (node (lf 59928551661581) (lf 8560226095687728234544) (lf 59928551661581) (lf 59928551661581)) (lf 140203907735759) (lf 92369177608216)) (node (node (lf 97318121824421) (lf 765699907515662356) (lf 97318121824421) (lf 97318121824421)) (lf 1990867) (lf 16712130791) (lf 139650191573046))) (node (node (node (lf 13221798021) (lf 139654620758136) (lf 13221798021) (lf 13221798021)) (node (lf 93696104730989123407855638) (lf 114359947362360) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 12986944728738600517712) (lf 3178789)) (node (node (lf 1225023082331226120) (lf 765699906710355976) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 106115557105825) (lf 134151425392676) (lf 106115557105825) (lf 106115557105825)) (lf 136905372803273) (lf 3178861)) (node (node (lf 8191210140077751713934) (lf 8707628891700623392780) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 61028331806735) (lf 8707718984583891894322) (lf 61028331806735) (lf 61028331806735)) (lf 62129454063665) (lf 8265042148516679974936)) (node (node (lf 1917099) (lf 6494019607249497178132) (lf 1917099) (lf 1917099)) (lf 1777815) (lf 136905708437736) (lf 131955086458956))) (node (node (node (lf 4899282953) (lf 950340894631034892) (lf 4899282953) (lf 4899282953)) (node (lf 35737953542169) (lf 1098992669026058320) (lf 35737953542169) (lf 35737953542169)) (lf 1990885) (lf 3440961)) (node (node (lf 98966248267908) (lf 96766150443016) (lf 98966248267908) (lf 98966248267908)) (node (lf 13893181639) (lf 801734195918815274) (lf 13893181639) (lf 13893181639)) (lf 16846282987) (lf 3449251)) (node (node (lf 125356406513796) (lf 1098955282677432332) (lf 125356406513796) (lf 125356406513796)) (node (lf 5436465229) (lf 15973449838) (lf 5436465229) (lf 5436465229)) (lf 7852679219) (lf 100066832859176)) (node (node (lf 401449) (lf 1098959680723943444) (lf 401449) (lf 401449)) (lf 8120967257) (lf 1711436586065756252) (lf 92369580261406))) (node (node (node (lf 10403029131) (lf 116012436684880) (lf 10403029131) (lf 10403029131)) (node (lf 138551351550132) (lf 7674611236765148987428) (lf 138551351550132) (lf 138551351550132)) (lf 15638241445) (lf 3457357)) (node (node (lf 10330428896601853558792) (lf 8707529812508821061644) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 128107132035209) (lf 134151828045866) (lf 128107132035209) (lf 128107132035209)) (lf 139104127639757) (lf 3539327)) (node (node (lf 31339370061863) (lf 134149814779916) (lf 31339370061863) (lf 31339370061863)) (lf 7584096337) (lf 139104664576181) (lf 2064508)) (node (node (lf 100067639189650) (lf 11007164452) (lf 100067639189650) (lf 100067639189650)) (lf 1007643) (lf 14093884494345342271550) (lf 100067638165556)))) (node (node (node (node (lf 2483134469) (lf 139651399532616) (lf 2483134469) (lf 2483134469)) (node (lf 134702322573477) (lf 96767761121328) (lf 134702322573477) (lf 134702322573477)) (lf 15101305037) (lf 3375385)) (node (node (lf 113259295359110) (lf 1062965524495695952) (lf 113259295359110) (lf 113259295359110)) (node (lf 139650863194270) (lf 1098968476816965668) (lf 139650863194270) (lf 139650863194270)) (lf 66528037642313) (lf 3408225)) (node (node (lf 10551960965571011592206) (lf 7010501415318493364236) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 114912724082885) (lf 8707908134668730171440) (lf 114912724082885) (lf 114912724082885)) (lf 1080995317913796814) (lf 100065759117336)) (node (node (lf 128104984289447) (lf 103364831641620) (lf 128104984289447) (lf 128104984289447)) (lf 1531274456746983444) (lf 17114783975) (lf 131954281152576))) (node (node (node (lf 2617368583) (lf 9150449851752004452406) (lf 2617368583) (lf 2617368583)) (node (lf 1107989974220161174) (lf 1310776) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1585320401457315920) (lf 3309863)) (node (node (lf 10403094675) (lf 103364831543304) (lf 10403094675) (lf 10403094675)) (node (lf 106115624206496) (lf 96768163708966) (lf 106115624206496) (lf 106115624206496)) (lf 9150666052579048063144) (lf 3342703)) (node (node (lf 123708011454617) (lf 846773496364531724) (lf 123708011454617) (lf 123708011454617)) (node (lf 100949364644900102929432590) (lf 1540152) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507192107241) (lf 100066161770526)) (node (node (lf 3288686629) (lf 9002776801278559600660) (lf 3288686629) (lf 3288686629)) (lf 1827015) (lf 136905574121688) (lf 131955220676686))) (node (node (node (lf 110511187370119) (lf 950363984375562252) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737953443865) (lf 1099008062188847212) (lf 35737953443865) (lf 35737953443865)) (lf 133056612319460) (lf 3178821)) (node (node (lf 3691241495) (lf 104462731952136) (lf 3691241495) (lf 3691241495)) (node (lf 44535120437257) (lf 1062942977796014122) (lf 44535120437257) (lf 44535120437257)) (lf 15772246187) (lf 3219847)) (node (node (lf 1324114368224616454) (lf 12617613324) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 62128917192783) (lf 114361960628286) (lf 62128917192783) (lf 62128917192783)) (lf 9224480056519836713138) (lf 113260972589096)) (node (node (lf 925745) (lf 104463537258516) (lf 925745) (lf 925745)) (lf 8120901657) (lf 139105067180221) (lf 123155906297886))) (node (node (node (lf 11476787339) (lf 1062972118612672548) (lf 11476787339) (lf 11476787339)) (node (lf 4362592311) (lf 792723698129174564) (lf 4362592311) (lf 4362592311)) (lf 16443547845) (lf 3440975)) (node (node (lf 10330573028832560988168) (lf 747685508469276684) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8560262142083443769480) (lf 97868346441776) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104127590605) (lf 98966247473176)) (node (node (lf 57728185999399) (lf 765699907113009166) (lf 57728185999399) (lf 57728185999399)) (lf 123709085573321) (lf 139104664461493) (lf 113261777895476)) (node (node (lf 133053122240658) (lf 91270202982438) (lf 133053122240658) (lf 133053122240658)) (lf 1810635) (lf 1148555359906676926) (lf 105565330604086))))))
set_option maxRecDepth 524288 in
private def p17996 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19aa645c42d0282111a630c42b18c1322616982e8990f0fac2dc4c858b7a123c1e54c838b2a16e2602c42b18091a2e02980fe8c4b1314312465d8d4e1a2a30dc65d0c3519ee376867a990300940444c7f884231f6216813b07ca111a080cc7d0a7503de08083a501ed31f660586c098f7188c32b46c78d921b1a63cc3b7079216e263bc42309fa179a63ac597095a16d2639c4230bcd31c625085b098df10c42ca85fc8d4b196435386a50e612f262e2858d18d91b8e2158bc8847b16b411e86e2978f0a0406c82a9178e2fda636c28f022710a40894c5f98be16b2635c05518d3127c1744c67860a103a626c425082e170c626423d8dca1b4a11dc23b079208f2621cc430b55044e089812098cb1684629c43118a5318e2b383a0980716341418c0298c304845e382ac978b2f141554c1588060fec60a4c5f89521b4a5eac42507ae105c5ea464f8dca193a62ec2c507391916376864498b7302c368468d8dda1a341d64c598b36167c22f4c57885a0e241f084428cb7197432d4c558de61a06364868098a717242fe4c5180aa03fa41dc58f049620ea627c4250b1e171c1468c4d8be6303421d4c4b84fe0aa2624c3db093e16c2623c4910981311603d801298870e9c1744c418b3216e261fc5c3180d30f620f8387088530ee258845f09e617342f34c2788ee054a315c6550cb21bb4353862b0d4a309c09040cd819a004a602cc0501b21aa409086358cba18d2323c6d70c8d30e635086238dae188a61bc5970b26117a5e4cbc90241302637286e30bb130061438c0118112f165e286ea854f19541534c3588620a5c098840d0bf930ce1a1851e981f17442e7845e8c6718cc60782aa9863037c5fb4c2f882e109432a869d0dc20aac21e85350bb130b6238850098571a9c3524bb5899e14fc5da4c29818207da036c0d917ed01ae035800700d92f4e2588bd2984f0e9421d4c25893616f2611c5750afa117a610c4730b0d307e2e285d6966307c45984c1d8a26145422f4c1b87d6043260cc249046d2f7e2148bde982f10cc1498c1581da04c25efc43b0d3a1bb431586eb17bd304e1f58bd08c9319743244c118e620aa43528c0f8d4e19625f0c3e7096e16f2343cbe10d0d303634e8c0b8dda1baa604c4290b220a1c2f94c078852164414885f2980b0f6421d4c038be6300637586ed17ff19541544bfd822e171421580df03e20a2c136864f0dca18b40904bdd885a2f725fdcb910bad2fe637286e297ef10ac140811702412fd634586a70dd2175a5f9c2eb17e31a1c5f7c6e50cd92fb62eb8beb97221cc25f4c1f104d92f6e1f58bda97cf0f3c1d084ab0e612f9621485c3178217cc5f1c6e317c31b9437746218d0e1b943104bdf82420eac2f94bdd87c62f2a5edc13917b3038c0864bd7891617ea5eac5d708762e465c886e297a7165421884ad08be174428985fa97a3039c0864bcf812e02da2b9c5730af2117a5e6c6a70c652f2e210844697930aa45e3c62b178b1bb432a4bc381ce168411f4bc18b86175a186c30d081d2efe08d8130977b01e45c04bbb8932125c1e54bb98b4217f2313c6a70c4d2ede23884be976b11c428141bb89aa01e40dd45078bc211e428340938102103a047c08f0012024a5d9c3e707952ec626a81b6975f12440cf84928c170ecc1da860a8d9b03041108ba68ccb01fc0dc46378d361992302c3450c6d16fe01a80d489b300d426c45b78b6e0ed42df40058c0a0012303c6070009190e36686df0d5d18a6019822302ad183636e86428bdf183431445e98bd210042f74bad809e0f2a367c48b09811af635e86ce8c7700bc0a844938092059a1a2c6dd0c75012e025834509260b62269c4d109a6103a0fdc4810ab2055c00581fa866b065c5d6815508a6115419a4bad800e00240b384590371192e32186dd0c952eae01b8b9789060b32001c17f04662e5c00181f2866b059c00681b8865f0cd41ff832e975300dc24181548107137c04181ba974f15640fe4ba5890215640fe800b02ad142622b81568a0b141422a8508974700fc0af4ba18c2e028e376862a8143028400680a2973f2e7c5d0884706ae212a5d0c36f06c6210a5cfc37506d20d7442847f5807a121c0af47f38fea159c3f9467180fe06f626a81bc8a43125426785208c1710b422085fb08120d1a304c6d90db6182430586710c4e0ba41d480fc898b1b2433844c3898a114c26148cd82f605bc4664b9d885a0f8c2234b9b885a0dec182834890c301e4044485f90be21841e54b998236004a5cbc48702c1136623f82ce89af136426b840e972b0fa40874b9387d20442255c69f09531b94343444d895611342544b918dca1a7a18cc30106312e3e09f874097170f84216837f17160ffc2214b8d885e0b5c182837906912e2e16b842d06fe0d225c4c42d0706107c2214b87860a0caa5c2c8bd116a08cc45d4b838aba07f25c0c4db03792dfe1f5811096fb10ac08b85c70246044e2f986330d4e1bd2085c113076e042a5bdc0810375132e24284cb0a2120fe28c809e907b11cc25e44f789ee13fe27f845e907707c411b4735878a0ed403182fc8e670f7c12a85ac8e6310941e784130875095e3988257107e092441e47318e6a1ccc122873084af095c126883a96f310941bb83d9087d10de1ec843680f701dc03d840e96ef00cc0ab4b75818207ea5b9c02d0115) (ReplayFast.packedGroup 6 0x240dc4d6d870211226a3c0791a8d192632486f69ad70e1c2244d6987c2111a6b3c58f197232526b2c37708792e1e27e8b8681af1bac34e40d381ae002c0694cbd8b2a17f465e86009ac700240334d6187c63102347c50f05a61a3a6afc4710b6d357624d81d30a79356e139857b0576355e6ab85e881f7032412480fa8d17098c3454d598c8a187a032c04500c9355e2a485b6859f00ac1674d5583ce0aea6a9c057016d3546354861b016d353e08b8ca29a9b166464182950b7a17f4300857d0916303a6a5c5fd0c02320c2de85d10b9e122c239845e99831cc414581170d3a028c6604bdf822e0a3c2e38bde9a9300bc0ab4d4788aa06e223cc4790b09351623c84cf08bd350e25d85bc9a83025c08f4ced822e33b258ac185161110de02984368a372c541cd89c88a33146c28c845e9a7f046c04c812e85b30b641e54b65858a2d92089c0df022519de04b8cc4863b0e7433b831c8633106418c8677073934f633c86f48cd32fe43344d3b8b2234e634886f09a6f01ec0444d3588fe0b22699c309066534c6615843a9a5f03940344d2d80ea0222695c0e7022134a616b834689ef13dc693c5cd0bcd13e61f9831a89e713e42794d2587920432691c4b91921348623f82cc9a3f025c0914d1d87d6346e25c85bc9a3312e42db4d17859a11ec1984d15809205aa689c5a9147534461e485bc970f0df45c34d0f8b2a16f2686c6ad0945342e2e48d098b2a17ea683c5911199341625a845e988719bc34c8c429a070fac0874d0189060b3a67fc3c9022133f6071811099f70a2c08b8cc099f3143c67bc33f067a0ea41fa811e99eb302c33d85c30a1e17c41d3833e99e7133c2814cf1853204c25f9c2c508322fcc1cf4c5f98be0e82677c50b0be133b61478ca299d732a42ea468f8852036c2c8868f0dea17c2674c6230d91339e1e4813099cb0b4c04b86c90cde0ba207cc0c901f2106c064856f0741338e1d480fe99c3168414c86028227045c0894cdb8b1a336a66fc5cd081d33762e185f099b7143c2f84cd9865600c41664397805a02220fac59d03ea0e5a66bc3f30be133562c685f099a700440684cd188b61602175c2eb17e32fc41ce4b8180fe2e0261cc6910d9318bc33f86c8980f0a4461c8c06999f138c29c4ccd8b8e332e2c685f2991f09546474cc981b6095407f4cc78b1a3132662c2d30675330e01582ca9887159c24f8c4298d311e4280409180ea0242627c3e3089530e637a8bcd02492fb61f1844297cf177c2074689981a10ea33bc6770d112f26209856d09552e3e1698c6896fb1634466c5c30be51fd627485388b130c141a345838b12115c2c141138b8e0a2c08946ed87ea0cea255c43909560e82310c5c90bfd03e631080f88dcb00dc24181568dbf028c34e843e8dbb17242fd46d786020ce236ac475059110de1288436808f03bc02383ca8d93109c61c46bf87d615d2315c41717d91096212862a8c130f7430446bb822e2f2235cc41317cd1ad61eb8c4e8d670a3c5be417982f22332355c1810fe91a9e09d8b8e824710ac091443f884a10fa19dc427067510f6212843c8be710a42f941278856049a08fc42b023d049621581248beb10a42fa45f1885217c22fcc4290bf10d062138340867f109c19f4339884e0ce219ec42706791a3e353868e88a31b7c22846078dbe181a330c6df0cc1187636f861c8d371b7c35c44cd8d92133233bc6c90ced1a4636b86908d331b5c36a46938dca1a4a33ac6e50ce91936376864c8ca7194c35f46978ca61aca333c6530ccd0b5634d82d48c271a6c30940058dba001234ac6dd0d75133635a84cc88a31aac22843f98d320fe2349c69707f10eb634983ac8d231a441d6468f8d2a0eb2334c68f07590b5633482d498db171c08b8c6c9983037c090c42b024110e62128438992706dc22e81b5002207f25ebc0e3026117de21485f68e67163c3994bcb88622f5a5dfc3eb19252e962198bbe8abf10c45e5421f843e2e920fdc21f03f50e5e1cb855e889310b42244447885a111a222c42d0889110e2168442869310bc1a4444b885a112a1a5c42f06950d1e2178346869b10bc1a646038862180a2fdc4310bf517fe21885fe997f039c5bf4135886604d2097c433025d04c62198130826710cc09945fd886217f2300c4310c0132be1f08cae98df17246374c65852a31925c4c3e1171130ee2dc85b718ea164c61d4cbd8ba2173c28a8bd3184616da09bc433026d30e608f83f5067510de06d83d9084a03fc61c843699770c141984cb998b616b2032c02500c932de02880fc996b036c11c4bd78b3e2f5a659c5c9177113ce2798c589533084c10a8a989963193c3164caf885a107c1c18444995b10b41f38389089532ae37486798d4e19e2654c65d0dd130f62168c3c97df0b4c18c82e717de19d2653c0e7021d15d62ca85b90b7a15d45e9443b884a10ea652c5c517a92f2606c8bc88da71b4c2d54ca388560364090453b86e214ea650c655055517362e685cb08bd19be36b866e98f70a9463d80fe993f13e4279845e993b108462b4c9b8aee15fc60e4c038852171c60146d18b621b44375c6ed08521bac2f94c99885a2f2a64bc5990af616e264ac5c708520a342c885f297bf2f7c1d283a30225324e2cc85bc992315ec2db425384a6323e2c785b0870b0e142a74bb988660a645dc4c8d8cf6)) (q (ReplayFast.packedGroup 6 0x69466f46df86ee1b7a6e1c0e31835370607682429b7f15ec6dec3eb190533ae20d8ceb07411fd61b787f49a0b12bc6824d4b87c616546a54dbb83be13ac29c4db387ca157a6d6cc0d192906b60b581ac95ff00bc57f4d1580f206d266fc477112700bc0aa485f877e0f041e183b11126217a62cc885039e2232619c477034e00a40aa494f8342253a5cfc4590a05224e0e88892929f124402281689023025c40847e3886210cc4a787e305162032265c33709952d3e39d8bdf0ef12cde0138068966701140b34b2d808a2c2e24881668227164408946058c0a2a92580c03d12b52b9e0ce804515cb12540b34ad9807a058255cc48509492a9601f895a939f1fbc14787d692b712240af494f88660bd221fc3cf087d23462168433028d232e25288c98d2e1902425c4950925210e1f28446907f0fac2de4715841e2a921a4c04f00920d222f6c4cf092a1504619435987ca04fc0864091804a02421a9c353108e0d6442845ad841e081453e436b86d6083c1028a9286d72a741048b2a86cb0dac1b2437186aa0d6c422436586be0dc4421435386a60d944254585935227dc1078a3e8ab7108c66f431d87a20c7203ec0bf00fa004a27fc93f1502074458544798b1a16b2125c24b030e05ec0c988c88497092c0c6817511a108ae1158b0c84972cb4465422b954e072c4af42218496088415d408b8016022a110c22118a6167c2cd85c90bfe08ac27f808f049608ac23e8b01129e2a9a115c22b049617242ff8c650bd215fc24084791b62156c4e7422198a6166c2e485ff183a08840f545198a32161449781c7123916160e487148a33257455181c515cd0886629859b18de092c2e485ff18b2133c2f685e90b0a108c2108403183a146411583c507920ed46328391044207ec0d181a51571088615e808f09b6133c56c89cf011e0e4426d84cf044207fc008883f026e050c0878063173e256c57281c9169d2b6600781ff139d2ae617f8b9f166508ae2e485ff15b2092c6d88ab8829f053c2bf822a95ff11f40aa44ab879e12aa56cc24b16952ae61338ae8956b186c3544a91827204c236fccfb079e1b7a537c37b0885253e4af894d838a2ba23fec13f19311f9624081528e2b07445394479849631bc047842308f1092e637827304961ff455a81f11b662bfc4a6824b156a36b415b8c6504e6156c629859f0b360eec2e485ff18de10c43f282350e2a36c45378dc1011e108c03d894e94df167c2cd83c91572345409b811b129e24ac0e581cf14de36ec56d494f811e022401784ff0e3d1f961dd85c908621f944a78bbd15b11f960df81c3152236ec59b47158e2a1f926d9caff04962ad46d682b718ca09cc2ad8c5307760f241da85c90bfe31bc21881391b6637046de894f929e2b640e78db50bca2cda38ac24905161c526dec28b0e991f9614587e484972ad46d682b704e6314c1dd83c9076a17242ff84311b7e04e46d9824b161236f46d8892d037e070c48d8dbb12a936f60e081cb039e36f46dd8aa09b83070c0e08dab1b7625426d9c08f084601ec0448025005a043a3ecc1cf15d5092e12585c90bfe36c46d9828b0fb136fe1398c650e3a25326decdb115bd36ee267847d18b125365a08aff18ca09cc2ad8b01129a099c571494d95ae06fc0e181c1151e2cac6d1894c960317246d885fe95ff36b415b8c6504e6156c2e485ff15fe36c45804aff98ca09cc6d682b7156a156c588823115fd36e603d83969b6f2bfc5848207040a080c59489c91afe2a32580caf91602099c5644ab598ca1d9a559c9251566073c5454927951a249c0e78ab49b5b36b42e485ff1b62293c1338a1a9b6b020c26d8b7b96f6103a6d9caed162206fc0e181c115562d846d189649b63136c0db405d80c201740094daf849628fa596c18114c92a560d18150939f273c54a81c7038a254254aca93039224624e7cadb14de0744495471f8e3e273c57d81bf1525273e0e181c714f9272e00880d48e3f2b6c56381cd14dd1c7638f825504961c7238fc71f04ba1fda4d6c9cb139e2a5410989ac939f084410789ce93972cb44e58215151d36ae6d58919037e24ea6d6cc6504e6156c5194dab838a070453e4da992562b1c0e58a6e9b4f11f40a94d3d805a035268ac4951a29316e0188090973318bc21582d30d210fce1f983388abb0c04287831b1a7a17c22adc1f90aba156c2fe45ad8b5a316c2f840eb81d204d409980eb1731369662c86009b4700bc6b94da180ea027a6cfc3d908752c7658e80af12dd0bf61db83c705f936760e68a749b3711742c24c4d8b223132074c11901d204c227fc4cf09fd36660e581d1138d365e012808a9b2b0c0419e447998a617242cd85eb08f217b26c9c0db01b21cfa6c8c58f0b1a1e5a673cce7088e363e1da83b71869339e2018401052e339c6c6c2970bf935ae20f8d6a875b13141d64d8b89d217142ec4d8987c20e242254ca588ba140a18ec419058a0c722b4c56919492fd65fa83a09b0f1b9c60f4d8589de1762420c58f0b1a21026c1c1bf039a2b9a6c0c1c7161535fe0198d7d8902055a17ac28d051e1f6a176c2f505da0f2a247c48f091a0f2a6bdc36717e51cde1e783d507a21cda6bac413079e35d26bcc4131aef0ddc06b4d758b22035e06b84388a4314842a94d7388fa055a1cfc2c5073d35c66548bc09973170c65c85f29adf) (ReplayFast.packedGroup 6 0x19e02180670012027a16cc4ff05b10ba61d283a905d1257633d8c0b02490af614982bc927f085c72481fd00222bba0bdca7f153605ec533491d935e083454f44ff923a13fc0e5895c923b07440e6893e85b32a8c48e84fe84b32eec16c42578546096412b42398b2208e226ec4dd036d180e0718139172510f620a836d08790d064f28b49041e2ada19ec5a10c05049619f833d074e335a091c12502460ea41d583f507ee0d0462a85f89c93002c00481b908ba07f26a9c01708c60c5c67bc2e1058d03be077823e999f19ec0518cce83c307846a946ed812e028c33d86ed04fa18042858cf69c8f105c719439f87a20e7a621c3d1188536de1008db685d70f441754bef86a22fba722c3a70bf1390e20b8ccb1c2133be2ac858685a30b441d38cef0699048608b8c0b0146171c0904e41812e209a08fc097023e0cf270bce170d5138fe2408586848b0914600491d839e247271ec5970b7938ee2e185d88ca315845e045f78bee0e9c32848319062143c41340ff80a6094407f46ed8cf6028c04b812502460ea437642fd80c60fa417e810e8be7036413085f29c730ccc1978305072538de20b8bc0808f011c0344e3580be2e525c8cb910bb1384e1828e13069938ce2e284eb0bb10df6182837d0661319e2178c6699f3025c67c4e318cc21aba667c09719ed14e60ef853886f30c141bc8d290662142c6674e2f89d638b60ef853c9c57159c2d54d29860a0de46944c458b420a5430043bd877a03946224cff876a33fa129c4a104a5326e287879c98ef172463b8c9b0bf5166e2cd85fc9797002c22b81fc907b0aac32a8c0b1b9d12f65e584bd107a179a690c0351a4138a60e88a22884b10941554d3184c21bf2329c6530c8114ee24f853a8cb334c432c46d18b1a1b42713c03302a10a1606f82850249389621282a88abf157c1da8c5298ef172463b462585a60d4417340fd81fa1894644411f8d0618d408f4c0585163012711c4590a011a1e5be868718c538862718dc90392073c5644b6988362da2602c417180932c6658826e9c3f127c3824e1d8036053268bc7af058a1eea196cd170659386e08b86329c33298c52e85a9147d385e32d82aa9a3f07941554c1f8836159c60f4985822e347a305c0a11309145e04b859e868f182c28b838107fe10041a383c50bf538561eb8e1098c7106c6314e138772103a222c37b0889384620b843a9c1f0a8c396c27714950966127825904c21cb223dc2c507a610641ce42c988f60b22706c5c9053617f22bfc0e700c62e521edc57f0aee117a172c3db08320b141ce85a905c9382e1f0837f088538260f282ae8cef025c180841d0856045c14085c50d26048a30bc369060219da05bc617016d381e23d847105f1381632b82ac9c070dbc04384ed0635182e28b83811ada182c2214dff885637fa700c5a10bf537fe1808097023e1a4e349862c96d303245b44dfd837e2a9a25ec47109791b8e12780df0dc5328e20e8ca29bf707541574df98ace175a02cc05901fd2f1e1308bc69bef2ccc0884c5f87a6317a6fac1a3112537ce121823b0b3a07f2680c0371a0137c62a085fa89870bdc2614d73806635ca0b1c0c103f901360b18165009a2eea6f7c4ed03be021c4a34ca588ae3292631c3d318c537b61da83b7047d1bae3758c3314b12d9e2e18b669bd71bac51d458188aa11742c048938902224a375c9a501ea230a0d5c1ab0dd606c26f4c0d91a81379e10189cc9b3716843004b6796ce2df21d8c3b1081d26462b389909b0b163433a4ccb9722307a651c5c51b0931861478ccc97ff13bc043831a86970d2c1a682d707291bae022816a8d8711546cd467581b231b204ec00700120272273c2890dd6028c60584e68be7045c1408c6089f31b043618c0b0cea17cc1f784f88dd709845ff46cb8b1a0a241568c610caa0fdc37544e78512332c1fb8ca289cb139c27284508b630f7c13085b08b3f045c140859e8cf319e43654aef837211540ab453989da14e24a4c949073623ba567cacf039e07045774acf962607245674de5875e0ef40864d25876a3492475c8f711d6073447747d983821f626f1c043004a01a26f0c6ef0c9e09b26efc4190d252fc65f882e49bbb143c2fb8c551b29376e1418dda97cb16341448be49bb7163420c856717c93766141827f0f2d0e7e20c839e9b1710746c540f987aa03e2345c3df0d1535ee1e88d7a980f037c6034bc987ae2f225f9c3d117e5375e2b7862a86a70d941a9437186be0dc2255c41309551c5610987149b0306fc6c04c8f87be323a664c3df1991374e1398dd280cb06740324a6f883e29ba548c0e315212a560148a949bab01fc0da4d7f87c6320a678c0ed19e11ff61f287fc99cf04f46734229845235fa5f6c42117d9373e2e3828319952f3607383588ca3143c1f985f48c6709b4328864f179a1bbc6e7459f8c66048a2cdc59f0b36303c60e85fe847b163411e8bc09ba715ec2f44bf58782103a5b4c56f17e92d9e3778bf90ba915761aa855c93670f8c46ac41f088d234e2ca883e8a532d9c58b852916d1092e4d689d7040626ca0c2c1a302a905e612588d502f229a40c288d29ba30bf45c94dcf822e048614785f3075604826e6cdcb15be07345644dcb837e071c5824d1f851e347a6e4c93d12aa070c49648d58496235454381731579371e1f58c969b8b))) (q (q (ReplayFast.packedGroup 6 0x28420cdc61113d200dc2418ba902da064c16d84e3094627e40cb819b1cde282c50a8e6d0a6616a4508844d0c521ac44cb8613003203d44bf44a38c2227a401b848302ae08045d4816d03260b6c01e84a3132e006407a805b0c1e1c6c506821714211c6e05e8c34894718444f484830945064e30889e903262eac50944a38c5228420c9c1930c2227a438d81a5142a065c4fc84870946118c0b684e3142222dc17082c3141e230c0fd8a190e5e16a40198a49094e24043578d138cc22e5a461c22311851c6e0c9861113d2138c5d48a130e36285423b8e6319be055448480331187089473d89968e3718444f4871b006605441118a108e37128c45b861113d22ea450982e109c6265c38d890911861f9450c872f932e22dc507810b01ea084c39748c3844a39ea38dcba91426224c73d4193894622dc30889e909c639bc5058e6d005e28444618cdf1752054450a8a1304460b840c98997141e042c07a871a918718444f484e31cde39b40178a0b142239c450c84a3116e05b44618629044611dc2418a1514260b842998b970c6e1ac4689844c972f00741df830f01aa00445b948c38c2227a42718e6f1cda00bc4cb88c3172e284a461c61113d2138c7378e6d005e28447388e7a894718444f484e3005230cc50a84631afa39bc5058e6d0a6628447388a191aa605b40cc89f9141e121c2d484a30d5a0d145d188c29aa700a47388a19175205446a98a129afb18444f4802909c62a540c281a30902120c50c8a13188e24246a9c2231cf934de0068088988f39540444a5f861e0b1a52cc5dd0bc634da503c19f188d2696187808e92ff016c01d88c39a5a25fa308c1c7143508be4f781c7141d07ee3f28229090235f46a4816d002a00dc01486111cde230c73181971aa6285c4d28a5f14b237ac5038071090e00f402d860f068a001456c80bd045e07ec5184d538392265c5098a15141e27e41708d5301ea00f4333861500b518460b688e91cda243c48588a71cc6065c235890d11fe241c1708487007a03d402d86110c2a291e3308697058e13b42524909948e242273fc39b14a536062438d809cfb0e6c4cb48c39186072445b418580520612524c2290c52088c230847d149139ee1cd8a189cf323242534a51810e1c1a524ce63002e00cc524815102da065c3fa81c914b2294452f8a07090e129c3578661010e0b1a3faca17142a284c4fc8d5305c2121c3fa4e77810e1ee252fca5905c22942524c0331cee297c523847d02aa069451a8a450b52292252fc62908ee11f452f4e77839239dc50c862908ee2854689c5a9141d297e52f8d1314b1291e5238e778392284273ace75120206fc47e4e75839607044f44e73811e244c51381c1143539c61128d7c9cdf39bc0e781c9141539be50b81c1144539b6481890f03862402156c05504c20dd424f82ad0cae19bc31182e985d23142092c6350dee18c434080970a1e04926a1c3e70b32350a735cbaf0b6d39a62d0824299430a240908ca09547037c2c882911545399e169835d067d2ffe1808bfe9897093c6254cb98ace163465c45cb8b9607d2711ccab0bb138761f1813d0895381609e8c989b07042c69282f7107d32fe2db8c87093632fa67bc37301ad1b2e06c82610d950f1e3118e0485ff0f9c17f43bf88ca33da177c3bf07660f1c1dc848f03520bbc2604d8182be232425141f3840e07ca6aec59907d62efc2dc847319dd2e4e0318b92997f349467f80c500a22fca62fc56d04ba317a5bdc08309aa2dea656c2731ba616dc16084e31ab92ece1018b38973306a40854acb81c604ba551cb99024d1f6e140827f0fb51f763ee89ea94db072453647ff88a6388a3eeca0b038a240a236c46d1c390ef63ee828b0ffd038607083bc808f32fc0738c1b004e16641f2842d173a347465683fd008d17ee26e8db10bf52a0626084bf0b322eca539ca731b0636045654a7395022a8c0e18a729ccb2cfc5538171158901ee044808f084601ea0ffc29303fd2a6615882b51495274e4e98a991679398e0d28c269cc30da416282ea976f04ec5db464b87d6350a132c12d014107ce132864b03e51fd671884a68daf143c1b185c30fea1b041d3c67b18161b5c1d385f09cbf166411f4e5d81ce08fa72dc255189101f61da807c8c67045c14786329ac30fac0738599085a358409f8bcd10862edc41f8cbf0d9a0ff41768473091e09040d084c09bc307c46f08c94998f0f5c6634e538cb20aaa215c42b0d2219fa027c04f02cd32de0628cb69b9f105c1ec86591ca51a261eb86891b9d017e072805f172530061268c009abf071c57444fb89f6117a2bec57d1abd39662ca86009caf11d41664bb787ca112a302c549176d0536302814c9cab0034004806883e7155c0f94c5b88ce053261ac23318690bee62d809105f5293e5258a4f0562289a729c24d189531461ee8c509bbb0a5c1104a29933a30a45144843827e210a697c10d1a5e042a1aac3551bb93946728820f04122cba728c9d904062742519c9a9041228ca727c8dd05c22d32726c30b06992ad60078011013d10f61b68087087a02d655a80b4986b0d143068ad9089e07ca5f3c13901c6165461a407d82220434021802700f90e661cc80d48bcb17945f34e4b8ab207e266bc11701be0a2c0934a9b88c6121c17185310949279623286ab135f0b1c27fc6610c79) (ReplayFast.packedGroup 6 0x9665d6825888d30f44162835105a62fc2227c2c512c11136120843783422cb21e3c423170d0efe07386cd04810b6e0738df68597165c25685bc845f08943f241e98b2e164c0f441fb87921cd403184d9172907a62aa8d450aa5066e0f38d1d1a3212e42cb82290355064e22d85a303fa08fa0c3c0c9049228a20b0c01d077d057606d824d01ff0f1c62840f59582061c55d404b809604da065c2c517dd02de01a82ca811b036c07f407586da10da02dc4191cc100de04b8ccf016d008613f8b308033381c2aa400588e214fc28040038c2227dc0028a5302ba000c0e18611144e00dc2418157042e2ea40b68e710c5207240c281a5032e006402d808d114e241c486891111d2241401088fe80b7295451b8a2d14ae238c4d08a03004308cc2d480f5017a07ca00ccba9032e06942418185006e055c10b820102da39c431484c90042268c52d8a2f118228e450280f5003202f4234871b007a08cc35b860f03e6016c1ba83690ace13c2010cba9032e120c0c2803702ae085c100816d1ce218a40e4853100421cbc3fa899513fa27fc171844d01ea006405e86af0c3a032a010c53108c605b42438021117a231445d85a900ea3432010c0211535057600280030386138c4848a41144228d42418ba9030a35240b681a5032e22fc5228a01090e00f40468a4305c62a6c35686b1068a184c0b08233145608744cf80eb81ea006402d408d864a023a00ac487002900ee24284a500431ab41a286aa802b12944648ba2800b18444fb80051496000c0e48021121a00bc00a8223011900560178e71002a296a010ca4b000607240e184e308ee18a40108e6d11d2398c112803a804311dc314802f19be39c40d28020802b0e6c4d14005949611ac00181c90992070c308800505b60b8400a80eb10e621d44f588fd116600b40448d2d002239544bd816d0e5e00fc243815f0c7a11440ae822714b209ea0aec9f50aae035410c89ec81d700cc11180eb011a240a075c22300662a54453808d9396022200ac00505c20b6c52580030392070c3088015132622c44ce88e91332068c0148a951bea01ac0348d2f042e269c692804501ca0fac4cd85a9132a09040bf82330fe101d61a2816d0e5e121c119815c802b184400a89f680e7349441f4015800a0b8400181c309c600540fd839b144a2a544624015800a0b8416d8a4b000607240e18225073628944628911034600a462340059496000c0e481c30c22001400a89eb120600bc31d8e7104460086512839b133100560028a4b000622bc0e4802100e6054454a8153000e229c2298167002a23fa039c223044a23a401dc39b12210086017863b1126088c24d81e9056238642db8d2d011e206c01080eb171a39043f0402193060e6c4bc40158302066a002ca4b08d6000c0e4861102da001400a801d004200ec397848700e623f44c9822f011234b4008897b1746190434b84a70b52035411389f480e700ec397848702da11ac0e481a31ce222f430688c5174616a473c403b82da11ac0e481c313d622e473881990c8628944fd8a1f0b52121c73c8ba2800b292c00181c903861844046844f090e00144f5890313f600bc0cc8e71143e22e451281930402084c103899900762872002c08d090e113c5258003039218443978005032e27fc47f802f1ce228240c982010426081c4ca89fd0077030406a40058c22000c0e181c91496023403a84870e5e00ec039844f02da11ac47e822f000a269416340058cbe199c00286150176016c07880f5132600b40688201044e064c4fa407580ea27dc243819711fe15c44be4075890e113c4f589031302190c4fd802f00ea01243068e71143e28940c98213040e266450e80c1002502360b68a4b08d6000c0e481c30c221c6404689eb1206190c017860d1ce2287c51285a90736129c4cc86af0446344a046c7190d7a05b4525846b0006072445781970fea23fc4be84a7005e01d4357808d0cc2297a457c61113ed1c660b68719149611ac00181c9038618445d188af0d5e1984163830f116a22dc0cb808f11f922de04788fe916b000c0e18a26915f05b423584a7115e27ac481802f1ce2287c2d48a24915f27dc3fac19713fe23fc2d4802f1ce22822397c72f116a065c459472f833a068c4f3471988d618f452386408d7b05b40cd80030392070c308860d0c86068c47e897b0cc70094696464393d6240c4c080291a59183645988a7115e15c60178d2c89470d14358861515b2129c12a805a8337121c170801d08d6279435584ed1195064e2d4846b003a06540c982c709de13b42b886430899064e33186370d7a1ac42b884eb0899000e50780031426064c30889e909c6066c2518a191422230c0a88153006600a423b8997116e374450a8213032a03d438c44a383f612044618155005e24220cdca1102da000c509846b03260b6c30889e909c6230c0cd81fb1cc62a540cb8a19142a22dc4fc85a9090e1fd4253839b12021abc4cb802f1a25066e30889e90006284c0c982db118605b42718e6f141639b40178e711432352423b8a150a6616a422686af0cc20e6c4cb8b97116e018c069400383260b6c30889e9090600dc5d4815702da0804507819b116e30cc0c28199142a282c4fc84630a66121c2528a110d5a39c410b83450c1a286450685570005066e507861113d200dc0cd8a191ce2)) (q (ReplayFast.packedGroup 6 0x444405407f852601fc1bb8115029e202208ac1151929053e21f857b0d461b1c65641158dea30ac21f407f852609f403f87f70223171c2c883cf1af101fe149807e812335d43b3407f84fa1d9c2e385911bc20fc41e78d7680eb01043b8406780820a4c13e858d00ce0f4c03a807f100a2a6464a80db04aa18342e386f11ace1b443fd86230c8e158424d84a104e608e411b87eb02b207bc0d78cb7045901fe13e8ccd181a2de203ac3d304fa333437a8c2b0de21a64020829300ea10fc3b8407586ee0dd44028725102e094c0718b930fd5019e2c6882f0b8e0f5c6bc4041809a0a4c14b827d00ce01d403f809107c2326408888391082208c419880b199a1bc434c83d304a61fb4020872901c62e4a020cccd0de21a641e982530c8e1bcc37785c70852036c12a8733191e08e411b86910ad6159424e804102be18f431f845109ca0b54181850d099a09ac6ef4111809a1dcc2e2809100fe01d4149829702222034412858f07a6106c2b384e919d6175406286e90dce197434c839d04a616ac39982c30fde126c17e872a822301d403f827d0836159c5b380fb89d21db2048c07f00ea019c026829704fa206440f8815199a1bbc5fc80911b162072048c27d00ce0a5c40f8075009a206466686f10c8e1a6414988010b2201fc3fe8e0508421c8c1e680db04aa18343998253046e1fe42b087e903de09cc2f485eb029e1344281407f80ce32bc3b5407580ce01d420f8caf173a206a03ac06700ea01fc40d883507c2381203fcbdd0eed01d6026841b0ee60a5c3bc829304fa01d44018d070dde2fe471940758b8e019c149827d09d21d9c3b587750b22313c1bf876f0dae0d542ae4067852e1de41498767009a1dcc64a86f10d321bbc5fc859100ea396c03f8d8b00cd01fe3bb8bdd0ee901d664a86f30d8e1bc433786990dde12a42c883d105260a5c13e807f0122169424f8c490b56158407d80e30ffa0f941ac8cfd018a01441ba839f00ea322420f8445105103ee24f87290e3a09cc2f4837509c638b2048c0910e4e2f74394409181c61ff441a8b9d1836107c062839f104501fe64a86f10d32164403f86fd0dde12a40718067073e03141ac407f87a2127c71540678eea26cc3b6405f8ed60b143b6404d80be04f46b58d89052e09f402680e3176e210c1ac87fd07ca11fc1a7838108060314088812f00a2009c0488043012a2ad459b809f01aa079c03f82c1044e088c2a98075010e019c06bc93d123606fc4964075904a2084343882280cf019c3b582c517e616a44b440679036209c1e8805b85a60b141808625191a0cea026c05f027a35ac6c48293052e01345ee8e05084235b41e686fd0eea1de43b3876b0eda36443b7842901b6015416282d3075a1892026c293052e09f402686fd0eea0f7c3bc87670eee095465c404d80be04f46b58d89173a0f8c62784030702019c06b856101f601d4026849b0eda016c3b5404d80be04f46c48b9d08060f8c627838100ce03ec03a83fd052610cc02680d7059610041ff8d6b0b7a0f242c9812f156a07fc08a816b056215142a5808f1baa138428c8c230fc905ae1608179044a38fa08acb850fcd03ee1f182cb027a2e7420182930bea12e40f381af079205ac024812e81af017c09e8b9d080636241f18c4f0702019c68c88c700eb01d4066c71700aa1fa203ac05300ae1c8a02fc77100be0a4c14b80750eea1de43b384130d6901d609c86fd05261d9c1ec829704fa036c3bc8591189a1ddc2098075030e03ec3b240759ba615ec27e8d190eda01d43a9405f833604543b880e305260a5c13e81f10eea1de41eb8d910b8e104c06b836106e60db43b7876b0eda2e3402f83e90c0602640868027019907c63b387751b5e1d920cdc1150526292c0cd82730dfa07c4404871d147d066e1498297048e2014416819b0e49091e13e864904fa091c0f885f68c931cac3948cc70e4d17de4058cc71011091e406819b106d07c63ba819b84aa28fa08ac1150ee1061e13e861f0c8a17dc3b2411594960454324876505261d9c0f8819b030e1bf20cdc2930ece0ac407183eb0222370c0cd802702a21d4c123814b03ae29fa324c2730eed0456149829704fa105c2e286491b86045411387790ece16dc2c884b7079e33dc3b5411585261d9c14982970c92370c13e877907d6038c08885c5192a1bbc5fc8e370ac216dc68c84b7166e010c0978765022a3782324c6fd04fa1d9c3248778874738441d188cc8c930f64626464386d62752320c183157d161e2db85930b0d189e28783a68c3b0a34306c5910c1a3252153c1e5050e168c15344c583da252a25ec5c909790fce1f18c9686b70b4c1ad850f07e63352174c055093e0dd462486d90db6131431382e88b9705c458145778aee172a15ec273057918562cc85f48c23171c2b8460f8012055a306c6490bef036c0f88c188beb0f8c68d459786c6165a2d1cc0b0cf6143c1b185f68b2f0a240914125850620f2091c50f024a025c0914571978a17d21aac0a706a9155e4558cc312cd154e60b80e3025e306c088804303362cda033c06b00ce12e4688812e8a7f025c55142cf87c60e2425b8be10b6e0f1416744c98b22037c34844a78532366a241c09706ba0b4c06c8ce918a111fe05b8cc3021511ae08b869319ad0bfe20f884285f30f7402a8ce4859f0be417f847f059d) (ReplayFast.packedGroup 6 0xa3c3688c2902c61adc06281070d9a167435c85b90ada1d32134c6fd04e6034c2e382b7056603244ef89d913920a3c35e87710e621ae434e8211040e19344da89d104e209a44e0893f09ca1422368c9c91b6e083c1098a8d043e2ca235ec0d3027a1af2138c211040e26d413881c1038623ec6d189e28d7b1be4064861d13b2272439f825d04b6077c3a687390c2a1d2a35bc7fd02721d2235ac963039a247a355c1d3124e07340e589748d2f114c668469394c20adc593435586aa3262346c3771aa22de205ac377016a2de2077c23b092a03ba045c011011503be0b281670b4203ba1cec9f1146e080c516419381d203b409a839d0326124a010c595004217f2072c0e51c691a1e3eb87e719821d8223cc3ef08f1017602e810a8ca7166464346498bae2a2456881c5128d0e8e6058c2b074518fe1018207156d088615882208c530acc11044459cde39b2099c5d702661114542461f822a07240e88a708c1b183430f8afd04062a2a30fc211040e29f2306cb0714fe082c57c45a9822e0a04712456f8776135c61b41e99a32079c0f485bc8ad70e0462742e787ba19bc3118ce305cd0e3e2298b9e8643108c198431f871e0644190831f076115a6001890f142e07144f944bf88ee069425f437386da0dca286caf312da071455743f788fa18a218dc3f507ee388c18d448f8b9e174460e8da485f334b40038da0835712e40d542579542081454b41458012334a010c76505f2123c2b580210b522ff431f8257052a051212bc7930ad21e420a2c5a1091e0084073823f1706003c2e4863f0b9e095c2c1850d04f6051217cc40d0042123c17c856b0b52173c2e4873d0e9215a43a68dbd1842234a2b5c0210802210c247c6fd0eca16a42e08186804300843b44473822e301222fc25d019215b44eb427788e631020a2cc45092a0aec2b5819702cd00863b285c9054609dc010860d0ade18fc2ca85cf0ba2101c218864903f22e0c0618b4b0532051430f865307c6123c22f46498b920a8c13b856f0c7e034c324447388e616f2329c595028a187c2398d7e8c932cd459f820513b918fe2e785950b9236f4610883e80430a8c01085c90e5918c6064870a8043008413e82a30ade352c0a4456f8b52172415182770b0615bc5ac40218b52172415182770ade00842c18b58804309f401085c91aba2f0a12bc0e702c608fa010c27d0b920a8c13b85cf081a07e414080210c7e18c412b8bd70e7d095e12b8a348c63172415182770b52173c0fc827d0042170432486310c7e172415182770b52095c2c1856f167918fe2e482a304ee16a42e781f904fa00842e0863f030e1c0231fc5c10b52172415182770b9e07e413e80210c7e19266eb88048c7f10045ce863182761f6a30fc5bd107e0f8c0a2460d8b92383a2d4c5c90eed0c561bd830519b232ea189c3130b52227a179c2f319850c4e18983148c0738c425245fb88ce05d424384a48a3311c42a384c085c30b8428c45f78a86133c28f45f58a9a16f2288c02d07310ec61d783b08913122455286530a2117c60e1892f0c5223b22f5ce211b92070456f45d99c422c122ebc5d70396073c0e08a788baf175449181bf126d17560e181cd1229172e0e581cf10f916ae1088bb28b530c5c44c40f78c3e03da28ec45308aa147218ac31511350dce1b98377108d154e1e88c5c856b0dbc1bb8844853f159c5b74265856a09940968553028e0d1c14f456b93a61c544d8821113b515961ac81468abb38e41ca4553856a07b229cc9491285035e06b853914fe0704538453983960714564451b9cea1f7223dc56708f50ef63ed83bc8a3300744f243bf883a0efa234c41908d114360738e688a0716842fd40678312019a026c4e500990016267800489cb085c72444e1884235b207ec3dd01f913461b18cf8899b10bc709449d86de14e2236c5f118aa399a212c117082e1092222c1d1038a2b42012c02510c110fe0e681cf11f90e4e28d8b2883230e3c46a839282f72a740e7891a81eb03d421f817b02ee05fc54340f5832203d40c1818b157906465338a65032229a221fc16f02ea172a21cc42304f50ffe0a9815108aa35ba08dcdd502350ff647988f9040e23c21dfc35717fd04ce4a28921039a25b208dc133023606d21d6c96f16da0744558439d81da37ca133ca4d1462099c50b435b87d604e467e43598842112403f83e502810d561da86dc867f19fc378835a8677163c06d868c82470d8c09142a7849a0a9a181c5c719b50bf65f185d885f30a5c54842c18ace0b0216dc5c70506143c2b842d595d22c340e18b548583175c5fc86d284d7025c2e3836303fd094e08b8de882f305e44d68207041624720a7c14f150629d40e0891e849706a40f5424787d6166460982db077e310211cc40d0bcd08b606c8dfe83ff18d437b86310d02143c1478e45067d07c62098bde83df0f8c61e419b81b634ec64a418787aa2da20bcc9ad049608141048a9e82d7101c20283ca829f053c0e581c51599053e4a081bf1261045648d892d038e2552088c0b50871024606c82f880ff10842214067842211b2026c21715dd01061498297009a010409e813900ce1dc203ac0a71319019e3b387790dfa1dcc6d68b78808301043b882970ef201343b9806704fa0a4c2e283770121019e026877300ce0a5c3bc4067852609f4033807500fe)))) (q (q (q (ReplayFast.packedGroup 6 0x1c32419c1a3034a20ca423c6711319211602b86fa8d1f171c347484199361e9241ecdd90f4a0a343c4483b8ed209fc3b348398ed220d614187789067393c5a9482f8ece20b613f815c889707943b4437187c2112a1b3c37110920d9c427482999421f12413c0970edd208e3a282c50e85208670f870e903f1d2c3a6849f0e8520763de82c50f61206e0e2895e90330a043b448178ace1e82376c6ed0ca9205620e8e3a901b03ec3db84ef0f9903ee07d84ed0f75062659f8aa71cca062457388dc84cf000c13342cd81060cac19880311a8e0b32160c58d0b860b023fcc7f91b15202e1f285b48fe32a344a587f10de91b460e586d090131c7413d48038b3a0544019810a9003074c527447f88fe25aa23dcca908f51fee101893a8ff3048437047f789de25d2379c6d31a7908de1068213046d113607385991a5635742268bbe89a309ac2878d4109a20eac34086f319b91a3e1ee868e8feb04fc1238d608fe306f40e88b268a3b356441d435f8a1e0d7a18ac51d06290f6e1ed8c9f0bcd1fbe1e985670741109614084248bab073c2ea42778b3209da265c52b09951fb60c08a9a83ff171c0ff403b830200ea070c3c301c10cee1ef833a855b079415647eb8192317a048c35d0121122619b84888b6b04ec5ec457183ca0a0c2b845478a8a2d4212fc25f1bf5016e1e8835100b5061e2e18186896331d42da84b10a8e349a167c1ef059d1a2e5d5832e8cf3166472e44f7884613da308c4bb03f6192a2d1c5a30ca916262878610862b107c18a43cb86f61622027c3cb1776013a27dcccb0e6112b624d8d7a894f36b439843a19ae20e82249c4a701da0a642d084ad092a124c27d8136895b168414c8dc083eb16dc25684b117a6303c0fa45b197f6384204dc3e31a1d004e69f809b00250a1e06d824d050e31ea250c28702b9127624e86791c0511062858354867f0dd419f866f02d50e0e250868b075616c20b5c3df00aa2e3a025c7e7053203b42d0838308822ee4253840d009605aa3f4c08712c50af609c8293057a0afc0f3819288970dfc225439186960e422bec2930af90cb6696832c85730a4c15c459b85260aea134c555065609a4198448f891e166a080c49f0a1e040418145bb89ba342221bc3eb0b76043c21b82428fcf33c42068bb88fb71f6c6b247dd80063022123cbbf09720fac165824689f710342fe4021852a0fac6a6802089eb13d427d46598af630ea2fac477090216ea115c22b03761f5a1afc35f12b915f6139857b18f215f21f7c24d050e0f6415483ef180115f62cc8c971ab615ec6e985b70576090c1f3857d140d046607682930b32090c72f8c17023204d415e82bf174e39aa1f7c3ef0cb104c609883c90bea0afa0f4c4b903d11f6e0f28e168e931084224470b81921c0a0c6c8dd154e06345a9461f83922ba207ac16f01e9045630f8adf022a071454e4641811634f22d5c6410c7e07342d546418406081c559418f831e2cbc54b8211167518fe48c8a7d039e2a4a0c7c63f1542082c5a441839b5636a206bc0d70c1a080c103870a82ef25cc106895082e31d24574416f82ee060c4a78171161205bc561417182e219020bbcaa1151a063c0bb88cf129e29aa0c1c7db11b6060c46b47db83122c523ebcae91bfa2c323b0cd6f02a9154e20c855285b30b6468a8a728e9307044af46f7842627d2284c6f70a111ce60da81b7001a004422c845d02ce07f411d400f801e001c06a473587d631040738c130d9a397a03cc07900251cce57c8a8f039a2caa377c003147514262848a7e8d6b1ad4377472f80061ccc3978a228e67000c50b472f837e27ca396cd15087f1cb421f89f30396243a396c9eb1c52240a324c041057d175e2eb8648825f06d46ea8081025d09c615f8107820e09c2395c1cf158d1ca639489bb15c2083456b47298e5226fc1028adc8e53084c10389b88e4f26dc0e788ec8e472b4c49c81cf15e9183e30781c10392271a307c8ef038623da2f5c1b7036a115430745d98bd61762083c1070e3b09cc3b2471b8b3231e4121471987362bc237ac6f515191926324871903a229b238cc917038e24a2377c6ef15051c5e27e808e8def373437b470b924a070453d46f794e2070c54e46438dee1c2c42d436b839a0dac6f3864284af394412b89b48e2b07344a8820312a91c2e38581cd1112080c446470b910a080c44046f798b21bdc43f81cf10f51bde10181d1111116b62b08c40841316b437b89c504122be237bc20f0406270a2d6ca7f0b5a26aa37acad5038a252a378c1d112951bbe58781c715991b9e00489ca8db701e45b945df8bbe2dea36cc105004e034236bc1cf11051b4e008800b01111b460e78a9c86830d043688211042626d2368c9d9042a2a8235ec117196233ea35bc08f12b11ad635a8aa9037e2baa35ac1c31b3918ce2408d488127024c0da46299b6e2b8c0df81c303822a845a38da312b116760148150880b2c7447143fb87f610142f345099b962b22272c9c513aa070c4dd42718c521de2134c0311cad041e1348139056e0acc139810704e2142439d85c7051e277c70d8205168109c62b0856d09ca09c41478b408a13041406282b30d721adc1478897112a2d8c46f85e30bba178411480af1b721ad2272c5c70ac215b4103863304e31d340ef81d70b6e1d2c25c8738820f04e45888b091b6e) (ReplayFast.packedGroup 6 0x1f3c273874a8177328c65583be8163106406540af83b63282056c3d30ace106c1d040ab883637e2054c41b0ace0f4c11e40a59a3a0f2468140758ae616da038c353109a214c1a8885480df1d9406486fc80cf030c0fb406586ca0d9a01fc00d1ac500f625c84b700d100ee27986dc800f001c69b4039871a153a017c4770d9d00961ba82b4804713742ff401f88961dca00ec8270e75006e241874a802f0f2c1d98a6e802b106402a80ca8003000400b80150a86133c00d886108fa2374280801f16a600740b6818102aa2b140038ae4803b000400a801b10c2237443f801d12be00fc43f830f0002005c00a801b10c223742a1847d099e140400f8b53007601bc562401f891612fa00ec86111ba0c3c1948dc515fe2d345a981971066119400e8161158a2cfc32f86370cce00f424384a28037005c0008189154e005400b800110fe006c46e803915d2206c5738ac5154e198c4c6801f16a6121c01184ff1745007e2a1824a80372a9c000801510fe01440178ac500ca2d440128ae91036006c1878329169a11bc16f82c70cbe0d14056898d003e2cfa012c0150ce206ec0124065954e005443f832712be253401ccbb1002900be553801b00a2005c00a800110fe12542fb8305005e0d240b3819f16a62cfc5d88ae9038a257c01186370c72316c033820f04062d644ee86cd166900be00a801710fe0c9c2f6802592be00e44c64015815621fc000801716aa00bc5a98015004a23740d1806517520cba032c1a30a8a07aa012c02f16a621fc000801716aa00544af88730002005c43f8b55005e2d4c00a895f1702187a00ac015108e2374573887c802b0094553846300ca237457381a3158a2ea45a681eb0a4615145a882dd002a0b52032c025154e0c3c01d8ac500e22d440328b3e80e30c3c192806f85c22d32032c03d090e1fb417186ad0d5e1ac41a286610c262b640b080eb04662d344ee8b35043a1b9201dc19710962634056854703d500be0008017005e257c5aa803b154e11dc0d2861f09b61d8201dc001002e00bc4af81d116a900be5aa8dc5154e00965de8d5e803f00f45258265169608d40ad4017800221fc1878b57004a007c43088dd002e2d4c0178ac5030200ec4af82e1169a00fe191885a8077121446e830f064e0ca45a88b4d1c9e14ac232860302c100be0008025003e218446e819715fe257c058806516a1005e0008025003e218446e847d16ae37140d2895f02aa2ea4037801700662d344ee802f158a00f401d863d02fa2c0201dc607073602f45ac821f166900be00f8025000237144af8baf0076263200fc02516ae21fc553802f16a601d4562801f131a19c457481c512be0c9c194802316a22d3431b852b05ba1ac42fd401f954e00bc5a98075158a05d4233802516ae21fc01f8aa50c7a1984011895f00de007c01c814d0402292c30380bb018e1b644ee402388ce0c3c193832916a22d34011807080eb2d5c0178b53090a2a9c2338025000221fc18780a515d207144af832706522d445a6852b00460b74163865f0c6e1a5435884cb094a263403a818c814b00bc5a98aa7004a2d5c0008671131a06ec041895f007206745998499069a01945a8833703161d7a032c54b03d500e605288dc805f2a9c0128b57000221fc1878549005e2b1401c8ae9038a257c193832916a22d34032824b11b90196237802302e600f416f89af12b500e600080250ce2263401c895f007715244478891014a02a446e8b51149606a417b851900d6130c0848103091a321201cc1bb004900be2388549111e22445d7819f092226345d88ae9038a257c1938b51015a2374177894f00ca039c540402596ae000443f8b550076009457481c9038e257c553802f1b8a37d40d1818516a6114c2308039166621f201ccb5516ae2d4c29285e916b20c3c0af8ac5015e00e401f8069131a34a46d0415f808a01940348169177e0e143f9402596aa0c3c0128c33030a0cd45a9845508c21204562866516b2263401f817f015f149424284c712b6360431e869b08a2158c278402596aa2a9c0e8802512bd00ee5ab8b55000221fc18788dd0156057c57481c912be37145a984630a4a00ec42380ae807737145a98ba9064a065c5a88ac505c600ea0afc8dd16aa131c000887f061e0cd4562817116a6118c2928181015e057c4af8dd510e505c6000887f1b8a06945d4832f0a9a07aa0afc32502be2d44244898c82bf00c469640ab96aa2a9c0e38ae903a202aa057c8dd05b22d32055cd1512bd01d60ce80431b4234a46f14001961a01d45a8817116a608ac05780ab10fe1f5c5868537061e0ca457f8b4d02da066423282dd158a121c25286ad0d5e0d14330815f00020b1a0b8c171045708ac0574171986602aa03ac0af10fe0c9c4af8b0d00ea02bc43f832702e22c323ebc0b312bd0b56331898c815f2d5458680ab015e073c4af40af804a0b52055c8dd161a02ac05742d99c9e0584718887481570b6446e8b0d005e02ac696898c85b3237416c87d7161921fe047895f010e1db225fc1a51cc612fc0aa8ba90af600cc5a68b59073627720b8c67102e102be057895e90fb2b140bfc17f167d211e0ca8b3e82fb05f459f47d78156211c3eb48758a4a2ae2439c0a51319218623e818480e30b74163406f80e201bc4238ae890b702c45a8418b83162cfa424c7ab00aa)) (q (ReplayFast.packedGroup 6 0x1d4408b8017104a1b8c3cb8017103a0f94047808712d602dc6618ca68123005c41287b103361f52044c1db0249012e3bc80370096108464e8e0b18fe02240f281890512048c0c6408998fe02bc3a5404b806e005c0258ddb0eed012e1f287bb0836159c3f78be5018a16d43a2403780961c8402587a50096022401b8017011e021c04887990133015416288ad198625aa048c41908423274705879f033e1e72044c04b0156204a01bc03700971dd437e801704c203ac04386b6806f203c00bc037002e0bfc3b44037883e005c1f28a6f187a31f439d803703ca209c2cf40378f7e076c28b4031984a024200dc96516be02cc5884017883e2e2400b83e303de110c5378447003604f408382b30062352c1a783e30df21c4c38487050e1a1c4428785c3012e333c23684d10dc2162c1f886510b7100c620f801707c6111c00d82b303de2e245378d4b020e04f4221834f0062012c01b808901321dfc3e2878f0e8e09241488b408133364c04c868f0ea21f545fe878681331e5c39f8097051e049a044c7bf0e961e0c4038249090500de0188c410b3215842de849b006e1dbc02a83dd05a6024464487510e9e19ac336850f0cf62fe40ba833880972e241f181ef14de107c221834f088e04f40838031009602243e2878f02261d1a044c1ef07c629bc20f8447027a0f74044805505a6077c0c5875102e61cfa044c7bf0f9e1d2c0b088068097015415982b71882166413b821b0b7a08ec24d84910982068401b81df11ad00de3df80910e9500c63d787a90f621d0c3d585c30a1e025c66784d1180e1b841f8878b0b5a2f0200dc7690dfa005c00d841f07c6110c2238141009607bc5c4801f105e1daa00dc275002e0f8c53781ef04f20fcc00d87030e121c4c386883d03ca162200dc279002e0fcc1f18a6f03de2e2441e8031006e079400d4037907a1e94420879d0f321e2421482d307ba171c06d85911a7217e200dc01b0f6205743cb401b8036128468f85a30f1d00c63cf87ab0f9e212440381db07ba0a1a00dc7990f520a9c3c540178036005c53783b31736107c1bd8449027a0c145c4809d0659006e37e8775002e107c5c4801b006209cc38e810704ba112464c834f076a034c064803701121b741108db109ca178422f40898192097404487bf0f8a015424f858d02b50226064856d04ba0f7c02a8773093e03f430483ab0b5d00de38e80c904ba1eac3d481df006e1ec411089c4806f097428781968063006c00b803700622e243b78ce706ba00fc3a7874b103e05ac33786c51c5d00fe169835d084e0f7c06c80970906024436485a70d2100c600b801b006e107c5c481a9007e00c40b4849f067e02443a8403f87be04f4224834f083600fc3df81710f8900fe2b3841b00aa109c169803f1886361a01fc56708360f7c3e7858d015a02a40798bc0806f2e243b5401b802e107c5c48d6b187a0e1c09e82b705660ed41db876b003617f430084090b9e145427a82688037041c00d87c300631d1c35d87c480370154083835d0346095400d858301a60a7c0af401b85660adc00d8243047e085c471806b007e32040d081b50a4204ca00dc7971b2219d439f4017883e2e2421682790062006c00b837b060a29bc2248565075e0ecc1da8b9b025a04a462985e50629006e01882791712006c3ce87990e061e843cf816d06ba05ac02a833f0ce61e942f78cb319921e2200dc03104f2107c5c480890282006c38687090df220842cb80b914b9006e044803104f22e241ac834f0282006c3d687cb0f821d3402a81e50b2e00dc22087d2803732641da82610132157c13e80bd055a006c3df40bd84c21eac3a187a90dda382204cc0bd03ca06ec365810081131bf401882791712030c04487cb03ca02643e98cb3105a1e4a061c41f17121eac3d682611c12195432b86450d32188c1c1875b018632cc25e878b04fe33240a6805102b207b40d740b9897a1c4a04cc5c703fd02261308089196620ec00f82ad054a1efc4038655084e0b4c19d408984c2031c0448375067e06ea044c2610f7e1f142c682e8806309e420f8c3d09fa0e1c6b583b30aca02e41e3837d173600c404c808881731da43ba86fd04c209e46b583870aca30f41da8b89022a32cc41d876b00aa02e43c78c7701b6332428e877e817302e413c411584c22e240618c030f8a02e61ae8055070e13f420f8b89059a076c08a83210656021416180b905ce186208ac30911b2320408a416d8f321c0c3d0879d0f3e05b43a0420190821e7a055c0ab0f4107fe3e588310ae106ee3d887130fa61f143e7816b04c219cc32d8e0883531f343e887d50f5e1c4419f87c283470d745a140f381e619a20cfc3010a1e12720c5c2531742062a0cdc47b183d06662e3826e832f0f7c2c687eb0ada11e2057c0af0f9d02ae3d285c301561b84605883916f9061605586e90cba0614631418d83ca20a20c5c363179d06263a882db0e8d04063a8874702021d0a0c2c0c51015060610d843682ff1d04089878882fb045c116417587da2f020b9c429033505c624f82c082db127c04841698f9e1d2c6c2870c82c3045c29f4127822e07fc093415f8f0a117c388415b8c12312208ac68b022905561358cec829b163c65a4109843208fa081c4e9102903ae6018824817b02f438640cb83da39ca063cc030f9d030e60187b0817b) (ReplayFast.packedGroup 6 0x23c053828f14a2113a035c0ad011a01ac08186e10242027439d406b80d6014c00b809d0e8a0acc0838505101a031a046c06b002e1edc04780bc806300c4169858b187101ae058808d015a014c159813f003600dc1f18017011e029c04380b701860e040f4828f00d602bc45440c38f520b141478960816f021c277841d0b860d5c18d822c8163027400d808d0e8601541ee809d0e860da400b808f1046021c058855707021d1a046c0ad0036027400b87a70e8a015406c808d01f21df2046c017006e014c00d87a707ba02743a282b3056e0f8c047828f022e353c316862f0c9e188c0cc81b3029e08946208d190f1a02343ae40ad80a6041c3bb40ab8f5e0f7400b87bb011e021c055401b803610a404e803707c602dc2e985c3018610740668c4f06e20d3c05681030dc2302c31387090e8e30fc075844d0f1d02b601b8371189e02b404e83e30e1a1d2c3df8301012e03ac226846b100d03ae6c182270b6e16e417b8cfe819b030c05b801b015a0274029813f0df21fe438640c3816e006c056809d006e014c00b87070e8a1edc09f8c4f06e20d3c3d980970a1e33d43608dba816f006c0568429013a00dc0298017016e030c6278b9d17ba0dc41a784110e9e1f343e18301012e143c6ca86810b8e045c1fc40c380a604fc0838710816f1c1c3fe87ba8167023c2828dee803700dc0598c4f069e0dc45ee801b015a027405b85c30186040c37080a30c4e33b43a340c3806e0274056801b01662f741b88c4f069e2e7420880b70b86030a05bc74f0f9a1f0c06c80b6818f0a3c5b040bd80a602743a582b3020e005c282880d051e1fa2059c0bd0036014c08380ad002e02ca061c74b02fa1efa059c08f0a0a02ca05ec053020e006c056809d0e9e1f3406c836f017a1f0c1bf8053020e1f3404e874f0566005c28280fb051e2d7205ec36f016f0c042878117023d006e05680170f6e006c1b880b70f65006e01b8053015a005c3db809d0e8a0f8c15b82b3016e1ecc5c582d706fe0bec147801a816f005c04e81550e8902962e380a50f190276029803707c6381400b808f013a024405380b7017314144068b6501661eba05bc03700a604f41f18b9d080638740208130814f34d436a85b6814b1eec40682fd1929027600b803700a60f8c702813d1b12015a03fc6d50592155202cc62304a2016203ac421085a22544b28b11039e07045b085df15d9015e282880d14c1014e02980a50f49014e052803704f22f74048805318fe1a9c02b817f0242194c05386850ac201fa02bc3f302fd014e02b80a50f3e00dc13c8bed01220f8c38185c700ea1dec30e87890b321c2c029879900aa12b42de4053869e0dfc04e8d430f3a1d641d3805304b603da03ac037012209e402b80a517ba05043cf8bed069e108400b842d07e61e2441e808f0b22021c0ef84ed09f221ac4b289750a7a04ac1c784d3093601d2053cbed085a2efc329859901ce0bc417b82ed0bc22e54288889d11460c5c43540a580ae024400b808f00bf021c0ed84c480af00dc13c8bed01220e0402b87a50f8a030c3898c7f01721d4202bc0c3006e09e45f68381193a2f74210809107c6015c38186a70f321e7432c86170ef619f433f80bd0952191c3c48553073e164414880df046d015e01b82790122030c02f8c7f018e2fb41c08c9d08420f8c00b876f0cb20b14053805100ae02f4141829d16b602dc69a8d01014a277c5b18aab042a1d52053c05b012e1cf414183d1058a02c402d8625014e19b433984a90cb6154c1cf82130549017e06380cd0dfe171c12287010c2a211402f40cd88420f8c32c40c7993a1daa061c03704f20244061827480bf2fb464e842107c6005c2cc8615096201ac69a805e818703c464e80171a46023c03580af010e22b205cc357012e0b3c05c40bd977e194c24d856108d102e63d886170d0618d430d828503c21e5c30a87628167021c3fb405f80be2382057c0f100a60332056c2cf006d024600b876c811326a473f8a62806f00dc3ba404b80961ff43e8404b802e1ee402587d10842041c3a4871d011e1c3c0698d691cee03243d68055058a229417988f4809709cc3e84037802e00dc025884308220244056808f0ace1ff404440ad8ace1ef43f78bc1018a1b845e68c0b192a1e32048c03700961ff400b87bb011e021c09f87fd0132362468b847e809700dc00b804b012209cc210810719321d24069808f1ad20f341a7871d010e15b4054c0a90e0a0b1418e831909da1c24270870c81531c7412e80c911e50246048804b002e1f5404780a881571ebc68b805506d202c42ab83810f8502460258091002e023c0548d850e2102460258037002e023c04880a98ace022600b80870111024604787110e9e04f404380911b120266282880d12e9024604c87ae8097005c01b804b04e61c74069870704ba03244ec404b802e1ef402580171b0a1c1a025c0170f7a005c01b87070f761d140c38567027a1df45318581044a141c04781b70ad100de3ba804b006e1e9203fc5530f3100de01b80910096005c04783e500fe0d3c64c84210b1a1e6c353808718da1acc09083a9102219ac34289591c160b943cc409d87120dfc1004091802e00dc025879b0f4610642e3881717820614370874118163182044c4ef12ee25d42c08506809700dc0258089012231fc3a8881918fe))) (q (q (ReplayFast.packedGroup 6 0x7cc721405987b21bf2010c005003e1ddc37e83d91c221a74051806d0e75007e023802100b2001435f801f0f2a1f3413f807588261f6a02cc0e30b2a0a645e181090301007e20b82a31076007c1e78e52804300143bb8015054605243f386fd1b9e1d9a002c037008e001435f800504f2011c6de856100422f9c043874f0f2a1b7c3e6403f976210fa017c9c716260e6c592400580ea1da40238005005e07d414a821b007d00be3b48047000a00bc03a86fd008e00542ca8be10e6e1a1c65e827d1b261cec6a787670ed60164317402f852e32f2011c41309d62e4439840058ed2011c03a80150142008c14a8097188a124c002848b0a0600fc10c821b0e362ccc01780031bd61c92017c0150285008e050876900ea008c00a8725002a1f2400a882b0b8a106c00a868709d60764017856100fe176a017c0470b6e024400281eb005d024624d80471cb234242dd80910ba230b2017c015160a09443c8402381421da4023859500ea00546c682970ba2008c05382b7013a00bc10d822518d21c7c35a850904622012017c2b7052e39642ca8d8d081a10242008c830b6e31e41f380050d9e00bc09b85d708ea0d0c04d40a181421dda053c297014b07ac15f40a180961dca04ec2971cb216546c684dd0ba2103428f848b0ffe16dc2de8225076e363c09b82b705f2175a04dc32b011d026620b85b080eb01d42d08769008e0a542fe85cf0ba2341404bc2950b4216dc2de821b1bd9024600a872505660234377800304461baa046c2b305621cba03ac075006d01fe3708791014633ec3ef407580ea158403f80870e9e33043ca4087882613ea03fc279008e01d42b085951b1a1ddc2e0862a80eb09e40238d190b6e12bc25a80750dfa1ddc2098d9f0d3e2fe4723874b08e6201a03ac595181e3632035c24f1821017e2d28046809f1684071843107d215fc072804f02ce101c24a8ce080b71c0441d82610551015e20a80870221014e2e28cfb05161af431681b30fb901460ed8e528063105c001803080972fac72340478eee1dd42e280370077159c5ea4037802a1dc2018cb911c29006e0018a608033256458481cf168d005e39d85f30df9005600a8017003209ec2e98421020e2e7402540178122005c0478015003209ec404856d010e00543fe810701a610846b483d30e920d3c054401984ea005600d8017085a005408e8019006210842e48273193236cc1aa83af006e36d40654031802e00c400c80568063006c1a38019002a0474413860a803b07743b94019803209cc00a811d002e023c018801d03da0a6c1de8074803b006c13985c90842140c00f81ed003a006c2e48e010a06005c679847d0de900c600c8017011e005408e827306b2006c1a3803105360ef405088270c4223946d885450a821f644c44031803617242d085030076380200cc0190036005c13c82b70566023c282803107c6320c72c822500a500fe0778c44806309e400b809100320adc018880d0a0a023c159801b0eea159c01f80239b62008a01fc5d7044a021c4b9403181661f3200cc01b00320f8c2ba4019802a006c1a38827023a028400c8091002e00c409f82b70566023c01f876b008e0d3c02840539b62175a028c4ef0eea159c043831c808f01fc2478455036e0b144c588e70382261a018c01500360d1c413811d014200640a087770ed2011c073801b0b420f9400a8091085a00c443682590482086c4c8404785360ef44c7403f8fa21f0c3d7803f0e21006600c8278806319dc3e0401998ae100400d838907c20adc15985fd091e0f142598018802b00540188c99075e006c2e4842d08420d546da83b5089209cc00b808f019600ee00d85c9084237c42a2801d803a179a01bc5c90842322c1da86dd1c1a1454289857707b5005600d8017006210842e480150136342c2bd8bb50bcd00560188017011e09cc048801b002a1d043a68359010e076c1e984c5069e17242108347193a1d1c41183190ac2179c2a0803a802b006c01b813b002e023c00d809104e6017c6598347193a20ec37e81db010e005406d824d01fe1daa00ac7930f1e1e2c1e980148063024400d80170eee00c4023808f010e02641a380bb0e8d011e00d803799ce1da2018c2a304f1007611285d680371de400e801b0061007600b803700a60074383801b00d62e742088bdd0fea029200dc01d006e01ac627834f0036027400b856b00b6025c2e1873b014e01440468047197e15842a986850c9a19ec30b878f0efe0a4408b8be880a3005c01b809d003601ac627834f003a016c05382c5173a10440558cbf0ac2089c0858d2500a220fc24d82ea8157005c01b806b00360274627834f003a016c053873b0ad602360468708814f006c3b540978ad62f7421487af0e221d3c3e183d1008e0b4c30b8795099219fa02dc56b0e0e1e9c3a287b3008e0f4404b82d30f1a164406f853f08560fd46624031806e01ac5ee801b002e029c04780b8803b007401b806b17ba005c02b401d806e01ac1ea8c4f069e006c214809d07c6005c2b58031003a016c05b87a9058a029c04780871215016e01b801b00d62f74055401d802e00dc1f1809d0852006c0358c4f069e0f542b580310e861d1c02a801d00b500c63d387450f66036404b8030811b185c3418635130901ae029813f00d60acc00b80370e0e027437c801b0e0a) (ReplayFast.packedGroup 6 0x216041887910f6024a03fc07f0db6021404381d10ff624f2043cafb04062c12042c1cb0e2901fe1b5820880eb08140bd407190f2172c42c406f82f2001437381b4803b183400e87330da2255c105891a806f00dc282800500de0fdc37281070bc20222037c005194a004c0fc85050e3a01b62f0818e80cb035c0c1405d80ca01741ab836110a501961b1836f06ee213a02ec85506da214202dcacf1265016650d89f7038a244a02bc433081d011602282b700dd015615b856880a728cc4fb404983a60124025405180a22c5c58f85271641014602885310a562c8a028c0511631012e294852f0a6a2dc2024c52d0a6e2daa01ec043007a0124001872f13e629340f3807e809300f468a843f03ce1ce201ec2b10e5a023200fc0591339004e0388c650ef2004c0f8873a802701c400f829300961dcc0388013020e04e401e857d00d900f60098139007a01c400f8293009603b421a8049026e102c37e87750b8e0f645bc83770d3a1a84605866f060633543b7850b05a20d2c6948c6b0ed5012604a8071002604e401e81df087a0ddc37e876d16f21a3405a84230d3a1a8c02a8048802700f4038801f0526012c0768c15026a025400987730dfa0f641bb8b7903be1a3402b869d0d4602d402a876d00930d7c363808500ca1daa009c29300e2007c025877306ee01c408c877500e20a4c07480ed174a007c025805d002603145e48764807b00f4038401f80e231943bc801f00920a4c038805300b6041c03a405b82321dd2029c01f009201c43ba811900e20124083859b057a15f46ab856100b5007e0248071003e0af437e875304c628fc0838b3e803f1dcc02480530dfa2de42c686a10d32007c3a940538526014a024c04900e101fe0a589ce80fb052c3a9407583d60aea038c02b000101be4fb8a6103a2244a024cc6508262d3a01ecc650ef1007e1ef801e802703b41498ba5026a03a460b8049007a004a012c373004a21341b4885280db034c03789dc80d712bc71e40698b0e16f2032c3790edd017e3b3828d0ef1016e03786b880b308444c9405382720292028c5251635013e4568959032a25c201ec13901c60a4c01e80cf1a4a042c121819d03d5012e6aa81e704e100360e7800c808f01940384043800a202201ec005057100c600284388057001413d4023800a09d2010c0050a2100760e985aa802f0f042b7400d8be21752002c0150ee20014010801d001a36fc00b877507ae104c21d86a90cb6312c3b34017800a003400e85a1082600846df877507ae17242fe827d00a1003600282730042003400b87750d4a312c02d4017800a00740108c6f082609f402c8050801b005c002801d004232cc00686fd0eea2f1c39d401d803a00843ba877908261a2200ec00504e6008400e883d002e348c0118c910d4a00f415581d302de1d8c25387568047008c0ea86fb0ec60fbc3ab40238d4a008a00ec005002e325c1e6841308761aa432d8dc71a4600840ed8022802f00c40108017003a00ac403806b0f9500ae03a8020803b005c00282731075005e010801d0056008413e82810ee600c400b802103ca00142e485a101ce090c19e850b02121dd439d804f0e621dac35186c70a7500c6010801d002e00840028dbf1069008e15582830e26097c3b14017800a09cc01080171076007600e8022802f00c40158021003a010c00b877480870014010801d18de325c13e83cd0826394a018c02b000a008400e829918de1dd43528d31055d00ae010801d106a008e35282aa804300141398768801b0014139857b0b2a07d470640058eee00dc13c80050056008401882b7001a008c1f58047059600f40d583eb059604e415b80150d0e059407a403d844a088c2db8c791866340a018c02b082e0014025803100a500ee0da8568806300ac00685c500460014071812f0c920ac409a803b006220da01dc35b17b600ec02180cf0079014e3a880530f2d012e015800d004600141238020808b249c35586f10d2500ee41f85b7044e3492015c04b001a008c015805f008a0bd4663803b1c6e158468c877480bf0acc15b8015008a0bd434381d716210116023841717be17141e780990ace1f82015c04b001a008c002802b008a0a84123827d082e01b2022c1e7057d00ae025800d082e008c002807d0096003401582f510020afa015c02301ce091c02f807f008a2ccc24b869702122f441f480690056022203fc0e719fe0424085407d84fa0a84123806d97be331c3f0404b801a105c07181390e621a7c5fc804b1c75017e11d824304323492024c09f009201b2006c00d000a1de2006c00d04f100ee37083a30dd1003600686fd07b2384434e8c0b192a1d9a006c07d0046017c07682b3056e171420b86fd07b2384404c869f0ac22fe471d800d00761dd2006ce5f1a3216dc38d82171616003400381b50baa1fc202fc05f00fb105c03e405f8526017c2e2811b00621dd202fc41700be01f65ef873a80db01f4121405f81da0a4c02f4023804600da02fc5990486397c10d805e8047008c3bb405f826a39ac15f404b825e000a011c0230ee5011e1598653043619e2011c0470b86008a023c00500961f3a010c5c500761f4a00fc26318e1001601b804700421afc0028021003e017c3bb873b01e21dcc20b85a9084a045c14085c5185e078c051864d17ee30c413683a501ba)) (q (ReplayFast.packedGroup 6 0x26a2003c02300fe1b4c0028d3d000600bc002801b1b461612001cbb10012020c6d88dd50046002c0db81b51a2a1374040800303ce001a001c2b7000600c469983310762133418f845908aa001417886c300a216f2005c045000a17ac01d400980462ec40078d1500320024006802f000a005400b804900de392c009800a801f345400c800d000a00bc041802b000e0fec0078d190b6e034c00184b5095e00442ad4019805600140db8c9309ba17ac361802f02f2001401e801c802f00dc006c023001a001a007c403047100361f5802f001a003c2db8c79021e069c1a0400f8046003400782b7173201ca007c00d07d600bc0028009005617842ee8107009e306c0858de500920f0c030807a801b0034007802a801b003401780050ca6321c2db8593034a022a007c0050bc61784007804b002e102c05f85bf01aa0ccc01980270032347401f4019808616642d981ac802f178c2ee804b0bc2010c0028573002e0c1c1998d21006a192c1cc8bf4802f00342f185dd0096178402185730ac2031400a84d90c22005c0d284b9003e10bc185840f0aba00643da80250955007e30880150716011c1d640178c22178c1f585dd009615e42f08043000a15cc00a85bd07760f0400b840f09be0c2c00f838b008e2ddc020401f802a00e2006c043000a00841dd83c1005600a401685b30ae606c401980d5017e00340fd801e805b00ac0108593000a16645ba8043005e16dc25a8d050b9a00b420180bf0bce34f41fb84d500c900b600285b7097600842c98043005612d427b86e71a0a34640148cff0776041c00a8055072a014a014c02b0042164c002859916ea010c017806300c200a400fc3c10776001400a85b30bc615cc2f080d5017e135c0068551072a007a014c5b7034e063a010c02b0c960fac2dc8d211a3a010c00285e30ae617842ee86e7005234f4010802d01c202fc0268b7f020e0156468800d16e501366cb810518ce0c1c0c8832a80530fac2dc85dd0bc2010c00285730bc6192c6908d1d002a015403080290aba38e41cc80d50bae000c01280bf0182137c02b804c80ab192c1f585b91a4217842f18d1d002a157471c8053804a1012028c3c1077600140348c370b9a0c32003c0070055013e08680e700cd01260248208809b00bc00a81470739012e00286f2809301d40e581cd12aa080c02a40418a1a01240e88040809324844b681c71269007e00f8772808b0014649404387d601aa020ca770392248200cc31310c6219c18888648023010400c801110ae084c434403f8006008a00cc04110e2084c450401189c6073c020886f0426221a006c45500210026015800d1ce200240028633005e08a42f0821f036a021a006c03f09c600640028633005e08a4240821f001900fe7388009009a00640028633045200bc02181cf007d010e6db802e807f254c10288fa80330014319803f0031010642e86d7111500fe00285e11ce212046778009005e06f4314403d98e6190201dc18f005d00de00280d2805300a42fa8156805f00143b2401f80a20124299804a80231164183855a801718c43c04007800e041c38e8005001601f44fb400b9b4e18ec1ff8444800f004400580070e3a01140c740118016041c38e8005002215640178c29003d00be008855908ba116c00580070562041c00a8013005e1cd40db85690c0a38643e3402f8022156422e800b000e041c38e8005003e05140dc80428023002c00381070e3a00140fe81630022007c2f0803a8017001c002815302a22f2c0174007800a18ec083871d0da6001c016801f174e014a003c1eb000a18ec110800b020e1c5c01e8717000a1b4c00380790562041c0fb82668017041c0058005007e0ac403b863b006e1c7201fc00b011e041c68a80050c76377401f804100ee013c2f0832900b5013e02f86b4807f041c0028293032500de04480528017041c00582b10236002c083800505620224017871d00da002c0838005056202242b4802f820e1c74002822f0bd6369c613859d1c4e200c394805d03920ff4064804f0df5002e38e8005007e2ea46d3815302a2389c3f283ff08ae002c0fe8037005e02140388177041a0704391403f820e00fc083851a80ef1b4c01683971a5a034403b8aca811303a40c981f680df01bc4da40458bc2011202dc08900b5007e00f808d041e1bda046ca3d042a27ba00fc01f134d022e5ba818e81130e4c0df8ab7155a0e6c4da405b95ee1c644e04043856e016201bc0370e46016c1cd8726806f070c0e485388007010c00285eb00fe000c01b400d8112022c102800d136d022e395892a8113183c0e181c9040a24ea043c5d9010a0814038405d80ba021c595820d1689021e02e8213040a2ce2042cafb12a2070456d403780fe00dc530407f820e00aa038c60f137901764f089cd040e275202ac63f15f6072c4a840438086017402a800501162e9c320834080df3664475405d806e011202ac03700ba01bc02a85d680df0014320825680bb13740418071010a00dc03f8dd51b62022404382b700de00540da81b7010200ac2f1840f077239341c8805d10ed021e1e183c1047e021a044c6db1ca1021e01b87e310bd021604180151baa36c41a5839100ba2ac2038c06f006e0ac401585e30bba01fc04280711a2a01d631f8075136901c6158807f01061b6c32180710125) (ReplayFast.packedGroup 1 0x2000c03f80228007000c003802f000a00ac00d80590bc235cc51f8a630426)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17996 : (runProg 6 (evenMask 217) (s17996,get4 s17996 0) p17996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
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
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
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
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h14 h16 h23 h29 h30 h42 h64 h72 h78 h86 h87 h92 h93 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4133 u14 14) u23 23) u78 78) u87 87)
  have u81 := (R (R (R (R Z4134 u14 14) u23 23) u78 78) u87 87)
  have u33 := (R (R (R (R Z4135 u14 14) u23 23) u78 78) u87 87)
  have u97 := (R (R (R (R Z4136 u14 14) u23 23) u78 78) u87 87)
  have u22 := (R (R (R (R (R Z5088 u14 14) u23 23) u78 78) u86 86) u87 87)
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have good : Claims4 f s17996 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5523 u23 23) u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1307,(R (R Z7311 u16 16) u30 30),Z1307,Z1307⟩,(R u109 Z2316 109),(R Z3262 u128 128)⟩,⟨⟨(R u65 Z237 65),Z6452,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u29 Z1575 29),(R Z7425 u30 30),(R u29 Z1575 29),(R u29 Z1575 29)⟩,(R u113 Z2557 113),Z3684⟩,⟨⟨(R Z591 u16 16),(R Z6919 u16 16),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u45 Z1892 45),(R Z7644 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2782 u86 86),(R (R Z4909 u14 14) u78 78)⟩,⟨⟨Z999,(R Z7056 u16 16),Z999,Z999⟩,Z2083,(R Z2993 u106 106),(R (R Z5122 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5563 u23 23) u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1343,(R (R Z7334 u16 16) u30 30),Z1343,Z1343⟩,(R u109 Z2358 109),Z3433⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z6694,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R (R Z7452 u64 64) u92 92) u128 128),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,Z2646,Z3760⟩,⟨⟨(R Z747 u16 16),Z6940,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1980,Z7679,Z1980,Z1980⟩,(R Z2839 u87 87),(R (R Z4969 u23 23) u87 87)⟩,⟨⟨Z1025,(R Z7182 u16 16),Z1025,Z1025⟩,(R u42 (R Z2178 u41 41) 42),(R u107 Z3044 107),(R (R Z5154 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5707,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1410 u92 92),(R (R Z7363 u16 16) u30 30),(R Z1410 u92 92),(R Z1410 u92 92)⟩,Z2479,Z3506⟩,⟨⟨(R u65 Z440 65),(R Z6774 u16 16),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z7526 u92 92),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,Z2677,Z3826⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z6974,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z2022,(R (R (R Z7747 u64 64) u92 92) u128 128),Z2022,Z2022⟩,Z2869,(R (R Z5063 u14 14) u78 78)⟩,⟨⟨(R u22 Z1098 22),(R (R Z7226 u64 64) u128 128),(R u22 Z1098 22),(R u22 Z1098 22)⟩,(R u107 Z2236 107),Z3105,(R (R Z5175 u14 14) u78 78)⟩⟩,⟨⟨⟨Z181,Z6072,Z181,Z181⟩,⟨Z1432,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1432,Z1432⟩,Z2522,Z3633⟩,⟨⟨(R u107 Z542 107),(R (R Z6868 u64 64) u128 128),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1853,(R Z7595 u92 92),Z1853,Z1853⟩,Z2731,Z3873⟩,⟨⟨(R Z960 u17 17),Z7009,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u8 Z2058 8),(R (R Z7814 u64 64) u128 128),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2946,(R (R Z5083 u14 14) u78 78)⟩,⟨⟨(R u8 Z1218 8),Z7288,(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u107 Z2273 107),Z3202,(R (R Z5232 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5529 u23 23) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1315,(R Z7318 u16 16),Z1315,Z1315⟩,(R u109 Z2325 109),Z3335⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z6520,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1582,Z7430,Z1582,Z1582⟩,(R u49 Z2588 49),Z3712⟩,⟨⟨Z609,(R (R Z6923 u16 16) u30 30),Z609,Z609⟩,⟨(R u109 Z1925 109),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2786 u86 86),(R (R Z4914 u14 14) u78 78)⟩,⟨⟨Z1003,Z7110,Z1003,Z1003⟩,Z2092,(R Z2998 u106 106),(R (R Z5128 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5570 u23 23) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1353,(R (R Z7343 u16 16) u92 92),Z1353,Z1353⟩,(R u45 (R u43 Z2394 43) 45),Z3439⟩,⟨⟨(R u8 Z357 8),Z6723,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z7464,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,Z2653,Z3764⟩,⟨⟨Z752,Z6959,Z752,Z752⟩,⟨Z1988,(R (R Z7687 u64 64) u128 128),Z1988,Z1988⟩,Z2844,(R (R Z4977 u23 23) u87 87)⟩,⟨⟨Z1034,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1034,Z1034⟩,(R u43 Z2223 43),Z3067,(R (R Z5158 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5797,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1416,(R (R Z7368 u16 16) u30 30),Z1416,Z1416⟩,(R Z2485 u128 128),Z3579⟩,⟨⟨(R u42 Z475 42),Z6779,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R (R Z1778 u97 97) u106 106),(R Z7568 u92 92),(R (R Z1778 u97 97) u106 106),(R (R Z1778 u97 97) u106 106)⟩,(R u49 Z2688 49),Z3830⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z6980,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z2044,(R (R (R Z7768 u64 64) u92 92) u128 128),Z2044,Z2044⟩,Z2879,(R (R Z5068 u14 14) u78 78)⟩,⟨⟨(R u22 Z1105 22),(R (R Z7237 u64 64) u128 128),(R u22 Z1105 22),(R u22 Z1105 22)⟩,(R u107 Z2240 107),(R u109 Z3134 109),(R (R Z5185 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z6094,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1480 29),Z7406,(R u29 Z1480 29),(R u29 Z1480 29)⟩,(R u49 Z2527 49),Z3649⟩,⟨⟨(R u107 Z551 107),(R Z6901 u16 16),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1862,(R (R (R Z7604 u30 30) u64 64) u128 128),Z1862,Z1862⟩,Z2748,Z3878⟩,⟨⟨(R Z986 u81 81),Z7020,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u8 Z2062 8),Z7834,(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2959,(R (R (R (R Z5105 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R Z7294 u16 16),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,(R u107 Z2277 107),(R Z3206 u128 128),(R (R Z5331 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5544 u23 23) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1322,(R (R Z7323 u16 16) u30 30),Z1322,Z1322⟩,Z2329,Z3352⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (R Z6600 u30 30) u64 64) u128 128),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1591,Z7436,Z1591,Z1591⟩,(R u113 Z2605 113),Z3719⟩,⟨⟨(R Z616 u92 92),(R Z6930 u16 16),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1955,(R (R Z7666 u64 64) u128 128),Z1955,Z1955⟩,(R Z2810 u23 23),(R (R Z4919 u14 14) u78 78)⟩,⟨⟨Z1007,(R (R Z7172 u64 64) u128 128),Z1007,Z1007⟩,(R Z2099 u72 72),(R u43 Z3018 43),(R (R Z5133 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5581 u23 23) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1361,(R Z7349 u16 16),Z1361,Z1361⟩,(R u109 (R u107 Z2420 107) 109),Z3464⟩,⟨⟨(R u8 Z366 8),(R Z6748 u16 16),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1653,(R (R Z7478 u64 64) u128 128),Z1653,Z1653⟩,Z2665,Z3799⟩,⟨⟨Z773,Z6963,Z773,Z773⟩,⟨Z1993,(R Z7697 u30 30),Z1993,Z1993⟩,Z2852,Z4988⟩,⟨⟨(R Z1041 u92 92),(R Z7193 u30 30),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u107 Z2227 107),(R Z3077 u64 64),(R (R Z5164 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,Z5819,Z141,Z141⟩,⟨Z1421,(R Z7379 u16 16),Z1421,Z1421⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3595⟩,⟨⟨(R Z506 u78 78),Z6794,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1784,Z7574,Z1784,Z1784⟩,(R u113 Z2712 113),Z3858⟩,⟨⟨(R (R Z930 u81 81) u86 86),Z6988,(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨Z2050,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2050,Z2050⟩,(R Z2888 u128 128),(R (R Z5072 u14 14) u78 78)⟩,⟨⟨(R u22 Z1114 22),(R (R Z7247 u64 64) u128 128),(R u22 Z1114 22),(R u22 Z1114 22)⟩,(R u43 (R u42 Z2244 42) 43),(R u109 Z3145 109),(R (R Z5190 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6218,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u29 Z1491 29) u30 30),(R Z7413 u92 92),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,(R u113 Z2549 113),Z3656⟩,⟨⟨Z565,Z6906,Z565,Z565⟩,⟨Z1875,(R (R Z7617 u64 64) u128 128),Z1875,Z1875⟩,Z2755,Z3883⟩,⟨⟨Z991,(R (R Z7030 u64 64) u128 128),Z991,Z991⟩,⟨Z2066,Z7843,Z2066,Z2066⟩,Z2968,(R (R (R (R Z5110 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨(R u29 Z1255 29),(R Z7301 u16 16),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2301 45),(R Z3232 u64 64),Z5360⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5555 u23 23) u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1339,(R Z7330 u16 16),Z1339,Z1339⟩,(R u45 (R u42 Z2334 42) 45),Z3394⟩,⟨⟨Z341,Z6630,Z341,Z341⟩,⟨Z1617,(R (R Z7444 u30 30) u92 92),Z1617,Z1617⟩,(R u113 Z2617 113),Z3738⟩,⟨⟨(R u109 Z657 109),Z6935,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1965,Z7674,Z1965,Z1965⟩,Z2827,Z4939⟩,⟨⟨Z1018,(R Z7176 u16 16),Z1018,Z1018⟩,(R u109 (R u107 Z2141 107) 109),(R u107 Z3035 107),(R (R Z5148 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z5586 u23 23) u87 87),Z88,Z88⟩,⟨Z1385,(R (R Z7357 u16 16) u92 92),Z1385,Z1385⟩,(R Z2457 u16 16),Z3495⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z6767 u16 16),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R Z1672 u92 92),Z7490,(R Z1672 u92 92),(R Z1672 u92 92)⟩,Z2672,Z3811⟩,⟨⟨Z809,Z6969,Z809,Z809⟩,⟨Z2017,Z7728,Z2017,Z2017⟩,(R Z2864 u64 64),(R (R Z5057 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1091 u81 81) u86 86) u87 87),Z7216,(R (R (R Z1091 u81 81) u86 86) u87 87),(R (R (R Z1091 u81 81) u86 86) u87 87)⟩,(R u107 Z2232 107),(R (R Z3101 u92 92) u128 128),(R (R Z5169 u14 14) u78 78)⟩⟩,⟨⟨⟨Z161,Z6042,Z161,Z161⟩,⟨Z1426,(R Z7388 u16 16),Z1426,Z1426⟩,(R u113 Z2511 113),Z3618⟩,⟨⟨(R u43 Z519 43),(R Z6842 u92 92),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1833 u97 97),Z7580,(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u113 Z2719 113),Z3862⟩,⟨⟨Z936,(R (R (R Z7000 u64 64) u92 92) u128 128),Z936,Z936⟩,⟨Z2054,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2054,Z2054⟩,(R u113 Z2928 113),(R (R Z5078 u14 14) u78 78)⟩,⟨⟨(R u22 Z1214 22),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u22 Z1214 22),(R u22 Z1214 22)⟩,(R u43 Z2249 43),(R (R Z3182 u30 30) u64 64),(R (R Z5222 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6302,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),Z7419,(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,(R u113 Z2553 113),Z3677⟩,⟨⟨(R Z587 u16 16),Z6915,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1884,(R Z7633 u92 92),Z1884,Z1884⟩,Z2771,(R (R Z4904 u14 14) u78 78)⟩,⟨⟨Z995,(R Z7037 u16 16),Z995,Z995⟩,Z2076,Z2983,(R (R (R (R Z5114 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨(R (R Z1302 u81 81) u93 93),(R Z7307 u16 16),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,(R u45 (R Z2312 u41 41) 45),Z3237,(R (R Z5512 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5524 u23 23) u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1309,(R Z7314 u16 16),Z1309,Z1309⟩,(R u109 Z2317 109),Z3263⟩,⟨⟨(R u65 Z239 65),(R Z6454 u92 92),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1576 29),Z7426,(R u29 Z1576 29),(R u29 Z1576 29)⟩,(R u113 Z2558 113),Z3688⟩,⟨⟨Z596,(R Z6920 u16 16),Z596,Z596⟩,⟨(R u45 Z1904 45),(R Z7647 u92 92),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R Z2783 u86 86),(R (R Z4911 u14 14) u78 78)⟩,⟨⟨Z1000,(R Z7066 u16 16),Z1000,Z1000⟩,Z2086,(R Z2995 u106 106),(R (R Z5123 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5564 u23 23) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1350,(R Z7339 u16 16),Z1350,Z1350⟩,(R u109 Z2363 109),Z3434⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z6698 u64 64) u128 128),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1625,(R Z7457 u30 30),Z1625,Z1625⟩,Z2650,Z3761⟩,⟨⟨(R Z748 u16 16),Z6942,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1981,Z7682,Z1981,Z1981⟩,Z2840,(R (R Z4970 u23 23) u87 87)⟩,⟨⟨Z1027,(R Z7183 u16 16),Z1027,Z1027⟩,(R u43 Z2213 43),(R u107 Z3045 107),(R (R Z5155 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5789,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1411 u92 92),(R (R Z7364 u16 16) u30 30),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R Z2482 u128 128),Z3553⟩,⟨⟨(R u65 Z446 65),(R Z6775 u16 16),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1731,(R (R (R Z7530 u64 64) u92 92) u128 128),Z1731,Z1731⟩,Z2679,Z3827⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z6975,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z2032,(R (R (R Z7758 u64 64) u92 92) u128 128),Z2032,Z2032⟩,Z2870,(R (R Z5064 u14 14) u78 78)⟩,⟨⟨(R u22 Z1099 22),Z7227,(R u22 Z1099 22),(R u22 Z1099 22)⟩,(R u107 Z2237 107),(R u45 Z3108 45),(R (R Z5176 u14 14) u78 78)⟩⟩,⟨⟨⟨Z187,Z6074,Z187,Z187⟩,⟨Z1433,(R (R (R Z7397 u16 16) u64 64) u128 128),Z1433,Z1433⟩,(R u49 Z2523 49),Z3637⟩,⟨⟨(R u107 Z545 107),(R (R Z6873 u64 64) u128 128),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1856,(R (R (R Z7596 u64 64) u92 92) u128 128),Z1856,Z1856⟩,Z2734,Z3874⟩,⟨⟨(R (R Z983 u81 81) u87 87),Z7012,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R u8 Z2059 8),(R (R Z7817 u64 64) u128 128),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2947,(R (R Z5087 u14 14) u78 78)⟩,⟨⟨Z1219,(R (R Z7289 u64 64) u128 128),Z1219,Z1219⟩,(R u107 Z2274 107),Z3203,(R (R Z5234 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5530 u23 23) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1316,(R Z7320 u16 16),Z1316,Z1316⟩,(R u109 Z2326 109),Z3337⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z6554 u92 92),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 Z1584 29),Z7432,(R u29 Z1584 29),(R u29 Z1584 29)⟩,(R u113 Z2602 113),Z3713⟩,⟨⟨(R Z612 u92 92),(R Z6925 u16 16),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u109 Z1930 109),(R Z7656 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2787,(R (R Z4916 u14 14) u78 78)⟩,⟨⟨Z1004,Z7111,Z1004,Z1004⟩,Z2096,Z2999,(R (R Z5129 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5577 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1355 u92 92),(R (R Z7344 u16 16) u30 30),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u45 (R u43 Z2395 43) 45),Z3460⟩,⟨⟨(R u8 Z359 8),Z6725,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7467 u64 64) u128 128),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,Z2654,Z3767⟩,⟨⟨Z753,Z6960,Z753,Z753⟩,⟨Z1990,(R Z7693 u92 92),Z1990,Z1990⟩,Z2846,(R (R Z4978 u23 23) u87 87)⟩,⟨⟨(R Z1037 u92 92),Z7190,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u43 Z2224 43),(R Z3073 u64 64),(R (R Z5161 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5798,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1417,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z1417,Z1417⟩,(R Z2486 u128 128),Z3581⟩,⟨⟨(R Z480 u14 14),Z6781,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R (R Z1779 u97 97) u106 106),(R Z7569 u30 30),(R (R Z1779 u97 97) u106 106),(R (R Z1779 u97 97) u106 106)⟩,(R u49 Z2694 49),Z3831⟩,⟨⟨(R u22 Z894 22),(R (R Z6981 u64 64) u128 128),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z2046,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2046,Z2046⟩,Z2882,(R (R Z5069 u14 14) u78 78)⟩,⟨⟨(R u22 Z1107 22),(R Z7238 u92 92),(R u22 Z1107 22),(R u22 Z1107 22)⟩,(R u107 Z2241 107),(R u109 Z3137 109),(R (R Z5187 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z6098 u64 64) u128 128),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u29 Z1483 29),(R (R Z7410 u64 64) u128 128),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2528 49),Z3652⟩,⟨⟨(R u107 Z556 107),Z6902,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1863,Z7608,Z1863,Z1863⟩,(R u22 Z2749 22),Z3880⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z7021 u64 64) u128 128),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z2063,Z7837,Z2063,Z2063⟩,(R u42 Z2960 42),(R (R (R (R Z5106 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R Z7295 u16 16),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,(R u107 Z2278 107),(R Z3207 u128 128),(R (R Z5335 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5549 u23 23) u87 87),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1323,(R Z7325 u16 16),Z1323,Z1323⟩,(R u45 (R u42 Z2330 42) 45),Z3357⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z6616,(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1604,Z7440,Z1604,Z1604⟩,(R u113 Z2613 113),Z3721⟩,⟨⟨(R Z617 u92 92),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1956,Z7669,Z1956,Z1956⟩,Z2815,(R (R Z4920 u14 14) u78 78)⟩,⟨⟨Z1008,(R Z7173 u16 16),Z1008,Z1008⟩,(R Z2100 u72 72),(R u107 Z3028 107),(R (R Z5135 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5582 u23 23) u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1362,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1362,Z1362⟩,(R u109 (R u107 Z2421 107) 109),Z3465⟩,⟨⟨(R u8 Z369 8),(R Z6764 u16 16),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1654,Z7484,Z1654,Z1654⟩,Z2666,Z3800⟩,⟨⟨Z774,Z6964,Z774,Z774⟩,⟨Z1994,(R Z7699 u30 30),Z1994,Z1994⟩,Z2853,Z4999⟩,⟨⟨Z1042,Z7200,Z1042,Z1042⟩,(R u107 Z2228 107),Z3080,(R (R Z5165 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5828,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1422,(R (R (R Z7382 u16 16) u64 64) u128 128),Z1422,Z1422⟩,(R u113 Z2506 113),Z3613⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z6801,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u43 Z1789 43),Z7576,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2713 113),Z3859⟩,⟨⟨(R (R Z931 u81 81) u86 86),(R (R Z6991 u64 64) u128 128),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨Z2051,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2051,Z2051⟩,(R Z2891 u128 128),(R (R (R (R Z5074 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨Z1201,(R (R Z7248 u30 30) u92 92),Z1201,Z1201⟩,(R u43 (R u42 Z2245 42) 43),Z3158,(R (R Z5191 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6234 u16 16),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1558,(R Z7414 u30 30),Z1558,Z1558⟩,(R u113 Z2550 113),Z3660⟩,⟨⟨Z568,(R Z6907 u92 92),Z568,Z568⟩,⟨Z1876,Z7619,Z1876,Z1876⟩,Z2762,Z3884⟩,⟨⟨Z992,Z7032,Z992,Z992⟩,(R u8 Z2067 8),Z2973,(R (R (R (R Z5111 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨(R Z1278 u17 17),(R Z7303 u16 16),(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R u45 Z2309 45),(R Z3234 u64 64),Z5412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5556 u23 23) u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1340,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1340,Z1340⟩,(R u45 (R u42 Z2335 42) 45),Z3399⟩,⟨⟨Z344,Z6638,Z344,Z344⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z7448 u92 92),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,Z2628,Z3756⟩,⟨⟨(R u109 Z659 109),(R Z6936 u92 92),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1967,Z7675,Z1967,Z1967⟩,Z2830,Z4943⟩,⟨⟨Z1019,(R Z7177 u16 16),Z1019,Z1019⟩,(R u42 Z2175 42),(R u107 Z3037 107),(R (R Z5149 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5595,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1407 u92 92),(R (R Z7358 u16 16) u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R (R Z2458 u16 16) u64 64),Z3498⟩,⟨⟨Z406,(R Z6768 u16 16),Z406,Z406⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z7502 u92 92),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,Z2674,Z3818⟩,⟨⟨Z810,Z6971,Z810,Z810⟩,⟨Z2018,(R (R Z7732 u64 64) u128 128),Z2018,Z2018⟩,(R Z2865 u64 64),(R (R (R (R Z5059 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R Z7217 u92 92),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,(R u107 Z2233 107),(R Z3102 u92 92),(R (R Z5170 u14 14) u78 78)⟩⟩,⟨⟨⟨Z165,Z6044,Z165,Z165⟩,⟨Z1427,(R Z7390 u16 16),Z1427,Z1427⟩,(R u113 Z2512 113),Z3619⟩,⟨⟨(R u43 Z522 43),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1837,Z7584,Z1837,Z1837⟩,(R u113 Z2720 113),Z3863⟩,⟨⟨(R (R Z957 u17 17) u23 23),(R Z7003 u30 30),(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨Z2055,(R (R Z7802 u64 64) u128 128),Z2055,Z2055⟩,(R u113 Z2934 113),(R (R Z5079 u14 14) u78 78)⟩,⟨⟨(R u22 (R u8 Z1215 8) 22),(R Z7263 u30 30),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,(R u43 Z2250 43),(R Z3183 u30 30),(R (R Z5223 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6304,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),Z7421,(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,(R u113 Z2554 113),Z3680⟩,⟨⟨(R Z588 u16 16),(R (R Z6916 u64 64) u128 128),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1885,Z7639,Z1885,Z1885⟩,Z2772,(R (R Z4905 u14 14) u78 78)⟩,⟨⟨Z996,(R Z7053 u16 16),Z996,Z996⟩,Z2077,Z2985,(R (R Z5117 u14 14) u78 78)⟩,⟨⟨(R Z1304 u81 81),(R Z7308 u16 16),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u109 Z2313 109),(R Z3258 u128 128),(R (R Z5516 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5527 u23 23) u87 87),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1310,(R Z7315 u16 16),Z1310,Z1310⟩,(R u109 Z2320 109),Z3317⟩,⟨⟨Z247,(R Z6456 u92 92),Z247,Z247⟩,⟨Z1578,Z7428,Z1578,Z1578⟩,(R u49 Z2576 49),Z3707⟩,⟨⟨Z602,(R Z6921 u16 16),Z602,Z602⟩,⟨(R u109 Z1918 109),(R Z7648 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2784 u86 86),(R (R Z4912 u14 14) u78 78)⟩,⟨⟨Z1001,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1001,Z1001⟩,Z2087,(R Z2996 u106 106),(R (R Z5125 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5565 u23 23) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1351,(R Z7341 u16 16),Z1351,Z1351⟩,(R u45 (R u43 Z2383 43) 45),Z3436⟩,⟨⟨(R u8 Z354 8),Z6714,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z7459 u30 30),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,Z2651,Z3762⟩,⟨⟨(R Z749 u16 16),Z6944,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1982,Z7683,Z1982,Z1982⟩,Z2841,(R (R Z4974 u23 23) u87 87)⟩,⟨⟨Z1028,(R Z7184 u16 16),Z1028,Z1028⟩,(R u43 Z2214 43),Z3052,(R (R Z5156 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5791,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1414,(R (R Z7365 u16 16) u30 30),Z1414,Z1414⟩,Z2483,Z3572⟩,⟨⟨Z459,(R Z6777 u16 16),Z459,Z459⟩,⟨(R u42 Z1742 42),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u42 Z1742 42),(R u42 Z1742 42)⟩,Z2680,Z3828⟩,⟨⟨(R Z826 u78 78),Z6976,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z2041,(R Z7764 u92 92),Z2041,Z2041⟩,Z2876,(R (R Z5065 u14 14) u78 78)⟩,⟨⟨(R u22 Z1101 22),(R Z7228 u92 92),(R u22 Z1101 22),(R u22 Z1101 22)⟩,(R u107 Z2238 107),(R u45 (R u29 Z3115 29) 45),(R (R Z5177 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z6078,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1437,Z7399,Z1437,Z1437⟩,(R u49 Z2525 49),Z3639⟩,⟨⟨(R u107 Z547 107),Z6893,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1858,(R Z7599 u30 30),Z1858,Z1858⟩,Z2737,Z3875⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z7015 u64 64) u128 128),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z2060,(R (R Z7829 u64 64) u128 128),Z2060,Z2060⟩,(R u42 Z2949 42),(R (R (R (R Z5102 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨(R u8 Z1221 8),(R (R Z7292 u64 64) u128 128),(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u107 Z2275 107),Z3204,Z5244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5531 u23 23) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1317,(R Z7321 u16 16),Z1317,Z1317⟩,(R u109 Z2327 109),Z3339⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z6556 u92 92),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u29 Z1585 29),(R (R Z7433 u64 64) u128 128),(R u29 Z1585 29),(R u29 Z1585 29)⟩,(R u113 Z2603 113),Z3716⟩,⟨⟨(R Z614 u92 92),(R Z6927 u16 16),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u109 Z1936 109),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2790,(R (R Z4917 u14 14) u78 78)⟩,⟨⟨Z1005,(R (R (R Z7144 u30 30) u64 64) u128 128),Z1005,Z1005⟩,(R Z2097 u72 72),(R u43 Z3005 43),(R (R Z5130 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5578 u23 23) u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1356 u92 92),(R Z7347 u16 16),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u109 (R u107 Z2409 107) 109),Z3462⟩,⟨⟨(R u8 Z360 8),(R (R Z6730 u64 64) u128 128),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7473 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2659,Z3793⟩,⟨⟨Z758,(R Z6961 u92 92),Z758,Z758⟩,⟨Z1991,(R Z7695 u92 92),Z1991,Z1991⟩,Z2847,Z4979⟩,⟨⟨(R Z1039 u92 92),Z7191,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u43 (R Z2225 u41 41) 43),(R Z3075 u64 64),(R (R Z5162 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5807,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1419,(R Z7373 u16 16),Z1419,Z1419⟩,(R u49 Z2490 49),Z3589⟩,⟨⟨Z488,Z6788,Z488,Z488⟩,⟨(R (R Z1781 u97 97) u106 106),Z7570,(R (R Z1781 u97 97) u106 106),(R (R Z1781 u97 97) u106 106)⟩,Z2705,Z3843⟩,⟨⟨(R Z907 u17 17),(R Z6982 u92 92),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z2048,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2048,Z2048⟩,Z2885,(R (R Z5070 u14 14) u78 78)⟩,⟨⟨(R u22 Z1108 22),Z7244,(R u22 Z1108 22),(R u22 Z1108 22)⟩,Z2242,(R u109 Z3139 109),(R (R Z5188 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z6166 u64 64) u128 128),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R u29 Z1489 29) u30 30),Z7411,(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,(R u49 Z2531 49),Z3653⟩,⟨⟨(R u107 Z557 107),Z6904,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1869,(R (R Z7611 u64 64) u128 128),Z1869,Z1869⟩,(R u22 Z2750 22),Z3881⟩,⟨⟨Z989,Z7023,Z989,Z989⟩,⟨(R u8 Z2064 8),(R (R Z7839 u64 64) u128 128),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R u42 Z2962 42),(R (R (R (R Z5107 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R Z7296 u16 16),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,(R u45 Z2299 45),(R Z3208 u128 128),(R (R Z5338 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5551 u23 23) u87 87),Z35,Z35⟩,⟨Z1327,(R Z7327 u16 16),Z1327,Z1327⟩,(R u45 Z2331 45),Z3359⟩,⟨⟨Z300,(R (R Z6626 u64 64) u128 128),Z300,Z300⟩,⟨Z1605,Z7442,Z1605,Z1605⟩,(R u113 Z2614 113),Z3722⟩,⟨⟨Z618,Z6933,Z618,Z618⟩,⟨Z1959,(R (R Z7672 u64 64) u128 128),Z1959,Z1959⟩,Z2818,Z4934⟩,⟨⟨Z1009,(R Z7174 u16 16),Z1009,Z1009⟩,(R Z2101 u72 72),(R u107 Z3031 107),(R (R Z5136 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5584 u23 23) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1365,(R (R (R Z7353 u16 16) u30 30) u92 92),Z1365,Z1365⟩,Z2435,Z3467⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z6765 u16 16),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1659,(R (R Z7485 u64 64) u128 128),Z1659,Z1659⟩,Z2669,Z3806⟩,⟨⟨Z775,Z6965,Z775,Z775⟩,⟨Z1995,(R (R (R Z7704 u30 30) u64 64) u128 128),Z1995,Z1995⟩,Z2856,Z5018⟩,⟨⟨(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93),(R (R Z7201 u64 64) u128 128),(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93),(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93)⟩,(R u107 Z2229 107),(R Z3099 u128 128),(R (R Z5167 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5843,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1423,(R Z7383 u16 16),Z1423,Z1423⟩,(R u113 Z2507 113),Z3614⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z6824,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R Z1807 u33 33),(R (R Z7577 u64 64) u128 128),(R Z1807 u33 33),(R Z1807 u33 33)⟩,(R u113 Z2714 113),Z3860⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R Z6997 u92 92),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z2052,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2052,Z2052⟩,(R Z2892 u128 128),(R (R Z5075 u14 14) u78 78)⟩,⟨⟨(R u22 Z1212 22),(R Z7253 u92 92),(R u22 Z1212 22),(R u22 Z1212 22)⟩,(R u43 (R u42 Z2246 42) 43),(R Z3179 u64 64),(R (R Z5192 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6236 u16 16),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),Z7415,(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,(R u113 Z2551 113),Z3672⟩,⟨⟨Z579,Z6910,Z579,Z579⟩,⟨Z1880,Z7628,Z1880,Z1880⟩,Z2763,Z3885⟩,⟨⟨Z993,(R (R Z7033 u64 64) u128 128),Z993,Z993⟩,(R u8 Z2068 8),Z2976,(R (R (R (R Z5112 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨Z1284,(R Z7305 u16 16),Z1284,Z1284⟩,(R u45 Z2310 45),(R Z3235 u64 64),Z5413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5557 u23 23) u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1341,(R Z7332 u16 16),Z1341,Z1341⟩,(R u45 Z2337 45),Z3413⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z6650 u64 64) u128 128),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R Z1621 u93 93),(R Z7449 u92 92),(R Z1621 u93 93),(R Z1621 u93 93)⟩,Z2633,Z3758⟩,⟨⟨Z724,(R Z6937 u30 30),Z724,Z724⟩,⟨Z1969,(R (R Z7677 u64 64) u128 128),Z1969,Z1969⟩,(R Z2835 u87 87),(R (R Z4966 u23 23) u87 87)⟩,⟨⟨Z1021,(R (R Z7178 u16 16) u92 92),Z1021,Z1021⟩,(R u42 (R Z2176 u41 41) 42),(R u107 Z3041 107),(R (R Z5150 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5614,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1408 u92 92),(R (R Z7360 u16 16) u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R (R Z2459 u16 16) u64 64),Z3500⟩,⟨⟨(R u1 Z414 1),(R (R Z6769 u16 16) u92 92),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1674 u92 92) u128 128),Z7507,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,Z2675,Z3823⟩,⟨⟨Z813,(R Z6972 u92 92),Z813,Z813⟩,⟨Z2020,(R (R Z7739 u30 30) u92 92),Z2020,Z2020⟩,(R Z2866 u64 64),(R (R Z5060 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1094 u81 81) u87 87) u93 93),Z7223,(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,(R u107 Z2234 107),(R (R Z3103 u92 92) u128 128),(R (R Z5171 u14 14) u78 78)⟩⟩,⟨⟨⟨Z175,(R Z6062 u92 92),Z175,Z175⟩,⟨Z1429,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1429,Z1429⟩,(R u113 Z2515 113),Z3620⟩,⟨⟨(R u43 Z525 43),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1849,Z7586,Z1849,Z1849⟩,(R u113 Z2725 113),Z3866⟩,⟨⟨(R (R Z958 u17 17) u23 23),(R Z7005 u30 30),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨(R u8 Z2056 8),Z7804,(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u113 Z2937 113),(R (R Z5080 u14 14) u78 78)⟩,⟨⟨(R u22 Z1216 22),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u22 Z1216 22),(R u22 Z1216 22)⟩,(R u43 Z2251 43),Z3191,(R (R Z5225 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6334,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1572,Z7423,Z1572,Z1572⟩,(R u113 Z2555 113),Z3682⟩,⟨⟨Z589,(R Z6917 u16 16),Z589,Z589⟩,⟨Z1887,Z7641,Z1887,Z1887⟩,Z2774,(R (R (R (R Z4907 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨Z997,(R Z7054 u16 16),Z997,Z997⟩,Z2078,Z2987,(R (R Z5119 u14 14) u78 78)⟩,⟨⟨(R (R Z1305 u81 81) u93 93),(R Z7309 u16 16),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,(R u109 Z2314 109),(R Z3260 u128 128),(R (R Z5518 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5528 u23 23) u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1311,(R Z7316 u16 16),Z1311,Z1311⟩,(R u109 Z2323 109),Z3319⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z6486,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1579,Z7429,Z1579,Z1579⟩,(R u49 Z2579 49),Z3708⟩,⟨⟨Z604,(R (R Z6922 u16 16) u92 92),Z604,Z604⟩,⟨(R u109 Z1924 109),(R Z7650 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2785 u86 86),(R (R Z4913 u14 14) u78 78)⟩,⟨⟨Z1002,Z7100,Z1002,Z1002⟩,Z2089,(R Z2997 u106 106),(R (R Z5126 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5569 u23 23) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1352,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1352,Z1352⟩,(R u45 (R u43 Z2393 43) 45),Z3437⟩,⟨⟨(R u8 Z356 8),(R Z6715 u16 16),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R (R Z7460 u30 30) u64 64) u128 128),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,Z2652,Z3763⟩,⟨⟨Z750,(R (R Z6945 u64 64) u128 128),Z750,Z750⟩,⟨Z1985,(R (R Z7684 u64 64) u128 128),Z1985,Z1985⟩,Z2843,(R (R Z4976 u23 23) u87 87)⟩,⟨⟨Z1031,(R Z7186 u16 16),Z1031,Z1031⟩,(R u43 Z2222 43),Z3061,(R (R Z5157 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5792,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1415,(R (R Z7366 u16 16) u30 30),Z1415,Z1415⟩,(R Z2484 u128 128),Z3575⟩,⟨⟨(R u42 Z469 42),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u42 Z469 42),(R u42 Z469 42)⟩,⟨(R Z1754 u33 33),Z7567,(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u49 Z2682 49),Z3829⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z6978,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z2043,(R (R (R Z7765 u64 64) u92 92) u128 128),Z2043,Z2043⟩,Z2878,(R (R Z5066 u14 14) u78 78)⟩,⟨⟨(R u22 Z1102 22),Z7234,(R u22 Z1102 22),(R u22 Z1102 22)⟩,(R u107 Z2239 107),(R u45 (R u29 Z3121 29) 45),(R (R Z5184 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6086,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u29 Z1477 29),(R Z7401 u92 92),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2526 49),Z3641⟩,⟨⟨(R u107 Z548 107),Z6894,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1859,(R Z7601 u30 30),Z1859,Z1859⟩,Z2746,Z3876⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z7016,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z2061,Z7833,Z2061,Z2061⟩,(R u42 Z2958 42),(R (R (R (R Z5103 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨Z1245,(R Z7293 u16 16),Z1245,Z1245⟩,(R u107 Z2276 107),(R Z3205 u128 128),(R (R Z5328 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5543 u23 23) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1321,(R (R Z7322 u16 16) u92 92),Z1321,Z1321⟩,(R u109 Z2328 109),Z3351⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z6598 u30 30) u64 64) u128 128),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R u29 Z1588 29),(R Z7434 u92 92),(R u29 Z1588 29),(R u29 Z1588 29)⟩,(R u113 Z2604 113),Z3718⟩,⟨⟨(R Z615 u92 92),(R Z6928 u16 16),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1943,Z7663,Z1943,Z1943⟩,Z2795,(R (R Z4918 u14 14) u78 78)⟩,⟨⟨Z1006,(R (R Z7151 u64 64) u128 128),Z1006,Z1006⟩,(R Z2098 u72 72),(R u43 Z3009 43),(R (R Z5131 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5579 u23 23) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1360,(R Z7348 u16 16),Z1360,Z1360⟩,(R u109 (R u107 Z2419 107) 109),Z3463⟩,⟨⟨(R u8 Z365 8),(R Z6732 u16 16),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z7475,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,Z2663,Z3794⟩,⟨⟨Z772,(R Z6962 u30 30),Z772,Z772⟩,⟨Z1992,(R (R (R Z7696 u64 64) u92 92) u128 128),Z1992,Z1992⟩,Z2850,Z4982⟩,⟨⟨(R Z1040 u92 92),(R Z7192 u92 92),(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u107 Z2226 107),Z3076,(R (R Z5163 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5818,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1420,(R (R (R Z7376 u16 16) u64 64) u128 128),Z1420,Z1420⟩,(R u49 Z2496 49),Z3591⟩,⟨⟨Z499,(R (R Z6792 u64 64) u128 128),Z499,Z499⟩,⟨(R (R Z1782 u97 97) u106 106),Z7571,(R (R Z1782 u97 97) u106 106),(R (R Z1782 u97 97) u106 106)⟩,(R u113 Z2708 113),Z3847⟩,⟨⟨Z924,Z6984,Z924,Z924⟩,⟨Z2049,(R Z7783 u30 30),Z2049,Z2049⟩,(R Z2887 u128 128),(R (R Z5071 u14 14) u78 78)⟩,⟨⟨(R u22 Z1111 22),Z7246,(R u22 Z1111 22),(R u22 Z1111 22)⟩,(R u43 (R u42 Z2243 42) 43),(R u109 Z3143 109),(R (R Z5189 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6186,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u29 Z1490 29) u30 30),Z7412,(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,(R u49 Z2532 49),Z3654⟩,⟨⟨(R u107 Z558 107),Z6905,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1873,Z7614,Z1873,Z1873⟩,(R u22 Z2754 22),Z3882⟩,⟨⟨Z990,(R (R Z7026 u64 64) u128 128),Z990,Z990⟩,⟨(R u8 Z2065 8),(R (R Z7842 u64 64) u128 128),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R u42 Z2965 42),(R (R (R (R Z5108 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨Z1254,(R (R Z7297 u16 16) u92 92),Z1254,Z1254⟩,(R u45 Z2300 45),(R Z3210 u128 128),(R (R Z5339 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5554 u23 23) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1338,(R Z7328 u16 16),Z1338,Z1338⟩,(R u45 Z2332 45),Z3392⟩,⟨⟨(R u8 Z309 8),(R (R Z6628 u64 64) u128 128),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1608,(R (R Z7443 u64 64) u128 128),Z1608,Z1608⟩,(R u113 Z2616 113),Z3735⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6934,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1962,Z7673,Z1962,Z1962⟩,Z2821,(R (R Z4938 u23 23) u87 87)⟩,⟨⟨Z1016,(R Z7175 u16 16),Z1016,Z1016⟩,(R u109 (R u107 Z2140 107) 109),(R u107 Z3033 107),(R (R Z5137 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5585 u23 23) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1383,(R (R Z7356 u16 16) u92 92),Z1383,Z1383⟩,(R Z2456 u64 64),Z3488⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z6766 u16 16),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1665,(R (R Z7488 u64 64) u128 128),Z1665,Z1665⟩,Z2671,Z3810⟩,⟨⟨Z776,Z6967,Z776,Z776⟩,⟨Z2006,Z7708,Z2006,Z2006⟩,Z2859,Z5024⟩,⟨⟨(R (R (R (R Z1090 u81 81) u86 86) u87 87) u93 93),Z7215,(R (R (R (R Z1090 u81 81) u86 86) u87 87) u93 93),(R (R (R (R Z1090 u81 81) u86 86) u87 87) u93 93)⟩,(R u107 Z2230 107),(R (R Z3100 u92 92) u128 128),(R (R Z5168 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z6034,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1425,(R Z7386 u16 16),Z1425,Z1425⟩,(R u113 Z2508 113),Z3616⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R (R Z6828 u64 64) u128 128),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u107 Z1815 107),(R Z7578 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2718 113),Z3861⟩,⟨⟨(R (R Z934 u81 81) u86 86),(R Z6999 u92 92),(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨(R u8 Z2053 8),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u49 Z2902 49),(R (R Z5076 u14 14) u78 78)⟩,⟨⟨(R u22 (R u8 Z1213 8) 22),(R Z7255 u92 92),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,(R u43 Z2248 43),(R (R Z3181 u30 30) u64 64),(R (R Z5194 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6270 u16 16),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1568 u78 78) u93 93),Z7417,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,(R u113 Z2552 113),Z3675⟩,⟨⟨(R Z586 u16 16),Z6913,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1882,(R (R Z7632 u64 64) u128 128),Z1882,Z1882⟩,Z2768,Z3886⟩,⟨⟨Z994,(R (R Z7036 u64 64) u128 128),Z994,Z994⟩,(R u8 Z2069 8),Z2979,(R (R (R (R Z5113 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨(R (R Z1301 u81 81) u93 93),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,(R u45 Z2311 45),(R Z3236 u64 64),(R (R Z5509 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5558 u23 23) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1342,(R (R Z7333 u16 16) u92 92),Z1342,Z1342⟩,(R u109 Z2357 109),Z3432⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z6658,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z7451 u92 92),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,Z2645,Z3759⟩,⟨⟨(R Z746 u16 16),Z6938,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1970,Z7678,Z1970,Z1970⟩,(R Z2836 u87 87),(R (R Z4967 u23 23) u87 87)⟩,⟨⟨Z1022,(R (R Z7179 u16 16) u30 30),Z1022,Z1022⟩,(R u42 (R Z2177 u41 41) 42),(R u107 Z3042 107),(R (R Z5153 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5669,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1409 u92 92),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R (R Z2460 u16 16) u64 64),Z3505⟩,⟨⟨(R u65 Z437 65),(R (R Z6770 u16 16) u30 30),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z7511 u64 64) u128 128),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,Z2676,Z3825⟩,⟨⟨Z822,(R Z6973 u30 30),Z822,Z822⟩,⟨Z2021,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z2021,Z2021⟩,Z2867,(R (R Z5061 u14 14) u78 78)⟩,⟨⟨(R u22 Z1096 22),Z7225,(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R u107 Z2235 107),(R (R Z3104 u92 92) u128 128),(R (R Z5174 u14 14) u78 78)⟩⟩,⟨⟨⟨Z176,Z6070,Z176,Z176⟩,⟨Z1430,(R Z7393 u16 16),Z1430,Z1430⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3632⟩,⟨⟨(R u43 Z531 43),(R (R Z6862 u64 64) u128 128),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1850,(R Z7593 u92 92),Z1850,Z1850⟩,(R u113 Z2726 113),Z3868⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R (R (R Z7008 u30 30) u64 64) u128 128),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z2057,(R (R Z7807 u64 64) u128 128),Z2057,Z2057⟩,Z2942,(R (R Z5081 u14 14) u78 78)⟩,⟨⟨(R u22 (R u8 Z1217 8) 22),(R (R Z7271 u64 64) u128 128),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,(R u43 Z2252 43),Z3193,(R (R Z5230 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6336,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1573 29),(R Z7424 u92 92),(R u29 Z1573 29),(R u29 Z1573 29)⟩,(R u113 Z2556 113),Z3683⟩,⟨⟨(R Z590 u16 16),(R Z6918 u16 16),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1888,(R (R Z7642 u64 64) u128 128),Z1888,Z1888⟩,Z2777,(R (R Z4908 u14 14) u78 78)⟩,⟨⟨Z998,(R Z7055 u16 16),Z998,Z998⟩,Z2080,Z2990,(R (R Z5120 u14 14) u78 78)⟩,⟨⟨(R (R Z1306 u81 81) u93 93),(R (R Z7310 u16 16) u92 92),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,(R u109 Z2315 109),(R Z3261 u128 128),(R (R Z5522 u23 23) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17996 ok17996)
