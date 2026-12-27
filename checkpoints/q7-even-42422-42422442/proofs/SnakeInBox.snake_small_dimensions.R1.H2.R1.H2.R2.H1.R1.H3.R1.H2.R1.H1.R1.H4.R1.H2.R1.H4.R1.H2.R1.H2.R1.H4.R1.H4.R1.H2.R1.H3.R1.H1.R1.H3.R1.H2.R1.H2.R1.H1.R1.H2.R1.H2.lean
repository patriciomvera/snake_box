import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s10443 : Store4 := (node (node (node (node (node (lf 57349) (lf 8389566517) (lf 918844280247222336) (lf 57349)) (node (lf 2080595987) (lf 3375425) (lf 2080595987) (lf 2080595987)) (node (lf 8412670170696942895236) (lf 83566776254488) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14564270233) (lf 475166) (lf 14564270233) (lf 14564270233))) (node (node (lf 11342651529) (lf 8523849851) (lf 9298167936022699835476) (lf 11342651529)) (node (lf 1351843) (lf 3391835) (lf 1351843) (lf 1351843)) (node (lf 8117504253868195217548) (lf 810731504266543128) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 6241820749) (lf 1134999473396072488) (lf 6241820749) (lf 6241820749))) (node (node (lf 792721504878035080) (lf 1720444884563640414) (lf 140753058922600) (lf 792721504878035080)) (node (lf 11879686313) (lf 3187075) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632900) (lf 1134990677437808664) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1843423) (lf 98967589650476) (lf 1843423) (lf 1843423))) (node (node (lf 1237015) (lf 3408153) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 1008898681950724136) (lf 12416524441) (lf 12416524441)) (node (lf 1827015) (lf 112155286831132) (lf 1827015) (lf 1827015)) (node (lf 16443547845) (lf 9298167918430513791028) (lf 16443547845) (lf 16443547845)))) (node (node (node (lf 1409359877) (lf 1135041812513980596) (lf 113258154016832) (lf 1409359877)) (node (lf 10478164980977407000588) (lf 3522881) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729259986953) (lf 83571339657240) (lf 57729259986953) (lf 57729259986953)) (node (lf 679963) (lf 14227767326) (lf 679963) (lf 679963))) (node (node (lf 1006739467) (lf 8523833403) (lf 15033417824) (lf 1006739467)) (node (lf 1324080283297005574) (lf 3440993) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 100948774286038799349235726) (lf 83571339903000) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 6241755165) (lf 7600959370658021179432) (lf 6241755165) (lf 6241755165))) (node (node (lf 1543675923) (lf 17249042656) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 3416479) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 1134999473395925020) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8302034753247350751392) (lf 109962706092076) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1253527) (lf 3440925) (lf 1253527) (lf 1253527)) (node (lf 1414197357163462682) (lf 1008905279020490804) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 729173) (lf 109959619084316) (lf 729173) (lf 729173)) (node (lf 7047028777) (lf 954873077803057210) (lf 7047028777) (lf 7047028777)))) (node (node (node (lf 13221798021) (lf 2023667) (lf 1032256) (lf 13221798021)) (node (lf 1279072873654419468) (lf 3457353) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 99135754527527676485861384) (lf 7379454317788934766616) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2056413) (lf 94569274638376) (lf 2056413) (lf 2056413))) (node (node (lf 13624254603) (lf 1711436586065756268) (lf 10738532360) (lf 13624254603)) (node (lf 8560118009301034123400) (lf 3309923) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15101206735) (lf 109961363914776) (lf 15101206735) (lf 15101206735)) (node (lf 16980386013) (lf 112161460944936) (lf 16980386013) (lf 16980386013))) (node (node (lf 29139004465157) (lf 3293443) (lf 29139004465157) (lf 29139004465157)) (node (lf 1107986675349635222) (lf 3408255) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 679959) (lf 12080021532) (lf 679959) (lf 679959)) (node (lf 1892581) (lf 1008905279020417076) (lf 1892581) (lf 1892581))) (node (node (lf 6789122479188201341064) (lf 3490079) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 175926222979120) (lf 116553870164003) (lf 175926222979120) (lf 175926222979120)) (node (lf 6510288921) (lf 116556688949276) (lf 6510288921) (lf 6510288921)) (node (lf 1941613) (lf 14227767354) (lf 1941613) (lf 1941613)))) (node (node (node (lf 9740061028098481635332) (lf 1693418338862694456) (lf 13422805064) (lf 9740061028098481635332)) (node (lf 15100813465) (lf 3424597) (lf 15100813465) (lf 15100813465)) (node (lf 5302231115) (lf 94568200896536) (lf 5302231115) (lf 5302231115)) (node (lf 6510321749) (lf 810740300359565352) (lf 6510321749) (lf 6510321749))) (node (node (lf 9887797121270128132100) (lf 9445872513900345131228) (lf 140749837697080) (lf 9887797121270128132100)) (node (lf 59926672416781) (lf 3408249) (lf 59926672416781) (lf 59926672416781)) (node (lf 696403) (lf 116558433779736) (lf 696403) (lf 696403)) (node (lf 794719) (lf 123156577386536) (lf 794719) (lf 794719))) (node (node (lf 83418980840616371454885892) (lf 3244303) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543145) (lf 3539327) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038938879508502) (lf 116553870163996) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852597349) (lf 8265042163909842763828) (lf 7852597349) (lf 7852597349))) (node (node (lf 7969822190145161576584) (lf 3309867) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1613893) (lf 1135030259721961539) (lf 1613893) (lf 1613893)) (node (lf 14564368585) (lf 138546921832476) (lf 14564368585) (lf 14564368585)) (node (lf 16846332147) (lf 123153758814266) (lf 16846332147) (lf 16846332147))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7852564533) (lf 13422362688) (lf 77978150488493595035746308)) (node (lf 2080595979) (lf 3408193) (lf 2080595979) (lf 2080595979)) (node (lf 5302198343) (lf 918817891967795224) (lf 5302198343) (lf 5302198343)) (node (lf 1007709) (lf 524318) (lf 1007709) (lf 1007709))) (node (node (lf 13490135177) (lf 8389615675) (lf 138552693194836) (lf 13490135177)) (node (lf 99517413531813) (lf 3318163) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707800064226900869260) (lf 900803493190123544) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389369941) (lf 11274813480) (lf 8389369941) (lf 8389369941))) (node (node (lf 936836692953890952) (lf 2105596) (lf 140753864228980) (lf 936836692953890952)) (node (lf 1450157) (lf 3219847) (lf 1450157) (lf 1450157)) (node (lf 102762089264516544363790356) (lf 245788) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1843297) (lf 1008900880973905964) (lf 1843297) (lf 1843297))) (node (node (lf 2080579607) (lf 3424537) (lf 2080579607) (lf 2080579607)) (node (lf 101716973658265) (lf 94566456254508) (lf 101716973658265) (lf 101716973658265)) (node (lf 2023575) (lf 524316) (lf 2023575) (lf 2023575)) (node (lf 15369543845) (lf 138550545711156) (lf 15369543845) (lf 15369543845)))) (node (node (node (lf 1409392645) (lf 1135041812513849524) (lf 14227767360) (lf 1409392645)) (node (lf 1279072873654468628) (lf 3547567) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 99135754527527676485877828) (lf 810731499300306968) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1007643) (lf 15033171998) (lf 1007643) (lf 1007643))) (node (node (lf 5033287691) (lf 8255266875) (lf 1135030259856408672) (lf 5033287691)) (node (lf 1384615) (lf 3490145) (lf 1384615) (lf 1384615)) (node (lf 1712209) (lf 10201071640) (lf 1712209) (lf 1712209)) (node (lf 8389369885) (lf 7822320299542938452008) (lf 8389369885) (lf 8389369885))) (node (node (lf 1220629) (lf 3162371) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 3441021) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 11543085084) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445746397716005191840) (lf 8265096202707324796972) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1253401) (lf 3359007) (lf 1253401) (lf 1253401)) (node (lf 1414197357163397146) (lf 1008913530995081268) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 5973385241) (lf 13690830876) (lf 5973385241) (lf 5973385241)) (node (lf 128108541313192) (lf 1008916274136809530) (lf 128108541313192) (lf 128108541313192)))) (node (node (node (lf 1006706695) (lf 2023655) (lf 112163608428616) (lf 1006706695)) (node (lf 1288081172555055126) (lf 3359055) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 7969930299079227113608) (lf 92369177608216) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2056395) (lf 7379508369780556333096) (lf 2056395) (lf 2056395))) (node (node (lf 1155085) (lf 1711436586065756252) (lf 11141382182) (lf 1155085)) (node (lf 1400875) (lf 3482023) (lf 1400875) (lf 1400875)) (node (lf 14027432137) (lf 900803496814116888) (lf 14027432137) (lf 14027432137)) (node (lf 14832804045) (lf 8265096200508301541416) (lf 14832804045) (lf 14832804045))) (node (node (lf 46731190509573) (lf 3178761) (lf 46731190509573) (lf 46731190509573)) (node (lf 1515577) (lf 3441023) (lf 1515577) (lf 1515577)) (node (lf 974919) (lf 98964502642716) (lf 974919) (lf 974919)) (node (lf 1990885) (lf 12080070708) (lf 1990885) (lf 1990885))) (node (node (lf 7969714099905612644488) (lf 3522847) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 581699) (lf 1008922871206674467) (lf 581699) (lf 581699)) (node (lf 729161) (lf 15033171996) (lf 729161) (lf 729161)) (node (lf 139104127639725) (lf 116556688949306) (lf 139104127639725) (lf 139104127639725)))) (node (node (node (lf 9740205152083657170950) (lf 1693418338057388088) (lf 123158993305676) (lf 9740205152083657170950)) (node (lf 15033704600) (lf 3473749) (lf 15033704600) (lf 15033704600)) (node (lf 13758980235) (lf 810731499703140376) (lf 13758980235) (lf 13758980235)) (node (lf 6510321741) (lf 900812289283145768) (lf 6510321741) (lf 6510321741))) (node (node (lf 918828891447050372) (lf 1153060609606975708) (lf 15570567272) (lf 918828891447050372)) (node (lf 95119232770189) (lf 3424633) (lf 95119232770189) (lf 95119232770189)) (node (lf 1745107) (lf 123155503644696) (lf 1745107) (lf 1745107)) (node (lf 778319) (lf 9298167911833444024360) (lf 778319) (lf 778319))) (node (node (lf 117108257235091) (lf 3178773) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543129) (lf 1134990677302861848) (lf 4362543129) (lf 4362543129)) (node (lf 1777863) (lf 123151745237020) (lf 1777863) (lf 1777863)) (node (lf 16443580645) (lf 900818889976905780) (lf 16443580645) (lf 16443580645))) (node (node (lf 7969822190145161560200) (lf 3359035) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 46734412161093) (lf 138546921832483) (lf 46734412161093) (lf 46734412161093)) (node (lf 14564368537) (lf 94561892663326) (lf 14564368537) (lf 14564368537)) (node (lf 2007157) (lf 16912449594) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 7158066364012550996100) (lf 7852433461) (lf 13690830912) (lf 7158066364012550996100)) (node (lf 3959676955) (lf 3440961) (lf 3959676955) (lf 3959676955)) (node (lf 13490512007) (lf 954846689523630104) (lf 13490512007) (lf 13490512007)) (node (lf 761883) (lf 13690830878) (lf 761883) (lf 761883))) (node (node (lf 13490266249) (lf 8523833459) (lf 14228111444) (lf 13490266249)) (node (lf 8412490009117514285188) (lf 3375457) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8707854109071898083468) (lf 10201022488) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 6241820701) (lf 92367432974376) (lf 6241820701) (lf 6241820701))) (node (node (lf 936845490254889096) (lf 17249042656) (lf 17181474884) (lf 936845490254889096)) (node (lf 1450153) (lf 3375485) (lf 1450153) (lf 1450153)) (node (lf 102762974726248130400632852) (lf 900812289282998300) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 12986944728738600517712) (lf 11543199788) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 2080563219) (lf 3375389) (lf 2080563219) (lf 2080563219)) (node (lf 1414162721943142426) (lf 1008905279020367907) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510288981) (lf 954873077803057180) (lf 6510288981) (lf 6510288981)) (node (lf 7449944167) (lf 12080627764) (lf 7449944167) (lf 7449944167)))) (node (node (node (lf 11074117765) (lf 1135041811574325428) (lf 15033172032) (lf 11074117765)) (node (lf 1279072873654468620) (lf 3408201) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 99135754527523827993837576) (lf 10200793112) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 104576584825608356753915930) (lf 16912449566) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 10403029131) (lf 16980599027) (lf 16912466044) (lf 10403029131)) (node (lf 57727649128457) (lf 3514795) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750412361) (lf 7527172385566955733016) (lf 53331750412361) (lf 53331750412361)) (node (lf 15101305045) (lf 8265042157312772997160) (lf 15101305045) (lf 15101305045))) (node (node (lf 29139004497941) (lf 3195139) (lf 29139004497941) (lf 29139004497941)) (node (lf 828761849185206420) (lf 3359103) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 974937) (lf 918833285130780700) (lf 974937) (lf 974937)) (node (lf 9445746397715736690848) (lf 11543756844) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 10330573028832560988180) (lf 3408159) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 21475369016) (lf 98964502642723) (lf 21475369016) (lf 21475369016)) (node (lf 6510288969) (lf 112158642372636) (lf 6510288969) (lf 6510288969)) (node (lf 128108407095464) (lf 13422362682) (lf 128108407095464) (lf 128108407095464)))) (node (node (node (lf 2617319431) (lf 7852597305) (lf 123158724870216) (lf 2617319431)) (node (lf 1288081172555055118) (lf 3457359) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 8560226109437932765320) (lf 9297915701458217795608) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9224371956932425629850) (lf 8264952085320225423400) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 42333143932939) (lf 1711436586065690716) (lf 140748629737510) (lf 42333143932939)) (node (lf 10994736873683535806474) (lf 3252619) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15101206733) (lf 112160387203096) (lf 15101206733) (lf 15101206733)) (node (lf 16980353237) (lf 116559507521576) (lf 16980353237) (lf 16980353237))) (node (node (lf 46732801187861) (lf 3211529) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 3473791) (lf 4362543157) (lf 4362543157)) (node (lf 581655) (lf 109955995090972) (lf 581655) (lf 581655)) (node (lf 1990819) (lf 12080119860) (lf 1990819) (lf 1990819))) (node (node (lf 7969822190145161576596) (lf 3162407) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1614019) (lf 1008922871206674499) (lf 1614019) (lf 1614019)) (node (lf 729113) (lf 16912449564) (lf 729113) (lf 729113)) (node (lf 139104127590573) (lf 15033172026) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 9740205152083657170948) (lf 1693417238545760312) (lf 9298167931624653324364) (lf 9740205152083657170948)) (node (lf 319523) (lf 3424599) (lf 319523) (lf 319523)) (node (lf 59928551710733) (lf 7379508360984463310872) (lf 59928551710733) (lf 59928551710733)) (node (lf 8389402717) (lf 1008898681950650408) (lf 8389402717) (lf 8389402717))) (node (node (lf 1171471) (lf 1720444884832141406) (lf 16375873652) (lf 1171471)) (node (lf 1071953479747289230) (lf 3449251) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1744981) (lf 138548666662936) (lf 1744981) (lf 1744981)) (node (lf 1040479) (lf 11275321384) (lf 1040479) (lf 1040479))) (node (node (lf 117108257235077) (lf 3227925) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416622761) (lf 1134990677303123992) (lf 12416622761) (lf 12416622761)) (node (lf 2023641) (lf 475164) (lf 2023641) (lf 2023641)) (node (lf 15638241445) (lf 116560312827956) (lf 15638241445) (lf 15638241445))) (node (node (lf 2080612379) (lf 3391803) (lf 2080612379) (lf 2080612379)) (node (lf 117111747322053) (lf 138546921832515) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101272265) (lf 11543085086) (lf 15101272265) (lf 15101272265)) (node (lf 7852679221) (lf 1032250) (lf 7852679221) (lf 7852679221))))) (node (node (node (node (lf 872488965) (lf 139104664330421) (lf 13825065024) (lf 872488965)) (node (lf 1279038238836817932) (lf 3506497) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1646665) (lf 10200776728) (lf 1646665) (lf 1646665)) (node (lf 1007699) (lf 13825064990) (lf 1007699) (lf 1007699))) (node (node (lf 110512261243017) (lf 8523833451) (lf 1135023662786642004) (lf 110512261243017)) (node (lf 8412526040113556504708) (lf 3408225) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100949364644900102929465414) (lf 1134990677303050264) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389369933) (lf 7527172394363048755240) (lf 8389369933) (lf 8389369933))) (node (node (lf 936845490254872712) (lf 2105568) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 1466419) (lf 3391869) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 11274616860) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1585320401457348696) (lf 11543248940) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 2080563207) (lf 3391773) (lf 2080563207) (lf 2080563207)) (node (lf 1414197357163462698) (lf 1008905283517022260) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 5973385289) (lf 13422362652) (lf 5973385289) (lf 5973385289)) (node (lf 1908841) (lf 524346) (lf 1908841) (lf 1908841)))) (node (node (node (lf 11074183301) (lf 1040503) (lf 16912449600) (lf 11074183301)) (node (lf 10478164980977407000588) (lf 3424585) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135754527527676485877768) (lf 756688304174596120) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1810635) (lf 1032222) (lf 1810635) (lf 1810635))) (node (node (lf 11476770955) (lf 16980599019) (lf 17181179987) (lf 11476770955)) (node (lf 6789194545579406164104) (lf 3539297) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 53331750395977) (lf 7600959361861928157208) (lf 53331750395977) (lf 53331750395977)) (node (lf 15101305037) (lf 900812292907139112) (lf 15101305037) (lf 15101305037))) (node (node (lf 46731190542357) (lf 3227907) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476296319140) (lf 3383707) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 729111) (lf 954862082686615580) (lf 729111) (lf 729111)) (node (lf 106994141370981130044981282) (lf 900818886352912436) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10330573028832560988168) (lf 3440927) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 21475369008) (lf 98964502765620) (lf 21475369008) (lf 21475369008)) (node (lf 794713) (lf 14227767324) (lf 794713) (lf 794713)) (node (lf 7181262891) (lf 109959619084346) (lf 7181262891) (lf 7181262891)))) (node (node (node (lf 1122313) (lf 1693418338862825560) (lf 1008916276150272072) (lf 1122313)) (node (lf 1288081172555022350) (lf 3391829) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8560262142083443753096) (lf 756688308737998872) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1810525) (lf 98967321215016) (lf 1810525) (lf 1810525))) (node (node (lf 42334217805837) (lf 1711436585663037532) (lf 12349341752) (lf 42334217805837)) (node (lf 26941055131661) (lf 3375481) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206729) (lf 113259898847256) (lf 15101206729) (lf 15101206729)) (node (lf 16980353229) (lf 9298113868637915480104) (lf 16980353229) (lf 16980353229))) (node (node (lf 83418980840614172431630340) (lf 3244301) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639465) (lf 3506559) (lf 3825639465) (lf 3825639465)) (node (lf 974871) (lf 112155286781980) (lf 974871) (lf 974871)) (node (lf 8929278100447367282850) (lf 7822320306140008218676) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7969822186296669536392) (lf 3309863) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1630403) (lf 1135030259721961507) (lf 1630403) (lf 1630403)) (node (lf 15101272277) (lf 1032220) (lf 15101272277) (lf 15101272277)) (node (lf 1957999) (lf 1135030259721961530) (lf 1957999) (lf 1957999)))) (node (node (node (lf 10268778629) (lf 2056315) (lf 123159530176596) (lf 10268778629)) (node (lf 352291) (lf 3359067) (lf 352291) (lf 352291)) (node (lf 8707854109071898132676) (lf 98966247473176) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 6510321693) (lf 11274764328) (lf 6510321693) (lf 6510321693))) (node (node (lf 1216014781350232070) (lf 1720444884832075870) (lf 2097312) (lf 1216014781350232070)) (node (lf 1450033) (lf 3473785) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 10201579544) (lf 64327135043605) (lf 64327135043605)) (node (lf 778271) (lf 1134999473530830888) (lf 778271) (lf 778271))) (node (node (lf 117110136316053) (lf 3375385) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 1008898681950502947) (lf 12416622745) (lf 12416622745)) (node (lf 1777815) (lf 8456192028) (lf 1777815) (lf 1777815)) (node (lf 16443613413) (lf 123157382692916) (lf 16443613413) (lf 16443613413))) (node (node (lf 3959660571) (lf 3506491) (lf 3959660571) (lf 3959660571)) (node (lf 8412634141899923931268) (lf 810731499300290584) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101272217) (lf 12080021534) (lf 15101272217) (lf 15101272217)) (node (lf 8389566549) (lf 138546921832506) (lf 8389566549) (lf 8389566549))))))
set_option maxRecDepth 524288 in
private def p10443 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa320b2c165056100be03e8460801b00bc006427f8356118a02ac0550925092e074827f04fa09c41688230846f05740684231810a072e11e81af82ae024a073c0a3019d0396073818b01c906b61188183046d04960c1818b035d006605580d08027004c00c40f383320a7a05dc1250139025e06f8078812305fc0e5408f82fe0264053401f82f6007c02e80728077067c23981c6801b02ec006803a810f01fc1354037835200dc0474083835a05dc0e54081810e0614048405983f604d2004c0090722025c0c4807d01060204009815900b203cc125417982f20a420b8c171038d04560998114839b05a4155417d82620e1a09bc17d026e0732252c27b043507d603181f50721128e0c181c6894301fc0d5808c891f067c2474489833e122414e40cb819602ba0dcc04d0371126e03f808c892f013c0dc4493834a00c4244c2a704ce123a237c20f043111ae03e809288ab050422a821688a705641694449891e11240e3444d88fe071a0fcc1f90411111e13d8218804f009c07084a0859f040c09341438332059409780fb02850b260108070858707ec24b42c182ae0862155c2ab040a124a15ec18b04790aee11482b5841e08f2156c20f05590ac60cc81ff006211340a0414788de071a0a1c14308960a9c0a3428d834203ec1468142841b083c0f0c221047903fe0f080fe841711540a041d3841a074c10541cf84a2073a12dc1ab08e9092e125825a824f0464093426b834a09aa0dcc1b909110a860df845284e706e4139429f810a126a14ec1b908d502a60bd8446812b06fc04a409d813a02a205ac09f016904a60dd8128828b04e40a241418272050211ec1bd0479025e0df8096847f06f411f41278376049a001c2b500050936161824c82b30af40ac427b857a0aea120c2c904810636167818c849f0b3c13d424b8582092a0e7c2b1039d063614f818c84830a840c64159853a0562001c24f0005071610781c18452021403d4093837e024a0a3c1b9038904d60bc81b3028d04060de8240814f070409a40a18142029a07ac0f50201072e0e081ca839307040e441498276052207fc0f501fd07360e081cc894301a4228449f8356123a24ec1ab08f9123e03e808a851b0a3408541c78372071a1e2c0df00be123a1c8c1bf00c6024a096c12d021d08be1e3839101b208ba03ac04b00e908be1e383c509160f32116c1e90435075e117822d03ad0a3e15e828e891706f4114848a88bf086c15b82cd859e06f4166823c829b067c114807f08be053c0a6807a893705bc114845e815b05ec05641438272050a151c2670505043e081810e84d30694134426b80aa09a2037c20f01b206fc031817500de09aa128c003054609420d7c1bf035d02b610380ac8933018c036414b827606d40a544978272012c0a2447980d201ca044c03301110a4e167829288e3062c0c1808a855704e40b48055040a06940a241478276051a148c13b0521063e0dc846b08e207ca0b5c13b036a081c0c740f182d611e2056c13b036a0aaa037c2cf05020adc12f80f1043602b4037449580c6116e0df845a88b3018c0768459052d01ee0de807a8927115410c4469837a11a2156c1b9033a0884156426b84d60b34049818b047908ce100823280f701ec0494491822e10ea247c06902f601d2246c13903fe051223bc1ab02ea07fc23b448b841e11a2130c06300fa036c0ba81a5009e098222bc45701dd1196124843e889f008c227445588960ae2159c20f08a909f6164827c851704e40cc8031040a11920a5c17b02950a261458288852b0acc14a4463809e07fc2314479809e01b2235c16f033e071a156c23d08de071a155c05f029509ce1408287059e0ab413582ab08f2024a082c13b020906be2358063055e024c1458272826b06bc09a81c88913067c0b8846b00da0aa4131c2bd04c5116e22d809288af115c1664487827606cc0a544858276052a0a3c0fd028d120e019808c89030234019804088ff0ab4155447d80fe022a130c06d0116099c130445380fa018c229809283eb07d4036447b84d60b3c14080ee88f3053c0e34477809e09a609c826888eb088c119445f837a071c15282cf04d60b3422f446183561182231c16b0272118a239c0ed08e30aac156828688df0a94236c2cf059911ae0b881c688d308f416682cf08cf0a0407642c785920b1a232c44d02890a5e0df808501250a3614b82c905190a6615e829888ab06f41108455047a0b1c16482d088c70514036829705920982230c1bd0442115416382c904da0b4422fc09302ae08f2134c14505320af4134808a88bb01a403a4271855a09c2133c2c904cd116e076845984d6115e167828088ab08841194453811609ac167826483db07040f64291836603f40a4427581b605d40374105835a052a002c1050009092e125800284bb02ac058424d849a000a12bc25d056a095a0c7c179029504961608274824704940c78122814b028400881e3014907b60d68177039107ae167826a83a30acc148415b838205f409b81c8822f07b40e881ea822b045c0ad811488a3060403b444f830201e2226c2a708970b2414b444984ce0b24153444781c6017c03b41f584d60b3c12f415f837e0214114809500f708f413882ad05ad01c603d815f00e107ce06a80ec832b07cc0fa81d6806306e40b28199038d00b601680310329) (ReplayFast.packedGroup 6 0x36006833b01b611641fa4001815610c40008432801b017402d800d00de011414e82ff047a0c22037c31b031e0c02022c2a5055e11b414482bb03e60c82006c00500ea0a9415382af03d611b4133828900de055c07680d301b2003404282bb012a0c2418b803d00f100362368329061e0ac40808025018a02ac01e81f70082011405780bd0266003203cc025018a067c240407582de0a7401881c7060a066c1038135060501be23681eb052e0ca415a818b0125017602e805a80bf091c21f405d81b6116402e80db00c60f4c0dc835c80bb036c22c812501b6018c0b7800500ba0aa41318499009605ac1af849707e501760b8829d00620d5c1ac82070269016e19880db08b20fb2004c0d901b60c42002c009081e01d40ce808f0012103403a819d011e09240bb807d000a05a40ff81a3027a0024018816508860a9c07c81d304ce112c1638483091a012c14681ad03e2048c0998222805b012c1464005801206742058075000a023c124817b00120a441114005826605e402e805f026a045400281db03a900160bd81b3027605e407e8023023e016c0898161000a00b408d806e80eb00242028075033a05fc0d3800900d20a4409b810702e6054c0ff80fb074611540a081e901a60a6c03c81d1002e043209bc0750012090c09b840282a70914004840a821b05cc129815302190676101819c848b01b403a419d80120caa03ac249085e05dc004840d080a05bc0ce807507cd08de025848e84070024207817700fa002410184770815080e036820300121032111c1210805080e0e1846480eb0a9c133807d037e088c03a84a082ef00241b14121822e11040f483a281e30b4c13d821680df04cc07e812080130024037825708c9027622b82ba80df080c004817701ba08da02bc4a30569002602b800902ee119403780d901b60c540bf83c5043a0edc1a4804b034a01f4045826508da0aec1d0406f80de09140bb406f80ae122c232805700120c9c0318175042201bc1a381fb04be1264025834901e203dc1db405780ae002404e80d901b60efc1a0825782fe0a4204ec09d00ae00240bb825702fe0f1410e842706f2012c0d2847d054603b212bc4590681091606f8237848610e204ec00907f5015e004842b001205dc02b83c501be091417e82fb084e10e40cc803101b20a9415383bf03d6099c1ff8085052e02540328067015610d404e827706f211f4046805300520942101c00901b60cf202bc0090682124c1ff403980ae095c01c418d810a092a05dc0bb01d9024613d81fb0405002600484648107036c1924075854a0a9c163818c801308dc004817f0486020c0488197046601d4069843c80eb083416b827105a2099c03a836e846f08dc004817704ba07fc0d1817f043a012c2338299059611d41ae425d846e00240bb83c506e108de03e800902fe05dc12e816903fe08da12ec00902fe05dc1e2821d0096127c133828302fe0a441da80d901d908de134804b043b037c22e4219843a10ea004c1770192086411b806d001108de10c820d05a20b1c11b81a303fe00bc23a8300846f01b419c423383fe0aca10cc24301060cfc031837701b609fc21241f981ba10da0c2c47b012504960b7820f00c60d1c09282a5030a01ea08ac0fd004604520efc41303d20ec20c9c0db03e901d603e80930116018403a419187260c740bd8290830b06140e3411f8326064409a80fd03f2077c08f419d833a071a100c20101aa03b4142827b040608cc0c2845a8407053c16040bb8176116a0c6c1a7031a047411a41fd82ae12920bbc3dd00da1192082c337059e0cc205dc285029e0412028c07d02ee03540f9845b05060a140ab826704f6086405d808a806b06a403e80d5041e097411b81f308d207f4101806500ce0a041418285044e11b4133827b0202022c046821b03ca014401a81ce84d705a4102826a87bb0f8c21183dc887b083c11084688847108c0e982010879108e21183e387c607fc0e9843c87c712a410283e289530f8c0b4837504d701f413544a787aa035c1d144558806082c1d1444780d2038403b425d841e1184076814f088e0a1210ac0e104b9068607082c8821705cc0d080fb0282085408542f181aa0214178814f08b50bc604280d503e6116c082828484a705a422a423d81aa122a0e0c20f05760704169814f088d041613d82c081ef05dc082400581ee00120acc10902b108de10784608013036c22c8009042207fc178421181b605d41078210841302ac06e80ae802b030400a40bb809607ec082406d8486020a00dc1190035005605582368013036c0318175037e083c110823d068e0b4c16b82b704be09c410c827500da07fc00440018002005405d825283ab0754104449381b6116222fc01b05a10af6107822908bd084610c82b703d611b415e8390832b084c108819488cf05a42464463841e118a105c1e9034203ec105411183d204420b8c19b02e10c7606a80db0639118e03181c0846703b422d828303160b1c1194387870e0d1e0f5846d068d118622d818b08d10e1e06d8466868f0ad40c58390856307ac236809503160ad2155c17501b6086a11bc0dd014602ba10ec36703d20d1a105c16904150076034823700f1006e09c81a10481000600d80010039025e03480968417082c10e429180d200840708078851b038c164416782ce)) (q (ReplayFast.packedGroup 6 0x1ca012c34b041e01cc06483c7045e011c05580dd018a00941bd80b103ce0d1c15b82aa81930f1c03983c10187013405940a783de029a039c073063102f6114818c80e701cc11740b3841e035400e405786fa0d2c1e4807d00ad029e02180b4814b0264000409785a209b41148230809f069402782a080c7018c03e807a811301f4046826503d611b4235815703c1021606c822c80ef008403b4083834608ca03ac04b01ed01ce0bf8099052101c610780f10575016e0b782ac80ab025c077405182de051c15d404781b6122a021c25104f10066110807d030a03bc0ab8018807b0994162849d04b600de025805a805b021404a401f810a11b40f58229039500661668280802f07ac236823f0202062c0d74009814a078c01380f4800b01a40708018800301d40008047000a023c20640058002101400b800900ea0004002801f036205fc0e48291025604c401680c908160e8c2538072805b102c1ea83a3080e08740f481030096059a00fc03d00a9005e000800500a206c404140098002101400281b500ea05ec034801f014e041c065804b0522000401e80ad081a07b409581310012010c15b82b9057e0a4c13381d1002e05cc1d184a703d20af41f3401780fa00dc1e381a902e60e9420481e9020604640878017018602240164043800a000403a804302f60a4405381730166083c03883a28167000420840a7800a00040da80510107056c2014043815a0f5201ec03d0386010a038c1e901ae086a01ec075038601440bd82910386000401e405180a20156000840c80a3000403a80510046100a028c00100a210040008075030205bc23c804b06c2067c224405180a2010e021800107aa0d8c02a840a80a301d40bd84790096066c0b7800108920d8a021c001081a00240cf804302e6071c154828f000a01d4056800100a2005c0108405025e05cc20583a301f60442028c07501be067c0b981c7054e099c11b8070808701440218074808f0004023800880eb00041958001001901460008402808f1044022c14d07cd00f60838247024100c60fd846e801b104423183e680130d8c000c00d001200040188291034205fc0bd804b0912011200ec46900a203b2006c00900020314071801c800300c40048001020e001403a800d01b6034c19f81b100fa0c9410782bb045207140af82d105aa0b641258061007a09f414a8289018e03ac07780b3017e02ac05e80d103ee057405381c9066a04ac0988104801b001403a8031000205cc0418047063e0cfc135820f08d2003419c404780fa05cc02381f5009a0f92041c083067e122c192408380fa05cc02381f50096013c02e842480eb01d406d833b006201d404180db029a0cfa03ac03100b20cec03e849480b311cc14e403180120164018825706e500c6004805900ea034c164804b01aa070c0008173000a0d44056836f0062050c0cc82a5054e0dac236844b036e05140fd824706ee0ad410f823a80eb0164004800102e601d414881a102f6012c145836e80eb070c004805906a2038c123843880b3016403a8001060e0ddc023c06302e606fc107834700ae0adc12f81890316011c10d407581aa036c17f4059801207e406d8306808f09d415a810908a50026000804700b2001400480f900ea03540838397073e0ef41dc80ad057607140d8808f02fe07241da82d105a605540ef812b08960a3c08540f9873e122c1de4009808e00241cf814d077903ce025847c8197052407f848480f301e40764097889a0a1a03cc45b03fa0a1203ac107092101ce102820a80b30164023831280b30004023800900fa0ef402bc0db00c605cc0df820f068e01ec15b825f0722061c10d827502b209ba019c03301d9011e0008107022e07a421d40098002041c08b821880030024000817f052200240028001011e06c40ad817f039204c40df836700fa011c06a80d907260e6c1d783a9074e02b411482bb0232117c1d540478832122c1f64045883e09ac1ef403382de00ca021c1810046025a020c03106dd00ce140828708da11fc02b402d8082011c01e812b025100060048001008a01640428181004601a4039802d00960dcc0768281050607ac133809508fa020401e81a90066010c099841a80b30604011835b00d2025c039802d07a20fe402581f3041e11a4028c28304ce11c2022c009000201140b78181004601a404b844f01a600ec028819903360164178848b03f60dc409a836c80b30d4c1a7834d00b20702028c085053e09cc0f98352808b0604011806900e6012c244835c805b034c034844e8003000401680d501b20f641e7819107b603cc1eb402d882a05bc01d83668003002400280ad008a034c06c8001018a0d141cd83ad029a0eba000c075005a0eb4010806b000100b6028814d075e00b4244407587360076010828d0156032c00e4045800a0024056804500ea122c20b407582de00ec028c36901e60d92022c0ad07d60fa41aa819900fa09cc076400d83060142004c045001a00140d8815b06460214199820f091608a415d81c502be034c004824b05a20b540308155007a031405580c704fa0a5406880eb02ba02cc05381c9017a0cb4095813103ee049c197406f80fa116a02ec20701ed011606d817500c6003400281b102b6011403e845903ea0fbc025804f04220fa402dc1fb01ed01161aa81c506d1) (ReplayFast.packedGroup 5 0x3ac00580a6803b004c0128031007a083c008848b01da118400e828500c2053c025827b01be008c01c4049803200441dd80d909160fda01ec031004a004c008803d002f00d403e820f002211a40768461003a02ec0c18227044a0a04141814f00ca019c02581fb002e0ac4133807903ca02340ec800b0052052c024826b05d20b940e7404985e60bd40e74035803201f400882f705f20f84135806f016602ec210814f009607ec0bd8035090e107201ec0d501b20e5201cc3eb010a0e72018c011071500be028839e804b004421440138022026c03a40118022004c052801b034a00c4130802f004a00dc192402f8022004c052801b006209840d28169005e0c9418f8097017a122c22580c701a6036406480a3062500de03e8229012e0274133827d00ed004e1c780370362004401c817f00360e0403f822905760b440478099070a0724009817c80730e3c1868047070100de0088031037a083c01b807d0032029400d8139034a098416e82db064e08a404b81c5013a057c120826704fa0194033802b08fa126c0758053016e029a01bc38d00620044041801a80630e3c052804f006100be01b80d5002200ba01bc011003608140b4808707f900c6008801a805f083c0e6801a80230044052802f002200c4056837e806300dc0188037047a0e0201bc011014a0e3a008c01101b600e40238037070100e600880db07fa11641c74011805e004402e804b040e0c3419f832500fa007c04e80970452122c05e826504fa034c06c80c7010203ac18980e7016e0092008c049007200441f2803706fd004601c80c3071e01f4008403980720c2c01e83208093035406d831e80730c34018833e805f00bc0364019844206ac10682d1058e08d404481bf00fa083c03d81510482047400c82d704e20254133808b001602e40148063009208040418038811306ac044407580020c3201ec20f08c20074076804b050a024407b403782ea01f410881fb00ea07d2017c099005d00c606a80b303e601bc0258285029e03dc13d8030805f00bc19e833f064a00dc15d402f81b600bc216848b07f500be017804709260e3a017c3fd005e0e0201bc46d007900be0d582a1006e00ba064c0c9019d032e0108446809f0cfc027838e809b0f0c1178229009a0012064c2c3019901ce0ae816300e501de07580b70119006e1c4801b014a01da00dc01b083d01de1f883890816124c19c404d818e063200dc36f00360fc200ac0210029006e212814d0711004e0dd801a802301340084007800e004a008c17503250026008800880e7038c03b403381aa00ca011c02308a1015e0b6812c804b0f341e3802500ae))) (q (q (ReplayFast.packedGroup 4 0x12c032806700e6001406380e901ca08ac04f80b7016a0b8c02140098026001c007801700fa0a7415281eb07fa024c0308003004202a400c80c5041e0aa413d816f002a079c10b801b0022091c1048489009604fc00484448033001c06080030146004c0108208800f003c00c80d9033e00bc003801980b2003a00bc00f053a0a94236838105760e3a003c0d90779000e007829d05520a3c1538267054a07ac0cf816f0026005c00c801d029a00ec24d847d052e00b402a80d90016012c0328067017e00a417782ed0732000c1268027002a096412a83db03ce00fc0038056803b005c1e9401986fe005e0c7800e802b008410a400f802600440128031003a003c00a8017034a00dc1fa4017804201a4054801a802b004400a8025006200740078013004201a405483c30796013400f81a500e6099407940158026007400a800f803a009401880130022006400b80d301aa0bac17383d1003e071404e80bd04ca053c05f80c7015600140ae82130042032c05880af0096003c0f381dd08fa01c405081d7032e07ec12381950471005e0098025002e00c200cc01900220f8406a8034803b00f4012803100fa083c0de801300220124056801d01b20b7c17083b3027206941ce8229003e07140af8097006e0904132806500ce09f4015808d0116) (ReplayFast.packedGroup 2 0x2c20840018002003a008c3d500060d42007c00f0705001e003832a801f000c1a1400b80060dda004c00306ee0e1c1a1400780060c1a002c40d06e6000e001801100d6026c02f40038006003c14e82af05120a9c13382a5049e07ac0cf8013000e005c03e80190012053424d847d052e00b4077800b0052)) (q (ReplayFast.packedGroup 1 0x1c001800b000200141ae8047060e0aec16b847f015a0102003c05b06e9001600080110066002a000c0050002026400380090132001c00683828017) (ReplayFast.packedGroup 0 0x306c6002c00080450705000e001800b0002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10443 : (runProg 5 (evenMask 217) (s10443,get4 s10443 0) p10443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  intro h16 h30 h56 h60 h64 h72 h78 h87 h91 h94 h95 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u31 := (R u95 Z1572 95)
  have u96 := (R u95 (R u91 (R u87 Z1603 87) 91) 95)
  have u93 := (R u95 (R u91 (R u87 Z1609 87) 91) 95)
  have u79 := (R u95 (R u91 (R u87 Z1615 87) 91) 95)
  have u127 := (R u95 (R u91 (R u87 Z1616 87) 91) 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s10443 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z2959 60),(R Z5753 u96 96),(R u1 Z3 1)⟩,⟨(R u45 Z631 45),Z3614,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1781,(R (R Z4910 u78 78) u93 93),Z1781,Z1781⟩,⟨(R u107 Z2277 107),(R (R (R (R Z5264 u56 56) u79 79) u93 93) u120 120),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u72 Z184 72),(R u45 Z3108 45),Z5855,(R u72 Z184 72)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3735,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1991,(R Z4990 u127 127),Z1991,Z1991⟩,⟨(R u45 Z2334 45),(R Z5371 u93 93),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u72 Z400 72),(R (R Z3236 u31 31) u64 64),(R (R Z7391 u16 16) u64 64),(R u72 Z400 72)⟩,⟨(R u87 Z1228 87),Z3866,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2176,(R Z5056 u127 127),Z2176,Z2176⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5439 u56 56) u120 120),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z512,Z3433,Z512,Z512⟩,⟨(R u91 Z1447 91),Z4295,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u107 Z2235 107),(R (R Z5149 u78 78) u96 96),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2556 113),Z5645,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2994 u124 124),(R (R Z5773 u96 96) u127 127),(R u1 Z37 1)⟩,⟨(R Z693 u16 16),Z3619,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1847,(R (R Z4920 u78 78) u127 127),Z1847,Z1847⟩,⟨(R u45 Z2308 45),(R (R (R Z5299 u56 56) u79 79) u120 120),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u1 Z195 1),(R u45 Z3121 45),(R (R (R Z5865 u56 56) u120 120) u127 127),(R u1 Z195 1)⟩,⟨(R (R Z957 u23 23) u27 27),Z3760,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z2018,(R (R Z5011 u93 93) u127 127),Z2018,Z2018⟩,⟨(R u45 Z2338 45),Z5383,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z3316 u96 96) u120 120) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,Z3875,Z1307,Z1307⟩,⟨Z2203,(R Z5086 u78 78),Z2203,Z2203⟩,⟨Z2483,(R (R Z5477 u56 56) u120 120),Z2483,Z2483⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z3454,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R (R Z1489 u30 30) u31 31),Z4451,(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z5164 u78 78) u127 127),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u60 Z2648 60),(R Z5719 u93 93),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u107 (R u91 Z3041 91) 107),(R (R (R (R Z5785 u56 56) u96 96) u120 120) u127 127),(R u65 Z71 65)⟩,⟨(R (R Z697 u16 16) u30 30),Z3656,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1863,Z4943,Z1863,Z1863⟩,⟨(R u109 Z2316 109),(R (R Z5323 u56 56) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3180 u30 30) u64 64),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u65 Z227 65)⟩,⟨Z1040,Z3773,Z1040,Z1040⟩,⟨(R u72 Z2084 72),(R (R Z5025 u56 56) u120 120),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u109 Z2358 109),(R (R Z5393 u56 56) u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z476,Z3325,Z476,Z476⟩,⟨(R u91 Z1410 91),Z3882,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u43 Z2218 43),(R (R (R Z5123 u56 56) u78 78) u120 120),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2506 113),(R Z5603 u93 93),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z612,Z3465,Z612,Z612⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z4529 u93 93),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u43 Z2249 43),(R (R Z5182 u78 78) u127 127),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2734,(R (R (R Z5739 u56 56) u93 93) u120 120),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R u60 Z3075 60) u64 64),(R (R (R Z5813 u56 56) u120 120) u127 127),(R Z162 u8 8)⟩,⟨(R u72 Z821 72),Z3710,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u45 Z1892 45),(R (R Z4962 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u45 Z2330 45),(R Z5351 u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3205,(R (R Z7361 u16 16) u64 64),(R Z270 u8 8)⟩,⟨Z1111,Z3859,Z1111,Z1111⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5043 u56 56) u120 120),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5408 u56 56) u120 120),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z484,Z3385,Z484,Z484⟩,⟨(R u60 Z1431 60),Z3886,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u43 Z2225 43),(R (R Z5142 u78 78) u93 93),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u49 Z2524 49),Z5620,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z616,Z3524,Z616,Z616⟩,⟨Z1731,Z4703,Z1731,Z1731⟩,⟨(R u107 Z2270 107),(R (R Z5192 u78 78) u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2924 113),(R (R Z5746 u93 93) u127 127),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u60 Z2961 60),(R (R (R Z5757 u56 56) u96 96) u120 120),(R u1 Z18 1)⟩,⟨(R u45 Z633 45),Z3615,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u43 Z1789 43),(R Z4913 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u45 Z2300 45),(R (R (R (R Z5273 u56 56) u79 79) u96 96) u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u72 Z185 72),(R u45 Z3115 45),(R (R Z5858 u56 56) u120 120),(R u72 Z185 72)⟩,⟨Z920,Z3756,Z920,Z920⟩,⟨Z1992,(R Z5003 u93 93),Z1992,Z1992⟩,⟨(R u45 Z2335 45),(R (R (R Z5378 u56 56) u96 96) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u72 Z401 72),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),(R (R Z7397 u16 16) u64 64),(R u72 Z401 72)⟩,⟨(R u87 (R u72 Z1230 72) 87),Z3868,(R u87 (R u72 Z1230 72) 87),(R u87 (R u72 Z1230 72) 87)⟩,⟨Z2177,(R (R (R (R Z5069 u56 56) u78 78) u79 79) u120 120),Z2177,Z2177⟩,⟨Z2435,(R Z5459 u93 93),Z2435,Z2435⟩⟩,⟨⟨(R u43 Z519 43),Z3434,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1453,(R Z4367 u127 127),Z1453,Z1453⟩,⟨(R u107 Z2240 107),(R (R (R (R Z5153 u56 56) u78 78) u96 96) u120 120),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2558 113),(R (R Z5648 u56 56) u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z2995 u124 124),(R (R (R Z5775 u56 56) u96 96) u120 120),(R u1 Z40 1)⟩,⟨(R (R Z694 u16 16) u30 30),Z3620,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1858,(R Z4924 u79 79),Z1858,Z1858⟩,⟨(R u45 Z2311 45),(R (R (R Z5303 u56 56) u79 79) u120 120),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u1 Z207 1),(R u45 Z3125 45),(R Z5868 u127 127),(R u1 Z207 1)⟩,⟨(R u91 (R u87 Z967 87) 91),Z3762,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z2049,(R (R (R Z5017 u56 56) u96 96) u120 120),Z2049,Z2049⟩,⟨(R u45 Z2339 45),Z5384,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z459,Z3317,Z459,Z459⟩,⟨Z1341,Z3876,Z1341,Z1341⟩,⟨Z2204,(R (R (R Z5098 u56 56) u78 78) u120 120),Z2204,Z2204⟩,⟨Z2484,Z5494,Z2484,Z2484⟩⟩,⟨⟨Z565,Z3460,Z565,Z565⟩,⟨(R (R Z1490 u30 30) u31 31),Z4452,(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨(R u43 Z2246 43),(R (R (R Z5168 u56 56) u78 78) u120 120),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z5720 u93 93),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u107 (R u91 Z3045 91) 107),(R (R Z5792 u56 56) u120 120),(R u1 Z89 1)⟩,⟨(R (R Z747 u16 16) u31 31),Z3680,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1885,(R (R Z4948 u56 56) u120 120),Z1885,Z1885⟩,⟨(R u109 Z2325 109),Z5343,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z247,(R (R Z3181 u30 30) u64 64),(R (R (R Z7311 u16 16) u30 30) u94 94),Z247⟩,⟨Z1042,Z3830,Z1042,Z1042⟩,⟨(R u72 Z2088 72),(R Z5028 u127 127),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨(R u109 Z2360 109),Z5403,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z477,Z3351,Z477,Z477⟩,⟨Z1413,Z3883,Z1413,Z1413⟩,⟨(R u43 Z2222 43),(R (R Z5126 u78 78) u127 127),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2508 113),(R (R (R Z5604 u56 56) u93 93) u120 120),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z613,Z3467,Z613,Z613⟩,⟨(R u49 (R u1 Z1694 1) 49),Z4673,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R (R Z5183 u56 56) u78 78) u120 120),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z2769,(R (R Z5742 u93 93) u127 127),Z2769,Z2769⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R u60 Z3077 60) u64 64),(R (R Z5828 u56 56) u120 120),(R Z166 u8 8)⟩,⟨(R (R (R Z826 u78 78) u79 79) u96 96),Z3712,(R (R (R Z826 u78 78) u79 79) u96 96),(R (R (R Z826 u78 78) u79 79) u96 96)⟩,⟨(R u109 Z1925 109),(R Z4980 u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u45 Z2331 45),(R Z5364 u93 93),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z298 u78 78),(R Z3207 u94 94),(R (R (R Z7365 u16 16) u30 30) u94 94),(R Z298 u78 78)⟩,⟨Z1127,Z3860,Z1127,Z1127⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5047 u56 56) u120 120),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5410,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z489,Z3412,Z489,Z489⟩,⟨(R u60 Z1432 60),Z4113,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2228 107),(R (R Z5143 u78 78) u93 93),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2550 113),(R Z5624 u127 127),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z617,Z3589,Z617,Z617⟩,⟨Z1742,(R Z4729 u127 127),Z1742,Z1742⟩,⟨(R u107 Z2272 107),(R (R Z5211 u79 79) u93 93),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2946,(R (R (R Z5748 u56 56) u93 93) u120 120),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R u60 Z2962 60),(R (R (R Z5764 u56 56) u96 96) u120 120),(R u65 Z34 65)⟩,⟨(R u45 Z634 45),Z3616,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u107 Z1819 107),(R Z4915 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u45 Z2301 45),(R (R (R Z5288 u56 56) u79 79) u120 120),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u72 Z186 72),(R u45 Z3117 45),(R (R (R Z5859 u56 56) u120 120) u127 127),(R u72 Z186 72)⟩,⟨Z932,Z3758,Z932,Z932⟩,⟨Z1995,(R (R (R Z5008 u56 56) u93 93) u120 120),Z1995,Z1995⟩,⟨(R u45 Z2336 45),(R (R Z5381 u96 96) u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u72 Z404 72),(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u72 Z404 72)⟩,⟨(R u87 (R u72 Z1233 72) 87),Z3873,(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨Z2178,(R Z5079 u78 78),Z2178,Z2178⟩,⟨(R Z2457 u16 16),(R (R (R Z5460 u56 56) u93 93) u120 120),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u43 Z525 43),Z3451,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1487 u30 30) u31 31),Z4449,(R (R Z1487 u30 30) u31 31),(R (R Z1487 u30 30) u31 31)⟩,⟨(R u43 Z2243 43),(R Z5159 u78 78),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u49 Z2576 49),(R (R (R Z5649 u56 56) u120 120) u127 127),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2998 u124 124),(R (R (R Z5779 u56 56) u96 96) u120 120),(R u65 Z67 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z3653,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1861,(R (R (R Z4933 u56 56) u79 79) u120 120),Z1861,Z1861⟩,⟨(R u45 Z2312 45),(R (R (R Z5308 u56 56) u79 79) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z225 65),(R u109 Z3137 109),(R (R (R Z5871 u56 56) u120 120) u127 127),(R u65 Z225 65)⟩,⟨Z1008,Z3763,Z1008,Z1008⟩,⟨Z2054,Z5021,Z2054,Z2054⟩,⟨(R u109 Z2356 109),Z5385,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z471,Z3319,Z471,Z471⟩,⟨(R Z1354 u94 94),Z3880,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2213 43),(R Z5119 u78 78),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2486,(R (R (R Z5505 u56 56) u120 120) u127 127),Z2486,Z2486⟩⟩,⟨⟨(R Z588 u16 16),Z3462,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R Z4465 u127 127),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u43 Z2247 43),(R (R Z5171 u78 78) u127 127),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R (R Z5721 u56 56) u93 93) u120 120),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u60 Z3067 60),(R (R Z5807 u56 56) u120 120),(R u1 Z91 1)⟩,⟨(R (R Z748 u16 16) u31 31),Z3684,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1886,Z4950,Z1886,Z1886⟩,⟨(R u109 Z2328 109),Z5347,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z256,(R (R Z3182 u30 30) u64 64),(R (R Z7319 u16 16) u64 64),Z256⟩,⟨(R Z1065 u23 23),Z3854,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u72 Z2090 72),(R (R Z5032 u56 56) u120 120),(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨(R u109 Z2361 109),(R (R Z5404 u56 56) u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z478,Z3352,Z478,Z478⟩,⟨(R u60 Z1426 60),Z3884,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u43 Z2223 43),(R (R Z5139 u78 78) u93 93),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2519 113),(R (R (R Z5613 u56 56) u96 96) u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z614,Z3498,Z614,Z614⟩,⟨(R u113 (R u65 Z1714 65) 113),Z4675,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R (R Z5188 u56 56) u78 78) u120 120),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z2778,(R (R (R Z5743 u56 56) u93 93) u120 120),Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R u60 Z3078 60) u64 64),Z5830,(R Z167 u8 8)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3719,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1953,Z4982,Z1953,Z1953⟩,⟨(R u45 Z2332 45),(R Z5368 u93 93),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z300,(R (R Z3234 u31 31) u64 64),(R (R (R Z7368 u16 16) u30 30) u94 94),Z300⟩,⟨(R u87 Z1197 87),Z3861,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2155,(R (R Z5052 u56 56) u120 120),Z2155,Z2155⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z5414 u56 56) u120 120) u127 127),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z500,Z3415,Z500,Z500⟩,⟨(R u91 Z1441 91),Z4115,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u107 Z2229 107),(R (R (R (R Z5144 u56 56) u78 78) u93 93) u120 120),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2552 113),(R (R Z5639 u56 56) u120 120),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u45 Z622 45),Z3591,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1768,(R Z4731 u127 127),Z1768,Z1768⟩,⟨(R u107 Z2273 107),(R (R (R Z5218 u56 56) u79 79) u120 120),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u60 Z2950 60),(R (R (R (R Z5749 u56 56) u93 93) u120 120) u127 127),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2991,(R (R (R Z5770 u56 56) u96 96) u120 120),(R u1 Z36 1)⟩,⟨(R (R Z692 u16 16) u30 30),Z3618,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1837,(R (R (R Z4917 u56 56) u78 78) u120 120),Z1837,Z1837⟩,⟨(R u45 Z2307 45),(R (R (R Z5294 u56 56) u79 79) u120 120),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z187,(R u45 Z3119 45),(R Z5862 u127 127),Z187⟩,⟨Z934,Z3759,Z934,Z934⟩,⟨Z2017,(R Z5010 u93 93),Z2017,Z2017⟩,⟨(R u45 Z2337 45),Z5382,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u72 Z405 72),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R u72 Z405 72),(R u72 Z405 72)⟩,⟨Z1254,Z3874,Z1254,Z1254⟩,⟨Z2202,(R (R (R Z5084 u56 56) u78 78) u120 120),Z2202,Z2202⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z5469 u56 56) u96 96) u120 120),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u43 Z530 43),Z3452,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1488 u30 30) u31 31),Z4450,(R (R Z1488 u30 30) u31 31),(R (R Z1488 u30 30) u31 31)⟩,⟨(R u43 Z2244 43),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2628,(R (R (R (R Z5713 u56 56) u93 93) u96 96) u120 120),Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u60 (R u43 Z3005 43) 60),(R (R (R Z5784 u56 56) u96 96) u120 120),(R u65 Z69 65)⟩,⟨(R Z696 u30 30),Z3654,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1862,(R Z4941 u93 93),Z1862,Z1862⟩,⟨(R u109 Z2315 109),(R (R (R (R Z5309 u56 56) u79 79) u120 120) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z226 65),(R u109 Z3139 109),(R (R Z6289 u16 16) u64 64),(R u65 Z226 65)⟩,⟨Z1036,Z3764,Z1036,Z1036⟩,⟨Z2060,Z5022,Z2060,Z2060⟩,⟨(R u109 Z2357 109),(R Z5389 u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z472,Z3321,Z472,Z472⟩,⟨(R Z1355 u94 94),Z3881,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2214 43),(R Z5121 u78 78),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2505 49),(R Z5599 u93 93),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z590 u16 16),Z3463,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R Z4467 u127 127),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u49 Z2700 49),(R (R Z5724 u93 93) u127 127),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨Z141,(R (R u60 Z3073 60) u64 64),(R Z5810 u127 127),Z141⟩,⟨(R (R Z749 u16 16) u31 31),Z3708,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1889,(R Z4951 u127 127),Z1889,Z1889⟩,⟨Z2329,(R (R Z5348 u56 56) u120 120),Z2329,Z2329⟩⟩,⟨⟨Z267,(R (R Z3184 u30 30) u64 64),(R (R (R Z7353 u16 16) u30 30) u94 94),Z267⟩,⟨Z1098,Z3858,Z1098,Z1098⟩,⟨(R u72 Z2093 72),(R (R Z5038 u56 56) u120 120),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u109 Z2363 109),Z5406,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z483,Z3375,Z483,Z483⟩,⟨(R u60 Z1428 60),Z3885,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u43 Z2224 43),(R (R Z5140 u78 78) u93 93),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2521 113),Z5619,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z615,Z3505,Z615,Z615⟩,⟨(R u113 (R u65 Z1720 65) 113),Z4701,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u107 Z2269 107),(R (R (R (R Z5189 u56 56) u78 78) u120 120) u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2787,(R Z5745 u93 93),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3105,(R (R Z5853 u56 56) u120 120),(R u72 Z178 72)⟩,⟨(R u49 (R u1 Z849 1) 49),Z3733,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1990,(R (R Z4987 u56 56) u120 120),Z1990,Z1990⟩,⟨(R u45 Z2333 45),(R (R (R Z5369 u56 56) u93 93) u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z3235 u31 31) u64 64),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R (R Z323 u8 8) u23 23)⟩,⟨Z1201,Z3862,Z1201,Z1201⟩,⟨Z2175,(R (R (R Z5053 u56 56) u120 120) u127 127),Z2175,Z2175⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5417 u127 127),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z501,Z3432,Z501,Z501⟩,⟨(R u91 Z1442 91),Z4293,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u107 Z2230 107),(R (R (R Z5147 u78 78) u93 93) u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2553 113),(R (R Z5643 u56 56) u120 120),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u45 Z628 45),Z3595,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1780,(R Z4908 u78 78),Z1780,Z1780⟩,⟨(R u107 Z2275 107),(R (R (R Z5243 u56 56) u79 79) u120 120),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u60 Z2958 60),(R (R Z5752 u93 93) u127 127),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10443 ok10443)
