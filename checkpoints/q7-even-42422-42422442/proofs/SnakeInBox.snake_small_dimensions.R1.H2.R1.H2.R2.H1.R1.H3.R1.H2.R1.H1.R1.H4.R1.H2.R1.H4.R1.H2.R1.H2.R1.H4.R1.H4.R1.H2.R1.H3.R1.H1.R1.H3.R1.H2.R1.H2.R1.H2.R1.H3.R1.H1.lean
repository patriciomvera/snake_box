import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s32044 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 319523) (lf 7600896311467144855576) (lf 319523) (lf 319523)) (node (lf 175926222979120) (lf 78074720927756) (lf 175926222979120) (lf 175926222979120)) (node (lf 1585320401457348696) (lf 846774597486788644) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10268778629) (lf 3539321) (lf 10268778629) (lf 10268778629)) (node (lf 97318390292621) (lf 98966650126366) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262138234951729288) (lf 882808890453426188) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 9003056036550084984874) (lf 1925227) (lf 1925227))) (node (node (lf 13892837519) (lf 13087703092) (lf 13892837519) (lf 13892837519)) (node (lf 16308986035) (lf 9371954894725486215220) (lf 16308986035) (lf 16308986035)) (node (lf 6510223439) (lf 1153014973027663892) (lf 6510223439) (lf 6510223439)) (node (lf 2023543) (lf 936856487249707076) (lf 2023543) (lf 2023543))) (node (node (lf 954862087049461892) (lf 1143993478645252112) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1531963) (lf 1827004) (lf 1531963) (lf 1531963)) (node (lf 1826967) (lf 127555160834096) (lf 1826967) (lf 1826967)) (lf 3178761))) (node (node (node (lf 1335443) (lf 3457353) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 123155503644696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 101164465455116) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 140750106165284) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 918841536031588368) (lf 11476770955) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 113260301500446) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162629) (lf 1153055654421626892) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 9002839867066505691184) (lf 7315497005) (lf 7315497005))) (node (node (lf 10035389090457605734408) (lf 12886237248) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11363716797751741415444) (lf 8265042170506912530496) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 123709085573321) (lf 1044938477575929876) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693417238545760312) (lf 8707908142365311565886) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1237127) (lf 7084387473004291375120) (lf 1237127) (lf 1237127)) (node (lf 138001528610995) (lf 140752455090226) (lf 138001528610995) (lf 138001528610995)) (node (lf 15101272277) (lf 129754720993336) (lf 15101272277) (lf 15101272277)) (lf 3408153))) (node (node (node (lf 11074084997) (lf 3539285) (lf 11074084997) (lf 11074084997)) (node (lf 101166882259080) (lf 1144013269854748700) (lf 101166882259080) (lf 101166882259080)) (node (lf 8412634141899923931268) (lf 9002749775282748817420) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 114361826410534) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217707533) (lf 10939990040) (lf 42334217707533) (lf 42334217707533)) (node (lf 130854635831466) (lf 109962706092076) (lf 130854635831466) (lf 130854635831466)) (node (lf 121509793800333) (lf 936852086116188174) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976913) (lf 9003074054247129382960) (lf 7449976913) (lf 7449976913))) (node (node (lf 3422724115) (lf 14227767331) (lf 3422724115) (lf 3422724115)) (node (lf 134702859460757) (lf 8265069196502723313736) (lf 134702859460757) (lf 134702859460757)) (node (lf 1990867) (lf 107763145932836) (lf 1990867) (lf 1990867)) (lf 14093884494345342271550)) (node (node (lf 972878684850667656) (lf 139647641436176) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564735) (lf 78074452492296) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 114362363281476) (lf 1827037) (lf 1827037)) (lf 3522847))) (node (node (node (lf 13355835527) (lf 3309923) (lf 13355835527) (lf 13355835527)) (node (lf 12550758539) (lf 1008919572671741980) (lf 12550758539) (lf 12550758539)) (node (lf 57729796874249) (lf 6789194529629104635916) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 8560118005998136262698) (lf 1892455) (lf 1892455))) (node (node (lf 43432789794823) (lf 1008913529518686238) (lf 43432789794823) (lf 43432789794823)) (node (lf 12953460909) (lf 7600923348458071916596) (lf 12953460909) (lf 12953460909)) (node (lf 131405666967695) (lf 17181081620) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443662515) (lf 1098981675520393272) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801155093) (lf 5829855753602429288464) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 139651802185806) (lf 1515577) (lf 1515577)) (node (lf 974937) (lf 96768432144426) (lf 974937) (lf 974937)) (lf 141304291655872)) (node (node (lf 1279072873654468628) (lf 86871619387416) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 140200686117023) (lf 846766899026231304) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241820701) (lf 134156391448686) (lf 6241820701) (lf 6241820701)) (lf 3309867)))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 9371783742546483036184) (lf 1400995) (lf 1400995)) (node (lf 106115557171377) (lf 6493920523659648335884) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345441489) (lf 846777896021721124) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915460059277) (lf 9371783745845017919518) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302231115) (lf 1071960074803331084) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 1153055656434892842) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854093) (lf 954865381221548067) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339638579237) (lf 105565599039546) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448841) (lf 8707655917696434176020) (lf 5436448841) (lf 5436448841)) (node (lf 17114783987) (lf 1044949475376562256) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080579607) (lf 7600770206279531741200) (lf 2080579607) (lf 2080579607)) (node (lf 11585104751532957909018) (lf 15972810847) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9076798002143725928598) (lf 17181311024) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3326217))) (node (node (node (lf 872488965) (lf 3539277) (lf 872488965) (lf 872488965)) (node (lf 1324114368157466630) (lf 864777994168942620) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 46734143692805) (lf 127552744914956) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892547) (lf 1153035864822644772) (lf 1892547) (lf 1892547))) (node (node (lf 13624270987) (lf 9664225296) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 123155906297886) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344237589254090412032012) (lf 96766553096206) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307833233580) (lf 1044938479454978096) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114908697059465) (lf 1144021520621748288) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702859460787) (lf 112163071557696) (lf 134702859460787) (lf 134702859460787)) (node (lf 114912724066449) (lf 1153035863748902932) (lf 114912724066449) (lf 114912724066449)) (node (lf 8255332411) (lf 1153051260133146692) (lf 8255332411) (lf 8255332411))) (node (node (lf 10330428896601853558792) (lf 7600923328666862616592) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150620029098) (lf 127557510332520) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272217) (lf 12752224318) (lf 15101272217) (lf 15101272217)) (lf 3522841))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (node (lf 127555698294920) (lf 927847081589604380) (lf 127555698294920) (lf 127555698294920)) (node (lf 5302198343) (lf 1062926485121449996) (lf 5302198343) (lf 5302198343)) (node (lf 7852564517) (lf 134153036005414) (lf 7852564517) (lf 7852564517))) (node (node (lf 112709673787525) (lf 107212987154460) (lf 112709673787525) (lf 112709673787525)) (node (lf 1450033) (lf 8265096202707324796972) (lf 1450033) (lf 1450033)) (node (lf 8117504253868195217548) (lf 90169885884436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315726417) (lf 9002839868166017318962) (lf 7315726417) (lf 7315726417))) (node (node (lf 12013707411) (lf 1144030866671910996) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 9371900862525073948744) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632900) (lf 130852890460196) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141304358985919)) (node (node (lf 1946378251) (lf 954846689523630104) (lf 1946378251) (lf 1946378251)) (node (lf 69823216705567) (lf 846758102933078024) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056415) (lf 17181474884) (lf 2056415) (lf 2056415)) (lf 3260709))) (node (node (node (lf 9739988966106397196292) (lf 3457393) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 1144030862041055260) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485861384) (lf 1153018271025725452) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6912794663) (lf 936852087995236394) (lf 6912794663) (lf 6912794663))) (node (node (lf 113809185431691) (lf 878304193461829676) (lf 113809185431691) (lf 113809185431691)) (node (lf 1466419) (lf 9371810779537410097204) (lf 1466419) (lf 1466419)) (node (lf 8191291231262545068174) (lf 6789140490831622602772) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679253) (lf 8707746009480191049784) (lf 7852679253) (lf 7852679253))) (node (node (lf 83418980840614172431630340) (lf 7526956208386795044880) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362543129) (lf 139653010145376) (lf 4362543129) (lf 4362543129)) (node (lf 778263) (lf 107763548586026) (lf 778263) (lf 778263)) (lf 3162371)) (node (node (lf 1302559) (lf 8264916047727113371672) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 8707628889501600137224) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 6494019616045590200356) (lf 14832804045) (lf 14832804045)) (lf 3195187)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 7822320290746845429784) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 869299194305118384) (lf 8707529812508821061644) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214564942032) (lf 1153022670682914852) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 9371810767442782191646) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214411) (lf 8707745985290935238668) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 9002812845468741419056) (lf 16846282987) (lf 16846282987))) (node (node (lf 26939175837705) (lf 1008913531397734458) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412517) (lf 113262180548666) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448785) (lf 8707664924895688933396) (lf 5436448785) (lf 5436448785)) (node (lf 2023655) (lf 1062977068025610344) (lf 2023655) (lf 2023655))) (node (node (lf 10268893331) (lf 7527046280379342618640) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559979) (lf 2097375) (lf 105016045559979) (lf 105016045559979)) (node (lf 729173) (lf 129754318340146) (lf 729173) (lf 729173)) (lf 3408145))) (node (node (node (lf 1409392645) (lf 3457359) (lf 1409392645) (lf 1409392645)) (node (lf 15637815461) (lf 11543085084) (lf 15637815461) (lf 15637815461)) (node (lf 97926681115943859833552900) (lf 17181016076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 792726996127137830) (lf 1925283) (lf 1925283))) (node (node (lf 1155085) (lf 878288798956634136) (lf 1155085) (lf 1155085)) (node (lf 12819243151) (lf 7822230229749414133804) (lf 12819243151) (lf 12819243151)) (node (lf 114912724082829) (lf 130851414065166) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307430383788) (lf 140750106263600) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 114910844559501) (lf 1144024269602144328) (lf 114910844559501) (lf 114910844559501)) (node (lf 103916265447589) (lf 116561118134336) (lf 103916265447589) (lf 103916265447589)) (node (lf 941365585509941392) (lf 1153055654958497812) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114816699) (lf 1153052360450097232) (lf 17114816699) (lf 17114816699))) (node (node (lf 10330573028832560988168) (lf 109960827043856) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115557187765) (lf 140752455336016) (lf 106115557187765) (lf 106115557187765)) (node (lf 761883) (lf 15839232108) (lf 761883) (lf 761883)) (lf 3473693))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994520700901422022666) (lf 927851479636181020) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13893181639) (lf 6789167508031340363788) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 846773498377797674) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046280383705464964) (lf 123158389325852) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477585) (lf 9371954890327439704108) (lf 4362477585) (lf 4362477585)) (node (lf 1695823) (lf 101165002326036) (lf 1695823) (lf 1695823)) (node (lf 1657385143260479568) (lf 1153035865762168882) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 15944596496403) (lf 15033983072) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416606359) (lf 113263388508236) (lf 12416606359) (lf 12416606359)) (node (lf 134705007206549) (lf 11811553318) (lf 134705007206549) (lf 134705007206549)) (lf 9445881521099734106334)) (node (node (lf 10671579275) (lf 6641539518842936737816) (lf 10671579275) (lf 10671579275)) (node (lf 12953575611) (lf 96766150443016) (lf 12953575611) (lf 12953575611)) (node (lf 1663131) (lf 17181573200) (lf 1663131) (lf 1663131)) (lf 3211559))) (node (node (node (lf 9740205143287027277830) (lf 3309941) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 59926403964965) (lf 7822194193255813709854) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614601) (lf 9002812825677532119052) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 1098981674580869162) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671497359) (lf 1144021519279570988) (lf 10671497359) (lf 10671497359)) (node (lf 92487031319405306755432466) (lf 9371846808334429126708) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1712209) (lf 1153011674492731412) (lf 1712209) (lf 1712209)) (node (lf 7852433461) (lf 1153035866164822072) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516071190661) (lf 711647907975233552) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622745) (lf 122608164110348) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038938879508502) (lf 134151828045866) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3252619)) (node (node (lf 10551960982613777399822) (lf 7084360455804573614104) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2089151) (lf 882808890184990728) (lf 2089151) (lf 2089151)) (node (lf 778271) (lf 1153014974101405732) (lf 778271) (lf 778271)) (lf 3391797)))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 113259898847256) (lf 11611185285) (lf 11611185285)) (node (lf 1153027620096901296) (lf 9395552268) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 106994141370981130044981282) (lf 1044938478649671716) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5033287691) (lf 878285499884830736) (lf 5033287691) (lf 5033287691)) (node (lf 103915460010125) (lf 109961766567966) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634004080183119200394) (lf 8707908114877520871436) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 7231952435987167510576) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035244958226898321416) (lf 13087752250) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 64325255864341) (lf 123157785346106) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223377) (lf 9002839851673342902292) (lf 6510223377) (lf 6510223377)) (node (lf 1693418338862825560) (lf 140753327587436) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10671546515) (lf 7527082309176361648144) (lf 10671546515) (lf 10671546515)) (node (lf 103916399648923) (lf 14161510438) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510288921) (lf 104465953177656) (lf 6510288921) (lf 6510288921)) (lf 3178773))) (node (node (node (lf 4630683653) (lf 3391829) (lf 4630683653) (lf 4630683653)) (node (lf 12416589961) (lf 918833285130780700) (lf 12416589961) (lf 12416589961)) (node (lf 125908377247941) (lf 6789140486433576091660) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 103366038798374) (lf 1876069) (lf 1876069))) (node (node (lf 42333143932939) (lf 954870333587488792) (lf 42333143932939) (lf 42333143932939)) (node (lf 16040583339) (lf 7822257251347178405932) (lf 16040583339) (lf 16040583339)) (node (lf 114912724033677) (lf 846770197963816974) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 1153029268558086192) (lf 17114718439) (lf 17114718439))) (node (node (lf 936845489248256140) (lf 1144026468625399884) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 134702591025317) (lf 139650862661696) (lf 134702591025317) (lf 134702591025317)) (node (lf 696403) (lf 97867541135396) (lf 696403) (lf 696403)) (node (lf 2089087) (lf 1153052362329145452) (lf 2089087) (lf 2089087))) (node (node (lf 828746454143238280) (lf 8265069165716397735952) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105565801365684) (lf 846753704886501384) (lf 105565801365684) (lf 105565801365684)) (node (lf 1007691) (lf 107764890763326) (lf 1007691) (lf 1007691)) (lf 3408159))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 927853678659469340) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 40136939708425) (lf 8707628891700623392780) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 1153018273038991402) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 1597468) (lf 1171471) (lf 1171471)) (node (lf 11879686289) (lf 7600896326860307644468) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929465358) (lf 127553281785876) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657384043480219696) (lf 882808893406216248) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 15944596496389) (lf 17046986878) (lf 15944596496389) (lf 15944596496389)) (node (lf 1107989974287270038) (lf 8265096221399022469198) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9003002018649834406036) (lf 15838576678) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9408965512754617893054)) (node (node (lf 837756402512576650) (lf 7526983234382605828120) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575583) (lf 127552476479496) (lf 12953575583) (lf 12953575583)) (node (lf 6510321749) (lf 17181769832) (lf 6510321749) (lf 6510321749)) (lf 3162411))) (node (node (node (lf 10268778631) (lf 3424633) (lf 10268778631) (lf 10268778631)) (node (lf 59926672416781) (lf 7379508364282998194206) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668971721) (lf 8707691942095406694412) (lf 128107668971721) (lf 128107668971721)) (node (lf 860233) (lf 8707746001783609655338) (lf 860233) (lf 860233))) (node (node (lf 113810124955787) (lf 954870335466537012) (lf 113810124955787) (lf 113810124955787)) (node (lf 16308936883) (lf 8265096207105371308084) (lf 16308936883) (lf 16308936883)) (node (lf 44535523155985) (lf 846770198366470164) (lf 44535523155985) (lf 44535523155985)) (node (lf 134706416615604) (lf 1153055657374416952) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 810731505810817156) (lf 900799095143366672) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953526453) (lf 14161362986) (lf 12953526453) (lf 12953526453)) (node (lf 1777815) (lf 12617908272) (lf 1777815) (lf 1777815)) (lf 3326211)) (node (node (lf 999903581552459918) (lf 98966247473176) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738356228145) (lf 1071960074534895624) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826975) (lf 8707655926492527198244) (lf 1826975) (lf 1826975)) (lf 3359035))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 155653) (lf 155653)) (node (lf 352291) (lf 7822257240352062128152) (lf 352291) (lf 352291)) (node (lf 106115691421873) (lf 846754804666581004) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585320401457348688) (lf 8707664933691781955620) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110511187370117) (lf 3187075) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915460059301) (lf 9371756724247253647390) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262142083443769480) (lf 936852085981970444) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 1153049059365027882) (lf 7315742763) (lf 7315742763))) (node (node (lf 7600770206283894702214) (lf 1144013269854748707) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16308920467) (lf 139650057355316) (lf 16308920467) (lf 16308920467)) (node (lf 53331750412305) (lf 6567833605142233874452) (lf 53331750412305) (lf 53331750412305)) (node (lf 974963) (lf 1044942878306795588) (lf 974963) (lf 974963))) (node (node (lf 954862087250813060) (lf 6346391609265000529936) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638576115755) (lf 14161576004) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023623) (lf 129754184122416) (lf 2023623) (lf 2023623)) (lf 3211529))) (node (node (node (lf 1597587) (lf 3391821) (lf 1597587) (lf 1597587)) (node (lf 161630826807302) (lf 9371954879332323426328) (lf 161630826807302) (lf 161630826807302)) (node (lf 1663171) (lf 12617613324) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 7674728330355460833316) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 1008913528579162128) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 8265096195010743402526) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 1153002877996924942) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 1153022671488221232) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 79724190736521) (lf 12885450816) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916265447603) (lf 109964048269376) (lf 103916265447603) (lf 103916265447603)) (node (lf 114912858284177) (lf 1098981673104474132) (lf 114912858284177) (lf 114912858284177)) (node (lf 2056315) (lf 8707800059272789360708) (lf 2056315) (lf 2056315))) (node (node (lf 1253401) (lf 102264245534736) (lf 1253401) (lf 1253401)) (node (lf 102816351084699) (lf 140752455139384) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368585) (lf 130854232637496) (lf 14564368585) (lf 14564368585)) (lf 3424537))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 127555698294948) (lf 12482723868) (lf 127555698294948) (lf 127555698294948)) (node (lf 8412670170696942895236) (lf 1153011673955860492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 127555966140454) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217805837) (lf 10201096216) (lf 42334217805837) (lf 42334217805837)) (node (lf 130853696258190) (lf 112161729380396) (lf 130853696258190) (lf 130853696258190)) (node (lf 130305886822541) (lf 1044938477173276686) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976881) (lf 1153051258790969392) (lf 7449976881) (lf 7449976881))) (node (node (lf 82814444134824463330082835) (lf 14227767363) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322458773) (lf 113263120072776) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728659) (lf 114360215797796) (lf 1728659) (lf 1728659)) (lf 115457101795695841518534718)) (node (node (lf 972878684850651272) (lf 810731499300290584) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35738356244511) (lf 846754804398145544) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810635) (lf 127556503011396) (lf 1810635) (lf 1810635)) (lf 3178789))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 15772115115) (lf 13825064988) (lf 15772115115) (lf 15772115115)) (node (lf 99135754527527676485877828) (lf 846773496364531724) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944167) (lf 8707691958588081111082) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961593089371192508422) (lf 10603487262) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879686289) (lf 7822284277342989189172) (lf 11879686289) (lf 11879686289)) (node (lf 131405532717199) (lf 6272631656766815633428) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315699) (lf 140750106329144) (lf 16846315699) (lf 16846315699))) (node (node (lf 29139004465157) (lf 6346364587667236257808) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953542169) (lf 123159530176596) (lf 35737953542169) (lf 35737953542169)) (node (lf 729111) (lf 97867943788586) (lf 729111) (lf 729111)) (lf 141304291655872)) (node (node (lf 1279072873654468620) (lf 9371657641756916432920) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1564859) (lf 7231862342004387381256) (lf 1564859) (lf 1564859)) (node (lf 6241755165) (lf 17181818990) (lf 6241755165) (lf 6241755165)) (lf 3506477)))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 7822284261949826400280) (lf 1466531) (lf 1466531)) (node (lf 141300197728441) (lf 6567707499954620760076) (lf 141300197728441) (lf 141300197728441)) (node (lf 9445746397716005191888) (lf 7010591500505180471332) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 13490069641) (lf 3383707) (lf 13490069641) (lf 13490069641)) (node (lf 130304812884139) (lf 7822284265248361283614) (lf 130304812884139) (lf 130304812884139)) (node (lf 7181279307) (lf 1098981672567603212) (lf 7181279307) (lf 7181279307)) (node (lf 16846266603) (lf 6789203556619568693296) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175854089) (lf 954865386523361338) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339638579221) (lf 109963645616186) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535388905489) (lf 9002803822876323872788) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023667) (lf 1062963873886077008) (lf 2023667) (lf 2023667))) (node (node (lf 1677910023) (lf 8264852992934283558928) (lf 1677910023) (lf 1677910023)) (node (lf 11585104751532957843482) (lf 16376291444) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777753) (lf 101167015591986) (lf 1777753) (lf 1777753)) (lf 3195149))) (node (node (node (lf 1409359877) (lf 3359055) (lf 1409359877) (lf 1409359877)) (node (lf 1324114368157466630) (lf 954849988058529820) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 97926681115943860034904130) (lf 129751768203276) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 9003074047650059616292) (lf 1892515) (lf 1892515))) (node (node (lf 11476885643) (lf 13087408144) (lf 11476885643) (lf 11476885643)) (node (lf 12819243179) (lf 9371954882630858309662) (lf 12819243179) (lf 12819243179)) (node (lf 100344827885064449117683724) (lf 101164599672846) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1067481769849749676) (lf 1062952877964492848) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114910844559503) (lf 918844288233209928) (lf 114910844559503) (lf 114910844559503)) (node (lf 99517816152213) (lf 7822347334334842257472) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556881) (lf 1153049057888632852) (lf 123709085556881) (lf 123709085556881)) (node (lf 8255266875) (lf 1153055658179723332) (lf 8255266875) (lf 8255266875))) (node (node (lf 10330573011789929414664) (lf 8265006115321614434320) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224227824150620029082) (lf 127558315638888) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564270233) (lf 13154877508) (lf 14564270233) (lf 14564270233)) (lf 3375389))) (node (node (node (lf 11074183301) (lf 3391835) (lf 11074183301) (lf 11074183301)) (node (lf 1044936280432214152) (lf 954868679756480540) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 6912811079) (lf 140746883907596) (lf 6912811079) (lf 6912811079)) (node (lf 6778560549) (lf 140753326932006) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552868493) (lf 107214463729692) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416605713) (lf 116559775957036) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707800064226900869260) (lf 93468420816916) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315726385) (lf 1153022671622438962) (lf 7315726385) (lf 7315726385))) (node (node (lf 12013756563) (lf 15033172003) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 123158724870216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762089264516544363790356) (lf 134151425392676) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141304358953199)) (node (node (lf 3959660571) (lf 10200776728) (lf 3959660571) (lf 3959660571)) (node (lf 1432179870104240158) (lf 90169080578056) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 2056403) (lf 127557308317776) (lf 2056403) (lf 2056403)) (lf 3309861))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131661) (lf 15033171996) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614661) (lf 6789203536828359393292) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 1044938479052324906) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365063) (lf 1008913530458210348) (lf 87420906365063) (lf 87420906365063)) (node (lf 11289668610479358230546) (lf 7822320306140008218676) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 8781650092566125297806) (lf 846766899831537684) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679221) (lf 1153029269094957112) (lf 7852679221) (lf 7852679221))) (node (node (lf 83418980840616371656237060) (lf 8264825971336519286800) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1405158271937314840) (lf 9395920908) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 974919) (lf 114360618450986) (lf 974919) (lf 974919)) (lf 3187075)) (node (node (lf 34636696838159) (lf 94568200896536) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325179) (lf 846773496096096264) (lf 17114325179) (lf 17114325179)) (node (lf 794719) (lf 6789167521225479897124) (lf 794719) (lf 794719)) (lf 3227955)))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 10773348927598900822020) (lf 109961363914776) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9445602264933595545776) (lf 9002677717688710758412) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214564909264) (lf 855787294299766820) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511117) (lf 7600959365160463040542) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772262603) (lf 1153029266142167052) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 1153019372953288752) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361882121) (lf 12482723875) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412501) (lf 8265096210403906191418) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223433) (lf 9002812830075578630164) (lf 6510223433) (lf 6510223433)) (node (lf 7986913337) (lf 1071984267280367720) (lf 7986913337) (lf 7986913337))) (node (node (lf 10671562903) (lf 94567664025616) (lf 10671562903) (lf 10671562903)) (node (lf 105016045559963) (lf 116011094540324) (lf 105016045559963) (lf 105016045559963)) (node (lf 5973385241) (lf 134152364916786) (lf 5973385241) (lf 5973385241)) (lf 3457297))) (node (node (node (lf 2483134469) (lf 3490127) (lf 2483134469) (lf 2483134469)) (node (lf 12416491657) (lf 837768490630152220) (lf 12416491657) (lf 12416491657)) (node (lf 117111747322053) (lf 6272631652368769122316) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 103365501861926) (lf 1990851) (lf 1990851))) (node (node (lf 15944059559947) (lf 878296495538143256) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040583345) (lf 8264952087519248678956) (lf 16040583345) (lf 16040583345)) (node (lf 130305886871749) (lf 17181032462) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 8707718983484380266544) (lf 1957999) (lf 1957999))) (node (node (lf 792713258540826760) (lf 954875284275494988) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 103916265447573) (lf 9371900858127027437632) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008921229322190992) (lf 11006165028) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16846315707) (lf 1153055658985029712) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330573028832560971784) (lf 7600977371862391160848) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115557187757) (lf 140753461166163) (lf 106115557187757) (lf 106115557187757)) (node (lf 680011) (lf 15973449838) (lf 680011) (lf 680011)) (lf 3490077))) (node (node (node (lf 1006706695) (lf 3440993) (lf 1006706695) (lf 1006706695)) (node (lf 10994736881380184383522) (lf 954873077803057180) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 13490512007) (lf 846770197829599244) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 7231916403891613597738) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891648401546) (lf 286748) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1369129474381414416) (lf 139649520484396) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 61028331806735) (lf 12617678868) (lf 61028331806735) (lf 61028331806735)) (node (lf 1657385143260479536) (lf 9003074055346641010738) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 29138736029715) (lf 1144037461594194016) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819308695) (lf 116561923440716) (lf 12819308695) (lf 12819308695)) (node (lf 134704470204565) (lf 12348489766) (lf 134704470204565) (lf 134704470204565)) (lf 9445881521099733975230)) (node (node (lf 12550660251) (lf 6862900447727854010392) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405471) (lf 101164197019656) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056347) (lf 129757942218856) (lf 2056347) (lf 2056347)) (lf 3227943))) (node (node (node (lf 9740205143287027277828) (lf 3252619) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 59926403964941) (lf 94568603549726) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035269) (lf 1153019370537369612) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 140750106214442) (lf 1908841) (lf 1908841))) (node (node (lf 113810124972175) (lf 837768490630152227) (lf 113810124972175) (lf 113810124972175)) (node (lf 11289920815357025861650) (lf 112162266251316) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 44535523156041) (lf 103364025434132) (lf 44535523156041) (lf 44535523156041)) (node (lf 13724904574675183108148) (lf 8707908139066776682552) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108257235077) (lf 810727101253779472) (lf 117108257235077) (lf 117108257235077)) (node (lf 1581241) (lf 14161182740) (lf 1581241) (lf 1581241)) (node (lf 1777875) (lf 17181261866) (lf 1777875) (lf 1777875)) (lf 3285391)) (node (node (lf 10551960982613777367054) (lf 7527082313574408159256) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325151) (lf 936852085713534984) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 6567833613938326896676) (lf 1843423) (lf 1843423)) (lf 3522869)))) (node (node (node (node (lf 1204363) (lf 3375433) (lf 1204363) (lf 1204363)) (node (lf 15369347237) (lf 8265096191712208519192) (lf 15369347237) (lf 15369347237)) (node (lf 1597507) (lf 93467883945996) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 1062952877159186468) (lf 1892581) (lf 1892581))) (node (node (lf 5033517067) (lf 878304191582781456) (lf 5033517067) (lf 5033517067)) (node (lf 130304812884133) (lf 112160789856286) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 1153049057351761932) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 7674674293757002055728) (lf 1941613) (lf 1941613))) (node (node (lf 10035389073414974177288) (lf 927847087293972544) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64324987297813) (lf 9371954898024021098554) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858317001) (lf 1153022669609173012) (lf 114912858317001) (lf 114912858317001)) (node (lf 1693418338862825528) (lf 140753461805166) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1237139) (lf 8264952072126085890064) (lf 1237139) (lf 1237139)) (node (lf 138001394393267) (lf 122608164356138) (lf 138001394393267) (lf 138001394393267)) (node (lf 729161) (lf 107764488110136) (lf 729161) (lf 729161)) (lf 3277077))) (node (node (node (lf 4630814725) (lf 3424597) (lf 4630814725) (lf 4630814725)) (node (lf 15637881009) (lf 927840484519739420) (lf 15637881009) (lf 15637881009)) (node (lf 117111747289221) (lf 846766899294666764) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 103366441500710) (lf 7315726437) (lf 7315726437))) (node (node (lf 15944059559941) (lf 1008895936929988632) (lf 15944059559941) (lf 15944059559941)) (node (lf 16040419471) (lf 102266124582956) (lf 16040419471) (lf 16040419471)) (node (lf 121510062301325) (lf 846773496498749454) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718415) (lf 1153035865627951152) (lf 17114718415) (lf 17114718415))) (node (node (lf 936845489248256136) (lf 1008919579315667022) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702591025301) (lf 7600977402648716738632) (lf 134702591025301) (lf 134702591025301)) (node (lf 679955) (lf 101166076067876) (lf 679955) (lf 679955)) (node (lf 14093884496544902529118) (lf 1153055660864077932) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 972861642219094152) (lf 113259361976336) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105565801365676) (lf 7231754255613330292744) (lf 105565801365676) (lf 105565801365676)) (node (lf 614427) (lf 130854635290686) (lf 614427) (lf 614427)) (lf 3440927))) (node (node (node (lf 10134560903) (lf 3539297) (lf 10134560903) (lf 10134560903)) (node (lf 12550774955) (lf 1008918473160097820) (lf 12550774955) (lf 12550774955)) (node (lf 57729796874309) (lf 9002776796880513089548) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 846774597889441834) (lf 16443547845) (lf 16443547845))) (node (node (lf 17043571204103) (lf 139651063988252) (lf 17043571204103) (lf 17043571204103)) (node (lf 1581233) (lf 7822257255745224917044) (lf 1581233) (lf 1581233)) (node (lf 100949364644900102929432590) (lf 129752305074196) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 936852088934760504) (lf 7852679219) (lf 7852679219))) (node (node (lf 29139004497941) (lf 17046683715) (lf 29139004497941) (lf 29139004497941)) (node (lf 135252279705750) (lf 116562057658446) (lf 135252279705750) (lf 135252279705750)) (node (lf 9002984002601856041108) (lf 15972810790) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141304358772929)) (node (node (lf 15944730714125) (lf 7600770210677578252312) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114341567) (lf 129751499767816) (lf 17114341567) (lf 17114341567)) (node (lf 6510321741) (lf 130857722298476) (lf 6510321741) (lf 6510321741)) (lf 3195179))) (node (node (node (lf 110511187370119) (lf 3449251) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403915789) (lf 7600869293167915466782) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769540) (lf 9002839847275296391180) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257865) (lf 1153029268155433002) (lf 15638257865) (lf 15638257865))) (node (node (lf 13892706443) (lf 1008913530995081268) (lf 13892706443) (lf 13892706443)) (node (lf 102816485367955) (lf 116560312827956) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750412361) (lf 8560054943508725055508) (lf 53331750412361) (lf 53331750412361)) (node (lf 134706416484532) (lf 882809993186279486) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 954846693886673028) (lf 918813493921284112) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288703129) (lf 14966669354) (lf 106115288703129) (lf 106115288703129)) (node (lf 2023635) (lf 104465416306736) (lf 2023635) (lf 2023635)) (lf 3482023)) (node (node (lf 999903581552427150) (lf 9371756720948718764056) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 175926223028280) (lf 140750105935880) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843297) (lf 9002803831672416895012) (lf 1843297) (lf 1843297)) (lf 3391803))))) (node (node (node (node (node (lf 155655) (lf 3408193) (lf 155655) (lf 155655)) (node (lf 417827) (lf 8264979098121896673304) (lf 417827) (lf 417827)) (node (lf 141300197744829) (lf 81373255860236) (lf 141300197744829) (lf 141300197744829)) (node (lf 1585320401457315920) (lf 9002812838871671652388) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13490004101) (lf 3219847) (lf 13490004101) (lf 13490004101)) (node (lf 95119232770189) (lf 7822257243650597011486) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443753096) (lf 1044938477039058956) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 9003074050948594499626) (lf 7449960491) (lf 7449960491))) (node (node (lf 1187857) (lf 1144013269854871604) (lf 1187857) (lf 1187857)) (node (lf 8929061900174174208146) (lf 7822284280641524072506) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436465169) (lf 6789194534027151147028) (lf 5436465169) (lf 5436465169)) (node (lf 1040503) (lf 1071964476071067716) (lf 1040503) (lf 1040503))) (node (node (lf 1237015) (lf 6641539514444890226704) (lf 1237015) (lf 1237015)) (node (lf 11584834533905444192282) (lf 15839518828) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1630359) (lf 130853695766576) (lf 1630359) (lf 1630359)) (lf 3227913))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 161635054706722) (lf 139648178307096) (lf 161635054706722) (lf 161635054706722)) (node (lf 1613893) (lf 107761535320076) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 8560172045895129923620) (lf 1925351) (lf 1925351))) (node (node (lf 10403045515) (lf 9663963152) (lf 10403045515) (lf 10403045515)) (node (lf 8707655931444491223180) (lf 116558836432926) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 90169483231246) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 882808892869345328) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 97316511015053) (lf 13087801408) (lf 97316511015053) (lf 97316511015053)) (node (lf 103915996995749) (lf 7600977398250670227520) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709085573265) (lf 140750106034196) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523833451) (lf 1153035866970128452) (lf 8523833451) (lf 8523833451))) (node (node (lf 31337759301641) (lf 7379562399781945344016) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001260109995) (lf 116012436914256) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368537) (lf 134152767569976) (lf 14564368537) (lf 14564368537)) (lf 3473689))) (node (node (node (lf 10000375941) (lf 3424599) (lf 10000375941) (lf 10000375941)) (node (lf 127555161325704) (lf 900825483422728220) (lf 127555161325704) (lf 127555161325704)) (node (lf 8412670172895966150788) (lf 765688905285812236) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 129754989428774) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017446539126980612) (lf 13087473688) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176731369614) (lf 7822347323339725979692) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 130306960629901) (lf 1062952875682791438) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449944113) (lf 1153055656837546032) (lf 7449944113) (lf 7449944113))) (node (node (lf 10134659219) (lf 14228676692) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 9371873840927309676616) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 127554355527716) (lf 1744981) (lf 1744981)) (lf 141304358985975)) (node (node (lf 1269787) (lf 864774695634042904) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 8781289765007005958152) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056413) (lf 129755526299716) (lf 2056413) (lf 2056413)) (lf 3195173))) (node (node (node (lf 13745036271621) (lf 3375473) (lf 13745036271621) (lf 13745036271621)) (node (lf 8633913990596238000266) (lf 1008922871206674460) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135164195684672269221896) (lf 8707655913298387664908) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 855787294702420010) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365067) (lf 10603749406) (lf 87420906365067) (lf 87420906365067)) (node (lf 106114751766673) (lf 8265006135112823734324) (lf 106114751766673) (lf 106114751766673)) (node (lf 131405532684431) (lf 6493992585651732906004) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 7674701319752812838968) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190509573) (lf 6641512492847125954576) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362543157) (lf 9371954912317672259668) (lf 4362543157) (lf 4362543157)) (node (lf 680007) (lf 101166478721066) (lf 680007) (lf 680007)) (lf 141304291655872)) (node (node (lf 10478164980977407000588) (lf 6862963498122637312024) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819325087) (lf 103363220127752) (lf 12819325087) (lf 12819325087)) (node (lf 15101305045) (lf 17181868148) (lf 15101305045) (lf 15101305045)) (lf 3309873)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 105563317338136) (lf 1351717) (lf 1351717)) (node (lf 141300197728433) (lf 6789068428839538032652) (lf 141300197728433) (lf 141300197728433)) (node (lf 1013431976714764496) (lf 8707691955289546227748) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13490135177) (lf 3408255) (lf 13490135177) (lf 13490135177)) (node (lf 130303739125901) (lf 8265006123018195828766) (lf 130303739125901) (lf 130303739125901)) (node (lf 5167996939) (lf 140750105968652) (lf 5167996939) (lf 5167996939)) (node (lf 15906726091) (lf 846774598292095024) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898505) (lf 954865381221621818) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864371) (lf 112162668904506) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510223437) (lf 1153018271562596372) (lf 6510223437) (lf 6510223437)) (node (lf 17114783975) (lf 1071971073140834384) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080563219) (lf 86871082516496) (lf 2080563219) (lf 2080563219)) (node (lf 11585104749883086422042) (lf 2097235) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510288981) (lf 12617924658) (lf 6510288981) (lf 6510288981)) (lf 3244303))) (node (node (node (lf 2483101701) (lf 3408207) (lf 2483101701) (lf 2483101701)) (node (lf 12416589989) (lf 1008893184392282140) (lf 12416589989) (lf 12416589989)) (node (lf 97926681079912863791333380) (lf 130851279847436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 1153051257985663012) (lf 1990891) (lf 1990891))) (node (node (lf 13624500363) (lf 1144021517400522768) (lf 13624500363) (lf 13624500363)) (node (lf 11879669903) (lf 139648580960286) (lf 11879669903) (lf 11879669903)) (node (lf 100344827939109294114947084) (lf 12617629710) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307833036972) (lf 1071960077219250224) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 97316510998665) (lf 1008916280780783688) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702322573477) (lf 8265069192104676802624) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085524113) (lf 9003074038853966594068) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114816755) (lf 1153049061915164752) (lf 17114816755) (lf 17114816755))) (node (node (lf 10330573028832560988180) (lf 105562780467216) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9224227824150619963546) (lf 129756533588076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 761931) (lf 13960183888) (lf 761931) (lf 761931)) (lf 3391773))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 1008911876090232860) (lf 1400875) (lf 1400875)) (node (lf 4899528711) (lf 6494019602851450667020) (lf 4899528711) (lf 4899528711)) (node (lf 15906709733) (lf 6567833617236861780010) (lf 15906709733) (lf 15906709733))) (node (node (lf 774698310208405636) (lf 116559171977244) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362477613) (lf 9371900847131911159852) (lf 4362477613) (lf 4362477613)) (node (lf 8707854107422429315212) (lf 96766955749396) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315529777) (lf 882808893003563058) (lf 7315529777) (lf 7315529777))) (node (node (lf 7748434236364146507923) (lf 15033720928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 139651399532616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632852) (lf 17181212708) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140204578889967)) (node (node (lf 3959676955) (lf 1143997876691763224) (lf 3959676955) (lf 3959676955)) (node (lf 1432213955031851038) (lf 9127116808) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 1728667) (lf 129756331606096) (lf 1728667) (lf 1728667)) (lf 3326245))) (node (node (node (lf 9740205138888510980100) (lf 3506545) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926672416811) (lf 17046683676) (lf 59926672416811) (lf 59926672416811)) (node (lf 110514274869385) (lf 846774595876175884) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 1062952877561839658) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956871) (lf 11544059948) (lf 9731956871) (lf 9731956871)) (node (lf 11289920815357093109794) (lf 8265042163909842763828) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 8781650092566125265038) (lf 8707601874500905631764) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852564565) (lf 8560226100085774745656) (lf 7852564565) (lf 7852564565))) (node (node (lf 99516071190675) (lf 83572547584016) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526453) (lf 14161117196) (lf 12953526453) (lf 12953526453)) (node (lf 581655) (lf 127554758180906) (lf 581655) (lf 581655)) (lf 3195139)) (node (node (lf 10551960965571011592206) (lf 9371720692151699734552) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200551866527) (lf 846777894142672904) (lf 140200551866527) (lf 140200551866527)) (node (lf 778319) (lf 846770199440212004) (lf 778319) (lf 778319)) (lf 3277107)))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 112160387203096) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151800) (lf 1153002877862707212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942183) (lf 882808892064038948) (lf 942183) (lf 942183))) (node (node (lf 2885787659) (lf 3539327) (lf 2885787659) (lf 2885787659)) (node (lf 130304812916909) (lf 7822320294045380313118) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980235) (lf 8707800028486463782924) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 846777896827027504) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398541) (lf 12483584058) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339638464533) (lf 116560715481146) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750363153) (lf 1153019371074240532) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986815033) (lf 1099005865044639848) (lf 7986815033) (lf 7986815033))) (node (node (lf 10268893319) (lf 6862999522521609830416) (lf 10268893319) (lf 10268893319)) (node (lf 138001528627387) (lf 122608164306980) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510288969) (lf 17181327410) (lf 6510288969) (lf 6510288969)) (lf 3522833))) (node (node (node (lf 4630618117) (lf 3539279) (lf 4630618117) (lf 4630618117)) (node (lf 15637880997) (lf 864790088797028380) (lf 15637880997) (lf 15637880997)) (node (lf 125908377215173) (lf 6493992581253686394892) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 1062942977795899430) (lf 1990819) (lf 1990819))) (node (node (lf 24740152582155) (lf 878300893584719896) (lf 24740152582155) (lf 24740152582155)) (node (lf 16040468623) (lf 98967589650476) (lf 16040468623) (lf 16040468623)) (node (lf 130305886871693) (lf 846766899428884494) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523735119) (lf 1153025970023153712) (lf 8523735119) (lf 8523735119))) (node (node (lf 936828446616682632) (lf 1008918479804039244) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702859493557) (lf 123158187999296) (lf 134702859493557) (lf 134702859493557)) (node (lf 1008921229322158224) (lf 93469494558756) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16846250171) (lf 1153051262549065832) (lf 16846250171) (lf 16846250171))) (node (node (lf 101715094446217) (lf 8265060158517142978576) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916399665325) (lf 76974940848136) (lf 103916399665325) (lf 103916399665325)) (node (lf 1007699) (lf 16376103028) (lf 1007699) (lf 1007699)) (lf 3522845))) (node (node (node (lf 2617319431) (lf 3473761) (lf 2617319431) (lf 2617319431)) (node (lf 10994736873683535806474) (lf 1008916274136809500) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8486430125394151096454) (lf 7231889365801174908940) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 8707655929791062081578) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891447050372) (lf 1335324) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450157) (lf 7084387492795500675124) (lf 1450157) (lf 1450157)) (node (lf 100949364644900102929465414) (lf 104463537258516) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657385143260282928) (lf 1153051258925187122) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 29139004465171) (lf 1144037463741677664) (lf 29139004465171) (lf 29139004465171)) (node (lf 104465954128022) (lf 123158993305676) (lf 104465954128022) (lf 104465954128022)) (node (lf 9003002018649834406084) (lf 1540134) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445881521099197104318)) (node (node (lf 12550627475) (lf 7084261376612771282968) (lf 12550627475) (lf 12550627475)) (node (lf 140200686117051) (lf 12617580552) (lf 140200686117051) (lf 140200686117051)) (node (lf 9224371956932425629850) (lf 130857453863016) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3260711))) (node (node (node (lf 84122371432583) (lf 3375481) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055082509) (lf 6862999530218191224862) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455598217) (lf 846777894411108364) (lf 114912455598217) (lf 114912455598217)) (node (lf 860263) (lf 7674728333653995716650) (lf 860263) (lf 860263))) (node (node (lf 13892722831) (lf 837768491234181172) (lf 13892722831) (lf 13892722831)) (node (lf 12550840499) (lf 7822347327737772490804) (lf 12550840499) (lf 12550840499)) (node (lf 53331750412365) (lf 6494019607249497178132) (lf 53331750412365) (lf 53331750412365)) (node (lf 134705544077493) (lf 9003074058645175894072) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136316053) (lf 837748699420655632) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526425) (lf 14161313828) (lf 12953526425) (lf 12953526425)) (node (lf 1777863) (lf 97868346441776) (lf 1777863) (lf 1777863)) (lf 3293443)) (node (node (lf 999886538786652302) (lf 7822230218754297856024) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325151) (lf 1044938476770623496) (lf 17114325151) (lf 17114325151)) (node (lf 1827023) (lf 6789194542823244169252) (lf 1827023) (lf 1827023)) (lf 3211577)))) (node (node (node (node (lf 1335435) (lf 3408201) (lf 1335435) (lf 1335435)) (node (lf 12148056197) (lf 116558433779736) (lf 12148056197) (lf 12148056197)) (node (lf 565315) (lf 96766418878476) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 1071960076413943844) (lf 1925349) (lf 1925349))) (node (node (lf 9597722763) (lf 864780748316999696) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 7822347315643144585246) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710789) (lf 9003074034455920082956) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742797) (lf 8560118009296671146032) (lf 7315742797) (lf 7315742797))) (node (node (lf 10035389090457605750796) (lf 1008913531800387648) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11363446580124630417428) (lf 139650460008506) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 123709085573325) (lf 882808890990297108) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693418338862694456) (lf 8707746012778725933118) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10671546503) (lf 98965710602256) (lf 10671546503) (lf 10671546503)) (node (lf 103916399583387) (lf 116011094638640) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973286937) (lf 114361557975096) (lf 5973286937) (lf 5973286937)) (lf 3293461))) (node (node (node (lf 9463472261) (lf 3473749) (lf 9463472261) (lf 9463472261)) (node (lf 15637815433) (lf 1008905279020367900) (lf 15637815433) (lf 15637815433)) (node (lf 8412670172896167502018) (lf 7231862344203410636812) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 104466221613094) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957921293) (lf 1008913529116033048) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040583311) (lf 105564659515436) (lf 16040583311) (lf 16040583311)) (node (lf 130306155323533) (lf 846777894545326094) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144045712696983758) (lf 9003056039848619868208) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 936845489248239752) (lf 13826023502) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 103915996881045) (lf 8265060189303468556360) (lf 103915996881045) (lf 103915996881045)) (node (lf 1745107) (lf 12617809956) (lf 1745107) (lf 1745107)) (lf 14093884496544902398014)) (node (node (lf 972878684850667668) (lf 116557896908816) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 103916332548268) (lf 8707493781512778776584) (lf 103916332548268) (lf 103916332548268)) (node (lf 1007643) (lf 134153170223166) (lf 1007643) (lf 1007643)) (lf 3473695))) (node (node (node (lf 13355786375) (lf 3162467) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 13690830876) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 1153014972490792972) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 8707664936990316838954) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789811215) (lf 954852741804097566) (lf 43432789811215) (lf 43432789811215)) (node (lf 1450129) (lf 102266661453876) (lf 1450129) (lf 1450129)) (node (lf 100949364644899552838074382) (lf 130851816718356) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577896691) (lf 1044938479991849016) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190542357) (lf 17047249022) (lf 46731190542357) (lf 46731190542357)) (node (lf 135252682408086) (lf 9371900865823608832078) (lf 135252682408086) (lf 135252682408086)) (node (lf 9003002017000365523092) (lf 16375513126) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249059040)) (node (node (lf 1279038238836817932) (lf 7822131139562495524888) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575583) (lf 134149546344456) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 134156257230956) (lf 6510321693) (lf 6510321693)) (lf 3244331))) (node (node (node (lf 84122371432581) (lf 3473785) (lf 84122371432581) (lf 84122371432581)) (node (lf 11068532859376786243596) (lf 7822230222052832739358) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7969930299079227113608) (lf 1153022669072302092) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241481) (lf 1153035865225297962) (lf 15638241481) (lf 15638241481))) (node (node (lf 10671480967) (lf 12080021539) (lf 10671480967) (lf 10671480967)) (node (lf 133603213615283) (lf 9371900851529957670964) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436465225) (lf 8707628896098669903892) (lf 5436465225) (lf 5436465225)) (node (lf 1103514964915290292) (lf 1044939579771912254) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 954862087250813074) (lf 1008885487810871312) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12416622745) (lf 14966718512) (lf 12416622745) (lf 12416622745)) (node (lf 1728663) (lf 107763951239216) (lf 1728663) (lf 1728663)) (lf 3514795)) (node (node (lf 8191210140077751713934) (lf 7379535382582227583000) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223028272) (lf 1153051256106614792) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 1153018272636338212) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506491))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 102264782405656) (lf 1351843) (lf 1351843)) (node (lf 141300197744817) (lf 6272559594774731063308) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345474257) (lf 1153019372147982372) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10268844169) (lf 3416479) (lf 10268844169) (lf 10268844169)) (node (lf 130303739125925) (lf 102265185058846) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 1062952875548573708) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 1153051258388316202) (lf 7181262891) (lf 7181262891))) (node (node (lf 9346855575561) (lf 864793393975787578) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 8265006138411358617658) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 846773496901402644) (lf 53331750395977) (lf 53331750395977)) (node (lf 974951) (lf 1098986073835339844) (lf 974951) (lf 974951))) (node (node (lf 1677910035) (lf 7084261372214724771856) (lf 1677910035) (lf 1677910035)) (node (lf 11585104751532957909034) (lf 15972810835) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2023575) (lf 134152230699056) (lf 2023575) (lf 2023575)) (lf 3293449))) (node (node (node (lf 1089541) (lf 3490125) (lf 1089541) (lf 1089541)) (node (lf 1324114368157466630) (lf 810734797835190300) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 46734412161093) (lf 114358605185036) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 8707800041680603316260) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 10939924496) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 9371900839435329765406) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 93468018163726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307833233612) (lf 936852088397889584) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 114908697059469) (lf 1144019869408149568) (lf 114908697059469) (lf 114908697059469)) (node (lf 103915996995733) (lf 8265060184905422045248) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709085556937) (lf 8560226080294565445652) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523833403) (lf 1153049061109858372) (lf 8523833403) (lf 8523833403))) (node (node (lf 31337759285257) (lf 7527136352371890192400) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010609527555859234970) (lf 122609506680912) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101272265) (lf 17181376568) (lf 15101272265) (lf 15101272265)) (lf 3490073))) (node (node (node (lf 11074117765) (lf 3539287) (lf 11074117765) (lf 11074117765)) (node (lf 127555698196616) (lf 918839882200645660) (lf 127555698196616) (lf 127555698196616)) (node (lf 1630279) (lf 103363488563212) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 130854501072934) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787531) (lf 1144021517937393688) (lf 112709673787531) (lf 112709673787531)) (node (lf 130854635831438) (lf 113261241024556) (lf 130854635831438) (lf 130854635831438)) (node (lf 8707854109071898132676) (lf 1071960074937548814) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449747505) (lf 8707691962986127622194) (lf 7449747505) (lf 7449747505))) (node (node (lf 10403094675) (lf 1144030864524427348) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 116561655005256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 129753378816036) (lf 64327135043605) (lf 64327135043605)) (lf 141304358985967)) (node (node (lf 2080612379) (lf 918817891967795224) (lf 2080612379) (lf 2080612379)) (node (lf 69823350956063) (lf 81372987424776) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810587) (lf 134153572876356) (lf 1810587) (lf 1810587)) (lf 3227941))) (node (node (node (lf 40133852274697) (lf 3441009) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 14227767324) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 9002803818478277361676) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927719) (lf 882808892466692138) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956875) (lf 13087522846) (lf 9731956875) (lf 9731956875)) (node (lf 12953460881) (lf 105565196386356) (lf 12953460881) (lf 12953460881)) (node (lf 8781650092566125297862) (lf 6567779561946705330196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007157) (lf 8707718987882426777656) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 6862873421732043227152) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639449) (lf 139652204838996) (lf 3825639449) (lf 3825639449)) (node (lf 679959) (lf 12617859114) (lf 679959) (lf 679959)) (lf 17248813248)) (node (node (lf 1279072873654419468) (lf 7822194189957278826520) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 17114325179) (lf 846770197561163784) (lf 17114325179) (lf 17114325179)) (node (lf 15101305037) (lf 103365099175972) (lf 15101305037) (lf 15101305037)) (lf 3162419)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 10773132750418740527108) (lf 9371810764144247308312) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 141300197695665) (lf 846758103201513484) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564942040) (lf 9002839860469435924516) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7379382255801213173892) (lf 3441023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915728511141) (lf 105563719991326) (lf 103915728511141) (lf 103915728511141)) (node (lf 7181295691) (lf 8707718963693170966540) (lf 7181295691) (lf 7181295691)) (node (lf 15906726059) (lf 8707664940288851722288) (lf 15906726059) (lf 15906726059))) (node (node (lf 44533509398543) (lf 954870335869190202) (lf 44533509398543) (lf 44533509398543)) (node (lf 29140480991253) (lf 7822347331036307374138) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395921) (lf 6789203541226405904404) (lf 53331750395921) (lf 53331750395921)) (node (lf 2089207) (lf 1098992670905106512) (lf 2089207) (lf 2089207))) (node (node (lf 2080563207) (lf 9371657637358869921808) (lf 2080563207) (lf 2080563207)) (node (lf 105016045559987) (lf 2097363) (lf 105016045559987) (lf 105016045559987)) (node (lf 5973385289) (lf 127555295051826) (lf 5973385289) (lf 5973385289)) (lf 3375377))) (node (node (node (lf 4630585349) (lf 3440975) (lf 4630585349) (lf 4630585349)) (node (lf 11879620745) (lf 10603446300) (lf 11879620745) (lf 11879620745)) (node (lf 97926681115941660810297348) (lf 134149814779916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 1153055656032239652) (lf 1925315) (lf 1925315))) (node (node (lf 7453250302387237781643) (lf 107212584484888) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040468651) (lf 6862999537914772619308) (lf 16040468651) (lf 16040468651)) (node (lf 100344827939109294114897932) (lf 114358739402766) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1067481769849749676) (lf 1098981674983522352) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114908697043081) (lf 13423370312) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322573461) (lf 113262583201856) (lf 134702322573461) (lf 134702322573461)) (node (lf 1008921229322191048) (lf 1153051256911921172) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114816747) (lf 1153051260938453072) (lf 17114816747) (lf 17114816747))) (node (node (lf 84628054252196339615170568) (lf 9371810759746200797200) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9224227823600260169882) (lf 134154580099188) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007709) (lf 15570796648) (lf 1007709) (lf 1007709)) (lf 3440925))) (node (node (node (lf 13221798021) (lf 3375457) (lf 13221798021) (lf 13221798021)) (node (lf 32438613270539) (lf 12885426204) (lf 32438613270539) (lf 32438613270539)) (node (lf 6912860231) (lf 6567806579146423091212) (lf 6912860231) (lf 6912860231)) (node (lf 16443580645) (lf 6789194546121779052586) (lf 16443580645) (lf 16443580645))) (node (node (lf 918813498284261508) (lf 116561319460892) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288702993) (lf 123156845821996) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898083468) (lf 97866467393556) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7047094321) (lf 1044938479589195826) (lf 7047094321) (lf 7047094321))) (node (node (lf 1220629) (lf 15033172035) (lf 1220629) (lf 1220629)) (node (lf 12819308723) (lf 8265069198701746569292) (lf 12819308723) (lf 12819308723)) (node (lf 134704738771093) (lf 11408850982) (lf 134704738771093) (lf 134704738771093)) (lf 140204578824383)) (node (node (lf 10671579283) (lf 6346391613663047041048) (lf 10671579283) (lf 10671579283)) (node (lf 12953575611) (lf 93467615510536) (lf 12953575611) (lf 12953575611)) (node (lf 2056395) (lf 134154378182736) (lf 2056395) (lf 2056395)) (lf 3162407))) (node (node (node (lf 9740205143286557491204) (lf 3178869) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 6641602572536254922782) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035271) (lf 8707664920497642422284) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 1071960076816597034) (lf 15638257863) (lf 15638257863))) (node (node (lf 113809185431687) (lf 13087637548) (lf 113809185431687) (lf 113809185431687)) (node (lf 11289920812058490978322) (lf 109963242962996) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8781650092016033906830) (lf 9002749779680795328532) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852564533) (lf 8707800052675719594040) (lf 7852564533) (lf 7852564533))) (node (node (lf 117108257235091) (lf 9371630615761105649680) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515701) (lf 116011094343692) (lf 1515701) (lf 1515701)) (node (lf 974871) (lf 129753781469226) (lf 974871) (lf 974871)) (lf 3227907)) (node (node (lf 10551960982613777399830) (lf 6862999526919656341528) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564831) (lf 1153022668803866632) (lf 1564831) (lf 1564831)) (node (lf 1040479) (lf 8707628904894762926116) (lf 1040479) (lf 1040479)) (lf 3309875)))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 7822347312344609701912) (lf 12148121765) (lf 12148121765)) (node (lf 1153027620231119024) (lf 90169349013516) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 942147) (lf 936852087592583204) (lf 942147) (lf 942147))) (node (node (lf 2885804043) (lf 107212584542232) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577741) (lf 8265042151815214858270) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893197963) (lf 1153035863212032012) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 7010591507102250238000) (lf 16846250155) (lf 16846250155))) (node (node (lf 44533509398537) (lf 12482797626) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325255864357) (lf 9371900854828492554298) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436416017) (lf 8707691946493453205524) (lf 5436416017) (lf 5436416017)) (node (lf 7852597305) (lf 140753059151976) (lf 7852597305) (lf 7852597305))) (node (node (lf 1253527) (lf 7084360451406527102992) (lf 1253527) (lf 1253527)) (node (lf 103916399648939) (lf 140752454975524) (lf 103916399648939) (lf 103916399648939)) (node (lf 794713) (lf 12617973816) (lf 794713) (lf 794713)) (lf 3391763))) (node (node (node (lf 2483200005) (lf 3375445) (lf 2483200005) (lf 2483200005)) (node (lf 15637717129) (lf 900818886352863260) (lf 15637717129) (lf 15637717129)) (node (lf 117111478853765) (lf 6567779557548658819084) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 103365904564262) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957888523) (lf 878304192119652376) (lf 24740957888523) (lf 24740957888523)) (node (lf 12819193999) (lf 9371756731943835041836) (lf 12819193999) (lf 12819193999)) (node (lf 130306155323589) (lf 103363622780942) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718443) (lf 8707746005082144538672) (lf 17114718443) (lf 17114718443))) (node (node (lf 7674638247921714299016) (lf 13691805772) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 101716973625493) (lf 9371954901322555981888) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008921229187940496) (lf 96768029491236) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1144052310303654074) (lf 1153055660595642472) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 119307280490633) (lf 112159850332176) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115557138605) (lf 6272523563778688778248) (lf 106115557138605) (lf 106115557138605)) (node (lf 679963) (lf 2097340) (lf 679963) (lf 679963)) (lf 3359007))) (node (node (node (lf 2617368583) (lf 3490145) (lf 2617368583) (lf 2617368583)) (node (lf 90068884532266470469812234) (lf 13422362652) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1646665) (lf 8560054939110678544396) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 9002803834970951778346) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891648401540) (lf 548892) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12953460909) (lf 7379535397975390371892) (lf 12953460909) (lf 12953460909)) (node (lf 100948774286038799349235726) (lf 107762072190996) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1657385142991847472) (lf 1153055656971763762) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 46731190509587) (lf 17046683683) (lf 46731190509587) (lf 46731190509587)) (node (lf 135252682408114) (lf 139651667968076) (lf 135252682408114) (lf 135252682408114)) (node (lf 8117540287063797563540) (lf 15570108454) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9445881518900173848766)) (node (node (lf 12550627467) (lf 7379409281792660979736) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 114358336749576) (lf 1581247) (lf 1581247)) (node (lf 1810525) (lf 134155988795496) (lf 1810525) (lf 1810525)) (lf 3309863))) (node (node (node (lf 9731907719) (lf 3408249) (lf 9731907719) (lf 9731907719)) (node (lf 59926672416805) (lf 7084360459103108497438) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595131529) (lf 7010591487311040937996) (lf 128106595131529) (lf 128106595131529)) (node (lf 860261) (lf 8560172049193664806954) (lf 860261) (lf 860261))) (node (node (lf 10671480971) (lf 954862087988478004) (lf 10671480971) (lf 10671480971)) (node (lf 12148170899) (lf 113261777895476) (lf 12148170899) (lf 12148170899)) (node (lf 5436465229) (lf 6789167512429386874900) (lf 5436465229) (lf 5436465229)) (node (lf 134706416615636) (lf 1153051259327840312) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 117110136283269) (lf 864770297587531792) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515673) (lf 14966620196) (lf 1515673) (lf 1515673)) (node (lf 2023641) (lf 101166881374256) (lf 2023641) (lf 2023641)) (lf 3318163)) (node (node (lf 999903581552459926) (lf 8264952076524132401176) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 1062952875280138248) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 846773497975144484) (lf 2089183) (lf 2089183)) (lf 3277113)))) (node (node (node (node (lf 1597579) (lf 3424585) (lf 1597579) (lf 1597579)) (node (lf 15369412773) (lf 9371900836136794882072) (lf 15369412773) (lf 15369412773)) (node (lf 1614019) (lf 97865930522636) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1098981674178215972) (lf 1990885) (lf 1990885))) (node (node (lf 10403029131) (lf 900827137522073616) (lf 10403029131) (lf 10403029131)) (node (lf 130304812884109) (lf 8265069173412979130398) (lf 130304812884109) (lf 130304812884109)) (node (lf 42336231399437) (lf 1153051256375050252) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 8707691961886615994416) (lf 7315693645) (lf 7315693645))) (node (node (lf 10035389090457605750792) (lf 12885426211) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11363716797751741530132) (lf 7600959383852160712768) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 114912858316945) (lf 936852086518841364) (lf 114912858316945) (lf 114912858316945)) (node (lf 1693418338057388088) (lf 8707800055974254477374) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1302679) (lf 9371756716550672252944) (lf 1302679) (lf 1302679)) (node (lf 138001394393259) (lf 122608164405296) (lf 138001394393259) (lf 138001394393259)) (node (lf 729113) (lf 127555697705016) (lf 729113) (lf 729113)) (lf 3375385))) (node (node (node (lf 10000343173) (lf 3490133) (lf 10000343173) (lf 10000343173)) (node (lf 15637880969) (lf 12080021532) (lf 15637880969) (lf 15637880969)) (node (lf 7822338331541218279556) (lf 8707601870102859120652) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 107764756545574) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143965709) (lf 10200834072) (lf 42333143965709) (lf 42333143965709)) (node (lf 104465417191566) (lf 7822320301741961707564) (lf 104465417191566) (lf 104465417191566)) (node (lf 130306960629957) (lf 882808890587643918) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976937) (lf 1153049059767681072) (lf 7449976937) (lf 7449976937))) (node (node (lf 1204243) (lf 1008922877850550356) (lf 1204243) (lf 1204243)) (node (lf 134702859460773) (lf 112163608428616) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728707) (lf 104464611000356) (lf 1728707) (lf 1728707)) (lf 14093884496544365527102)) (node (node (lf 7969822186296669536392) (lf 123154966773776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105565801316524) (lf 1152998479547695112) (lf 105565801316524) (lf 105565801316524)) (node (lf 104576584825608356753915930) (lf 17181425726) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3490079))) (node (node (node (lf 10134610055) (lf 3195235) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 954876376337989660) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 6567833600744187363340) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 846777896424374314) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789794827) (lf 954870333990141982) (lf 43432789794827) (lf 43432789794827)) (node (lf 12953460881) (lf 9371783757939645825076) (lf 12953460881) (lf 12953460881)) (node (lf 131405666967751) (lf 134150351650836) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846332147) (lf 1071960077756121144) (lf 16846332147) (lf 16846332147))) (node (node (lf 29138736029701) (lf 684626310076760080) (lf 29138736029701) (lf 29138736029701)) (node (lf 135252682358934) (lf 123159127523406) (lf 135252682358934) (lf 135252682358934)) (node (lf 729159) (lf 2097190) (lf 729159) (lf 729159)) (lf 17249059008)) (node (node (lf 10478164980977407000588) (lf 8264852997332330070040) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114341567) (lf 17180983304) (lf 17114341567) (lf 17114341567)) (node (lf 6241820749) (lf 17181802604) (lf 6241820749) (lf 6241820749)) (lf 3260715))) (node (node (node (lf 9731907717) (lf 3506553) (lf 9731907717) (lf 9731907717)) (node (lf 103915728511147) (lf 8264952079822667284510) (lf 103915728511147) (lf 103915728511147)) (node (lf 8560226109437932765320) (lf 855787292689154060) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108541542600) (lf 8707908131370195288106) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 113810124955783) (lf 12080930868) (lf 113810124955783) (lf 113810124955783)) (node (lf 12550824083) (lf 123157382692916) (lf 12550824083) (lf 12550824083)) (node (lf 44535523123217) (lf 9002776801278559600660) (lf 44535523123217) (lf 44535523123217)) (node (lf 134705476960436) (lf 140750240579646) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 7822230218758660702340) (lf 9663905808) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526425) (lf 1540179) (lf 12953526425) (lf 12953526425)) (node (lf 2023647) (lf 114361021104176) (lf 2023647) (lf 2023647)) (lf 3547567)) (node (node (lf 303139) (lf 7527109335172172431384) (lf 303139) (lf 303139)) (node (lf 1441187619047669808) (lf 1153055654153191432) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 6789203550022498926628) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162431))))))
set_option maxRecDepth 524288 in
private def p32044 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6f284ac3e71fb1424e38283c5201942460f78feb07fd40de2cf85e102ba40da847c5ef0e0a0f1439382d10e7a3fa67f483fca037053c0f045c18b8e170480d508d8ece36da845c0891ef942267bc887680eb01f403a8024a10f1bc438e508587be10423fdc8870ff5420e35b870c9087222c42185708e1b1c243868636901b203c4065081912220c64358830a0ff019c0d8507d85a2100283dc15d035941e60699077817e30c283ac0bf185541ce2cb85dd0c013d162fc83ed1e8915660ba8558a0e3166c837c6790e3d17f62ca85130bf941b62a085d4a0d7019c5eb50698ad6119a833c15b03c1419616f8412a0c7019c0d54fe39fc6222282fc5f920bd3f7e2fc83d91fbe01640fd4fdf8bf20f6480e8fdf039e0092830c5950a2a17fa82fc3d31e89417607a8f64a01f177480750239006202c44588590f6e215c81181ee9f8714f47e1505ba01e062442d81ef0f83203c3e050598bce14ac30650578bba166480781ad20ab214c3d1c87b0f45414e401880b111621643db885703de16c43004fed9fda07ba7f4cfe9111141462fc8fe187d23f82827c5f707c207dc2e98752a03f407c3db504d8e5e1cb431b504b808a05e4824c01b01a9411e2a0872d0dc9411607984e8a08714f42f48558a08314f42ac45558866155281fc64d0d5140f629e8554a077216442b50398396078281bc1ad206b0784819cff30f4140c60e381891fca07ba817cf55035940b60c49006a0570f041fe445388a61622814c7b71116409e40183fca04b1acc36b50238ac6180235cc6b70d7218da810c15d1ff314e47fc4ffb8bde3fea80fc88b109d40762fc83d92037067c0fb4ffb8c02213c44587b711123fea0fac1d101ca07d27ffc5930a723ffa80cc3fb202f215c42c880aa02b213c809c88b1111400e0b39002a0230f942fc819f1e89403e2cc8600a01b1cf4444888b2017200c1fd500988a2120a803c5f1078607340f7500590a23d0241cc469103b20e4443881c907721ec41d50038bc2400629c858d0a9a3dec7a04fff8a9a06b47fec839110e1e827fdc1ef0ade1cf27fcc54d107621ec3d781e09fef065c0de47bf90b21efa7facf7103c13fce44387ac9fe31c747f7c85710b221fa7f6c3fb1fd71edc7f4c88b10053f9e0cb870f06b13f960f087b71fc7222c3d54fe183263d127c7c5f31f1d3f7e0e881f6842300ec1084fdd8bd210cc2ab4fdb86d2167c0d847cf80da1f3c44187809fb31cc47ebc70f0ea53f5602280d49fa721fc3d3c8590f4d3f4612d83be851b196c1464fcf8412028414482649f9b19543544fcb824a0332146c5530dfd089634780a1051a099206bc6670449034e069800b01ad3f1e1058fc69f93196c37c4fc782920cbc3e34fc5812e09527e1c5e50ab108960ff82249f83107425284309f7f099c1df4fbd9f261f0a40bc84d102d3eee3e987c29f7312d426285d49f6f05247dac04502f13ece22980249f6310742a3842e9f5f168c2c44fad809a154c0c04fab8d121aa27d4c1d703aa00923c5c8850f151dc63ee8771044d1da63b480069f4f0804176476d8eda001a7d2c6590d51111620f84c3088921c620e86470a8e10c225fc20700960cf411044b3897e12cc2ea47e791061f9a3bfc77f0f511dde3bb887080c301842c44fa3883e11123b5c1410db60814408876b0fce0bba3ecc7d9110620427c8c2071f211f4e44187ce8ee31dc43e944e588420184272867108a91a3634182528d171a2c34685d49f4305e40c081971f3f16940e04f9d8c6e00943888f9b83420d727ccc6e10df1094604a826b04a11f6e44287da90df1f9c441886e8fdb050417547738ee61fb27cbc41f009e197c2204f95883e013c32f84428f3b080411247778eee1e727c9c8830fb11fa644287e8899f15e41ae44cb899e170c26547c78dc20c12115c20104551a6643987c6842b191401b8214815b1a6405682649f2319743708305001a08827c7c5e50b421832358c29f0d5b1ab430e86b0844f080c02b82269f1b222c3db4f2b8ca219fa3bec77d08be3caa114c05504512ffe329867e97df02b42ea477d97de1c5c5ff477b90fa21fc3bd877d10421e9c233856d035d3e2e43e8f8990d620827c3c5f30b4e14b43064f858be614f42d085889de717cc28e849109d10a06050828101993a7674e86cf0d9a3bca74ece9d0d923a7a7c1c6930d791cd639a87330c6d3e067a681fd090b074401242298cca08a223fc4850aea11fa349c6930d2217527bfc5ab037d3df62d581c09ef721447bcc88710713dde2f0854b1eeb077c7b9c83b10f61eba7b8c7ad110e21427b7c48909513db624b84ee9ed735041168d7c9ed3305c1168c1c9ecf17dc2c487450ba920ce3be88328ad315bc2b4873c9ecb17d422884910a3613a27b1c4510be614842744f618e621d527afc5e515493d762f985270bce182a7adc5f70e1e1cc43ac82bb07593d6639886e306093d5e0d88f558f6e222c3cf4f538be2073439381f11ea31cf43df885911253d3e0e5838883871a642ea41b9838615e40dc43a9873a02ac13243a78752174c1d34f4d8332073c0fe4f4b8c9e19fa7a4c36507f53d1e1688511017e04727a2c1d303ed3d0e1be81be9e8317ac2c685d90c013cfe2f585190b32181261ec09f014617525f1c1ff04212eee5f18033005a2eea5f1cc3d00522f8a79ec045019d) (ReplayFast.packedGroup 6 0x440635982c6a1f3429c23e50e1a2021c623f2c82321c243e421286e70ab90b4e3f282d2a26f1a541325131809e44ae32f8220a24b3fbc30251018ad6118a87cc6790e41438640f88230cf2118c2b5871ea0e7122426a506186560d6a82bc5dd2261414e17a8354a0630134220502381e2411a7fecffd0a9540861e08354a0031ad426a4fdf807e010c2ab4fc582b6347a7e0c5e50c153e060cd80249eef17b48954f538b4a4492445c36321f1221e2f090e0910b067c7ef48838bd6415a43dc5eb20a521e62f8903090e71784810486b8bd6408a3b5c30d0ed51dee2ce877a90c717e47c048618a723dda42fc1cd220121762ec900090b30f247a9484d8bd64182108c64b0421212e2f59072909308047e2480f8c863f023f6c2050fd9094610182508d1b080c346421583fe08520f8c5f103e1088e10082228c0b17ac30242f3840a0bca177c20505dd0bb610282ec85e3081417842eb840a0baa12ac20304a9095e101825684a7080c129425984060962216c41d085910be20e842e885710742154431883a10c226bc5ed09ad153629c854c8a9314e42a446038bd6180a39ec5ef0e7907b62f881ec83e717c40f9473f8bde1cfa39dc5ef0e751d0e2f7874289bb17b426e44db8bda136a26ac5ed09a913662f684d8842707fc109420f83fe083a3f9c80f0fe51ece42c87b28edf21cc3b7478590e61e12422c88510891db6442876c9027221440947c5910a1f12412c86b10491e4e43587928ef321ec3bc482390f621e23cbc8870f2d050e44381429033221c41147f1910e1fc22dfc88b0b7d1fe644587f89003200440c4787909a1e1a3fbc8630fed1e6e431879a8c33220c30c476991061da23ffc8830ffd186642e8618908f218430c484590be18622dfc8490b7d1e5e42585be8ae3211c2b84779908a15c20a1c7970285001e3bc80068edf1dbc00351358e0a42c639381cd216117f62f585fca267193c37c41ef8be207ba898c5990bff17ac2ff512380360c122aac5a30bd215523a0c5ef0e8141662f99058a21716ac8854871807221c23e3c20b0f8d3e461968f909ec317dc7b04f6d8bea3db27acc20b1eb108861038220887b107c21e4443883e110a372c5410dc90ea610483a8829b150c0a646118be61842307c5f30c1d18362f9860c8c1717cc305455d8a7a15722abc53d0aad156e29e855a8933108c24c443f883e10fa220c41f088113a62fa84e88c2717cc309445588421152132c20904c913ae2fa84ea89cf17d427344ed8bea13b2277c5f509dd1d662fb87588ea317dc3a847558bee1d52182c20b060907ee2fc81fa83ef17e40fb41f98bf207e23a9c5f70ea51d5e2fb8756a15b169c891504787ca42b2384c709208d08961048224815b08240564f5d8b4e3d727a6c5f91e9944be02184c8a25b0fbc0fec5f903f944ae0f685bb09ad05fe00a817ea2530fcc2e050f582c243d2893c7fb0f7144960de81c102de01d20fac5f903e9448e2f985e70a4e1832890c1971efd209e42c8826a01f071c0f0481d903a118a410c5eb201d03ae435856b1042119a072c0e501d6009288fc1931e8918062f58600a23b06c47e9871ea237179c28e84c6a2330dc40ba9098a22f17c40c481eea22b17840ae9038a22713ec87547b787863fb42b187b6a223147c263481f90f6207a82ad0550351443e42d90390f6b203c3da510d8bc205740d490332071442e0c99109811206ea849c5ef0e4e424a883c71f10ea222644585ef11121cf23f5c8730fd53fee2ee872703960f247fd91058ac6440e2b08f50984f02fc61351018b2e1c9c1e48ffaa1f7064c87d50458bf211442919044a1f717e41f990faa1ff17e487f4fd78bf20fcc7eb50ff87ea07da87ec82b1035152e29c854aa1f703c40fd50f982b643168628400a1ef056c2f090f58de23ffa879c5e102ba3ffa848c5f121211ede2f883ff1006201c445887b0f6e21e40f790f18ade1c7a877cff3100943b62f090b6a1d7112423350e990561e3a852c5e32149439e43c887b10cd3fe62f08ff8a1cb109c23150e382ce0782870c1671ff11dd6003884d0ee942ee1f390baa1bf0f8c6df50dd8bba071c82dc5f120b5428617a83e32141436e0c481aca1b30f1c1fd50958bee42523d6c851110e1eb40f150d7832e3df286ac1970b11434e7f98790a1a33e243d250cf90f221ec85c50bd8bc642f241fc859107d1e564078794a19b1e7c415c88b1055432e33586bc836700f406641a98366158c0d447a98f5217b426c880f10693f862f98fe0a19316f42d781e0a18f0c4c0f050c5835a1e8c40350c38a7216440b386f10bc215322aac53d0aa9430605f84f902393f7629e8fdca17f17ac83990171e9121a64358868a17b02fc0f350bb85ea42d285cc807080141ee2c9907a90af215c42c880b080142de0ae81e09fdb17c47f650b586e23f9a2acc53d0ab13fae1e1818907f63fac80350b3a06606b27adc3e703a63d6c85650b187923d462f78f50a13f167c84f50afa1121c72806c5ef201942b62fc819f03a607f2855c67908cd42a60e59066a14f16142c18358a14b02fc0ef4fd98bee3f62851c4910ba93f661f387671fb13fc62cb8f410de23fc2850c37106a9427e0d68fd30e3942760b385e10de23fe21abc3cf0be61d6c7ec435586aa161c1ab509ba0d21c627a8cf5103dd42660cb90978b4a)) (q (ReplayFast.packedGroup 6 0x18663a990830ea9122e25684af0916186421752cd8b321802965c5790b0a1202964c08b08f9449e89383888333073c0cc81f6a2c717648b151458f9a10b21e9c1cf228902ee1e981f8816702ec05950b382b6177485990a8a58f122426c515f8912457a962c6bb16b5464e2c89192a587164484e52c184b60e9a95fc5cf0ea94af635a8740a2c3057466950018a1212242249000a2771424244913b22c14aee07881f8a557179c95552b9817e301295bc5250c2128462c8859b14210f863ad83e0a3830f74827c0f103f50f861f0860f0aee15e482744838b4e14b424143e18b8e17141f091c107c21d4a95ac15b19c14ace1ee81faa563169c2968612a55f206c23352ad82ba338293ec3b324f94aae2958610a55302fc2f181e2a54f04040fc52a5884e3722951c62d0d55126624c85d4a5430f7c3ab51c58892471294fc26505764a763978758a5373ccc76883111c514a662bc860ea5274a4c94d92991ca14a6e134827518a54a661378c62a52737dc9498deca52f09a413b8e6ca52b09c4755529384d630ea0bfc00902fd4a46025928f8cba088223cc59708f140be0c4902f222d471603391c48cdf16bc30044798b22167c50d446f88f211bc2c4466d8cde19b42c4527fa4fe36d2444c8890bfd4a3632c829d04414a2e37885df215d4a26213854aa50f1bc44ce52858e3a4a0e7f785fea503167c41187a30e3e15bc0d6527f9b1a0c4469e527d87a2096c1d6527b8816183a93cc5a70c1d49de3788a1c980330045e08111195149d628c8602a4e7165c906500f8bba403a926c5dd249a212a86bc08d06ee435a938c35506560902937c15b110549b60e581e2a00b40d40d548899112213a7bdc1cb21391fce7bd90c283073fcc802417d830600340be431f8a9a21043f9831ea4d704047b252698bc249347a0526781b24402932c3732455498e005808ea4c3056c1b38882a4bf160c1ae525d86da48ca92dc2db049102ce05f80b3085a001e4008006a4b3011c066525782020b1a92ac36d20a5186630c8810a4a70f048294fa58d1e3e92925c15d0bc2492a928cf711041493e0ae85e1104249364288ff3201d492e7fa8820a493170c3054ff186ce3fc2923c6e10df9491632e86f6a48717642ff524187be1aec3ab4f9b9f360d5417f8024a47f196491ec047044148ee382871ca4730b6c12152378cf619f431b523587be1d4a919c3cf20a548c635d82c6a45f067c1ae51d981ba476426c522d81ba07b2915c2db0825472e0e691caa4530f5c20947cd90021f3275cceb90a8e3432913c6790b361c142f7848908921ad426a882f1062480444885b50e7548963568db08acf166c22485ed038e037426d882f106a48043e0856703d9488e0e381eea44311542c45089a1121c62900c823103e1de438f8467030a0d84900521f86fa070290ec779111d486e3d592199f1a20ac90bd1df03d9485686086c30959484e3278f4b2423189c37c520fa01e48367b88600a41740ec30052098dbe1be2903c09d01994816411871ca4071cc43ac520180c607028ffc1970381139e22884e6a24302341bb9120a3fb17a482185570dce109487051fb809210fa8fcc587037947de224907281df03bc0125163a2c615328fac1fd01ef03dc07e8024a3e71c5c6d051f1889246b28f7d01f0bfd47b604381b8a3d7021c0e051e989b6042c36b46e586021b928f3c5750b0a06fa812c0d9021640942774fa38cbe3e8a8f2c5870381478e4188854a3c3064c0e051df8ada135a8eec4f520e5476e35a84db09b215b48ecc5bb03d9475e3598758a3ab1a2435551d3884a1b9c81e51d18b0613ba3d4c18901ba1ea40d64839884e177c41c854aa39f037442c50afa15e15328e6c6b30e75472e1e49116a393012422051c789aa420439d51c5831203740d591c38f4646028e0c58703ed46e60cf91b8a37f112406e9181237b207c23351bb903e11928dcc3ef03ed46de0cf870f07e60d628dac425029e155a8bfc59d0dce1574212846922fe11928d9c043011d46c638783f30eb146be25688250f614676382919ca35b03747bb51ab811e46a600a8178a34f1cc43a951a590621ef2229c05f08a5468e2cc8161228d46861b381ad233f15bc38e519d8d6a1cea8cdc36f06b946663398480a32f16ec2545195808a03328c9d0c30de242ba8c8c5b90e75463e2de873ca31b0d9c3788161213d3f062d08fc0a3171c1439d43a5874a17528c4c1d303f9461e01f808ea30b006c0bc5183807a13228c0c7bb105e3dda8bfc56d0e2e06c28bec013011d45ee39391798e0a1cf2349c69309c612628bbc45109d145d622384daa2e7125426451718892135a8b7c043087d426e33c909aa2db027406a4f8183423e028b5c0f5027545a60c481c703d9459e2ee8601038e213c7c681eca2cb405430051639ef221443005161884e152c25388251079451e2ec86f1228d457e06c84d8a2bb21442ff481d8bbe109c40e854aa2b713543689159906621b28aad1550eb1455e22490aaa2ab1acc26d51538cb611028a8d0890a91453e24884e68dff112426d46fb8dfe187c37d514d8912135a8a5c5bb09ad452631f8be2a28f17fc7bd854ca28b06640a65143878207f27fec5e302ba41ec2138ffca2831dd4423513f8e1e1d4a89ec651088144ee35f84d4a1e31e8c411859f21e241ea89cc3810775) (ReplayFast.packedGroup 6 0x108429f85888dab1a8436a42fb85f60532729ce5304f209ac73c4e539d6e09cc729414d832205328fcc57723f14f3e105835aa743065c9d081c0a79b3a9475785471a0d4f2e1e383c514e9421e2c890869373144428684f713714f263af860e80e714e42ef879680e323344678024800301c40008072a43f065c90f471b8e36158439048398a1219e441c51518bbe164433c842722a21c829e3c197010e4f161bb81c0a7870fc49e0c70f032e0ddc1ae4f6d86fa47b207dc0fb1ed94a660fc81fb0b8e4a628bbc0f50a4645da9dfc7050e4e1ad48e353bd8b4e1484306528b8b3e058494551d78892122429c85df084e118c40d882b0b7e135439191d6a77707ec0fc85790b8e18329dcc19f07de07ea9dbc52509da15d430644ed81ea1aec2764f8ba0824ddc37384250e423e2c231529f8a4a18342ba857909d2174489652958bbe4a22776c62b041218c435e82c09d3b3a747765147814e4a7a054c5c301513bbe2cb91469073163c41c481d8b1e207259ec5011679196e1868eee8a7709a494a41438a76050a1c3c65b070d4c5e2f39316a76b064c0fb531f81424c7a508c59f142143fe0cf90fe842307fc108480f806a203a9d9c19320bd4dde2d09376a5230d0c94853b18e4e0f148bc42fd85fa1c22999c375032e4cca9d7c6b525ca1cfa9c5c16724d11ff61c487fd0ff61efc446938aa75b40a40f853ab90d21b627d7c53d1f5d4ea627d844909a91a4e2ea80a981521a4a236c05d08da11529d3c1d322594e9616f813ca747107c21085a325914e862bb835aa73f23bc3508936a73b24043788944a237107c211911aa73716842f2903ca733108c210852501ea13a29cbc41f0846179c29584c6a72b107c21085a70a5a4b229c9c3df082d4df6294937ca723107c31986210b4a155c81e81750df14e3e39b85d499df339c68c830919dd4b2e9658f7ca71b4c54734522985ae48a29c5c1cd27130f249c3c73d270b15bc0f75383a702398c13b8e4ea70309a41388e9ea6ff17dc29f842121ab1c3c86a537d883e108404485ab08f931466308c7904da31429bdd0571ee242a249cc9391262109c4a4537986d24b9a7f8c7051fe1125e074849709d144ee22485e30b3a109c0ae854b103a20dc415913aa6ef17942ab537587c60d721c3c55308850e161c385bd070921ce2c988728d2319ac3488636a0b719cc9a3501f8c06407c0f84b9b8b5e16f482d4b7d973e2df45cd537387a20892222c0490cae1112114c20104514dc67dd8212a6df04bc0664b9584120994317802496fb09a45ca4b7b96ee2df41348b7a970b2ddc5c2827716f94db619e8240a6d71b6c1785369839a445a9b3c32706b14d9636d814105dd4d8e40f90eaa23b062488e5361820e014c034535f842e0a829aecfbb26a14d6e02a934aa6b30e0c176535780aa08aa9aac5f70be61d929a9c7c30fa61e729a8c05726954d3e02b822a84a71a0c12987c2a69b1f4c111534b8cce08aa9a4c6a30c6d4d1e1b78242a68b071c2ee81dea687165c30252438b1a490a9a0c7ad0c054cfe2d4860e97c700b45f1403380662f8a99ec4751f2d4cee03688010f114ce61ee92baa66f16a482c5335889213ec26b53338b5206f2998c101208d4cbe16f8410a5eb00f409192f4a65b0c541858df2a6574cac18a830b1c054cae706830f1d8d2cee2868b3a967b13dc27e8b3c967714042898b3aa6531a24353532799c2353418a8da688ef11dc328804308854c960a380a500494c8e2ca8604a643140435a93210e7615842b585ff23c61352990c891112620c481d84d50abe17fa7d3c5950a262222755cc631bee09ec7554eef8db63e9a776ceef1d361b2c7764dd59bb636143658dd4a63f0a1402380d49cb7380472d826f18d94c5670b826f190539b6736931518a609c461d531584e64c52736cc871c3609bc736522b86f248aa832c37920c94c7600f801101a9005e00b80190e1924ee1708412925724b4289850d125524b649684fd12753bf677e83831cd54c6e3ca885aa63302fc09053178a3a182a98ac27b1bd94c4e0ee81a702414c4634a8fcea61f47bc0f6515d987a46527facff322b938ae7fa86009883310471582791bf54c361888d30a61737f462182791c594c261848d4ca60f02b434a83a90ba94a0e941871ea60b0b6c20b50b384e2336a764d25121513a4e7498e0704ee3b52702c5992165344e00d81809a1f30f424280cc99cf343c6898e050632339a689c317062a344a687cec91a1e0c6c6ff5303808a06020f2c5e3018607920f3c5e50b42183a0eec1dd0b62079a980c5970c014bfe26c92fd8b5a17fa97dc5db0a1a17fa97cc0d318614bde02492f5813a033a979c0d319194bc6025855ca5df012c0278556a24b188c007863502f21be4820506f8b2e144c892906e84a73e4c12952ed95e61a8455a52e98f7a20c43dd85f125d14bae2cf867900ce06c48688468a5d3037422487790b66135a973c59f03594b962dc84d4a5c707ec2e8858509dd4b8637092df8caa1be296bd03d25ae410296ec2cf18394b6e37c865b0aad4b66820903d02924b5e0268178875b17142e383aca5ab14d47ee8532a5a717440fe4fdd8b463f72242c0450092155a072c19901ca06760cc81fb03f2067424252d18e1a1d5a967c0e701db03b4012407780fe01dc012528d808e4a32841c2cf1b05))) (q (q (ReplayFast.packedGroup 6 0x1d8458194d5878e437a9fac5fb240945468a88a3ea40b0fdc7ec51519ffa1bec37894d49ffb3ff4a708b63168e250c4a08afb14ce538c2d4859b038e198c5b383e70e1e480c3598725278e26f2392c5e3017e0b440f1948110d21ec2331c5e3038e0d9438283c7240a474c7a4900d0dd61bbc0c6818f10062014403872520263fcc411874103c2078c38f866302c653927fed4e127ea16448a894df15de27e41b481891ff9438628490e0a9d30ddc6d253f5a9c245444438aff15de16a42848591032e4fd440e814f06ee06f2a73c0bf10c1539605c9140910f16443788886a2a3295c51f836522a1538686b94e129c7287457d8a670312056c0e385e3206a4de2a70d0d70bbe537c51f8aff13f205740e3818926f21e7c3d08f8d1fe607b485281df01b22674058852d011604d2a6fc59121ea1bc444389caa9bb1c3ca434887838e221aa6ac3f70bf653546f254db962a2beca6cc3c31e91535e3788af6a29b13d48a654d59fb21d82a27c70f07ce513aa69c489165d15262138548a1c3177c213867921c151961be9464a9a3085c15445498b22177c2a451bb8e0a4ec442c91bb2161533ea618afea99b1c3ca65c3e7240543862cd90e0a993065c1bb81bea40b0f1c38293e907f6158c9028806a98f0ddc12454c586ee47b2a61c6f116c553062cd85df084e152438b8462a377223c2b6810b23751ede16886790f6d52fe1b281cd078652cca5ec5631fd952ce1e181cd06ca3d247f694b3100d52ee38281cd07921c9c8839179111a223c3fd88230e320c341c450e586ca424a36ac2cd0da920a628490e4895b14440608829095952e63508c2aa96f169c290860aa96b1a8479450e18a9220f47bc8f8910ee43827b7c4f91edd52ce411919ea9631a844c954af8df63692a56c5a11f8536e62a38db8a957169c228852108f93ece2108fb2a5130dbc1aa40a986be0e6c1cb85d5057e02a41604829823a1e54414481d8bbe19e4944881d1ef215ac43b9070a7c30dbc9f054a9829e4ddaa53c5a1090a5172a52c0c1193d528e1cb942ca7df4fbc20051d38e0a4fa2390c823103e1c848e98462a943109c58a549f85a226c2a4ec36f1b39526e29086bb09ce173ca4cc70f07e21d628e1c06701ba11248e18fdaa92f1e4c08f549586de0902256c51101821a84256549385aa2af2a07c2d5281d03ae88e80eb0f494bae16a93d6a34b17c48d245658aca1e5a8d2c48901ba13e48d281ed0aca1e5c3dc4fd3829e1b9c7e141b1a5d606c421286e7273506c62cf80670cf206c47e9871aa9231c3c1f88756a91f1d7c0f3548d8116522e326867ea913122403947cf845201543e754878ece1d4aa42c3e3058d520e16e82bea90319e428486d6a69b4d343c050e78e36439c3684b1b891220ac2df856520e52c1ea408b07078e2c6aa40c3c307922cdaa3fc6230c6a1be2908c61b242151f61b48feaa8f7188431986f8a897186ca25538f8c6618bc211938e8c57188c315867ea8f31884314867e8cdb19b433f547786ea5042a3ad2ed1ba551ce311862b040e19fc12150af8b2242baa38c19706b951be1ae83550e160c1236cc2cf0db13e8e0278fa2a8db0f2478e443d887e10f47cb80430ca2092aa35c48900e62232883c7050e4e0f2488354698a4645aaa33c04b01dd519610b834c8e6f187430f8736a8c7052418254619f2e4e6aa2fc47324264e6aa2ec5a11f86454c9bb444188ea3f7c220545b8d42516616780c118c94a8e30f92a2895f1a846ef44ab895616b42575457a02645e2a2ac2c106aa0934174838c8833106420883d50eb944f620c841107b61d72239c4732279514ea10887ea8a30b6c208544f8d76480aa26c68f0d4d512e31286a6a8930b5ca0854478aee15e41ac54458312427aa21c61d0c5a1be2a20d42725bd50fe36f87370c3a4822a1ec75b227f0f6c89f543ba86e3682a1cc61d0c5a1bdaa1bccdb034e2f6aa1ac35506ba066c1825433831248b2a18c3091a2150be3878756815b17dc05680a10baa1cbc132542d81b20afaa15c6e1281150a632a86570ab9509e30f862d0d4d509616b841081df196411040e981d203baa11c0f5027150863d390daa0b7416c38c541f8e0a4fb2a0ec5f508a23eba945c3672515506e12d82c0a8330dcc1aa54178cbe48f27b0c3d51ec150565a691cb1615504e2bb84cea2f70f248bd541187ae1042a07c217268d469e1ea91a6a81b165c300885310461e8c8d0540b83da036427754098cba1be2a03c6bb0eb2173c27584ef08a214da94ed329253a1a9a87ac36721e9501690486f906020eaaa01c2db24615006378854ca4b70dcc92d53ff84c609847ce53fd843e0d329fdc5db25994fe61b99374a7ef15dc2bc9374a7eb0d841b281c1037a2bec9f9c063029e20e29f8cfdf03754fbe4348808a7db062485851518de2454287ad28b0ade43d29f5c5a70a4240223dbc1cd0f6d469624480dd03da469426b500b878e402c9f2cf8d20264f929f4c3c71fda16f48065091839a0f0c84853e7860a0d7a805c369201543d62ef90f4a7cb0f1c8bc85bd222d4f8e7c6901303e216f48bc53e187c6414a88ec59f22394f7e0e6886d87864eb236cc51101821a8425786d9104e21b29eec48908924efa9edcae70de22cc29ecc2d51f02097415f53d786de4f5610b8240a7a7398c38b8e84a7a3099430e82209d6f) (ReplayFast.packedGroup 6 0x1c1484388771ef2430c52e5151886611fa2b9c369205d03b61fb857301da48148a88adc8ae703b42b98add22b22bec1e181cd014a2bcc8568aef0b364f0c4fc8369205e057451f5159878607340528af31f1e14ac28e899d22122bda2b9c0ed014a2bcc8568aef0bce1c3c1f392030d6619e42b9860d0b5227e48ac91c38d762bda8acc36915de19e427e91c31b9636744ce823b047e35fc09e82cd01962ad22b9c4f10a5614744ce857315ed44960a7924ca2130b4406e93ac9e93147430648678a5a3e3a3dbc02122491ea621c939a8e430364a41462b832e4422235c5b10c0103b623580ed1e9111ae07692048363165c94240ed86ca0294076846b215a179c0d885a9266e183428e862b0f521bec43387b70e422c52433c9bd13461bc4a5f47a981da029423590ad03624cdc2f385a90c1a147431584f106ca363440394d920fa268a315cb0b293e26c45a180dd27bd06c685683650c56166c33c81b10f5252fc38d8a07162a21fc0b094208f530d9437892771fd62c520d8c365215a18ac2f38f8f0b4213c42958d8d100e53644d181b1140d18ae5858feb142511ae1b28b0d0c5607341e194bf29b21b9c3788fed100e2d4c38781970ade208c7c7939b1f0a41c42358b3e8c572c347f58a1481db18ac076457385a2112406e85728e431bc4a74462b87ce4f022b9c6d722b2136a076d3c9215a1c84508836507ce1c3c90186b30f524fbc33c80ed10ce0b4428b8d7f1b9608ec6ce40ed8e624f2485687210df60f9c38792030d661ea49f786790bce18342bc857306ca17dc07684fd0c561bc49db8b5a8c5736946eb866b0476522c6c386cd1bb903b637d83651b9e372c6ce939d0c5608fc11d835f027a04ec17f80c9187a03b29f7cb47110e295a3d4ca1106ca13c4295851d0f5219e443382d127de1b5a433c9bd27ea25b23d4ca11142626c45a18b4703121bc40b08fff0b5a1ea2390c5e7215a3e3c295851d0e4106c60c481b08e433e3c27885a106ca0f9c38792030d66514c33c8d8d105e219c36b82d1137625fc22484d5038e16b43905453a93e284c0c4859f1116295a9e4c0a5142a167c1f3870f24061acc9e48b3f28a62d4c4438a5ca8a706247c7852d136e0b444458a5ca7930d942cf867927922d4c9fac6f102c2514c38d53c98cf206247c785a10bca13c40d88d8d136e219c29286d716a20b24166844923022b0c06c921b84b60afa8e1c1892385486633c92111e9636ba8cfc80d1081457e387835ea2b7158c8cf50b98b524f1a4a0cd8d05a242e226fc5f70e1e065c90184df0b11114e35d9498814b114c052894088a702942298add07863ff61fb83b91ff945461dc9150a1cf16949e350d986d2436a229c0a508a625061fb8941291e431e3b08fd387ee0ee46db445388a602947a4c3f71fa5114e05283f70772114c8a88a4288a725047a48365014a071c2f18453106720cc4d14fc98aae3f248204f4987ee3d240528fd3877242327a4c365014a25047c785a10bca1494278852d1fa6295c52183c31b1a201c7a44fd3814a25047c784f106ca071c2f18fd308a70f0ca5e84529fa72c4458584490cf21c862cd85e50b421c8486340a981ba122490d81e2814b0fdc05285fb29be02942fd83f706ca02a485f924d078e056c7ec8761144a250e1bb8da68e4b13942c440a9814a176c2cb860106ca216c40680a921b229b2054d3f5014b25041fb80a515fe079c3af8941014a2bfc7c784f1147e178c0e385e501522bbc2cd867907ce1c3c90186b30e4a26742928af7091211248ad84d5105a20bc7f9881f03c6129423140a989e2071c7c38521133a2bdc05f82d10912037408e92190f1d02964a08943015202947e950c79f161ebc80d48338bc620ca7e9c1e707ee1d7a229c1c70b420d947a48fed100a201c2b78ff310461c747e981e0814b0f9c38792030d7625047c780a50bc6071c27885e50b420d9424d853108a6166c33c8d8d0f5e07840a7815b20823e2c9088f4b0892367c1bb8a189b1b19e42cd88230e4215ac838445387ce1c3c90186b3038e0d945a1845308020b34560825b2786520c50980d90312167c0ad92c7219a06b2229c5e3100620144158ff320e60784223815b1f0a065c50940a587ce1c3c90186b30e62071c7c784f10bca16842f983650a7a126c0f48f870a4236344dd90c708020b24166899304b60afc2298103014a1a4a863c5e3100620144158ff320e60784223815b1f0a065c4b64d8d8bc6071c419c0bf03c60d467f9880520f902a64a085e50b420fdc9e489411f1e13c42f285a10be60d9429e849b07ee0f9c38792030d6620cc52b86791b1a3f0c81e8f97009a517c6cf8daf1bae35141df83111b1e1aec1cc83510a620b640544d8d94ae19e438783e724061acc373871b21ce21d443e86a1105621a4518948105a2096c35d897f2906457c531483389e23e1c290897f14c60b4406e8401258e20cc405494386ca29ac4a5894f240a2da4331856323a525064a08943162a2bec1b283c3039a0fdc1dc8a670bc6536ca5f8da91b2e20141a78ff3218e36324a1c94107ee0ee44a18add1b6e1d7c8a8c3c31ffb0fc46d449438b221bc4a598887148525068a88ffd0bb6165c300885b101a17ec1fb894312822bec53386631e922d9c1e0873129b945467fe85fb07ee454444394dfa7ea537aa70c3f729bf)) (q (ReplayFast.packedGroup 6 0x17142e9836f018a520c03f80ac8f170294a698b8d161205660c480a5290e17ec3b3926f1b4e0dbc57340c59862024c06c810505ba357c099805700c6088c0d587d102b21e2c6db80c529cf099c1dd54d3814a293aa43c36726d34f845734b8da7f6213c7c685db0bf602942f89369039a217c1e08b390e1e521c3918767171a1d5c2df86bb29a5528606580ac80ff0b647a893d700fe4f62a29c2e315794db631286a8a6a3208c38c43a98d1e0ea28ddc6310d5144f634d8c5104e609e47274f5783123d5c0f650878af23d427fcc52908661322659c36d2279256e1b78f50903b142440e483387fa43bc0f142b3817e3082052c8330e7202941fb895b2232435c15985a91fee4f1c0a7915927c232ca7f1c0bf084e2182659c3c719663f8c9d88895101a0ff43828fe3226a21649d885630212043c4468ff303ba295c7e191ba9fc72c2c58a8a431b7a2c342cd81c729cd32ce4d189bd12fe4ec42f08fe320710ace05293e105651ff60168212856720cc1e3873907ee1d846df8d5f0ffa362415582b3056235cc6f18cb3012e1a149a887d10fb63fa412c47fd90661ce41fb8761078e36fc6af895b21ae065c052911906de0c1c1648db71ff2421c0e691350e4e06340c787fd04460ba43e8835b0fd247e417783410db63792843c3c70e0a2c644d18b0b162a165c28a8f410bb2222442788510b7a4f8c7f990870212078a7fcc36f298a021c9b6495b92b60da405294531ff220cc855c3c71fd33fa49d84ff992b60da4052945312b63fe41b480a506de20cc1e381cd226a1c9c0c287fd05d20d6c2bb90ab05a225b2855c8332762225440688930f7e223c40f888d1fe644d42b183690e720fdca479059143a28542ef90ab13953fe64ad8369144220cc05293e1140e3fec4e5495b814a0dbc419873907ee256a7e1ca6714ae109c52e4dbd961652845864db9a126281a17dc1d505f533560448a5692b71d7c6d3483390660f0c0e6895b014a53bc1b48cd5144a435c2d49119169a3fdc90f93c716ce29b42cd814f00c627042f081e11ff21eac3d78ff30e2e3e3440f8805200e07c41fe856d021e119a66ac8330786256c0528cd50b523fdc1f890b5064e36a266ad4ef06d20d8441983c312b6029466a870f078607341f8835d030a40a266ac36105921c3c1f88da906aa0d741938329064a15e466a8fc31b7a4d1c1208a1d08ee36e2a77c8330786256c05294ef29ea16a488c8ff716ce29b40a785e1207243bc1fd54f59fd62892a77c833078602941f894eea9d302040b881b8906720cc1b480a529d24f8458e54e9814a4f0ca29d3e1140d1c6e37386730e3520ce05283f710660dc46d391f1a7861d7a419c0a527c220ca86fc52b1f1d40862f19020906753a40e38a0703123fb458e870f0312256c05283c129ea514c4d18833161a42b458590df0a2e1eec417949d23e214745884833814a256ca748b1d07821c3ca7a9453038e20caa29d4f7161a42b4295945316162c4427e949ca9ef0fdc24d94f705b22aec912c3bb0d424892a7bc36f1aed53d648a891905920b341688abb13460dbc9eb835d00fe3e0407393d8a9e7170c7b154ef86de3662a74c0a5240b4f8452150df8f463f6c033836f13460b746bb495b92b62da486f83692786288286fc95b16d2481458c83c3039a02941fb8feb07f6288440187f929dd408606181e292b702941fb94e922324f0c3b0895b12ae2d9c2ec8f41109e21447c68ff3204207341e1900703e206340c78d5f04461f5c536903903c605940498774a0430dc458e82f52042437a1c2c77507160e143f7872905dd53be1f894e5216a1c8ca75c2e9071153a605283f729d653a43b0949f144953a6425885b101a214c40f88511fe6213c7c685dd0b2e0fdca74836929de42ae1b481c70786401c0f883fd03c615b406c82c9016204244b68139026613c4031808b2156284aa77cfd9140d53a605283f706de53a2a75d4eb240a29b2a75d4eb144a51f458e54eba9de02941b78a43078653aaa78c5d329c953be1b489caa9db07343fe54eb87e23662a74c7671b4d539638783f1290d538e37a94e188721572a6fc14f2501537616a8d88a9b720341fe54bd85a20ff27fbc3711fed52ce16583fca93f0da41b78da682ff0d840bf545f817a078aa29c5e7276d508635994cc90db0b4406e886ca50b0f9c94253ef87c64fba9fac2cd08014fbe1da92c0a7cb121406753df886e3f7c24292ef00a14a261b09288a7830d841aa5029a05207ba944c3e720a54a1617a9288a3ef13cc8fb51878d7252627a8c70f02ff0fc41ae40ed9f020d7a052c17f01da029451f8aff16063feca708adc88d7165c1e3870503124f945cd884f08d63d42052c0a502fe2bcc07683f70bce461c9e489f8a30f05fc1fb80ed291e2bec581836903124f943cf907b147d45662f393c8a10f0f8c521417f81da0fdc0bf8761210e0d944a1508786ca03b40bf90870312402c5b4926f14d9421e1fb836501da05fc3b08a25078e424c9428dbe82ff03b41fb90870bce4f241fb80ed210e523c37d90ad22b24f048058b67169a2704378816100ce337c5ee817f230d4f263af933ea2b303b41fb948f210e4cdc8ac53c18df60d940768a2524ee0f1c8498dbd250b0f8c5035159a2b2402c5b3888714d9456650e88871395421e1fb80ed291e0d940528b5316ae) (q (ReplayFast.packedGroup 6 0x4f42674cce90626383a755d55b1d5609d4643555b84f609dc63155079c36541c75555599a9633242a38d40aaaf0b5c1d98410a42f20ac7c69216a1d3176c2878602a18343a486055559a623be418a8e2ea9b7051c0bc46fd8a7a1bf294fc3f7015947663878758a323136c26c856b23211d0e079929f0b86171c2748585225913761ba908a83e7140c97f884f23b2536a0f8c1f303e215b42b785bb0b7a13748408742a42b122427c80dd0bc602fc0e381ed106a1ee43de88190f264852aa9c19303f555463988750aa9f00340058397050609943168304aa9b00a431d84a52a97117c21655499b4e35dc2068d9690af0b4442b9274aa8f05748175545831249821a2c3450691020e0cb83751efa020c44255438bba1802aa0c14f034e45faa9fc081004954f68e3953b8b664802a9cc0d320e932c635a8cb0aa6f057443c5535839a0f0c0f85533878e4f8aa05c1850b0a502aa98d04d230d44160e68727220a181297fc82b1f1a545a2afc7bd25fe20c42af84daa9b7180c30285ad29b5544e06e8f8d1056452c1e087570d66544a0a6c1d502991b9638586e4a52b163c94a456789fe159a900c59b240147f62cd91fc9f370f8c7cd522789ee489a8f4c50523d1409608690248fcb166c3f24d0f8a7a343a8d0c59f23414ba627f92e8a4e30dbc938513b89ee44ea8e8d1d10ead4736223856b239a13ba9c4c1cd20263e343939388aa5f0f1c35a8740a9b7158c41a51d98b62180a41ac0dd106a13627bbc0dd0a063ddc30183c1109e1d647c6882b0d6647629c2d4db10b54c8e281914aa5fb14549914f778a06180c8a5884e90f7140c06e8595109a112442792fd10563dda3a0cf8d20261cfc3a085bd270919be1e38803101621ec809903b0cde15a2a83c279187550062a99400a9c34a3ca708220a7fb108c20f84cca75f1aeca8f52cd8e8215ac9d7426184c202ba58fc513163d445e1bc93fc8f7f40ec3df92cd0b62445aa00cfcd0999452e4158f8d01ba07cc0f8856d2295148e28c8522a02f165ca004523a02e1812276c52309d94ffe2cb9506a59f0f8c16e92cf04820d5412482bf0602194c9ff552d8af2466aa95c3771dc549161b08358a12306241b49090868b49141a254d7a9ae2d6aa94c5190c09549e28985191349549633c86d0aa4737c471682731885548603c94c8a6eb0ddc9ba46fd8a821bf20a6c2ff0299547e07a851f09d7124427554018bb25002a8ec18926f1546e3cd88149eff02347bf551980c606fa82dd05b06a9428e2fa90a2887710ec2ab505b8dce0cb482d514181ba476a246c48d2281537e2cb867928a6144c42994df0fc954460258240a3b3544428191d8aa2f0374a89551587b6500a84dc0672135544e8ec95118ada136aa87c6bb2a1b124428d84e6aa17451c160550987d61862932c3d724c9541e1b390daa5fb1ef47c68831109e4bf426b506d8c6e1cd483652a18e1e4a82a82c489242f037490b52ff8f7a3e34418884f25fd48962ee92250bfd540e2898eeeaa0317749069344a11342242a64b1f8a022c7aa74c37d29d153fe37890e08fe71fcc7a0520f8bba483a8f2c57723c91c7e38f871906320782843c361210d53f61f1835ea93305742a650f783120d9c87b46b781160dbc16e83f10d6e5262800c50920021ad42448449105e471c2da8778a9f7036416354f985ba0902a7bc2711acd53d60168645042553be33582c0870f01341c354d3859a0ff2a4ec27b1b05521e1b78d96a8a7144c30253f38cbe110a9f7c14f2071454e2ab91532081141e28394c0a76f1124991884f105647729b4d20b10150bee0b682faa037406c82050e785fe0602830cff321913fde15a94989fdb21ac1fd4f6d838e3fb23fac2f527dd06860d0915e8d6f1adc1aa824905f248da276c45109d910a616c93d6815b02948738b31015a283421493370b522ca486b8b2321c24f6c90f93f31fed10a605680a5141a065c8738b310b222cd42ec8a4f1e8221447bc90c315ce0dc48458b230ece369c7b693c706d6053c2bb87f50a9a152c83087c50dda10a41098d4ca1cf02b405290e71419489642890f39fe6403a868c0e70275119622484f308c93e2e3b08db6971b195c32a903c887b42640d7c14f201d05660d790d121d502b605280ad166a056421e8a4f215a41642d085790a56179c3d28b311646062487993db276e527427e8b2e8f4b0d847a8443d814a2ce438280a5015a2cd40ac90590b422cc40c49135231a4da45844159814a2ca40ac8b3121ea2b9c9f0843c8f1701140bd443d814a2e341b08b2902b22cc487a8ae703122c2489a8b390f4a1e2c1718f8b164610f421385091b813e2e171808b27ad2e3605280ad166a2ca45278159166205742f181c70b3e062483d881d0f3e1e845918f8d1fe614b40f681df01b202c406194530271056605280ad166a3e3ca47815906c20d9c57393e10f4920d641a87c103d91e965948921124a1e2c17183f127ae04a403f478ba44a2af20acc0a5015a2cd47c7852d1646149459784490cf213c42f285a11652293c2f181c70b3e06246c68f8b0f5e46040a781df01b2436c05880c30f4a2af416c8f890266018c87540c5a066436a056c5fb0ece2e3c052878b12422494a6981c7031220844278f8d03da036442987a310a23fcc86e83c10bba167c0ac8b0921523fec5738b3929ca) (ReplayFast.packedGroup 6 0x4d5eb178d40980b34ec1388d6497b7099c948865d251e48f4013804f008230147d98bdb046208b4aa696291ba650ec6ac866500aa01bc3c087d326ad55361398ccb1ad235b46b28d4f08be55340d380552c6720043c4806e980b30141c28c2b184a2ed4118822d0c8630a460c8c2108be01540d3806f0f0656064099580ac4b589461156319ae209c46ee562f9b8a09c46b450b3a166332ab16cd6d04e2374aa7bd4f71b612f6e5ed8273179d271e6b3826f1a7925a64b480c10186257a4b4c969017a271ab15c40d077d58a66e9845f1b89589e38b8d64a3e737748f98dd2ac4b36c41398d66ac473794b10cdd90e2e369ab0fd4430d5d5876b0e8c1b04d2305ab0ec27504d634d2b0dcc2304d6359ab0cc7171ad95846b08961784ce1ab2b0ac7171aed584e19f86f8aa37099c069416baa3605aab08c2671f66034c1c2560f867e4a3a7d9cfb304f209cc6b04fb39ade09ac6c14385983a30ac1368c1a81d706242cf83690cf2145c03380eb1f6502de05b81c70786401c1fe818f04d60e129bad5651f65218e07b8862a6830d8c937519186ee579244ac19726e91d061e387408f8317740e580bd26811ef63e088950f7a20c406e86b5232149262d385212492139a2b4c88d0f721c9c2b490068713072c1c4560d8c9610bc3e6c7cd042156b6ad69294a5e3013c978560b9af610346d45609a1fe174c8d8560781e24ee2b02c5e102ba0f0c43c560386ea1c3c1ae5601889213fc26d518fa31e490aaffc59709f657fc99a882b1062213c44885ff0b5e45e2affc5970e0a16e42d68888abfb071c81483fd0ade200c40290131fe6432439e531b8bba02f4165931a8a9705742a555fb878e4372af3c053031606aaad6c837105647daa4ccf4507da1cc42c395ad03f10e9606c81f887470e8c1d253798bc2526295fc36922b64de2440c87710fe22047f987a7101a056c1b181dd2bce06a28e8c6bb257e4742afcc0bf0bca168495487af0f4606ac0a795a3294e2ee29efc17727bd57de1bc9450abeb0edca1255f3807a023c00980ce83bf17840ae81de9edf178c05f8f6ea2ff45fc0a781a903561c5cab155f18ede1e3407155ef8b520dec0ba95a3037157b604081beab13064c0fa958900e94c6e98d8602a057100408f83612a3113e606c8109205607f2054c1c7017e13e405455ebaa0a1eaaaf4c8511fe606baaf3c11108014bde25c92f6abcb064cad455e384160d52aa5c63d2a95430624490c109ad2eee0178bbaabc3193435355df886657742648689053e1aa2aeec5e90866131aaedc3f502021d642e785d309de16140fe5055a0aa1802aecc6f106ce42ba80cd0191041575e08381aaabab14cc2aa8534aba70c2476955d18cca1a0c3b85439a6da2a02253c4a70d7e118a9b6c6f115494a5e60e810717a143562fb90d49c37386c69b4de984e637a2943c61b26d9386e6b0826f183937dea1c8fcc8ffb4a1c4de447188e2017422a47b58c921ff2358c4bd0d6115c63da85708a7737dc94b853b1ca137de6fb8e1b04da37b2ae7c67d043e091a871c5e121c5573628292feab97191413d80329c4f572c71386431c45572e32586451e454e9e0c993a68e2b166c27f881f0f4643ac38a8fb2ab931c147f755c7881e0d52ae2c3732afd3d262f38f48ab870b841b983b7282157061b68412ab7f0b5c65955bd832e56ee1eb93b503f656e6ab795b78aee0d72adad43d0b8a4cfaad9c3d92b63067c1ba819928dd4da69b483fca417158490555af86de48be1f8870f245d13ae28e84eaab5b1a4c3ac55a98b5256a4aa955aba192462aad4d56f03ed463eab0884ea2cb165c8b293b08cdf200c337886b202615848c75105a20a4e2442755a786d2424a3f0c7750fc1409e1e38741204d569617a83aea2a73f7c8a955a38bca3f7ca2e5429833e07da424c3d104c91dc63b88848a39350a42ae90410986168c8e455a199a636d418c8d96ab3f128422e842cab3b16a430946ab84ce1aaaacdc13101a5095e04a868304ad4d769ae8212ab33566401b803b1a39566667580391c29565e01e8280ab2b05040b455938db60bbaac8c649063600dc109558f8c7e084aac6d2f725ea11f2ac5cdb71b7e100c6c4507f8a5a169c3054fb38b3a41fa03dc5ab1f66009403d847ca54f0f7495355898252073c896558782024ee2a82c82b1f1a071ca8247438a4a1d0a3bbc1410a8e1b6c0b487770de55616ac28315061e3b2aac2cd1b06123452ac1cce1061e3652068c01f00220342ac0c6a1085955fe1e89556aafb1ad4ab044dd832e1372abdc40b1bbd55e62f18b54a507165c94155778bba4d14abacff310a2180a987c1c70b2e177498752258b2e4892ab9c59722cd407e0e3901eaae343a498dd31b023918563e987e726ae18541774fef8b2e19e42fe8fef0e3155be0e081bd00b200fc992556da3da021c25f82408a87150c29e8180860b18cc0088305030247e41ac52b383264aca9f8c5a502e64fc28e0c193238155ae064813caad3014c014810700d9559e31e82292a0f10b440987d09d573aaca8355658ac615b423355638b3a15b40d284668ab316942ac53df8b464f7a34bc69704c949169a1901527610e26427885b0ff220341c483fb05d24912ab0c82b20264642aafc59f06d21c7296dc5a50bd24b6c821555d8eb6079aaadc32505060e5caa783050036))))) (q (q (q (ReplayFast.packedGroup 6 0x34dc11c8bca80af080c0978d37182e2f2c6a18ca9008a034c06692070976004c00d8091194a023c5e68057036e199411587d10fb6211412c8381179e0d041de4bcf9a9640f436d8181064e34e2097c04b25220cf45e78c1d17a235fc09780d3019a12ec009801b011e06040db903c979f0cf4948804b045e2ed45eb8ca901a6033425d801b030205e45e3c5a52079089e215845f000209b460d822719922f1c1178ccc844f10ac22d845f0c761074000827304da306c01c8bdb1a6e305c6028ca917ba089c69c8329179d089e1338141179600f410180cd240e02446528bcd00ae19943ba87d7044d2f7660d8bdb180a2f3c60d800104da34dc31d84250df635349bb840d0ecd2f6e215845f000209b434d8ccb17b62f74b0a8bdd045e1c5c5e94d358aba17a40694ccb8856117c31d800104da0cfc6658bdd9b0e08bc5ee4ccb8856117c000826d0e2e2f4c1178d76995304b40988bd6979f1c5c6a54bc187020962320c40d1a9910ae31d8643000209cc60d82670c82009c017803917822f343328bcf182e2f2c6648239025a301406980cd240e126c00d8ca5044e1f44409842b0a8a1c5c0c08ca78682352a5e7cbc104ce08b4117960f17a61c5c5ee4bc184da099c69b8bd12c1e08cc6544641800209b432086651aa21904332863b000209cc1338bcf183619043328d328c8300041368bc10c8235445e086410c7600041398267179e306c5e086411a652f065e0863b000209cc1368c1b044e099c6538d50995335dc38b8d86994f34cc5e7c22d1aa6306438b80472c1e35725e6cbcd045e34ca5e0c6432b021f42320c387000209cc1368c1b04ce19045e0822f182e329401e812d240d2f061338d37183a32a40208ca68c83099c5e58bd1176a2f040238fca8c7700041368c1b1a7a35e4117823117aa36bc6aa838788be00bc3509566800300046b28c1b1a6a08b48598d608003359c1c38d690c86000422b8c1b1a6a1a6c31d864117b608c4b0c8d708c83306c69a83871ad2190c00084570c761a6c1338fb3070a011cb078d71247a194cb0c463b8c820cf401c8cca870f306c69a8387179e08dc1178d6d0d9635821c3c63b070e359231dcc1b1a6a013c133865f04420cc46b343879a9e306c69a804f04ce197c11083070002115c02a8387199600ac0d3806f0f02110c6b183251acd110e0a08614870f306c69a82670cbe110a000cc1b1a6a3df45e78001046208b46b68d4f1aca18ec1c38d68888712fc6b34387809e099c32f82211f620c1c027865f088615141c3832d1996358c01581a70282565430a87988c77000460d8d35046235b47be863b045a1a6c6b38bcf08be00bc6b2864117b63ec638b8d708c830cf419f8ccb1ae219047d8476b8bd24bc2320c33f1ae20c941988d630ed63592000c267183634d434d8fb3070a011c6b08d672c1e35c400084bf0ca635b485996268003099c60d8d350d363ecc1c280471ace3df45e78ccb005600046b48f9727e613042a294e1060e0c941988d631aca05040d381692c5e1e62000c02b04ce306c69a869b1f660e140238d611ace583c6b8864110021e248598d65034e1dac0008d6308be0c946b6934f8ca648f2859c2351f431b2c6b646418056099c60d8d350d363ecc1c280471ace583c6b886411f62117c6b68653046a08846b28307064a069c3bb8d629efb306c69a8267008208dc6b68d672c1e35c41199626994f048c903416b90e200e42a3816a983709dc1388d611efa2f3c11c827704e235847be8bcf0d3653dc1068c052166306c01b8ccb06823e8260dd0b3060e09c47be8bcf04f6306c13b8d610c8a1a6c13382130f861f4c9ab962d1a9e1994096803d019a02749a78ca6a6af09c413b8d611efa08f45e750b384ee09c46b0869b29ee099c1df840d1ae53e86b18823d2c513df6138827b183609dc6b086450d3608341338063005a3df49ab90b3180a564caa68ccb008a3e846b5959f08ba205c9b287cb01a60334109801b092a0c5c0c084c70aa235c27d0c0450262033400d8fa0ab27083434d8f7d26ae00b4138827b183609dc6b0864529ee099c18394f50f861f2c3e988172b3e35ac09895932c6e332c0229207194e014c1118d4eac6f0c1c4388d710652358c0a0962f8c2a353aac9c2670936034a859c27704e2358411d869b216658b29b2c105024a04c46538d6b00a64cee99d959ea1671a6c1068f7d26ae117c138802d0d42559c6a74f7d84ce1a6ca7b827704e258bc6b08f7d2166069c6b284092b2658c418d95910f861f9cb1b832326ca358ab1bc69b1f7e53dab1ac14126d5564e19a83be9efb099c34d94f704ee09c413d8c1b2c5e012401680631ac21914b1c82130f86564c6b883411ef9564e3f39593064e358c36d8d7305da103489c5593834605e409f81492b26358ab17c27104f6306c024802d00c609dc6b086450d36099cb1b8ccb2c6a58e410987cb0f0e58bc0345639a9ee099c1838f7d2c620c5cb1c8d649efb01242a98387030205f40c896391ef958de138827b183609dc6b086450d3653dc1339637060e5534b1cc409077d58de024802d04ce084c3e587872c5e01a4b1ac1050092034c90384b9194e04346b5562f80a6329c7e5c09d1f955536106954c800301bc0008053020a481c65356298e2e58b2acdc49b2b35553660281a7062a053c03181b913f1) (ReplayFast.packedGroup 6 0x1fa61b293e115691f8606c904681772b0486b80ba8fbf037416892150ada43023eac3c703e1159635a856523151ef60c980f1225915969df856511191e6e1e28fe883e31ad43de80dd03e102ee05d8ac08d3f1aecb0440bb817627aa1d2d1291f0d02ee85680bb074a3e1c0698abd0d5a2b0c5188993017e0b4483a869f0f360da4610479b983a3da411d8239185230645da82291f762f8a1d2d0ad017628c41d286070c261d7c056912914e51a4e022904902f5184e56180d31326144461343a5a15a2b0c95880d320ee264a096c0a5139d02ee5608a31025a184c3cd83e115a6178c85685f301a6264c05f8511184e30c45b68b6b0a42181c56386b5185a0f741d287230e4e2aec0e9869301750e9635a84890bde462c44688910f2e20c40e283a5258d1e6e3cd8f868c2742b4561412d946227ac0968a730312169c8568ad315861d6c30987df0a424854563412d825a29cc0c487df132644d44338abb15961f5487b8ab48fbf42b495886ad132252c46ef412d94e6041485681c70fbe2b0c096814f02fa42942f28f8f0f564ef42789505158d1f7ea0f925d15751f561eb836d07620bd4ae384108f37171c99c4799831248523c4c0bf01a630922dbd2e90ef216dc916436386c6058486d4777838e57ac85247738b3a418a32fc3f3285d196e097916f03711906292959c8c774bbc94746178b3a185603391be81530da405444c7820a54e2260c1c710e5110e7b892a88387070c1d7443f8fc20952215c3d1082d0e561eb841685e340cc0d542eb807e46aa113d115206641ea0b4c02f2a9505060f6884f0ac617fa097c04d087d04b60698ac3146227ac55a899302b64ae2054c1c70b26551a035c0d923a101a60e68f56809f1784a9b402b8bc602a2003c1c7205d001656983f314e5000e25c84728003306c000804f04da34dc69e86410006306c0278fbf1a79000e60d800104e6013c60b8007180a09b469b8d3d04ce00143208105025a2f2c0928ca52272025c029868300d6352c09780030f023e4c12c4003800601a40d38cc91a660c9c32d8d3880070c1c001802b19920c9c9b58d38825f025c34187730fbe0962035c09700a60c1c1018329068234e46648141005601ac3ee825880d71fac3b7861705e1001660d800104e6013c60b80051a8201241368d371a7a2ddc5ba868304ce034c06684c1012230f4035830707020e6c1ca8d391a7e09643ee87eb26b21fb436d8ca71991013e0038005000209cc1368267025e013c6be8c251b36011cb078dc704621c5c6e1404f825e001c000826d04ce197c02784bf0442583c1838325044e35dc6c38ccd1aea050438b8d81046e2f446a881a70056110c02a87810f3201bc0b484570a8a4fca127c7171b01089e02782672c1e09cc1188227049e015c6108c290e2e30ba127cdcb1b3a1c5c6e7422784ce08c432f822f009e08841928307097e1b2466c8d8f17b2367c6ab81a70056110c02a8781036f01a428b806e825f0014000826d0d36099cb128dab1af208c46d780570d9236b2051c1a7005601ba02bc1310145001e002800104e609b460d8267000e34f41168d78800f001c7b48331247a197c7b54007800e34dc60b8d4100ae1b246a180a38972034a02bc1310d92350a003c007066208b46be941718390016000827304da306c133863b00ae00140038331045a30749a78d80800f34dc11d8d44800b04bc03180570c76000460d81b7180a351400381b91a66001466481a704e6305c1368d37005e190c212841d00aa028c6a1845d2c66567a051ccc9034e099c09880a31a72089c6a595591a6a0c644fa42278c9e3e62051c1410616028a002ccc9005e10741838005065234e40a08d330147080c02a82230fa21fa43b6824f05d500161398c1704da34dc21282672ab2089c2129559060e33240d38273182e09b469b802f04ce2054400879b0f1205a40028a1d0c2a34d2035c6410775001e60d81b7180a00041398c1704da34dc097863b04ce10ac19383411a960c1c133826d1a6e09cc60b80451f963294029800716ee2dd401786431a721ddc06980cd0936028c03584bb187a131c218854502f6068c69982230fa21f543f487f70cb60dac1c083f70775131e36d88110fce4d6469f8403072a0eea035c053005e190c212869b1a86131c22e810d2b3e17a4400817b0f12068c0354777805e190c08281311a86117499d442b808a3f2c00386830302151411388111f2610aa30ac105026201ac22e8d428857329404b8bc10779089e01786432b3e10c4acd8d42800f00bc321841d0406006c09f80cd024a04c46528d43012e014c003959e836f04bc017806300ae18ec321800104e609b413381b71b0230a46cf80472c1e375c11384bf067a187c6ab842b1b1e0c343bb817d209605e42a2849b027e10c430a88108eef018c9d0442b8292518c0bc838f23ca51c2113c267008e583c6eb8d9f005e33640d38319044e363c192962b2c45089e3218776836f04bc31d800104e609b434d81b704620e120dbc2670ca612fc0178643008e48f4b078231060e0c946bb8ccd1b0e35d40d38776825f015c000826d025e06dc5e8823117b106de11b822f1b0104be60d8bcb1836015c6a2800104da08f469b40578c76190c212841d000209cc341826d1836099c215845708be116c02b8227025e08b41198bd0825f)) (q (ReplayFast.packedGroup 6 0x1ad4875956110351fa62348abd0fd22ad41b6800513d6020c56987050f122aec9f68a7307b2067cadb47e9800a27ac3c48469157a0c1c1b383bd06e6365a3c4c469157a0f94567808315a61c1400289eb20220f3c53981890f122ad41b3918d159616842f287e9288a1b9c3f6927b16e91fb63c483e5159e020c5698705000a27ac8088a7303122ad48c68acb0bca16841b387e9288a1b9c81e9041009a44ac96c927e8fd300144f58789156a056c518478988d2497455e446981062b4c382800513d60da42348a7303124fa2234c469000a27ac1b4808321262b4a239d04703a653343988f5b057656941df408394620f94567808308e62af41ab875b077a36da239c083156a00144f5815b07ca2b3c1b3847314e6071c7f590f72a3a2aec56587a11fe607842f18ac321be2daa239c08307ee0efc55a800513d60f9456783670e1e0fc42cf819f2c0e3d6c4c98abb05a222040e5888b22b642743738acb0b42179496c835e81070f94567836f27c22aec2398083157911ce1b783f10eb64c121f2c00513d623bc476859914621774410885110a63fcc40f83e514e6062486e91670782036423987891576217c8548ad3156a0db416d940306aa0b1c56382f90a021ae410f9347048219cc33e806321d62b023c4c473000a27ac1f28b6d14e51d060ad900e88e728c400289eb07ca29cc0c48821109e3e342fd8abd2bf6401c5698fd915750f961f28469a0222aea1f2ca310bba00144f5882110a23fcc8548ab50396213c80987f907ca2b4c38291650e4e1cf455e873b07821acc1b682db28a90f9651885dd000a27ac41088511fe642a4ad78ab481d30fcc0cf94f103ed020e00289eb06d251f48498a73245e2b4a002c0e9159e11a455e808314e611cc3a083e5000a491455d474180f603a45678f4110a23de451890c3156a0dc482980e9159e11a455e8abb248a2002234c08314e6064c47788ed06ea56ea0c8c70b06020d62041c0e9159e01ec2ec819113261d04569885f1576020c56381f31e82213c99186b308d22af41ba83c114621fcc8298ab48e8301ec0748acf0322264c7a0884f01062b1c99181f30d6611a455e83c109f3065cb01446987860f1c3c48aba810703a4567807b01062aec2ec885f1001020e041807b01d22b3c518861327162ad2041c07b01d22b3c7a0885b101a213c55e944f15a60f1ca99874101b21acc3f483ff0592521203dc0e9159e06444c9807b158643a44288ff301064aa45184083810629cc0e38a3080f72b2c518807b09f22aea03dc08314e62b2c2348ac1146203a456785dd1fba05bc0b9814f0bd210cc0c8899311de23b423986032aee213c0588f8d105601ec28d8ac703e603748ed86b30f13533456944738322264c0748519159d020e5658469158223bc476808301d22b3c0c88993159628c42398abb039613e45618443888643a227cc0e9159e17742348ac11fba053c88787ec88e72af40748acf0322264c5658a310bba064c2348ac10b4a14f447788ed03a611cc3c4814f02e605bc3f58ac3086617a43f6884f10a2216c4158ff3101a07740f090c9016213e42dd807b09e2146c563932109ae2b4c22390d480f745cc03d47ed81d2212c56747eb817e43a47b881dc8f132b2c0c984691efe2b02239c361157a03a45678191132628c42ee885688d306444c980e9159e4bf42398a7314621e24031867908d11e261bb81931f3d11a60748acf0322264c429881f104621447f985150b2a16942348467084a15ac38c86e70ab640f40a785e9217a2b0a239c4731461184e1ba923288e711cc303c377213111ce07495e9159d06460748acf03222b2c7a08991157a0dd44288f790c2606445658991157a181c92e8ab501d2405c567419193222af41ba80e9159e11cc5608595032229cc84c8a31029e483a303c991157a0dd40748acf08e62b042ca819114e62aec0e6860715964264518814f0bba38aa309c14f23d9181e55d8991157a0dd40748acf032229cc5188ffb15a60f6c7f387f3156a021c4c88abd06ea06e4193932e88e7264426e8abc83830dd48ff41919322470455e40e981d206448f886128323264c2d488ef11da02ec239859b156a0dec33c851703222b0c2f3933f0c1a1d6c28e8ad3158e1c1435a84491462159c53981932b5207041e080630fd64aba0c8ca31017611cc55a8457093657bc565842706f6196c3c4899281d302ec22b93371586264455e8473156a0decaf7865b1596109c6e487ed01764cdc5618991157a11cc55a837b0b5223bc476875b0c0e2b4c9138ac723d60b9ca748087032203a409d47ed93222af499b8ac30b5202ec99f860d0eb62f02309c5a90fd911ce5e585a90fda1d6c5698bcb0b5228c45bf8ac708e618342f3861288e728c405d867913260c1c22b86070a3a2b0c06980bf29fe30a45659213207a52b4026847296ff28c438285ef1796264c05d85170cf20c1c2d486b50892159c53993b315760ef4393918b16fe48044474bcba66e2b0c2d480bb29fe2b2c7c7955d178314945699227158d2dde1ea925496d7264c4f58a7307ee2dac07580ba96d72af4567846b16d52dd696c835496db0624518926124ba2ad25b5cfd915a526461fb80ad2c0e29ca40ac6010ac6401a400d3c315a51f5628287d48fdb28c44c9860f0bce41e456147eba02620ac35a85052599) (ReplayFast.packedGroup 6 0x17740e588c5216e2512038c93d116201c425386210c5e132c35385dd0b2e14042ff88511fe6072c4628937215224040f192a9204202c445583e505ca225a265c5dd0b2e14042ff88511fe6072c46281e10bd217742cb85010bfe214c40f88a1125e19e45b681a729bd129e49e88b10bba165c28085ff109e404c459895d0a7e108469f893d00e222c428084a7099617eca3c85351ac23c22265c37f05ce4212253c8b1127a01c426588cb1a8224dc4a284a709ba24ba465cd4f26fa51e431986210dee17742cb85010bfe214c40f88511fe6072c0f0892f128a112433c84630a8e375a265c8b1127a01c428085fb0a7e10842658d3f0a69132e2ee85970bfe21447f981cb1196353c31986210dee107c31781e30162132c35483b7273a373a465c1cb1ae123262d5841f0842023423e48b38e4e4672458c951116225144648071116222cc2f98381083e004429f8023003e4ddc9cd85e502f20cec7e3938f17960762464c071116255744a248b3979a2512458c0110a8a008c458817b00e224f446c88c502ba22cc9ca9479125e19e427e913b1a4e14ac49b48b3927a007c00c88ab11660f843ad88e70206037465148b3927a18bc31486bd12ba1ad466e48b19162178446c48b18a7224f42f688d903962f644ae8c1b0d6a4674446888f11221e5c40f883110d2122449b90ad266e24bc55d88aa915f032c35445658bda1c9c2b248a1829e05747ee8944912f0edca68462b8e1e544a2ecc37b2be9106e0ae8cd686a3037422f889e816f0db4afa40719272249449e853f08420d442ec80b70a0201c445785ab21aa491446d40718022008c49e892512720d442ec80b7003e0064280859708421814922884f11b63e342fb870f205a23240cf8faf00e2468c46540b78b2e4e540e5884b0bba21447f981e11142427488a81570bba072c42588511fe607840f18031029e216c406884f0ff23e348b2841b0c5622d4463889701160dbc16e93d71ea222cc0cf80b7116118ae2d5862a914317748b2853f084222844688d3f129123462ee91651142252445c850128fa33a4ad788de914317740e5884b10a23fcc0f0814f22ca107c2d185570b8a35a22ecc92512720d449ca893d11a2072c2ec893f0b464e8c29489350912178c4508d41117a51f45bf88e09143249449e85ed0c5e18a435e89550eca1c9c9d886b5111a2ecc3cb45d991a2072c2f685390bc217644aa87272762569c44688bd0f2e4df424489348bb323440e585d90af216ac45e88730de2256c47d45d98bb24dfc45e48998326422a2ecc41f084234ca1a8c939124a24f420f84210bb2358c46c81cb06a2228c2d388a126fe2264699c369222a057488687af2502018c8cc48a18bda22b46998727276251ac4504b7f8e1e2dfa1a8c8d906a20b443cd8d6c86a30da41a891149ac725142ec892512a2107c319862126ee4e6c5e68d630df1176649c85d91b1e23626cdc36920f9363e2ee884b10a23fcc81c814f128a072c7ee8d7191564aa449b45d9924a24e42ec88d89197256c46545d98bb2212c8b288511fe644546b6c53f0842257469f88c49ad353944ae4d5da4a24452695d2fb23c647da253c5012486214c40f8851103217642ca84490912109c25393b6927324e44a886330c4224e449e89250ece357437b94790702107c280892f128a19e49218f271e5a3cdc42985470a6a4e7440f8d2b16da3c5c0318333067a092c17183ba9abb35a42f48d4f1aba23126b4d4790a5e24ac6b08f2c9abb0da44a894df125d24e6492841f0022008c49c8bd91aba4ddc9cd81791ac70cec1a088c506d2365a6aec8d9118a35746b0c679125d35761b48945222a43c43d74939924a18bc31486bd28f20e0449e841f0ebe357449884fd0cf23cb47938f17077624e4456853105a2179c75f829505264ff249cd2ab03ce24e26aec6b51bc5355e7168c9f04de3a1a6a9c26b1861353e2f493909a8314fc21085a521a934fe2d590d49a6b4ddc948939a9a671d7c7ae4abb8a0a166c33c844915751eb605e87ac99df2314033892e99d30044011801f003201c49bd88f899cf0734a194bc19782339c186831119d1332e16f839499530f7c49d4ca7a3de488a652c3151b1530b616f9392984f0f749da4c258312469260dc72712b930663d888251edd30161e28bdd8e4e1ad439f4bdb838e40d486d4bd98b524dfa5e7c01100464ccc92e8180979b17949c84bcb87b20d525e0cce719de0c2c1878e0e976b53dc69e4b7f8bf2067c75b4b758b9617242c44b6d8b2a444a5b5c5dd26f52b4e2429206818b03140ee46178312185a567c3b30d592b2e345903e8f6b0c5c3da4ac785060c941cb93d0958714643e04ac18f564aa255dd1e921d52ad60848bb488cb1124213848908ca43f426b4a73904a12a2430c1cb0b3a109c05f815d10c128c60ba909693d71c9c8bc90152601264e9958d169323074489b48ef8a26490a476c5010d6a463a440c6b301b213aa43ec44909fa1ad4972918a9037019c33c851720e221f443f8f890f4e4dd2400c15b0bc2576221fc687087d1fb66c6882e8fd322341aa87fb29d51e2639394ec88d30fbc8c84083a712424c89a881b106e15b4a60400587ca2b3c2348abd000a27ac0418ad30e0a1e2455d93ed14e602ec1ec85c10fd219e430684f1033e07ec06c859f2c0e04044c98ac700ce))) (q (q (ReplayFast.packedGroup 6 0x9ac7314ca5a27a3a7a651cca304ea09e41358dee994730cc61f826918b130ce13682771865306e18b95d2982f195437e4c138b56023480444a398263cbc2518c9e982712842528c96981b2c8c2138b3098172bec2138aee97c705240bd4bd9ac3a386a08ec2cf02392f3e2708dd0885f117c217466f878e19ba5e5c7312a112f1620395c6977700bcab34bb387864412265c03b09952e560149360916316344584b89807658322a5c5930a952e1e2d095a29637190cacf403384ea00ca218c64b08610a1e1438fa4958f24b456349fb862658d249fc689207d24f60318bba9267049c97b49318b264de2496c3252a9d24ae36e9132923b1774abc41a187e2068247dd39900e10ea614583a891b7446c03848c786de416a03fc36f00fd22e627991d6916b166c84d48a1abc63e7244fc5ef200105662ce81588167107405947e58a261f9240ec50522811ffe2c8908889bf0f9c26f44ad859e12b23fbc59110391f262f68b1a8f3b13dc9ee46e58bd253822cac59528a51b1638894fc8cd317a47fc46338bca529a218c03b086118a639d90812c0118962ee8ca68ae7143cab8452385a240a41fe85630a4515764fd815d148114d639986e48a6700f4050936e8997192c8a2821082970ca41cc814b0f8d11ee13b8279182d10ee18783131c5d09fe2f4843a81fb3ae47624019841206640538b95003203f40ce40d7a61a33c2053c2090016007c053819c810b035c1ee827f055a029c0cc80fd172a099430e86250c5a0dcc23d955b010911ee1ee9418810b090412180850cfd11e66068c13061a302a1e6c64517c50f2e1b9841686d737541b586c30d8a374a1b5cd830d7e360213fc3dd01ae17e40fc85c70b9a174c98382db058d035e06b82bb277108561878ca4841f067ca374129825225fa06bc27f076e0a2c1d9828304ce07a423d83dd0332035c10782150996352210ac2150a66337210ac3dd03320c3c18d8315042a362c3e38da4842b0f740cc840b1b2a11e46ee86c31bc1083e6668d37061e0c6c6ba84791b0d035e1078d85199a34dc6c182150f861f4c06b420f87ee083c5c48b871b76376c6a48cdd042a1f0c3e487d30ffe1fdc6f1840b1b461e7411183cb079a0dac383866903161c9c39d859f2439083e265820f0a671b0c66d44cb8d86351a107c667006e4d4c107447b9ab635443618d5888f340443e3441b9bc637443608dde86a3177480f43458d76576a0edc52b277506560c08025032a3d4a03dc3db09f101c649e88a100e2236403d81db0bf6212c4279013124a3f644ae83c70e0a4af20edc8a111b201ec0e3807103b60d1449288c503120da41a8903712890d46462859f083e16849bb88cb11b6053c9298572868b029448e41db92a224f4450807b124a02b445585a90faa4dfc4ae407b9142236403881db068a0d4403d43d586ea065c2d291ea80f751ec0e3841f12a2212c4288ff312021fcc4a283cf06ea555c6a785a50ab601ec49b814f03c90d469f08070868b076c45088d900e20044319802306a205ec1ea83b106890f5623c939d07aa251445890f711f50f5645e88b90fe622d21a8c1db00e2107c00884230c5e108400f83d506a2168c46583b108360dcc20c82e1047a033423e853325aa57542f49400883701c42d188cb0762076c20f8011084618bc210801f08f614cc96a95d506e617a420c82e1019a50021a8c8a103d2006400f8103127a107c008808f28f214d420d8bd71b9632bc1a88dc0883724f4280892c87ab106c1ea8b7700e10f56038841b07aa1cc40ed841f0022008c310947b02f2232c2ae85770b46171c2f4929d0a5e24ac93e939f1b99106e0ed862f083e004401186290c421d7435e841b28f605e4465855d0b4617a4a3c852f12561a9c7968f2f0d7e3cc220dc1db09961d7403882df0835132e1e8807088370ec4ae041db80e2107c31986210836076c1e882df1765076e319862108361be420f86f726ee0cbc0a7833b00e20ec45e686e703b63e3c31786290d7a228400c81e9003e040c49e80110996149c04788c7113e22b42cd86790aae1c149a848c781ba231c35a8cef1789231e49888c70c2b166c49f44cb89e22364450893d11561ddc49b441b80e222840f4893d0c5e007c314801908364e5408188ab01ba0d5c4ae86bd1961106e20f939b11422364038893d179e24bc20f939b08362844008802302f651e433c84fd179624cc45c8189099618544de44cb8c5e18842654bcb918a057466c441b883e4e6c008802302f6107c4a28427083623125d9c6f70df24ddc1d8833b08212dfe0a78abb86ea47b249fc4ff238924e68ef930e926b0dcc208411d817a0472473c2df29f523863a382c691b74ddc19d939a8aaf20bc447887c868740f41a1855691a30cac196855c9197107c008802302f251ec2ad48b182ba458a450c8a111cd22be0c9904e91434044038c07112310d1617a836d0689076e1ea875b03b60e9c157841283b71d6c7b04073a3ee20b440c85e3091217b421395ad00e6076c25444cba72e22bc26541f18a0a07c244bc0011b05176e0608c9489eb13d42ed85610ad617fc8f190728abf1654695453f829e5462265c41f084614ac2f384c8828317740e3850301ba157c97f814080e301c446c44a7876e17ecadf43e58bba42da038c4a71162177449e85970a0217fc4288ff300e2) (ReplayFast.packedGroup 6 0x72c39685c50b2e427450e86010a02214c912814f1f9215e42d18a130f4a1f9204ac0730e5a1cc42e2874f0e9a03cc0d6860b140e28840e585dd0b2e33744f0909d143a025435d8a190a0248942ff814f10a63f242bc85a306b2284c1b087e4812b1cc450381cb0b2e278484e8a1d0e5a17141748f5928c604fc7e485a31426186c2cb85dd0bd61cc450381cb1182231446188bf0d661cb439184fb089248942ff8163109e214442987f910563fcc7a7838d09b64ea40f1809503d603842d9848f0eea1de435c87070e0618e4423461b8d762862305c74f09f21cc41dc87471b6d06b6079874719b217140d6933f141913366958b3102ce182a0d6c5c50e5a01cc0798747267e186c3988a07039613340d6896c8c37053c0b38d3f1439133699f81e720fe2874508909c835b1d1c2e2933f01e61d349208a190e62281c0e5807307c2278435995cd0a0a1eac3bb90e303ba285450e80b10b421332079c74700e6336439880f3035a2c2458c83e1150e43dc0f38b14835b03cc66c81ad166a21ec0e5807302b61d343a386b30b9e167c1b3909d16c620d44df8b751552436c3cf87a1248220ac7f98b5f215207742d6891d016213543348449169513363a6872d0b9e17142fb8fc90f822e3430d828d09992dd64df85d3267120d60d680f31ab206b407981cb0b3e01cc84e8b6306ce21ec0ad81a30e9e1acc2e9872316ea20d45aa8aa91ac215e42d181fd169603640339601219a06a26b0c74d0e9e1acc39685cf0b9617142fb8fc90f822e3421c84cd016212140ee81790f5605147a6882b0b1203648ba41ad835a1d1c0f34b758396178c3e487ab215120d60c481cb25fe20d43d585ad2151186e30d85cb0b8a4b5c81e8015028a10d491047c18b8a1edc465874d0e5a1be482692d70ce205145ba41ad8e8e06b40d1817d00e6056c3a78cd90e62182c1b987c0835b171439880730e8e21ec30881a302fa056c66c860b07c235840d68593137935860e5815b0e8e35846b68f5d0a4235a45ad8aa50eee2d4a6b6c1cb168e35a62c9909c9ac3072c2ce8d611ac742745524d618396056c0c486150ee61e847f990e32589182e37d860a90f721ec278807301e61d1c39785cf0b8a184427e850509ee2d2c4df8b551ac2239c5b14d618cd257742aa80cb1f9921ee079874710f6356635d8b5e984b0d9c97348e78b263dea43dc4f10b8a1842305c3b927b6348a0d6c1cb213a26f2079c07301e606b2276c5dd1d9106b635d859902b61d343a7872d0e6213b43058b110a02415c42987a3035a0d84a1a460b86ce3812276c7310ba606140c481fd150e13b45b540f381b21acc39885d301e613b482b8b6b109e2c447c6882b09b613642b685bb03da43fc54344ed8b32177439885010c162c42079c4ed0b32177439880f30c17483485440f381b216644d180f3150e06248b344ed81b21aec35985190b32056c398905716d6213c4298b1110561e8c26d856d06ce06b2039c07319ba2a02039cd5919b22b9c51f84ed15de182c43d89f911ce1c8c2e2942f0d66309457f81e7256e4aac3088afb15ee2bcc2788072984b144c2ee88e7285e1acc38781890e622b740e5872320ae213c429885524823e3440f886915ee07b422487c901b22bcc2ce87310ba6173c2e585c50cf21b44231869b084a1334a50948291cf06243a3875b15fe239cab9487b8c16356466c8ae70e621cb443d8745032e0dd41ac9463298921ee3058cd915ce356439883750f83105420b82e50779182e9e18a3f133a13b45778cd915ce27e40c4860b0eb62bfc289930f0bba21ec06c951515ed182e2768aef13f216744ce806703121cc456e860b15ee13fc22480dd19ce460438a92e88c173364573870f248113b63988add147e072c66c8ae70e461714276875b1eba169c83f933f15e6182c4ce89f90bc630942908af689db356466c8ae7147e1cc456e8aff1ac21d1c276899d0a321f0400282d71ac64f0c4fc44ed89ba27e427682df15ee14046b1c18929f64c3a6b0ca3f15fe17746ac873115ba072c66c8ae70e461c3ca1792410d662bdc2cb81410a0218044ce884f0f922bcc2948dd09ab7543c57b4d5999b20f7c5734cd987e233643988add07ee0ee466e8a81078636a26a8c36913f135261fb80e89a8301d40dd4d3f8b423f22695c5a51f91349e77e8ece99df115c5c44cd999ba3364398872d19de0f04693870f1a5621dc3d0885110962aa469f93c313c134fe1b2815b257e4b9c373936d030a34cca564d2b99ba1cc466c8cef1a4e2a1c38783c10e5a17147f98f7921862a949e189e10b3e42a42ee8aa90b423f24a31835f030a066c445817925ae0b24025803f0df2193c1224d2787821cb439885c507860d94443870f162a349c7f98d2b140e065c2d28fc91a67518c1af4d2b8e62221c58a8365038e056c0c4924d2a3a078458c879f0f46178c7c68807161a07b483e80d90802268c164852b058e1d1c7e04d278e620fdc402907d015a268a677c7311ff933a61f9819f22bd33762e990fe99b31c3c3988a430e5a174c1f8943506c24f0c4e58feb285228ba66bc3ef2bc932c6292916a90e30fa48fa43fb8e4e0f141fd900d2416202a40bcac50d6a2b3215cc57b0afa0ae41ae47cb8f96205c4384bbb88be2eea657c3c715f9150e0228542994f099c1368c53097e301a628d13d18a2)) (q (ReplayFast.packedGroup 6 0x47457a950102420364248814f00c63d948f38aeb0cf24092609c705038e1c7c339945f103a19e45628c13157d3da602590e69827146c6094f5b94ce3d6c58a4b05960a02945424f4f87823d3c0f04f5b9ed228748088f5b27c22cc40528a7c9ee70edc16b875d08253dae28095609ed32c54808925d143a2bec7adc821154a056c42987a327fd3d662c291889e9f07140fb4f37817a0772793c2cf017a318277ec36510ad3be616b94768e2b54f42ab45b7876e48a22dac0dd031217c42ce806709fe11248c087150b6d16ce2da85b29dcf16a40e08885007e4cca3e0c2a90f820a82765c39706a91f065c6944c891f0f5c1aa43438bca3e3c86f85a110ce0b9c1b9848f06863b2c77387c1035a4d1a773c3430dea11041204ecb891e0b9c1b9937727360d04a0843439f2e0d0a2d9c5b3238d123e43390df0bca3b2c7c785250b4214f42f993c7091e07ca765c5e50b42484c0d687c09d930f245ee448f9f2e4bbc2479377273618b436f84989d7f188ca3f87c09d731684a208b8d0f813ade3ce8a62837716a40c981ba9d43179c85147cd8f9a10c2701d37709723f026f9c13b007a04e2620c59920a930de00693029837310461b827718353106184830d18812dd65ba8ecb1c0e0c5c76b4c37986e37cc13c8e029d2f379418d8ce096eb2dd470883111df13a2e22f874e9caf359c1348d789bd702846f54ced81420992651cca315b5006e2f69488801b006c00680d499cb33b46724e558c4e1c449f34e4f801e00840c04dc382ce430c0f2cf7303c933c66788dc29c9b02f46104e2f82ce17847ba90c29bff3a2c6ff82771d8d38ae16795489beb00046d04a0382ce056c501419d81ee06726e1cdc31be937f60228047178137ee0cb835528de0d740a491f88957142421384aa8fa71f4c9ad4d09800235bc6848d829bd700f406a4d6f800235ba684c2691a8d328e53e8afd10be2be223dcca308f6351c13a8c2a994734dca4e8c1c904f328c41346298d6a18a262dc2791c99304672b8c5b04f23a12604cc0904d609cc6844c09981209b46084dd5a85a45a2652cdd5125a0882628cc51194937a631d903c989b09a413a8c5c986b37ec6fe4827904e30d413d8de8986b30d41388c4c99e34e0c6f5826d1c1933b6671826d19d9264e13b932b2862264a26dd58509b633c270dc27718de0c2463c4e0f8e4e07341e491272395382e13b8d2e9bdf02f46f74d059c16383c682830f1d15383e18a83091a05382e6fa932d19c9381600d800d019937ee72c826f18d137e6761827b18d137be93981e29a27002c6894de181423f52621cc431bfa09ac6f84ddb84f2383267bc31b1a0a09a467b4dd7aaaa346e68d8317063233c268dcd1b063638426eac61d0c3e448c13244bf8ca612fa6e9c65d2479373e74b8ee704ee382a6e3c2711a11370e9c08e4e99c733f467a827719c537061b38d1a818b0d9c0ad859f0189368e02d8f8484970dcc1254d9f85924c2c13b8275193d126626694db0931367600282cf1339363e6ef840d1b05361628e86108c4b06242cc86249ae305d40dc4d6d9b2e34f418a8cd29ad319e45b64d63876e32a26b0c08705ce55b412086530491356624891109a671774a2f94b32636071406c91429a331cc41d74827994637e472a826f18c91ece05f87b3104e465c9544cd98cf2145c36b4be38bba443c7a04b7586120c347174a1182fa2f8c1a343859f660e12473c08b2b9d220e44188e71d220c246fd48e7862e0c346f948839d4237d41888e8a86fb0df4af6487b8e0215ac8aa4835839a0f0c7f647cf833e0fbc8fa47c1a73640c4a5647a59ee64a523bbc40b1b111d3e01487ce8e9b00046158d6f04de351a3a2c659053612fa397c5dd2aea0772396c6f520811c1e9cd87a9086a14c2334c72d0e5e1ae4968465f8a265504a6f465188be2e22305c5a125ad13ee00491a889b738441858e06899b002c8c2448fa81251820f9c373247107ae35d924881e70dcc7a8407380e6336452783730e1e03cc3968731286904fe1b381610de23462079c07319b20f7c52740958d7607cc531407381e601cc0c985d3012a1d240fb4095812a197c039c095292203cc09f8cd900e602540f5848f0e621cb42e287450e92065c69984cc891f071c39687310b8a4a843a287490eb6065c1ba835928c634ac9618b6283d717145478aa902b31d6c99f413f99b204fc54783df00e604fc66c8a8f02b203ca0d6c6510c9e40f20acc5970e622a1c0e5872d0b8a1c3c0cb837506b2518c6958d62827f03cc03d8cd900e603cc39685c527162cc48928d2a81e704fc66e80f300e60d9c39885dd02b62084441885103123fcc8548a86827f337403980f302b61cc40d6813f16322aa40e5818906ce239c6128b630f3e1e847c68ff303da07840ee80d9123a02c40ac89bf19ce54545af41598b9e0b7c33493af027204cc5a58b5f09e2018c33c8158827f025409f41ad99ba01cc079815b012a336439687310b9e0ee45848b35151e072c0c4870f19a6518c0be8c2503ce1e7c3a48f8d015a26b41af8ce728162cba079ccd9141a01cc04a80f319ba2782079c731140e072c39685cf0b8a04fc51085dd01e6286438787f30b2e212c50e884f10a2214c7c68ff31046502c807941d029e284c7e486790aea1c7c277856f01b255ca09fc75b254103ce2ee8731140e) (q (ReplayFast.packedGroup 6 0x185e50e8a17215a05642f3861720b21834278851d168e26f40f4867911b91c561b38cd30816334230bc5790aee4fe22c5c15b0ee5159e2e785d124f905660ac8b14899f4fdc9e3423d817a30c20acc159099e285c2f3823d0b164cdc2d4933f137a49ec30684051efe42b4278851d0e2a282c1db807116ce159c5a388170b3619e4a5d8aa48acf1c1403885a915d623dc57a86792bca1ad42b38a7c8b17299c50e858b047a133c0ac8005076e2d9c38293ed154a08f4202819908160e04107458b942e08f42678159215a179c30786112556162c278851d137a28744f383b702fa4ad457e8aeb0c2e2bd24f3cabf158a2b3430bc67900ce4d8c2ab4159942e1d6c7ae85e702b20f84267823d0c1e1844955857709e214744de8617076e01cc91a4617957e29c44f38ac50cf2185a4e4c3b70ac701cca1e44cf942e179c26793370b5205644de860d215a13c428e8a5f1415133e50b84cf0ac629a48568a53143627222b1ca17047a133c1338381077a158c202840d14c9076e07881da94cb42b41b695e316ce28744a28b470e0a29944de80bd059e019c60e93ed17a22a9401e888494cb4164b039447154a0ba47074563a55626f416782db1b11133e50b875b04ce179c11e83810e1e0f6c1de836d099e183a11ec563142e179c11e93370b5205644de860d1efe42b4278851d14161c5452fc2cf017a16a4515d3330382053c03181dd143f434c090481786ea0f64af18ee68e2b16a405d8acd102e2b1433c87050bde112438a423d942e08f450f8db6847b158c50b8005215a08f44de9607154a0f241eb8da8847b0b3c6bc8a1d168e19e40338daf047a2f5250fc75b16cd286e1f0819f07b229a40fd87270e0a0364b038101137a18a452f4a17893615862b08b62941729a45298a5f0bde1c1433c8557089254ec9df45639df2158a4fad3c316c9158e2b1849b0ac2282c1b68073287a27d2505c56307b650924faca65143605f437d94cf15f2056c69149dd87ba10422b1d5c30ac527264e4941f145523765528b470c2e2d6a2ecc3d72be9158e2b182e506e650422b1c9bd0ac605f437d83732b41158e24d856115f22bf44fa941f14fa0f648568aeb0e0a206c1b094248ac30e2453344f9a712213ca9485630ac242c21fdc3d7265d0e2627c83890bb20fec2fd88dd11bf1c3c1f981930ece3f5c039837106b9237659885dd22ca2d9a435c19901ee07ea41ac5dd24e9205605e82cb10650fee5a984f9071217649e183fa86a3072c2ee83c310d60ff440a81e3022a04241a848158f563fcc7c68851102916e603994e487f717741fd88dd0a462a9c53882cd078a2b0c1fe89bd0b72202a291c3c3039617747fd886b29a62b321fdc1cb0bba23741fd89bd22ca2a9c1e1852287f7177446e83fb22ca0d9457e808725d50fee41a83fb154d23765458ffb166517661c4807b09f20e242ec873d83260dd438fc3d903f6578c08080712b7917665a98b67039617743938ffb0b2e1c144f5884b0782213c428885320263fcc4118f9d231646744de86b3153a2b0ca868a71152a19e438f85d914f916e681d8f7a871317ec2dc838901d20e2427c85b913ba0fc4410885b101a213c7c684ed03962d4c39e902d14fa237446f836927ea41f453889bd12b64bac03f80e78336039c03b473d95c62a2c05689bd19ce2cac24886bb2816256a1c4c9dd1042216c406884f202613e42dc8b5314161cf41f7819f142e0e245b34a1796661c9c8ce958716551cf65538a8b0e4e0f14602873f297a2a74359951f13790e2642790130e4e0f1439e87010711282e410884f1f1a3fec8168b3293bb16e427c81cb0bf63df40748a0b13ba0f0c94f8523137916e627c85dd16a6285c50e84ed1042213c4288f8d1fe63dcc2dc89bd1f122ac44de836d07be287cafa8ce722d22b147cfc0d92a29239e1b683df2bea00122dcc3df06da578c410884f10561fe47c681cb16a6581c16f93af00e22a945ad916901b2520c1aa82c7049a0ba417c86b30d720e3447385b927522d1a7b9c4f91eb728742768afa9563067c0794a178bba17ec50b882110a23fcc1eb8f9f137a3e245588f5b159a0db47b94ab18bba285c41088511fe63e7c4de8f89109e404c27683810bf61c9c7fd8fa505b62ac41b683d70bf63bf2558c3d71562462c8ce82d70d66495c57a4fa587ae328c1b68a1e9f3f208442790132c0e2d9c7cec7271ff6462c8ce86b32a3e2a7250fca7d2bea29c250bca1f0e4e3fec4ee83dd2c0e26f4561884b13ce213c16b9013231646743599257142d3e260e5945e9eff1c9c5b34f7d8bba282c8b28a1e9eb72bf42768a1e89f3299c27c8b1480f30d5497582f7010201e44314efd8eba105a40ec2d1270a49d227ccf5b09f2207482885dd15163df44de93e11dfa29f27bec8df11ba0f8c1bb93f705ba0d5404382ff259e5444a644261818e12540eb80e704c13dee2fe8603152a140482e8a9c9eeb0d94200481d89f24f8459885fb1fb22bec85f83c716cd13e67ad8b5309f24ecc55244f9a7c213e44de8375032e3dd41d980f310393dd627c89bd06ea0f3c0cb85fb01e61d7449d881c89f30dd41e785fb05be105c27c875c982713bc038481d838e177442588511fe62074a2f8acc903b212c42a886910b61e54429882310a23fcc427882b1f1a165c2ee8c131562146440e80bd059e) (ReplayFast.packedGroup 6 0x13a61f481011eb213a2384c7090d7103de0b7817301ed29c62e381c520351a2e10482be8a7f1a2c35444658b1e13cc23241198a7e0462534c6b52b5929961b88cd694bf0e441cb835894a705743d24a1f817e1e9250ec0c313691e963d281dc9437287c7c44815902a001250bd4f3296d282e28e914e94070b549af49f582024e9a2aec1670ab9279eb038aac929307148dc49478b524dfc0cb870f279e0fccaf2490f8b1e3f8a486d4971011242e352934892133bfc1fc8ee286fb05c41be48f9890e1322239c3f308e5195e32b847e91cf100487791148feb0c8c1af47578ece1d5a1a5c4b1097617520bdc20b001e0084103817b06951ae635d80710d711c061fa886a8ae7171c896456199ba3f5a275cb11161656b458644ad8fea2bfa1a2d33f0b8e4ed207dc345095a13ac39e90b9137a0b441f18fe127c222541bb870106aa0bfc07d856114fa0d947ba8803100a201c8098ff3104641c454a808d2242053c0c090c9009a4674a558a9c81f70f8c1bb835505fe578c44a87010b064f849e182d10b5215cc1b28afd11f20f1c3ea8af52bfa409c0a786b32992548407d953e8ae7071c1bb82d10ae620144038ff3104641c447383c71b31239e2d48b49011a4484954818116a60134293847c8ae73dd465783fe89d712b439e8345217226f416884eb0ae522067fb8d788cc7179c304860c8ae70ddc2b0879b1216243c66b8a848ac30ddc9e18aa7128e252466b44eba786071c4de82d109d62d4c2f180bf0a462c5c1e388328a47071c1e1883289d7071c16884eb162e0f1c3ea8b0f204e22049d644eb838e0b441e1879b275a0ff48848b5d01b220242758f6510d21acc66c8b48895b1cf41a285610a46198c4de80bf05a212b4425857310b603644068f7511ce411c9f08a7c91cf178c05f884b10a23fcc93682d10a22216c3ca931900c620347ba8197150a2b6c69992eb157112b616885e31546239c5899331208e2d6406c84891e8e12b43c98ac910121fd47ba8af891cf0b443cd89f48cc7178c331960715464f0c5429165154d148e1a285610a4626f405f873d05a202dc24d93c30eca362461880d3052636da291c0b7068a1cf42b085230cc70f8c04382dd27c222541bb857706aa09047b494c88a474f0c47381c7109621447f990210b2e07a42f180870a4624244868b171572198c4f345239096216c40681e90a4653644f3d2eb1945239e5898b65160e1e6c16480871fd243941668af927ae2b2246ec10125a63d8a44fc79f0f42404c7f990c923391e761b7825c88d73d142bc9058868b02dc1a285fb0ece2cc450e879d16ce569c23588dd16291e7650e80b7212a2c54a3e80e915490d1605b834516622874ad38b1520162372390c7cd1e490f2e28b8557103e1dca1a2c3450e7a1c845b380b7212a1d9c46e8a1d0b3e26f416880eb03122d1c44590ad15f61fd41e544738fea11ca390c73d068a2d9c80883e7143a2a942cf818927c22bec0ad888b2a3a0b343cf80051f1a096c39091688e7b02dc5984345962a02dc1a28b310396178c39e89bd017e078c7f988051b36287239ec0b71662581c50e947d15490d165a9873d16262c5c44f89bd0f3a18240cf870f016e0d144ad8b0f02fa0ee456d85051406347a44fd6070f3b02dc582473d96a602dc5988a1d16ce2d8ca3e870f154a067c30496070e7a256c50e80b702fa0ee47e28afa8ee7167c03391568e7b26f4282834516b518261f9819f0e1e17dc29390ff2c1207ec2e685d309ca3f5c30485888b6f15ac8de4497881a319205bc0b714cd0d5e1ba83fa82b31a8400240b7892e05643ae80b70ee60d5a0acc357016e0f3c1ba815916a6105c20a83b305be41e44de4497a78602da1abc3570e7a02da1abcb15154a125c1ab89e702b22d4c38a89bc892f2c545528357016e42e47fd8b6286af0d5c05b4089811251a21abc07b16cd02de5338357202202da1e5c9bd16a602fc5054357943a0d5c1e589bd02b22d4c05f80b70b6e0f445528b47141606241d9825b242a0eb49de8b5a86af0d5c1e589bd016e2d9c382881b06ce4f8457d435786ae02da1e5c5b702b202dc1e582df0f3a2d6c29280f51be604e444f80d5092e16142c193f8913f0b7c1e8921a8f3b2d4c27b8b470a5a3e1c2e285c724fa1ab405d86a11b990d5e1ab85b6879716dc1e5875b016e05645a982df16ce1e745ad852522d6018c55287050cf2497488e836715f51e76552859d03121e721e5c0b707a20b7c1e541a5aaca0694838479d8e0a227a38ad389158115962448564816f28742db88e707b217041f0815916a62c545b3879d137a02fc50580b702fa2bec0ad87152569282e35680d3297200123cec7431f0e2d6c3ce8b4691cf239c50e49e7838e072c54248e791ce2c54a0f8aa491cf16dc0ac8b5316ce1d6c473836d13ce26f405f8a0b1ac64bca505c159076e4be24f3cb6707b60b7c3ad88e706da105a2dbca6713ce40442db49e7943a16dc5b18aa524ba551457d441387ba104a473c073227d16de58a8b630b6e3d6c53345b794ce28745b188e702b22d4c41088511fe623dc2db425da9060d54975825d05ee01da2dbc36d000a1d742db48e782b22d4c41088511fe6239c47bc1cb2041185e1ee929882b3185c0ac88dda0222a9230bca1702b2185c3b9c5a926660dd41e781c1007e49740c082ff06a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x278454095a727c22a1a113d6070166089c1b4849512da4f848478a06844f03b407d80b3044e1ce43d495a712260eac4d14227a7c203b407d831f133a23f41d589f883f302cc39c83f707de17049e440b3816607e411393c30e39089e0fc83f70fda089c9e18aac844f43ec23941f98e0202cc2c481f9253e25b4b0289a283f31c042c4831f0f7a07e44f08a81150e0da4113818512b507e63f687bd0e0216243a183f501e2076c0fc81fb277607142e981850b0e14b43ac86b30b1e05741b4822709d5163e50c8a13142a17b433c858e8fdb1ef4059831f133a56bc4c647bd8166279c4e0470187ee15bc05680b30e0215bc38e831f2176267238ed29f13811c062b781c70b121784380831f27c227e2380c15d206a16440ae90d88adf0c7c80893e11501087610e949488e71ef43af85c7267d02ce05285890ade4f0c23980b311c60eac4f040b385a202cc1fa93b50ba6554c1fb89471fee0dc41dc8d78816702cc380836911cd1c06387819f07ea0c7c8cd89f88167281c48980b28daf1fd4917447385a211cc18f8a810dae42ec4f046d788e6238c059447385a2447c18f83f708e623f405989f88adf15bc556831f160625744ac8a648c67433c38e456f8b12255c51283ab85a202ce1b4815d0bc2164486284010ade061c0c58805100e42bc7f98f790f4643c437681dd0a9606a422f80b2863f03b418f888701f50c7e07680fb0c660c7c1d590b913190eae18386fb0de20d9418383f71fc20ee41bb8ee0863f03b407d8365232615bc37881670bc20c7c7ff89e0863f0fdc18380ed0df603ec378816702fa34c43af8d2307720d942c885e1063e0ba40e983aa8ae715cc99f463386ca03b407d907d233e430a2c4c0ed01f515b635a86d710ca20ac809887c89cb1c1424486b509ee227c973856d20e6471c830882c89ab13f4224917124ce13521afc2eb170d075e2d085e5090a033c266863281db16841af93c703ce0fdc3af835f0bca065c9f89119179a075c07688a715f6065c380435f83ce3e3c27885a10bca0fdc3af835f0a4a3e1c82c80ad09ca2a6c4f08a9915420fc416e83690b4217946c687ed105e1acca7d84f289cb1c3c2d085e50a7a17cc0cf84e50b110d7e0f383f701da075c3af85a10bca25b44d183691fd60d7c4c6477788121dda445c279186510be31e842e856f0adc8a3428985123782436c3ef25750cb6196942a8a9717842a5463f805e2c6a019c63f0065219e05b8a4a82e716940b940038092000a3efc49b2bf10c162cd917e8047008c18246718bd2577a03fc3f100fd163e2c788b8898f126c26346638a2e22d22b5c3752b7915a632e961289bf1954b0f4471879215a21f3d3df0a61075e0eb819703ce3e3c2d0853d07ee1d7c26f94cd21aa19c423893c483af404407683f703ae0da41f38523815a27821f3c0a512c1075e80881e71f1e0fdc0eb90df10ce1494056875f299a1acc54d8a990fda2a820ebd01101da079c1fb898d12da1d7c1f381d708ab4f844ce41d78b3e06240ad888b184a0b24166879f000a3e3412d8dd481db079c1fb875f27860fdc0f3875f0b4203b40eb8369092a281c0e582d108aa28542f180bf0a4656bc4f044559e92198c50c886d13c1075e1fb81e70ebe15ac0eb80ed0bca16841688ac5161a424457c84548ad7075c2f285a1158a28520ebc0ed07ee079c3af85a1215a15ac3318f8f09e2075ca3e8941161515ae7c784f11282284a076d3e101d9075e7c784f112822a62076c3f703ce1d7c2f285f30a7a03b456494cd0d7612542f284551f1e13c42d081d70b3e06241688ac511162bca22ac5e50b422b1454d41d7943228543ef89e081db17942d087b711960fdc0f3875f020a42b47a4901103ae1c3c1f3819b01da484426684fb05d6040c22a8f851f021214600929702162ad20ebc2c907ee079c3af85a11e92404485684950bca1edc4658f8f09e2100440188071f1a20ac41187a307ce066c07686e7029e075c8ad92bf0ad628648d689e0961f0fdc8f84b07987a4f92582cfdd068215523d4cdb9144912561b28d50833717942d085f30a7a4b6430585350f5207540cd81c283af557c38e859b142503b62f285f326ee52b407684392422510c0eb849520d91b162f2860b03aa066c36240ed8bca1684a568d3f04fe1c2c37080ec95fb065c7a149418bca16844a04afb934626344ce83c306ca5364a5f8afb1eda201c37385e30ade208c9cd89b720e210cc4d84afba9b252fc40286e71fe64fbca564af98bca16841afc19f06bd2bd68388a1295d744c469a47ed89ee17942d087ed23ed2b6e193832929592b3637a87a89593074ca4c43ab8e620fac68c8fd1075505de0bb827e8d8b17942d0853d0be61ea496c86c4954b2a947cd435f87e21c3c1af895b25b21b847e38fc8958b02fc28885e320fa20144058ff30f6646d40ee47b98f7220b4a8b44e587e6067c7c3960909ca07ea435c19707de21aa560cc1925512afe24292ef054913ce24484f283eb064c0fa8d4088470b4485544218842108c6094669896e3c6230cc6690c312ae615a8eba954f215c1b0922e954b3f7c97782408d8b14d41f181c38d8a1cd40e1863695470c346ba4a9d9b921f346a64a959eee470a4dec9bd08860e22279c4f322e105ce0b9827e951757ec0c4934116050bf617e8a858d72532a53ec51720d5) (ReplayFast.packedGroup 6 0x56c0c6940d1eea061c0c58c4103ba07243758029000a09d418e820505e61fbc4728774831b212c4288ff30bba419c018415181320fdc3b3818d1b6e0c1c01883691b4e0cc419a8333064635346f28ce11b2a192436d815d02a21bcc43782ee831b06340f7803101320fdc3b3884b10a23fcc42790131fa60f8c84a82d51516506c54083650d66056cad541ef813200c41fb80e9031a07bc3b3949e83df00c408c90111606569c56e418d806202641fb8767031a425458c947d01d22aa20c6c171060e02640188b692b4e12b458c417181320fdc3b38171212a3f4a0b8c099006205c4ad38b6882e302640188b1916d2402c8088aa8825b067c1f9870f0dad046642588511fe61774018836924de42fc0ad81851e9d00c608c80a5006102061928354806300c409685dd010205c48b28a8682e302045564031a7c200c20b6c26100e901de35991d8806304b44258853103e21447f9884f1f1a17742cb807707a60fd40b88ffb06a20f0c9369039200e54d49b48031029e06340c782c92786024c4828903133e1dbc3b6912102da1e343c18af10ce6038c5ca8b6c82e30fd41e98171025a212c427807711ea23cc9e18adf078e4f8ca9781c71096213c7c681ef031e06344288ff30bba49340f1881d0062024caf843f587a605c4096884b109e404c040807714ea4ec49e18a8287a704b485f83c1109621447bc90c302e201dc07d819706ee0d54303814928dd0d962dc8aac82e301dc0b88377112a04b403b912523f10b2e97084da82e30204540809907ee3f641b2807701320fdc3b0894282db021ca63412d814a02640408aa882334f0c03b408180ee02040b6812d02e241442ee91652c0e226c08c412da0a21ce40964171a0a217748b281711096216c40690510f2a17748b2819307de0ddc1aa835d041e15dc0a48f4d22420364080885706ca2b5c56c85152bfe0fe4815417182320f4c1fa88e882db020403b80992c0e10fc0b693e10232228c16589108233064c1f7919b0aee0df41b895e3023205c2165c2cb0f3510fe1f78193013205b41b881192bc6466c1e9857711d60df40b8c17108a90f4e1f783712bc6503c054947900f105b60b6836501322bfa0b6c0992126414458c411982da0bdc1e9408180ee020421f93c3023211cc0c983ef2c0e0dc4af188ad08dd11ce828812c8233212c42d8795101a21447f985dd032634cc165945f2966140c28a8401038a0f041b081fd01b2040408c85ab168910fe03b93c3087d11be0b8919b06aa15dc17b837d08ab5484431417182e221aa21fc09916d105360e98870810301dc21f809907ee237c1f780810326466c388814d0c4223c4a0780a90cfd05361f783712bc601e4002408181320fdc3b0808107de0ee41bb8ee312120d9475882d5156d02069e1960713824f0c9f093a713ea01c41f7884b10a23de41bb95e30102053c07b87eb0712430c581408187de0ddcaf188950aee27d403881d3032605340df80810f9d10fe03b93c300ee414404c8ad112a6255421f807986e20fbc0c98078887f0264580836507ee1d841dc952a87eb212c42d880d10a23fcc0c985191a65046605e811903b90e2e133826904d634f491f8c2285b302f450e425d81a617a468741d186460f4a096c09907ee431a076c5171b1901de1fb80770a4603b203bc0ed00ee03c409682dd23720fbca418991058d04b681180ed825a0744076884b10b6203412e94d3078e0e2c4b0425d825a03b404c85dd22ca0fdc39c876503a201dc4e794d513c904b612e82d91096216c406812d059a534c7ba838b12c225bc4b283c3250a259a1c5c84b10a23fcc2ee945f038e2782096c25d00ee04b216cc25d013202944ef425d84ba1774425885110b63fcc40682d927ea534c1b083c1033e07dc0e2945f1ea225ba16cc25d0bba01dc4f68aa712c5097604c83f701d2288a076c1d1013201dc4f4896b13be02f416581c7078e20cca5985af01d9074603b81d10bba212c8b288511fe640444f289671292517a0e8c09900ee27a44b582cb087d01de1c5825d0bba459403b82d9253e07444e942d981320fdc12e838b0bba459439c876508aa01dc1c581d187c60fd203bc38b0e0a09742ee91650e7211bc0cf91b907de408c16c80f10ba207440e7868b116e01dca4182c725d6395412f89ef0d7a0d94822906f13f911c635a8f6a88df0e2c12e85dd22ca026439c83f70eca404422ac96705a2537212ec09908aa097494f89de84bb115404c88bd11760e2c8118a0521ca424c4fb836107de03c412e445581320e2c39c83f70eca25ac168879b140a1154a6a89de88ab02641c5896b05a210fe3cd901114090fd604c83f70e721d846df83c713c10eae237867e871702944f0809907ee03a4512431f8bc2178c5a9422789fa07e633c856c81db515c40140b3a2de04bc0dd40a9811a4baa04cc1f907ee02b405981f9078e071c38285ef0b1214e42f080a9114a22a407689a30e4e11c489a879b10b21e5c7f987fb031a063c04c903924da0e2c0b2826b087d03b618f845501530b4411380b303f20f1c0e385890bc220540548739063e03b41fb879b140e2b74a0782d525d611dc04691591b7a35f2113c0b303f20f1c0e385890bc2205416883e3078e1ce41fb82d50ebe3ad20fcc227217207e4059898d0ade423c54341f983f2089e059831f044e)) (q (ReplayFast.packedGroup 6 0x2dc0b386fb05e650e454d80c30d4234b461b8c9c844f0cd42d48267266e42b47a48227215a02dc2f0816707f250e454c870506390fe62d48f4900e2205a19ac5e503ce099c5758343066a034c35683f90a47263454d84078d42066e05e82cf03350fe6133819327664fc41de8eab1cda101c00c42279b3a2bbc1138af6866b16a47a490ad1f1e13c419a8a9906462a821b5c36b016e05f437d83f913f2145613386ad02ce49dc69684eb8d4228521fcc9f9016e1bec0be826702ce49dc6988d23077a103468582cf12da41642bc905f13c10dae1a1836b059e25b21b5c34306d6099c356896901a627841338aeb07f239b463183d9033e0ab40fd44e58612317a270cc23081a11ea1fcd01107790dae1a1896d017a099c57585a1068617944f090ad1e92183c1fc92112886484c7e686bd06d610346118bb5090a0a02263c6a11651125e24b8006895b072c04c4497a91e099c01483bf27b61bec6da44519c3a32241378e6e8047001c011845116d1123e1bf8d608917021c9d2445186ca1144512447384ce041405e92f888a32c0c22886fb016e071c0b386f108e6370c4e0933716ad11ce1338105017a337c6178e05260511461a189c11f1e13c413383a716c214745ab86ad0d42131a1d3c1c701ba04743c78791242e3fcc2d6945e83af10343588c1c8047008c0148b371556288c032d3b32b65008e0eb8065144a008c5564335979a205a0ebc065155a4ecc512419b892e321a032c029141e00a419a8a90800f00140038065033611442398aff03ae507c56e41d783460ecc1d381d702fa334a0ebc3b303ad0e9e1d9814f02ba02dc2f294ad07a2096c1d386e11a7d001e032819b08a211cc16b815b03120d9c3828c25000e1e7c3d083c11f1a404c7f9916921920364880873a88ef3f948b441d78b4217940d181d688e711cc58141d785ae0f3c0eb447380ca066c2288b6908e643dc05b4473868616842f289c108ee0d9c239927b2a9111de4e0836708e60b5c6bc4473838e167c062810902223d5a228c06503360d9422881ce800f06240e38879000e16bc881445180522b9c22890f701f511460ad81890346071c014892512420d9ca0f870525ce427c58487a10dce3fcc36281e10437178c594419b800a086c0cd806508a228841ba8b6908df2c641e4878905d2123a234c3d705dd114610d819b08a20ecc1ba840e88a3066c510421b8336073a0e4c53d160d066e032846908de07244fc8469000a066c10d80b70df605f40b392772186348c41b83b3202645ec503421b868625b20ebc25b074e0c0496c832d25be0a8a0cdc1c7258602dc2d087050336281c9c491cf0f5628649548f491429066e0e392c3016e168408283b3079e066c50a802b017e286428882d70ace075c7b1852108a25634641419b879e0ecc2f285a10f6e232c0cd90ad2432284a0ebc5a10bca075c3e085a10bca4bbc7cb945d04364e6ca6d940488df01942348a25039300140e4820488d311a40148ae688d300a40e3875f25860f4e0f38b308727079c07d435987260e641ac420f834611a20c6c36706e63b8a04cc4f70ac901960c683d3041e019453f837315660264207c75d2451026655983b301310fd60cc80308643103c6db4065831a0f4c1078aa900ca581c4df406582b61d74002894b129e2da42cf83670e0a0fd440d8321123a2d5405f851103ba1ebc3d888230f464a04412923b035219d433b86eb00ca0b841b9848b0d963a8a190cb4b07ea02dc1b3859f000a056c24d855508661b9c91d887710fe3fcc3f887a703ba0c840d484cb02220b841b98e9888d302dc0be846782ba349222ac15d143d10fe2908451142e563464b420f841e2a04107815b155a0d9c38283f5016e3d7c21f90ad277a2a6c2728aa0887f0d0c4c6881b15310fe62f2860b07ba06621fac70510010f4e0c68029166a00a4a4780fb27b6057449888411ef21dfc43b91a115cd0d960148b3886a34b0c05b41f98cf2166c28b87050c52155c22481f9103e042c23343358052249c494846886471c1435a8323089216ca191c7050bde19e42ab844924010c7633c87fe831b063400242f39fc2008a107c3dd03df06648088030831b06340f781cf041e2aa2177c5a5032e34ac820870b0dc20d62107c3dd2b622882018c3dd006107be0c68aa9031a073c9d98a20839f00a459a418d831a073c1eb809903de2782102c3d703df0dd46fd41cf839e00a454741cf8052067c1f7892512422ce45738a0d19ae1c141b085c110d6464c9f88b30831b063480889e103930dd4abf418d80522a3c0148fe11419062e1ee92a702024b8a0b8c6bd09c20afa0a8c5a5272255ba011c375032e0f6440b8bcd0045026680e83d9039e00c61b9820e805302940b8809900620fdc014815106d23f641dd948682e3026401883f7005205441b487611b4e36dc19a833307760c8c1988de519c20e046ca8d4d13f61f9c3e1959082331c441ae402982a200c41b481711096216c4068119031a062c0b881190052063604c8d48823305c40188369031a046480c81c927962a0a0e4c171031a0464014c03109da00a208cc84b10b62034018836902324fd40a88031155e569c55b418d82e2212c42d880d02a200c41b48381202200a40c5d3f514dd061e1df8f8a805300c40b8884b10b6203442887f11fe617740a8836924de) (ReplayFast.packedGroup 6 0x3ac52b416182c24afa319d2eb0775120e3828a4f000e4f8436b4435888e120a0e1c029147e236446a83690b3e17cc2008633100e1b9c37887a30a6a299c69f853d25b24e6c0a781c3086a06a40338a56877f0efc9f083ba8dcb0da40148a6d145e06248e946d7951e4fb458441bb8b5206ec19991e08ceb14344d34297897a0a5a230c4610ce91b16825855a885f00bc21746b1862a3b6a353c243048219aca4646979cce33e42a38e708ceb3c245f9845f1e01148e59d85228cd3311c6428bb91776320232bce6b04de3862324c01324c515ce7098e6504de31fa081c1030ae62faa305c60b17a918ee662826d197118b62198f2a8c53011c70281790dc9183e050828524b115ce2b98ea68c17308c0838cac8c0f099c06645ab97aa308c0898dac85570abc1558f610b5511863038f0308c22fc2303c45b08ba2fd22dcc5b91e2117065f08bf704e22f9a2c4c5891e1515d62ba8e448b7338641388e6a8b6732d41388cb88b571a5c3aa458f9c2a09c473345899cd209c470b45759bce09c47194573821a32ea0d6c5e90359043e28d867e820715cc5f9810f178501865058575262d017e081806100be040a2c3c1171b5915ce08b810b198115be325803b00aa1174a83934a81c7014c08680e28adb099c49f456b8cd62ffa14bc131052e034a2b3c6a72bc2195a108cfbd04210d8e2c983628acb064c2b94523967a2d042848b4e8a2b0f241e38b0889c3001416cc6a114b905660ac8b54810b021416c449793b245ec4ff447384ce1ab427589e1140e0f24647446f961a2854a0f8a9a87cf02f406189b6814f099c06986ad0a45006605386950032062c1f343a7874e4e6a233c96d13c2281c16783c92c150fe69bb83a7896e3e3a1b5c61f0c5a1aa2042c3b10109029e0538264843700a410d42f3815a2a3a16ccce519c609a46e342618002336a00dc72700362234764420f9c0a1e2a0dec5a9032606f20e7c0011b6106366bc8c2304ea34f2011cc751c1209bc72f4007831a073c0118261030e083c00382d906862bfa16cc1a304ce0bcc4cd80bd191a034c1b582d91fb90dae4cd81a315da019c5fd803d22fa0332179c2671f822bac710836b099a4654646827b04de0bcc78c8e7327361a3c7e6436b84ce2bac7108fc126ee0bcc6468e0301a50bce05e80c304f619a44cc41cf831a09840c38023034600a457281e702fa119c571418d839e008c0c382610319073e01181a3030e09840ad8d25039e079c0be4261800e008c0c3875d03461d7c130834305e509863af81a304c20bce0be9161016d098613381a30ebe0984266919515d616842f282671a7a308c13d89c71b621a3c5c686a884c3099c57585a10bca17cca568fc928861b7c3708fcd1a1e2f14755422782022b820c3c023000e089c0c38267077e02dc0ae81a302fa33820c3c023000e089c0c38aff04ce0efc37d840d016e05742f08593034605f41de8ccd19be0b3c3fe90112872071c0c481e10f561ebc7c687a322d206ac06c8063027604cc29586b125da336a113c227030e079c57f4227800e061c57f8267077e10341de85f30bca16841a18aeb1f1e0dac12e86b1073e34220c3c22706e6001c13383bd044e008c0d1826105e602dc0be818702b6068c0be8dc0830f0f3c206901102b6334455481c70982438c18687ab199e3e340c342f380460d9c0038023044e0984aa48267077a404455480c5018609d413c8b551a760bcc6d0426184c202dc0d1817d0df604fa130c36704c10dae29e826717b211ec1ce8357971a14fa18ec27918410b66266919484c3099c1de85e50b4249ec575853d0be6099caa48d3b04d209dc13a8d651b4230841cf839d1f721ab2113cfbf000d061ea51916880fb09d46ed404d84ce0ef2011c22715fe0b640c3831d06ae001c13383bd030e0b6481183cf044e001c18e83751552071c0268023278e2aec2d28f69288d01361ea80b71b862d52011c023044e061c16c831d04c21d7405b81670bc21bec26e83751bae2dd417f818100fa01345a5870529861df43ff4261879e0dd4af181971a9e09847a942f38e8a03bc9fb827e83371a840cd42d9830e089c003826705e6034c16c89bf08e6308c20283bd0816103476596108337066c64f42f3844e26fc18e8187044e008c0038267017a2bfc1d38aa9038e4b0c05b837508de16942f4836b0eba36dc1798d4d1b4e0e6c1848d94874f25344a8856a86a31ab41a8436b8b4a44c431d8bc6863b089c51042f39722343c6184187844e001c1338186844f008c0038497044e0c7417943518d42327a18ec5a904ce0c741b58351074e137435692ed15e62bbc0618c0b0a12489c57b8525192a47ec79143a784ce034c97686ad074e066c23943a784ce034c37d89990ffa030c64e435184ce0d0c0f38aeb01a61ab41a8899c86d70c742d485e7215a3d2430684f115de0c8c57b431d863a221c05b431d863a099c1a181e715d6034c3568351136e030c3508c87187e0ef4205840d18f2209c184839718dd0d4605e84e0863b16a42f3860d09e23d248569337063a0cd64dd832313610c762d485e70c1a13c405e82cf14550bce4fc82f3063a02dc0be86fb0a290c7617982670686034c0f386ad09d6066c4b642f3838e0d442d083430bce18347a484f112da0e9c50c422786d6089c1798a80844f089c19a82670d5a))) (q (q (ReplayFast.packedGroup 6 0x4bc09d8a3506ce1db44e2413b834604ec9448018834704bc0d1413b8ebe04be07281ef00321014206875b068602dc1ab89cb0da60ec41db813b09c21ab4a1b8693027a14b409796070a291b4e1b085858df610d228aca2f09c21ab45218fc328da29b2214c0fb27b613020d1c633077103960d180e503de0064065842920224f8405686d288fb1a4c615442981ca07bc1dd84290771087619e94f8834707bcb0380e503de006406583610eda02b44ea40e583de581c072417b8c4618d437b817a81cb03942fd875b000e0edc1d881ef081a101400c85fb000e04ec356800503462d5c3509271286d068e00286ad03460d8423786a10daa50da09dc361043903960f7875b081a101400c8361027614543a18343016e17842fd800707620394239ca15140e28942568a1881cb145447d877d1182039209dc5fb0eb6001c1db801906c207bc202840d076208741a180b70e02000c2d3852d027a04ec8b6804908fa161492f40038d5a278450a8005140e2894509867901861a8421383c908e6142478e8f2100063c7a10ed41320b107be10e81ef01961c6c51a80190ebe0d9c9e189c48e3708740f78019019617ec0c38ae706ce4f0c50646d386ce29da1abc3610ed908760f793e10c6507be2028357043a07ba28ac5a923c10b8e0d38bd0843b0d5c206840500320b8c28a88a71156087228ac3b7000a0d841678bd1034e1b5466642e386ae06ec3ad8a25076e0ec41ab81bb081a1014002896d140e1c9c17186ad09d6420a171d0ad142607e41718a1886af1d6c00c85fb0a2a0d5c0038a3f06ce272a1abc35715b610149e080188a2b0d5c2d081c086af02dc3ad801906c217ec1ab86fb000e1b4a1abc3b7076202dc3ad840d080a1e0c0028335041f083c5368a2f283e290a107c15d041e26344d1941f1381083e16780bd199a083c60e433588ce2892159c3351381092e39381f8839314ac4d6409981322ce2076c53d06ad026628a8a8e8033032c04c8a4f0132006406585fb030e0ee407681c90496179429e85f321be2b24179424b81f6404412541c9877217ec0c3911f05e503b600c80990bf6061c1dc80cb039226b4808824b151e03ec2d085e5038e0acc594802b25522cbc3d793bd01da2c8a159cf8f09e23d2438d8b2f0f7620bca10951683930ddc00c80990bf6061c03980cb0eda28344d685f317a61d6403385a10bca2c8c85681c905662ca23acd3db295d1c6e2f2882301da2c8c2aa871b0eb11db62d491fe813300642fd840b0eb6001c04c8343016e1bec369c783086b05f41faca3f027e272a04cc0190eb6102c20285fb000e29b42fd800712fe02641d9876c813317ec003878301320fd4517409981320ecc4e5897f2a921b4c5e940999b320f2452140198196006404c8a4e849728343bf8a8e81330dbc12580190132032c17983a7a0222c2204cc24b0702006404c424b8032032c2f9824b0b4217941d3875f135a2c2439883b51a1e393455e43f9a5522ca21d3c24b0bca151400c80cb1ae2072c1c089ad077628341338bd300ce2c8c10b90ad277a34ec5948b2f17122b02125c24b01f50b8e28e81012775092e00c80cb0ebe1c04506815d0efe33445478327236d02661dd82e327a900661d8840d08161d6c00c8343016e14e42c88099148629b438089cb0496581c517424b8e0a17bc0c4910722f619cc33c888f14ae10d43bc4099868602dc04c824b144a1dfc4f3424ba66e13740dc8b57074e2d3204cc343016e17841d8824b03461dfcb038a870e4e072c3828cb11542467404c888f08de208c85690711531092e2f083b10496281c99b84dd03722c3458583a7829e1fda125c70503961c9c3808cb11432467404c888f142a208c8568af480331d6c20583b7000a006471589c080330edc202840d0816001400c8e2b12fd00661db80050762092c1fc85a10bca3e3c1d387891156229c4d1941f131a06740bb8485003231421fcc1a30e0a0edc05b85e102ba1dfc85786e702f60fe4455898d043b08740ce43f9834602f4610820f19a1092e1db8005049635c4715896c84970ec405b859107f2268c4b681bb0372263419e91070ce6092a1fcc3b70ed90e9e35683f906820e9a0cec19903391e26aa48bd30222042c6108ad319551e0e2d481c08eff06240e390368efb14acab5476d9c560012369c2cf0da51d6629391508e8b04b43af471da0220ee2380c5a9243d1bce19993668dd70ccc36ac32706a91b4e03380ba8bb703641f6446b8052108c4bf40cb961e032a1f5c3eb1a310fb6282957c8197032c80883f70ebe56bc1dc40eb8052272a065c0cb00520fdc4e5875f14ba28bc1b48feb14860fb400283b5147e43d453385e5299a1acc056897f05a203ac2008a5710064ef4ae68a6287db00a41b48feb14860b34200880910d2508435082cd00521b54369948109ee19cc52b93eb14c5070e28886a10bb505861f7919a826b00a44c0909312e9032e01483f713961d7c0b081c30a560fb4517846b0776032c078813487db00a41b48feb2409070e0b083f70ebe56bc36b41618052272c1b483f70ebe179c03983b9147e1bac23581d312fe0b44200880710461e8c0b08a670a7a3a8453185050b4200a44e583690802200c41581d307da01cc0cf90470386036443d41618de20582375c3f7005228bc05686d7805228bc4e5897f215a) (ReplayFast.packedGroup 6 0x6cc27f80670892000c2fd81a90f5e20bc87685bb0396135c06c861703b216d41e58a88837b068c0018f5d0bf602dc0de81d98762061a0dec1bd21da072c58541bd8f56404c5a688b3161506a60ae859f103e1e8c41d90eb03521c5c4984199939601840de819912fe298c1f085b5145d06660018f5d033106f60018f5d14ad06ce0f380b683431f84abe40618006068403081bd00063d740d981e70e7a28340ec89ad02ba2cbc5918615151d076652289c512ee29242da8a28836706cc1dc812d0341018635d8060837b06cc1dc81bd0341075e28b907d103619e42db8806837b04b436b41b38342000c84a41a18bce000c6c281a1167206840018f5d141a26b459783cb164506862f380031b0a06820d1c00303cd06860018f5d005206665368a57139625fc1e58a6282ef46cc8c1413f8052290c53695a71395017602e8ef2802f0b4448683fc800705dc0148017000604fc1dc9011145d04fe0bb813f0052005c0968a2e82ef005c00181770e3a2a3a0bbc17700061d120bbc01700062a3a02dd1450425005e052801680331f5453140178006293c00c800302ee071c00b8a0d0b3e10a40c480ad00c63e3c02d821b06be401423a94a880b742b41758198802f4f8400b80030159005e09f81c7000607a40bb801900c628340c4819d01f616842f28adb1fbe3e3c00b89ad165200ac59785210342023a00bc5e50b423f7c29e90ad159a1924047801500b601740ec8f671f0a124c00b419d8b2643b40ae82f082ef4f0c09fc0030ebd04ee05e8a1a814f26840148974810b261c014897080372694014897880071d6c20580190bf6006c1a180b70006061c37d8085010e29044e6817d027d02163828085147e297494594ff19aa272a042c6fb266e10d2001c75b000629b400183b70762006c1a180b70eb6101400c80850d5a00145ab80c30d42021c512815d08fa336a042c59100c64cdc0ed8b1d144a2ab40e5815d03120bc48764003876e006c1a184050032000c04286ad09c2022c8b78fc31b89000e1db83b100360d0c05b875b080a00640318085010e581c045846f0006057441c808d9532507c5854085a0b215dca96401b8eb617ec042818714da1d6c2fd8085030e006c2068019147e25fc46c8367139602340bb881714ae2974517859b0cf253fca5d80b71486179475c83b301a61384a2c8004810b1d6c0428a6d010a0edc3ad80051382029c35680d3080e2d5a053c3b7000a1d6c04289c1017a0b3c2068019215a029c32481b3183902161db840d010a00144bf813b0d5a034c270945914b904ee0428405081a102c3ad83b70762290c002897f059e06744e5872711b2235400c85e7215a192409d8a57036602dc0fc820f14c6221428e8491225d067646c88d52bca28bc1e481770d5a138475941778b52179c8568f490c1a054627881a2810b0edc20680850d5a034c00283e725ba26dca588c2a810b0edc1d8875b081610342028019215a029c324813b28e606cc05b800502a205dc455896d02ba0674375819f02320104042948b03e505de16780bd1839054605b820f08cd029e85685e7076e1d6c20680190b523d2430684f1000a0acc16780bd183a075c299889680371d6c20580190bf6006c053818702a20ecc0bb81bd03df161405b41bd8be614f41af85a10bca3e3c7ef93bd08ea4e6c9bb9443287e12620bbd0ad05d605dc0ccd0ad0bce168413f94ad26ee34fc7a4808f242211b436e8da282a31d6c2fd80a7030e006c205840d00320d5c85682eb02a205de05b86fb07e9054657594ad2426090a053c3b7014e1ab420581ef076e029c06986ad0816103400283e71e4e31e4a5889b6814f0edc1d8801b0eb6102c2068405003242b4324813b016e029c0d9824b215a51cc2f3800502a2272c4bf8a57059e145c1e58e9b0a3a298a0a8c5ef0c9206cc29c80630bc23c9c38289a3136222ac4b681cb0e4e19e4838815d10ea1dec0ce85bf09e2010c47c40a780321034205801b215a04ec05b83b707621d6c0538a25041e001209dc5f30a7a16845668177011e016c3368243067e0cf4a5640a7876e0ec400d875b0816101400283352a920b3c4d1941f1319006e3ad840b080a00642fd813b014e061c1ab83b30036093c9da81bd0326554c0cc85c7007e06049de8ebf02a1093e5368a2f14ba25fc521917b0a221c141e4888f1dca208c290907114ad006e038824f003606f472795e48037006c536424f849e3e3a00dc0b714c628bc52e8a43039a006a1abc6ad03df13846d040a782761d6c205840d080a00641d883b70d5a034c0f7835709ce029c080955289cf034c125435788ae4ef429080bb0b86314427382bb1ec5029e06986ad2bde45bc00280a71f86138477441ef8eb6102c206840500e20d5c0f78eed2bc90d5e09d83b701a61d6c205840d0497092c002424f811a14c2125ca6d1e4e27020f7c13b076e034c35683b108161034202801903de3a7411b8005014e373c52183c9145d07be09d83b701a61ab41d8840b081a101429884570176029c2708a5d12fe030463c40a79e4e0f9c05389a3079231da09dc5a90eb617ec2f390ad1e921834278813b030e068e5368a570646298a09dc3b70b52179c30684f108161d6c7a490ad000a38ac159412f96722cc45918b2f14d22ca2072c24f1b0d032e1258a18803300641b080cb01ca)) (q (ReplayFast.packedGroup 6 0xf04035413b82a2023405980b7002e0f8409d89e10176115489d898881770544030808d01660edc06986ad0176030ca5c413b82a2018405983b70d5a0ec4046801707c2000c0d081bb027600120ddc0610a6202340e380d3016602dc00190ed0f5e20ec251854a834302340a8806101660edc06986ad08ae068435680bb018613ac6154129818604a20d0c5a708ae02340e3806101660edc06980b7002e000c027877f035243b41e0836100c61eac3d7883b0a9610940d087530eaa160c2408417017608c4157874c834302340e385f1016602dc29c8061063e000c39185bf093a127c64f41518166023405b8061063e005c1f0800315362854027815d026a0f0406c91d10166005ca1e85c500c2000c93c85310c2102ce0d08003011a0e4c0a880ad0376054404680170006071c014891f124626b401592a90a2206f43d787b1103e20ec41280b303d62c8a0ddc08d005207ca0a8c1bb034904ee2f18267027625b208ec11d16450236046801700e650f40a841a183420ee208ec9ad023a2832046c06102a20edc001808c82a3293c052815083af1aeca484151945e054400b41bb825a005a0d0c003212a005a0a8c0030ac104d60e38476825f20f42dd8a72825313ac64f408d8d5a13846ef40178bf604a400380610006005c046812f07620edc1a180b7256217ec0038005169a2d5c58e8427039604d4512837b0cb61ab4a5a413582ba07942a5412f811a0d94094408d80c204a400b812f06860c7c05b8003256217ec00383b7076202342d4837b2b3a190432d84f1026a4a940a84135967e0c8c5a8408d800a0d0c18f80b725621ab409a80c303421d0c292808d142613ac2848f2e83430544529847282a32c2c2568b42826b581c237408d818605743d2808c825f04a4014800307a604a40148921124a005c2fd800700c2000c097959d05e656240dd412f805215142fd8a0d02ba120c3a192b1025d005e0018061002e04a42fd8007026a26dc1db80d3000a0f9c1a84135825200a400b89ac8253000c0f381350252005c030800312fe4ac405b81f914b904d600b8135002e04feb03897e8253005c0018129027e0ec44bf8a2f14da290c958941f139616a4ace864102a104fe0948017026b25fc05681a48253005c0308003025204d41d88a6d12fe297452192b10e863adc52b4129800656742b28129037504d600b90112c0e25dc4af83690269020e09f8a4e802f000c0f380170106005c05b81a10df628fc37881d68343018400181a114b9075e0018de483430edc0eb40838bf6001c03083b700060414069823d0009005e00b8083167102ce33c859b017e178c2138a1f1052152425584a902ca055c225844d0dda1ba434e848c8107005c0ec81a10006020c7e085e50b5201840ba93770e5a11042d48afc810701840d08017010607649f08a4f165202fc030831f16122c8c606850b01662a3c8bd87b3112502ce00180610aca02cc0dd92f5192507662fd8007149d020e030801703b2020c5278b291612083c0e58715151d076600b85fb03b5020e85081a0802f000c0f38017003300a45364017802e00a403081a300320764533802914ae0694521850b0105076600181a100320ee403081a3002e00a42b281bb03b223344678a6483b3018c06c802914ae119408081bc8033018400181a3002e00a400c81d9076a07e652b94ff147d00660148a66802f00a4536801903420ee40148105002e290c2358a2e802f000cace83450aca06ec27883c101b2018c00b401980c2068400181a3020a0b442888fe10032285c2908ab92491006601480190349076601481d7820a07620d1c02914b906860eb8a0d0bf6068c0eb8b3903f206840eb820f0772041403080031612293c59180bf03962184033850b25521cf43d785a10bca18cc40f87a322a657cc18283411941083e3828b09149e072c39392a90f56404c8bc873b0782067c46e86b5037907e60eb81f380c22ca20ebc13f034306842fd81d703b7061c52741d7834204140308003076a293c5948abd01a602fc35684c7193d06860d0802903ad076627080d3000a1ab4a5241d794c6272c99886e483434f8416884950802200c2828029139629b40d086e480c3179c001933f00c1006600c897e80c3000c9558060837b298c0148b2e834b2a3c0148a2e83471b942418b3883330fc430c416180ce16741b481d6823b2cbc2da8a8e8197067c0b0406180c2179c0018d8480c3018408e896c80c3068c03080cb0ac6018406583e1033202dc2f0811d00063d741d883b70277284c50c89e1140e001427f8f890c561eaa065c1990bf6061c030811d00060ec47ae8a25140e032c509411d8006079c0308199034a047405b83e100063d7429c859f137626c44c685ed0892071c260877f031243b43898570823b047405b80031eba158c2f083b1076e2d0c28b813a823b02dc0ae83e100063d744e48005017a07743d787b1103e1e4c2828773023a037454c41a9838e06240ce41a5833206944dd8199034a01840d181a883672d84588941f154106a62f380031eba02dc0ae861109e206a41d886fb02fa535c66f41a98bc217ec0d4813b800a2d0c58882cf00ce04ea0d4c3b7030d069600181e700063d7403081a9136211242f6859f0bce02dc29c861109e2270438286790aae208c40f81a50ef106a60308003037a) (q (ReplayFast.packedGroup 6 0xc3ae80e500860edc00283b10112290c543812901022aea044c37b076e00140448a2f09f2332c4bf40898e4e17747fd8ac3131a1c142cb82df082e0f047d38889153214040448aa081cb010c1db80050762013c0728a6d163a2b0c8e089c081cb010c1bd8193146202dc1db83b101ca4acc08080d911da2c42072c193000a03941ee81fb020203644768a6281cb064c56183dd03f6036447688af00d704044dd4043876e00141d8804f00061d74021806b14da289458e8aad0bba072c56185971096493c0c490dd1382213c4288855016e459c1e08f8d1fe621a406c88f7201e078c16f8b5701ca2c14a0a85130cf24404368406b8086013c001875d076e00141d8806b14862a1c50385dd0b2e212c0948189038e21441b683d722ce0b7c7f980d906aa403c0f182c7064a02c407286a71b3e363a035c043009e0edc00283b100d602ee4e5941f145d01ae3938ffb158626344f08821109e21448098ff31166462c47b81b30d66547c54d4043809e000c3ae83b7000a0ec42fc804314da289458e85dd0396212c42888531fe6208c40f8b8f11ee07845ab8157029e2c1403585e9169a144c33c94df23fa37446ec8361033e0f6408c85770755010e0f483b7000a0ec405d8a43122a246450385dd0e0a165c425885110a63fcc411813b016e0b6c1bc819f07b2466c1aa86eb118e15dc17b832514e2156c021949481771c9c05d89cb2c0e25fc79f884f2026462c8ce86b30316298a05dc3b7000a2b0c073882110a23fcc47b9607017626da073c0052c0e039a09dc15d07ca077409d80bd1345039e4e58ac312d9010e02187ce80ff01fc97580e712b5055e0968388826b06640eb8070825b072c1f240dba2160ccc44c4075832616940ba8a3103a207d2027c04f000601d4057cb35005229aa03ac12d009e04d400281a5076a01d40148a4328fa026e9e189ca80eb04b40278135000a06941da8003149e2c240cd83f106e253943878197216a171439185cf0ba61bcc17482f7065215645988539038e177448f8921124624942cb85f12a86213c42887f90b7e3fcc1c6809b0d0e403c0f1824d04aa05940ab80b10fba1dbc0c7957301b2036c07080af135a2cbc03a86bb23ce13ba0cdc1a50006283405689ad07e21c3c59a87670eae075c79f85190d662cbc97f884e82a30bcc4d6412187e2048209ac04f04ce0eec099c0031fb104a60e385dd1bde268a040c14f02ea403c0c180b6809f4f0c1db8005009e0204ad78a2e8103013c4e5804f010204a40018a6b27f616547a08a5d14ae2c1405b412986da0b7c1ef83b1148607340c483b7109e3e340f680d929060d540909311064a1a9c23d4081809e0ec4521897f039a000c53581891e7e213c7c68ce703da3e7c531404f876e0014040800314420ec450381cb0b2e177402783b72a8621444298ff3103e40840f18a150e1e02c446288c105be04a49d782b7143204e4099852900c635a4509412981623ecc5ec928706d61964a9840818102013a046c0011bbd020609a83b1011a102c41088511fe6020409d90ed204202dc0a882df07be578c0944151ac0e2a6a09dc1c503964ce45434081826a023441088511fe6102c16f83df0b3217740e3818922ce43b40f180d9016e02c434582df07be0edc09486ad010211ea046c2df07be0ec409d8071185a0ccc1988151011a4ab405b408d876e1ab46168333011a01ac8dd41519a1211ec1048fcf0c3a186209ac19b08160ec41ef82df026a02dc001894d16320edc0a8812987be0edc1d8812906aa048417c86b882a305445af80f5246104d600185e102ba581c55481a9026a018c06c8133058e4c44a41419b80060f7c09d8b5f129a0ec458c83b702a230b40468361016e581c3bf8aa882a324740ac8b55018623dc27b8489235d04ee07a91d082531bd42f4806b08720c9ca23903c81cb02c434d827904f64c2c19f87772a920b8c11b80e482431c3ca8582c6811b0f7c616808d066601aa046d3af00e21862027c3b7000a023402785e30762000c510896d140e165c2878ff511ed0236001808d0b3e013c1d889bf13464bec7b888f6811b0edc027849b0d5a030c069819a80d717a4a71404f876e013c00240618a2e019c411881f0f4601aa027c04f011a25b41d8800300c22882046c08d01770ec400189bf134617742cc8821039621444298ff3103e1e8c1f281e1016e2c142f489b10a2619e4a6f80b38cbe069c8348fee811b0b3c0468405081a102c375895b06aa33342bc832902ba410c05b408d859e02f404685dd0b3214642ff885b0f2a1ddc3978121034e5522046c003011a1584554408d80060ec458c81cb059e02f41db808d0d364a1c0598b05016e17840ae90ed10e61dfc0d481350f621c5c08693aa81672d2ca4586790a2e30a425e8dca811b0b3c05e83b71bbe3624618800101420aaa035c3050cc501865618a06809f0edc1d88003000a005e5aa89b715862c32001c0b3002e158c02780b3076e018400186ad095e0012027c0b3002e01ec05983b1011a013c1a180b70006005c1f08061142a2c3454d815d0312072c3bf819d19c20d84031821c809f005c05980032b6a000c0f380170166158c059808d016e005c1f0806100060edc0a8813b00d6057402780bb08aa1e94061898280d7000c030808d01a61ab40948004809f0c7c027815d026a) (ReplayFast.packedGroup 6 0x37dc75540e5816e019403c40af816e039407b80ff015e1fcc56f40af8bf61fcc38288f311ea265416f83d7015e27bc1ba8efc815f1fcc05780939e82214c3d188511ef23fcc4278f8d038e16340ae88b1031245a40ef80930a95046e33c88b1015e1c4c87840ff80860db41eb945081271ba40d595e7012655a401a87810fce1da4176814281f31dd416940f781ca03d60328a8681cb02dc07a820501ca3d047fd88510aba43ca072c1cb0a7201942ee85eb01ca039c39380f7041e3d0442790130b7e22cc243917714f503de3828065041e27440578a7881eb03d407c80f71ff6270207cc0f501ee01944c640f786f6029a07ac0f5016e3fec6ae8a2481eb072c05b806501ea492c4f140f5839602dc03280f52496258207ac1cb0bba1c9c2f580b70a723d0442785bf090e214c40f882310a23de47f9901300ca04b439387051166462c4ed86b322ee547c07a89d7092e4734283907081cf01944c284ed12c10396032820f1505029e02183fa80f335744f0406581ca4f0c03c80650052249c07b4079814e01e4072851913ea1774301884f00f21ce403280e5005203dc48d93a701b211c203cc0e700ca00a4483807881ef01940148b3900f3029c03280e5032617e401480790b4a03e40e993a713ea036403880f7165e212c281884f10a2216c41588190f2a053407f8b231fba2ca405f914d1ede046c223842500c63ebc240892b0ab503fe29e84f3266a03fc594414d81ca27d403885a503260bec1be814c81ff121c2f492db0e66175203cc0e501ce0194014807881f3019407380291611029e072905100ca039cb0380a681cf581c07f859700ca03942ee802901ce03ec07c85ff10a23fcc9f7912081f314640c18fdd02e605bc07c40e7ac0e03fc0e580e50a8a039c89040ff8bba165c01480652c0e549c2ff8853103e208c4288f791fe607cc0e580e501fe430c07d81f50cf24fbc2d2802923fa078c4d680bf165107d60148065164503fe1bb884f20260e040c993c307de2ba4a3788b3044e3d3207cc89d0a02060c07c89a901fe3d9207cc4f10a3214040c188c91352009407c8f6483e7010c03285fb2119060e28c867481cf053c2ee81e1030626f2040c77703e500569848d948013002400a818a80cb0394032808101cb039c01480e5202207d40148a0c81cf03942fd80e901ca00a40738ae901ca00a407389f11042213cb0389972b0e4ee42ed8ae081cb2ac407241c5963a14645b540e5838a208411e815b043221447f9884f2c0e039479b8005076617ec3ae81fc81cb27040729046847b08640e2960701ce26745818821109e411c99880d907da2bda10ec3b3127508660e2960701ce07e41ee85fb0432056c01883730eba0d540a48dc084330f7441088511fe6213c80985dd15ba2c0c7c48727000a0b5c8c5919d0d66495c57b41fd86e60b8420941f9934613b44ce41c5a0222ac410e8219141207e4b03819f07b2259c2ee823d038a16ec2de81fd26420404500423d909621447f985dd088607844ff814f047a3f744fe423d8e0a572418c906e843b086410e81cb0886067c1ec80e70bba285442585e910a23fcc81c814f06e600c41aa830306ba15dc7e4421dac0e25b210cc1f90fe602da107c16717c507e607389f883eb13b4584405184320142073d5af0bf6039c3b280431b6d07ce1908d7881cf56bc2fd80e682435334090415784f2055a0f5c0031b2d0136021804c830f010c0c341e9808651920f2c04314050776001876683b7010c26f41d78086445a0e8c04320c906fe02191328377010c1a441b380860d320d4c043068d068602183bc833b010c1dc419b8086305a0ccc0430a8506560218b80831f000c3ef418b832a05e20bac2c9183505b60218cb282cb0c5c67b4157994e222a0a8c0031af104ee2f28d3e82531c1caea40af9042214c3d1881f104621447bc884f0b3217ac289867920e2558c05740e787ba010c3ae922a81cb0364238806a81b71d746db40af8a7205742a5884308b206aa054c40d17b102266cf8df9261501d661a8c4d1885013e62e827b1be1010e0018043009e2c641d880ae809f000c02180af0006010c0448a2106f629ac0e5804f16d21c9c4a883d700ea2aa41e487e922f501d61eb819700e902260018043009e2da43ae941f15520f741b6930481072a340148a2c80eb309c03a81fa8103064c1bd871e80eb578cadc4043809e010c00c808100ea010c0d2808300520f1c0448a43076a001416683fd100619bc7c690130b6216bc9c3408980520e045d983bb0a2602a452b4083924a248452785dd1ff6071c58483b505f60014425885106e2065c17a8ff3201e078c81083e3029e02f45949447037e05b44d6408180ea000c02780430ec606940408029078e272c5cd8dbf0f7e202c44983fd0e7e0f8c3638bb3148502060d28a4f141a17747fd81c710422c2442883b51fe600140f180bd02a101d6027804300ea006600c8b3880f32c249d389f501b2020203ac075008601e48088a4280f300a41d34075808601e40418a4f0b2e4ec4449903b00ea54a44bf407591b2235403a80db14ce23bc52b40838086013c03c83810105020659888ed165d01e61c0802907762494490807900522834410884f202622ccac38b2e8087013c1d883b7000a010c072808914da2c745568ac301022aec4e04089809e))))) (q (q (q (ReplayFast.packedGroup 6 0x5c4bf81431396290c51f806914da0dcc0a687051fe20d9c0cf83d9016e0d54018835d02920c0c7a6857702023f2453185d70bd2140c94181b10ce61b9c92d855b0eba346c99e8ef080d3050c05c82e106e6025457f8b19156228841b3859f14d626fc5548d77018a04440848068812b0f6c03991d901722ac400b897f0d660254517414381720b841b993c30286005c521875d02aa05360a68a6c82ab0f6420b414d92fe13e45174143800e29aa096ca3f00f22bfa090c00313b9046e6758e150a8e387a07fc6c91d51039e3ae926481730b8405c40e586e61d741ca40db86e61d6c65440b986e60ecc20c40b38d9e36ba057c017000d029e2fd800680c3436c7aa916880a3164c2a6401781b6072c030807900ca014454d801701ca169422193c71319014603c80db0bba217c02885a5278e01849e181cb015e2d5a028c0db0396018400b80a700a202cc221896c8167212c4278f8d0bba217c2fd818924c243740fc916916060f043cc80d90e1e501c57b4051802e036c2ee885f00c201e40538051144a27e446188bf07b601cc8ec86b30c36177442588511fe6072c0f180b9207205540b1850d10a6208c427882b0b2e122449c80e10f92477427a87750e521cac22788470dde19dc38c4051909621447f988f7000a213c4158f8d0bba217c0e5818924c243748b488ff12022c0c1e080d90a1a17dc387807323b21acc35d8af70abe47745778447244a078c7d7814f01624f64045843700a1029e57984ed1429005e06d80610bf6010c1b680a702da212c4288ff3002e23dc0594017802e0b5c00240a786da029a06dc07900ca2a1c06d8add2a8a281c2d28061161a071c9e384431345036e06d8065150e281c0c4957301b243741e0804300c22c342fd836d01ce268c20a87990eba545458840e780ca2a1c425885510d243741e08061161a14340c495730bf6039c58582e703a21d7407f80050d425494359812081ff03641e0891512321e72073c065150e0624ab980d921ba0f042fd891512320b9c0e8875d11c21ada06dd11900f102be22189c080c30184073884b015e2b744288ff307ae01e42f48741140e0dd40d782ee812706242c5406181b601ec05780db01ce024c03980790bba0184276870f07b647647bb861a80c317a44fc818900c255cc57780dd1ab5036e07380af012601e42f48ffb1606071428c8a2501b6489207acd39061634ea073c065150e02bc03c85e90bba039442588511fe640e406dc14f06fe11a2030c83500c2214a059d449000902be05983db015d02ce2fd804301b5024e059809300f2165caa188511fe60dd421e40b381ea01e404985970bba550c4288ff306ea4fbc84c40938126039c4d18a070312498456e884b109e3e348b480d921ba0f0442987a3103e21447f9859700f217a42ee836d01fe2c2c33c851301664d140d582e70162018c09b851f16221124231835529f2109446840e780ca2a1c049c59700f2039caa1885110a63fcc40f87a3012613b4096811b15de06bc7ee411b8bd2177408d412d81ce024c86e83c1015d03fe2d18fdd08661554294814f01fd046e059900e8127165caa18853103e208c4288ff3012601e42f485dd2072053c7ee8a130cf2144c3f2908723f9039e049806513c203944c680790bd20f6c1b680e70b463f7421985550a520cbc85392c881cf212c42987a3103e21447f98065039601e42ee8a9903c202ce289867929be165c059409380ca17ec3ae8093150e268c50390dd03120f0493081d115b9024e2fd875d01263fec4e08a2521ba13b41e081d11605024e2fd875d00ca177404980e5155a27ac1e081d0812701942ee898f0126039a07fc1ab065e018c87c40f786e6512203fc03f048101e605b806500f20c1c0b3938b2872217203cc079278603dc07f83d100fe019454081c7016e16342ee860110a23fcc03c85fb06ea1d7410e945f000903fe03c861301ef01fc03285dd01ee2b745408ffb160601cc1ed870f152a476207bc079278601e41bd80f7008617ec07f840f000903fe03f81c7016e16342ee87ad0c0103de032807900fe02dc2c685dd0c0221447f98a871f1200141bd80430bf601ec2074079816e163403f80791e8203dc07f925d13f103fe03c807f016e16347a080f713f201e405b807f1e82129c2c680f710a23fcc2ee8a071f12001207bc8530f4621447f9884f1f1a071c0ae818922d2575c0ef407980f2019405b925d13a250e44584079816e019403c8a8680ff03dc03f80b70ffa400c03f899d01ef03fc5bf80b724d203da07fc0b701ee4e2c03f80b701ee3d0442890f302ba27e207bc0f709ba01fc05b858d00ca1774a1c80ff02ce15347bc88510bfa2a6207fc065150103de03f80b700ca50e445889e0815f010cafb407fa4ba01fa049c04313d60f04915407f816e01fc04987f315b9024e049807b015d024e07b80b700fe0c1c7a088531226245c503811b012503de07a807f816e01fc07b80ff041e3d044288ff3133a2dfc80740ff81ee01fc0e580b700ca263454081671c5e3bbc05884f1091503de03f80b7041e35744fc40e580ca27842768a8080ff02bc9e180b700fe35744b6407f816e357405780e506da23140bd807f016e3d044288ff30bba072c0f180b1201e053c1b688c500860f6c20a817b000a0b7c09083550e8e0be48c381d7043e) (ReplayFast.packedGroup 6 0x45747dc80091f51057e0ac840505b61a24160415d80622dec002415980620b6c21581a082af3a2468085471cf503860708d8882a7192c01d845b228a563a043c153010d055618e8d7681b70c4c6d240d781ae036c185815719e9036e62d8c4e81af302413682730616317a044cc5101120c2c06d40c381ae030c76383131de9034e0218ca48187035c18c830b1da502267478c6f04d63972043c0d11bbe102c6d08031000a068420680c30112034402180871ba64a441c28cdb072e0c2c6c84087806200140d0840d018603446ee8319061a336c6c88087072e0e12043c089009600c425f84050816103402191310006034c98f916d01aa412c04392cb21a214bc16286bb0eb9054e018800302a5036e6048cfc81af34b4688830d1a2d030e018804325da022406880c32522583c1b98041037250ec4fc40c381a200c402192ed02b2360c068808901ae036c205815502ba057c0b182370185058e018804328e9030e0188043000a4bb404480d1097e123ca1d89f30186270a0aec0db081600c402192ed193208dc25f943b037205720afc031000a0b3c0218999018625ca0aac0430ce600c406880db08164bb48f940db8062010c9768dde81af010c068803125da02246e9923d0ca60dcc8f9408981a20314068808901ae036c0af8031000a05540188043000a4bb4825815d286e37ac684415d808627e20acc2c91b1d036e04480d101ae00c402192ed1b41035e044803100864bb4068957a81130344001803101ae057c06d808902a7005c0ac4089806200140ae80890816058a044c0891d8609a474383970512054c749415d9c1a102c71640db81b6057c0688031000a0d840ae81559a120a246f581b881b7057c0688031000a11ec018800501a2035c0af815502ea036c1cb816f0086412c664830b1a7105d6068815f02e700c4684800482ab034401880050816023401880d700860014068815f08160224825839702a905be0af80d701a200c40028cf101b634ea0b1d38301b70e5c06d415f85be034401880d30189057606880c482ab3a4c6a68153861e382c68640db81b60a240a9815504f6139463041559d1e0c2474f415384ea386a06dc9931a09035e01881a080fb220c0ba8dff00fa31ec1888c3881a300c435640cd937203342808505136903364dc89b30a322d3a05dce3104f23112038ce5318a9003e038800f124101e66b98d4d04de30c2038c02911a900866a68d950622379200fc2d50009007621d80d680270a8c29d8004801f004431880210026007c205800f003a188c31a84051141007e00886310042004c00f8409001e007431186350806228200fc3730062105c1e08207000a082405d4013806200143188209040e188c3548bb4801300440098008802305744928011002e00c431786210d5e4c744a88079083e000c69a80da802300c403c8071083e0044317801f0c4217a406880cd0d523562068c0790c5e18842f48152818b00c40028155081a031203cc15d00f201c420f862f0c4224944a28031000a057c3578937273e23ec45580d10182070c6488521084e24ba0afc0790c5e188435488da82bb00a446c407991b201e4014892480f3236403c895082ab00c423d800482a71aa49fe40db800a04b406d8eaa829b00046d88d67071635e2096c2a71cda001204ac36f01290486ac18d4c8213000c1b983fa81f3179c6c240f3964e00a452d40e780522962072c7110c4e0d741ad838f28c5005e1b9801681c3354c6b940df862234ea05dcd4d2b1609a46b94017802e067c07980df01cd005e07080df002e290c05d8a6d07b600c40d0945081c317ec08493c301be005c521803103420fec0a640df86e60484018800516ee037c072812116ee037c2fd8079016e04b407084dd1576295c0a7950281cb0f5407240df806217ec0908b77000a054c1b980e105b60dcc39894cd00622ddc38791a7079e104406f80f91d960e1432c8faa81c301e40f740df86e61c3c2fb853d01be15e40704153a78604820a1c4a50f9904861b982db024104e618b8de4824317ec1e78efc82130f6401883752766068420a922f0eb903e631480d281db09cc72c40e7806206842fd80e681cb4fdc01883cf06e6578c07282e7082203b489880f70bd203e46e986c481f33b2c1c240f7a26237a2076c3cf06e610447658d0881cb1ab42f488cb06d64a1c96f8b8d25b24b5c31b873503aa1a3c1d740e1806203840d040df8062037c0d040e1881a297c1ac8d092c223ee45ec40df8bee00c412e82db0062106423d8bd9159e0e742f480ec81b70abc1568420818b35346ef827b186101ee19692df104d00c601880f700f6000c17280e480f700c4b0380f700860f6c001803105ca036c5548a6b15fe01ec510815b00c203142cf818906ce2f6c61280d9016216b448e879f02724ebc294882b16be13545a540db81ee010c03983db23b20ecc01882e5020a0dcc13383f7002e28bc52188d711a628fc0e6859700f6272c0c483671aee1aec53185010c0a213c4298f8d0f4607b49ff80df01c2057c0a980f8817317a45e340af92f601944da409585ee0d52034d237048500c61b985d900d200c400192650bf61d6c003406980625714521806906e60b840908a2f1396000c06d941f14d901a60018ef880c3056c2cf836700c100c605c8069006202bc53540318172)) (q (ReplayFast.packedGroup 6 0x2a1200ec03103ba02bc11381d703ea089410c8043001e0b1401880f3003a04547cc8dd70152189c09a834f02e102a6057804303ae00c4112801d022a3e6400786b90151045600781350595007605781d7044a010c1628031022a007437c86dd0dbe1d44165411583ea089410c82c502661b8408a4133815e075c0fa82250432010c16286f9022b03c46eb40f3815e075c00d822500860b147148d2906360c3c7998f991da103c61a782c081cf0b143af929a815f02bc11282c5008600c40ee94410041033601082c4810708941628031033a04cc3af8020803b007470380831dad02be042944b07360e3c00d81f50432000c01882bf05821a243b394e5179e1af2054c2c50ebe022e74b8d4c80ff01fc162408580620672041c31b1a2901ae0bd94ca803700c40ce801b043253343af8de30d8e362200dc083011601ac2788215043214642899423000600c400d80a9010a02944bb89a705c6075c2488670815349ac0574083811600c4066806b09e2010c0038003033a03cc5268491014a13a4041408b80d6033428685110a12000c0188187058e293452a80a522ee0acc041406b819a01ac018808b0a1a140407382d68117000c079818709ee2982035c03109e2085410c806b057a02a409b808b0006057a054c13d07d20672035c0cd000600c40fa8219057e03c416a8029056e1a2435e8031027a000c16a80290ec6085410c80432422155403580a919423b1408a897c80d71464280806a827b000c16a80a505a61464280898881e307d410c82bf006213c410a80f105be022c09e40cd85c2033216ac2d5165a14144d542d58a3214044d442d385aa141416942e3858a4e2c1c4415f82be00a415b42e18062077216bc50d0a022c92066c6bb0d1213c400182e103ae0b5c291808b01990b86007813485bf000c0af80a500060b7c16a84fd152d0b7e289850115250b5e0eb85670a450b560018a9f014a2cb2169c003131602944d542cb858a000c3b1812084c30c6413042c7800625f2162c2c50086000c57f42c58086005c5738029008628fa15cca3300522b520f1c69503c50ade15b8a6109fa295215bc5130a022942159c5d110d90aae6088ec104e6319a154c02900ca2cd2153cc73182a0c4c65042a582760bfc96c817925be0cb4242812c84cf099c67640d384ce034a07bc26701ed00169608004806300c400242a384ce4a1a150c26706d50a7e133919483d307a4002429d957e00120f2c1e5000906c60d880048537099c29f400d84ce003214cc26722b90a5613384be8527099c6e9429184ce4962147c2671c090a2e133903e850b099c565428384ce583a0edc26703b509ee13391d480af099c02b427584ce44c2138c26724790996133884884bf506c002425d84ce3f3212dd2eb00090956a07800481df099c077424f84ce519a126c2672545092e13392068487099c948424184ce412a11ec2671f21089e3518004844b0a6c0024221853a001210ec2670441086614a8004842f0a3c0024215853e0012107c29900090816142800483fb0a4400241f9852600120fac28b000907ce141800483df097c00241ed842e001206ac26701a9078e133826483c30aa400241df854a00120ebc6a500090756150800483a3099c1df41cd96f22e741348b92839700046a341c59e16385c13b8ea6838736c469e82771af101a634a816e8023004403441b980222a920d8c011121506be0088a64831700440c541ab80222f2a0d0c01120d906660088f8083270044348418380224c920bdc0110e1905d6008904c82df004431b402580220092027cd572a4609c4027416586fe0b9c018800502ca0134a08416586fe133a0b1c25b0009057e58f8b2109fa2cb203fc15f00fe00241df829b0086077416540f582c6085407a4163999e33441848cc882bf01fc00483bf053607746eb40e58caa491a03fc07f00120efc14d8295048501fe00483bf053e1934072866b0d124ca40af86bd092201fc2f4862d0992146ca45407f82be000c004876300860efc14d829502c62dd40a4807f0301058e02186fa82bf0024099819c81cb00240ce80430006058c49580e50ece5542072c04300120efc14d80e5284e058c00187630dc2126c31382671e960a3422b801502bd058e07280090a6a06720afce1109963baa072c009077e0a6c0ce8043000653343b180e5071e4b7c5ba415997462e5c1848ba081cb00240ce94cd000600243b183bf0536067407281590273369c09c8d4c82b3010ca2040e580220a6c1338043001e126c48580e506aa15f42c0819707320e6c259817d0a8a2a72054c0430006533a004c1590062000c0d0875d001219643548689299900260ac803102be0024054800482bf00c40d0815382b21014765400982b210140438003098a12d400483a9044a0e7c0a9875d0bee480c15c85d482a715ec2bf8fb88013010c9468087098612f416d803102be3f3481f86a90c720024043849b006200140b18d7d1a6e35fc6bb81651a163af418a815282cb05940a98d8082c7021c24d8031000a058c0b782691ad605d43678e6082eb09a40ba8cfb19fe05940a9417580760c540a982130f963a020b7cd430d9e35120b1c1631c4a1b3c711416384d239dc3678e748013010c0ac800300120576039875c8013004401881a103320114021928d010e131416d800f02ba) (ReplayFast.packedGroup 6 0x1acc03b4061966a14645278065034a177408280611646213442988230f4601cc506862501260f0457380ab27c20262055c6bb015501ce03986bb00ef1c3c1f8875680e7065c5918a4f166a01940d285dd00321d8c7fd8dd1161214dc1f1870520e23fbc1b086e72c42046479580b927c24f6a030c06121ae2832030cb350a32293c03281a5038e415c42788511f1a3fcc8b480d91eca0fe202cc0591f1e2cc409b81bd149e2b9c0b393db0df6000c7878d2302fa14144d6933709ee2ca202cc13700e62b9c5278003037a016459886fb27b6059c030817d1a45018652790c3106e3de42788061034a057c4d6914b0f720f0403b40618b52430c41b882b09e2000c5d790d52362182422386b320e62ca202cc0590e1e065c0bf805906ee07aa02ccae7149e28340ad859f06ce04d402c8ce9034a2f6c030821b0a3a06f2030c3670b3e056c5ed8061043603740e4413595ce04d40de8a4f20220694179806101ba26b209bc1d9026b01cc229412382460c641858e908247342c1868d0281ef0aac18c8c0919e9037e16286f1016d01c62f480f6807300e4638830b18f500e618c831318d500d6021827500160b1401a8071181209b46488c9d00720c646288233177a312406f8235193101c60058035008609d41628c591822301c18c8c51046608d40384035858a09ac13c83071d0a048c67e82951cfe4f4c13a80351cf1048e18382751cf20c64731803584662fa401a8235045a39fc06f8e3481571c3c3ab40a98332457a03fc0ab17dd003619d944306c204d4006807f00621024054847a80ff07cc19d80030ece0034a2181350df61544908807f001e013427d81d107c642540b1801f04be04dc0b7829d0d7a138c32e81830bea0682006c1f306761bec2a88545051a01fc0018fb5099a003414793e50062083c24d87671539003619d81f3008a536c7da9443026a1bec2a8853d24220a34091824303a2003420584091ab2074402681351a122e141cf834b083644fc7c14123867601341468003006207e410781630ece05bc09181e883e70cec37d828d2886000c0da813503e60dd40e88767041e07a637d85451b9207a46a68cef242507ce2a2837f009a0e0400181d10ece058c6b98ddf1b9230c434687d9101d07a66a68dc917be19446ec41e18dce07a2097c0bf0bc6243c94a8427025d076e738826f1915075e16782cd1359075610382090025073625e9616810b131c01482d8809b013404241b9998a128465f406b8412098c03541b19daa0c4c6974017802e26bc0148980835738647818f151a421f2cac841a98262546a0b9cea517d63aa45dd8e3682771a54344801280b316842f292d90dc23f1c09d402580b2009200bc173030e005c4d64187805225fa0b9c0030e72061c4be414d8a7a2de4073844516de09ac5ce414782223a2a08dc65525be48247dc824c82130b6c018819d023605cc099815d021207345be8411028e0a642e9874902da1cdc1d081a9029905b60ae829a828f06cc0a6411b86da00c416d819d0299042616d811b021205b208dc10902ca0b6c0ce81730062051c018817305b60674099811b02bb1314b0b4147839a04cc5be82411f6a051c0ae8fb8823704cc8e48133006202dc22293cd0d2e09a408d419d82e6062e205800882e70b6c0b9417997062dcc2a38b8a82ef16cc66241718546522a052c0a51469040625e951a814b00a408080a5144d05be1f182be820300a4b03897307de067c1fb901103f60ae406c8101147614140b78a41078a2f7435a957d1122213c41884d90dfe4b1c2d68a37147249d48568a3c82df067c1f781f70ba607ec014960712e60b44162888081030204aa4415f82ca02b209ec1d1003501a6104806881a7034c0f94137904e077a09ac25d003504ce94981d4822b082c370816e821f4fdc0dc40f3801e062a078ceab03c1039e5bc8b9d04da2eb202ec4910bce017206bc32b049d02265fb8beb04ee2f8203dc0312925002e03d80e706c2010c149828304860cb437d944303a2013400581db04fe0f3ca23400b83a20d8400582c5011209941aa407b80f6039c141800b158e0d841aa839107ae539a03dc69b01ce010c14982c50486197406b86e100f5039e05481d081bf08a43eb878700aa117c5dd945b00d902ee1c38c4a815f31741368c9e815302bc0218293081602a46188ddf04f23622057c043052602a40aa8da081530a842b4407184da02ec0388c57070e2eda034c66b00d1023e04783170612364a047cd4b061a34e202ec05d02ee023a02ec05900b9005600a8da68107020c36386cd1e71020e79786c31e6101fe2a786fa8067136c162401d9b4a037c6c5401b80fe007401981b5007e02bc00d84b7093607d41128043006206740be817929b615140a483eb0ebe2a72019c033044a08641224033815e00c40eb822700fe0774019801b03ea086405480e701e2020a073c1dd0086066c495921105820d4c5c883aa815319ac08786bc8067003c0d5819c803700c40ce8033003a02bc0eb849b00360894021800f006207740d580e71c521bec14685450e4100ce057822703ae006c0fa8225042a08640078031033a0e041cc838f073600cc0ee94ef036215045d88e29192e39f475d84b304a208447924033833a0e04054875f1c52325c73e8ebb1e5a00cc7de825081530674007817b0602))) (q (q (ReplayFast.packedGroup 6 0x470b41378002348209ac001196d048e0008e38824300046aa411b800238ea08cc00117c904560008d7882230004679410f80022f52084c0011db503fe0008bea81fb000466140f7800232d207ac001180503ce0008e6881db000471940e3800239aa070c00118a5037e0008e5081b700045f340d380022f0a068c001197903360008c74818b00045f640c3800232ea05dc0011e2d02e6000804319f209b468340b78002397c1368e948167000477140ad80023ac2038c071015902c60008f08815f0dbc0d9408b8002010c0458bbb0b1d02b600092648157000478d40a980021ac2049c1750ec102361f880a8811700042ba40878002311c1398e3280f3000402382bb002501de0d38075a6b61f5c3c38055036d01ce024824a809f134c071404d8c9e0452021c0011b6100fe0ae860c806f0004846403180021182010c00117490076000863b1975006e18c816a802f00046d74015800201fc6d7400d8002073a005c001038500266db80018002581c0044001800200c40d28001006202b4004400183a2021c000804f05b6010c9468036800302ac000808d0156000402182db00ea01cc0058275049e1dac05b80fd02ae09ac06f8ca0801300340558001186235cc0268381001201e46a6801b1bbe095c00a87dc801300040068c3100122f7c026801d002e04446c48021042d005e0009095002d008600681d1003b02ac000803105b6038200ac6992b9500360268381001a00840558001003a006c6b98d4d1bbe094c00a402183a2083a00ec1d1001b00c4147800d0012010c00e93030b4a070200ec031015600041628043011a4a3401f9326801b02ac0008043001a0074107928d01190076004800117be2e4405582c51a9a022c090814b1abe015411187d10f8a0054059808c802b00240008bdf00360f346ef400d80020b1402184cd02fa3edc14f8f3d0a8a083c24d8d4d00421f342a98dc88013002403b800d003a005400d81f90002024a03bc015041e002600481d0802b00540008c30809f0004055808c801300240558001011a00c2004c00d001100fe2048037815600046b9804f1a990036119800d015600046b98ce11a9a00dc11c823f1b12357c6ec8269007d013e1348d88804b00f404e8024807f19949a99148801b00fc0da80431f6e08cc00680ae807f02ac0008239046601d405d4015815602c4027801b0172077c11c80b900020b1400a8077009e006c05c80010086030c01f81491f5a06042a28dc91bbe050c6a640c380024c9c1624077815602c4027801b0172077c11c80b9000201da027c001017202ac058804f027a000405880b9015601d40278239001102ee00d81de8127024c6ef40b9816208bc0208073003608dc055800101723a0c74386cb1cb101ce02180ef00e502e611780011b1208dc13580b90d96006c0008dde817300046ec4073815600040398ec301da31a2059c0430336046a055c0ab0166539c16d81d1009a0dcc1c88001082d02ce059837302a602ce0e88162815f00040664005858a00b4660935d1c81000e2d085e50006058c00283010549024e6ec86cb1b11020613382af01e101f603e86cd01fd01f678486cb1d4d01c6038807d05b600040408373000200c4038807d01420b6c0e183fb052102069b9893480fb01c416d80310002073c06884c3097a35e472b8d3d1b5a36ac03e8bd5046e02ca03ec0011b5a161c017845d1aaa01549a6806c80e30b6c01880010096000401882db00720a1c0c6404bac3635e201ccdb11af209e461140339f4642b47ca400183ba000401c81dd081610141aa40018002077416d803108160024038804b03ba0b6c018800b008609d42058087080a01f414f80f302ca0524019407d899a02e4689407180160b141c2807d012500ce0be944700e100060ee840b0012077420582db00620b14000803901e90006162800b010201f400080331be9020604080af19be0c2c6c940af861a0c646674093812602bc13c8155183e0c3461740af9b2237741868da08157058c02640939b0e2a8c6bb408f8e961c92040cd8b01b6334203ec39701a500ce1308ddc803b00cc00e807782720b12019c01d058a010c3278f9902b200cc37d85511256482437e804d0036003c00f8077021d00ce00e82c51bae01f400e803280ff011c329821c80fb1b840df4077987a01fc0ef406b8e1201aa01aca4510ce53fc523401d83ba01dc16280430062102c16d804d031600741cb8039052a09c40058c51006a03da01cc04d072e067200ec18b009a101416d840b0062010c162801d037e002c01c819d014203d4022829f01e605140c840398062002c062401d83160b6c205803100ee0b14021801d052a09c4061803904f2048c0404039807211e200ec2c50816007203bc2c50086194c326864f00ee023c0ee8031080a01340848397178201f4a2382891bfa02840d6860702ca05f2047c40b03b90076047801d058901de16d81dc80e70b246cf8077015e327c6468043058a002c13a8ca100e6324c10e861f0ca6556c64d8c73061a31f411980bb177d01de164827904d63c6474382c500163cec03b804b125a06c203bc2791e32010c13a8f290592002c79d82c504d63a1c10e861f0ca6556c79a8ed5061a3bdc1198bfd028e392a039c2c5009624b4153406180c206f45278b3500ca06940a086b50032) (ReplayFast.packedGroup 6 0x8fa00ac015096e585a00ac015003a099c0c3402784ca061a00ec2dd0001002e2e585c90ba60a6a000c0390002002c00ac4c32c2d004e0138030801700dc0008039039a000415180310002002c2d3948a801700e401f8001802a004c00580010072183c07340158002061c1678166802700e40058047002600040c3804303aa546c148860f0496126c25c84bb187a011400e80150216194c02085270cf601c40564041808600e400984b9008a00040c3801d021607a4321841d01be1a0c101800b0936005403f8235028e194c02981d5008204fc0c982c28083194c121832b0296056c36d82230fa22114330867e802b0b3c0b940138002061c0218039020602740098291049602240248079022e07a40df863f10221f4c0a340138026115c01c8001030e040c04e8043028a2f5c0e2826d053e03cc0af82bb0382050c02a935b0fae1e1c05186bf021208d40584013807200040c38103013a0a3400982910389004e0008013030e00e4081809d022e0a440444013830e040c01c807300810006021801500260af4000866b1e56010c00a800100ae004e004804b002602ac99b80eb03ed004e02580850086005401c80010cfa0af406381d520ba004c03f800d0d2a078c0bd90ca80270754009813b010201a4865830100d5021601c8043002a012c00082bd0cd6031c06481d5010a1a5482e90cb009a0232042c013048608d402180450172069c05b404581fe09b406d4015808a00e400a8008808b010c35080450a52002c08a80430d8615ac0d04057851a010c02080570d9a2f5a02bc043051a010413b80570572071202bc0430ad60af2025c085008501160d182a6807300e40258287048a1a3c1454027848a04c414781a9096212ec24d82970086015c04582af0502009c02280cf044a056410e8219036a085c09b81ab26b619143e887c504260c1c187816b07461f1a045c275011609e2061c0c3002a07f40e6860f0019033e35f81b7033a0e1c0e140c3802a03541228047040a0884021812702ae051c06f86650d061dc4061809d126603bc0674127802a03541228221058e010a06ac187059e0352077c49b02e50356a8d849b097205ca00ac131024e091412482cb05a6005419b821f0672035429580aa81ab00540ca82cd008e4c7c06a809f01de010c0ae816d239205340bc873c81df09b47d04015808e03bc00a86cb00850b4e0988114859708141108043058e055c0a380df2ba2030a163c6cb002d0b16087801708be0772160c0fd08be081a068c10d01a10af616086cd05790b060a286c303810af636081be857311740c542b7836e070c22f81b4854304640e8845f043100ce7c78032830f061c150413385760ad4099417b82f60bf2159c73d012706ec14a845503ed01c6038809280c301c4030405980e201620ebc07103ad02160388084814b01c4052401980e2006208ec071023906f603881bc834b01c40d242ab80e2303204cc07101310aa603882f2843701c410d42a780e2131a152c07126a90a8603889ac853b01c459a429580e22ca20fbc071141906ee0388a4e82c301c457340af83da02ba09fc6df0dc606ea018c03108fe0a3202ec51d051a017453e408f874a023a074c88d11223fcc3c99312811f067c03880e9011e256c02c408f805203a4146808f1396058409f408f87e6067c2d48345011e5822074c07101d1023e2fb81fb011e07da01ac071051a53fc07d8034852701c4584428d851a01c4591428d8052295a01bc071006d023e2e6808e81e301c43af4041828a03fc22e81e8807b00f402080f084c301c41548a4e80eb01d40e840bb80e20982055c0710ecd01f602180bb0d7e02aa000c00100f902060008080809700040254039800200e20dcc00103710a26000845083ab00040ea40238002008a0b9c00102e50536000814c835700040d542838002349a0edc00103b504ee000813a84ff000433440e78002039a13cc0010b81040e0008102811300040444275800216e2138c0010b11071600081c484d700042b942698002195a133c0010b550996000860a84c70004508426180023e2a12fc0011ad9097600089c684af0004acc40f1800203c20bbc00102ed094e000938c84a3000472d424f80024c52126c001075904ce000813284830004623423f8002379a11bc00116e108ce0008b6e845f00045cc422780023212112c001175508760008ba88433000472142178002386210ac001191508460008e48841f000471e420b80023c1a104c0011901081e0008cbe83f3000476c41f580023bea0f9c00117e107ae0008e6683d3000475241df80023b320eec0011b5507660008f0283a3000471f41cf80023c020e4c0011981070e0008f048383000478641bf80023ab20dbc00117f106d60008f128367000464441b18002331a0d6c0011dbd06860008db2833b0004723419b800238020ccc00119d5065e0008e1c832300046f6418d800230ea0c5c0011c2904b6000812c8307000469e418180022f820bfc0011c11004e000801282fb00046074175800234720b7c00118d905ae0008ece82cf00045cf416580022e9a0b1c0011791057e0008d1e82b70004746415980022fd20abc0011d5105560008f1482a7000476e414b80023aba0a4c0011c3d051e0008e36828b00047534143800239020a0c001190504f60008c228273)) (q (ReplayFast.packedGroup 6 0x3a4459400b8016000c014800f00f60fbc12d81e5057e0254012400b8006003c0d7800507de006435a84d1001607bc00f800d01960dbc12d81ed04aa1c4438583550022522c33f804d219603c4041803d015e04a4131400d81e23622005c187017a075c0a88001055e565c0d94009a7c2029c0014005800600a4b0382a88007000c0c380052c0e0692002c1bb00064a7c0c34003800a06f40dd800300321f540d282d10d6a404452183c507de4ee46dd82b51af5000e0dd8003034a00240c382d12c120fcc0cf81fb056a0452001c005037a00240c385050e1e000c53580ab2686544c4274003800a06f40dd8009030e0b44282800b07820f0c52194cd0d664bfc3cf886519b20a3486b93e10005002e06e81bb2296200c3c783ff023e0d841b480630eda272a004c03703764a7c04781a4800b00140c381bb2b0e4a7c0d240058376002400c9587034a0f1c00283e301e236fa002c005037500260dd82d10d3e1aec0d28009299a290a004c1bb2122026a002c4231485000e05289cb031206ec1b18fdb14ce018c0018001801600240008005002e00541188031018601f2005c017000200540028231006204c40804009802a000400b8005046200c40048659097a09ea004c001055e0032002c001000a0abc004856d0019002600b80150025001600b80150026005c00480a1002a000400e823b000a07cc0c081b7018a046401d864b055a034c9ae8315053e058a002c001003a002400b80150342060c11d82ad000a0a5c021812126b61f443e294f501420a7c12f4005830e028414f800500861a3c32686ab0936002c08680f7003606c2005c257039e04e40a181c10392057c32580a926b9001634d800b004204e471381c1000a0c540af4021821a03dc0d881b90037081c2b781348017034408440098342043c0118017002a0004013803100120074016823b2a36126c00d800b062a073c0a1864b00aa4dc49a5400b805a006c18a81a700ea00b4325845d00b500260068015004e00c43268023002e077400e8021005e546c24d84c50ade0024152822f0222002c14c402f8392057c04e829e8043061c08681650042057c14f951b013e13141424027801a005c14b80008047065c0e580150316060400b800100460a5c018402380460a5c09c4023805e064422e802301ee049404e823b02fe0a7c01c402380a6025c086804f0f1a1e14036401b821207e40d6856f0235005e011801b00661a3c00b828b048d008e0198023004e043c00a8001003a061c0258107018208ec09a8bbb01f900ce013801704b9008e013801b021e005400b893d00020ab409982b1051209ac019812b030e0304020826f007e07ac5dd935b0c9609a43e8823b0f8a204c01187b5042610c40ed83070612151407282508083030405a893d0316064411f868500aa2eec9ad82690fa21f5c11d87db10261e1c011825907020e0c0cd804108ae05c2020c42d0146191c0cc8fc7029100ce00b8001055a009c087825302260102013c001004e03d415680e1002a082400b818d0c9607fc20e810f127a090402a8033044e117c33282b503664d6c13f86850fa21f5c3e28813108a1e1c109842f00de1c0c9454033821e005c0c6824100aa006c000802701ea0ab407080150412192c1198237127a193409981b30cce1a1411587d10fae1f143ed878704260c1c1588033030e08ec06687b5062a0c2410a817d02de3f1c1c0824d2826533412c8091008a093cb0b829b017624ac0e9851d00bd0116288856e80670414095806d08ba0502013c033020a03640134033803a061a00dc00105ba005c019812c802f0004164820d008a1a6c00b827d0fc620fc087824100aa080400a8209005e107432c8231045a089c066827f0452117c332863d09361f443eb86ab10261e1c340842f00de028c42285df0dd2014200bc001021e011400b8231002a000401880470542006c09582c080370054000818700ce02d405e80c1045a015c0ec804901fa054c07182b505620adc342935b0fa21f6c12c83810506035c11e81370036055202bc015030e000411680b508be08a4025820703f21f440f582b505621f6c15b81f50d0a09641c0838303be08f438b820a808f011c1168187018202d402b81d1026a086408d82b5055a0ac40b4819d01da083c40886851f2609641c083830e2e048c11e821080af061c05a805500ae012407e815301c60ad415881b50d0a4d6c3e887d70fb61e1c12c80a30506035c09b405780aa061c06080b504522eec3e887d70096081c0fc87db0f0e07ac15a82b10146070c0fa81750d0a035c12c838303bd011e082812b040e03f47458134802f043c02380570242041c3a7801680af00541624045821e00540238001008601141628057041207440ec804b020a1d3a02bc057020a01a400b8e8b024101a611383870481015e157805703661afc1134057855a061c0248107070e04d2025c187020e0ab41034049830e041c15680fc808f08c40004045800208c400a8043008e021c08783870089011e104827303d501160718273044d00ce0228000802b00cc09e80150066000400e8045830e0ab41324015802a010c1398d6e806700cc000801d008a12e402480150502061c13c8271021a092c0bb4033806e011425c8032808b0074a8d404185ba061a01fc0ed04de090201cc19900ee) (q (ReplayFast.packedGroup 3 0x40de8187052a144405f800b051a19e410d873d006a0aac159812f21c2058436c814f03c1002e2d3843e8013000c01485fb00ca0022003c0030052001c1308009855201840c34007800e061c04780030052001c1548186800f000c00381a5038e00a4082805900120a342cd800b037a4f0c4ad81f700ba061403382950126063c07d400b800600a408284d127860472004c007034a526c0de90ad000600a40158294800f000c01495af00b100060018005030e17ec004800b0002001a005c019000600a40d2809903e10006001802900120a4c00281870a0a006400781af03ee002c05e81d70002054411c80f10166) (ReplayFast.packedGroup 1 0x1802900120a740038001037a03c407c80030052002414e800701e2079c001802900120a7400380f1000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32044 : (runProg 6 (evenMask 217) (s32044,get4 s32044 0) p32044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6283 := (m.poolC false [15, 54] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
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
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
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
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h56 h60 h62 h64 h78 h80 h84 h87 h91 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32044 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5005,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z6885 u16 16) u80 80),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7435 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u84 Z181 84),Z3864,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1124,(R (R Z5245 u62 62) u126 126),Z1124,Z1124⟩,⟨Z1887,(R Z7002 u30 30),Z1887,Z1887⟩,⟨Z2681,Z7625,Z2681,Z2681⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4464 u62 62) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u91 Z1293 91),Z5646,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u56 Z2057 56),(R Z7226 u64 64),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2999,(R Z7776 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R Z510 u78 78),(R Z4767 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1466,(R (R (R Z6260 u16 16) u30 30) u80 80),Z1466,Z1466⟩,⟨(R u107 Z2237 107),(R (R Z7338 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z934,(R (R Z5049 u62 62) u126 126),Z934,Z934⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6922 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z7460 u30 30) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4020,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1142,(R (R Z5296 u62 62) u126 126),Z1142,Z1142⟩,⟨Z1955,(R Z7036 u64 64),Z1955,Z1955⟩,⟨(R u56 Z2750 56),Z7650,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4582 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1333 u30 30),Z5756,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2080,(R Z7260 u30 30),Z2080,Z2080⟩,⟨(R (R u60 Z3078 60) u64 64),Z7808,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4849,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1505,(R Z6532 u64 64),Z1505,Z1505⟩,⟨(R u107 Z2269 107),(R (R Z7358 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 (R Z1036 u83 83) 84),(R Z5126 u78 78),(R u84 (R Z1036 u83 83) 84),(R u84 (R Z1036 u83 83) 84)⟩,⟨Z1780,Z6944,Z1780,Z1780⟩,⟨(R u49 Z2527 49),(R (R Z7533 u30 30) u83 83),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z263,(R (R Z4114 u62 62) u126 126),Z263,Z263⟩,⟨(R u87 (R Z1196 u83 83) 87),(R (R Z5479 u62 62) u126 126),(R u87 (R Z1196 u83 83) 87),(R u87 (R Z1196 u83 83) 87)⟩,⟨Z1987,(R Z7139 u30 30),Z1987,Z1987⟩,⟨(R u56 Z2843 56),Z7683,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4685 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1352,Z5797,Z1352,Z1352⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7300 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z616 u80 80),(R (R Z4903 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1572,(R (R Z6732 u16 16) u80 80),Z1572,Z1572⟩,⟨(R u109 Z2313 109),(R (R Z7377 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1082 87),(R Z5173 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1856,Z6972,Z1856,Z1856⟩,⟨Z2575,Z7592,Z2575,Z2575⟩⟩,⟨⟨Z318,Z4236,Z318,Z318⟩,⟨(R u84 Z1238 84),Z5610,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2032,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2032,Z2032⟩,⟨(R u113 Z2928 113),(R Z7739 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z475,Z4734,Z475,Z475⟩,⟨Z1413,(R (R Z5852 u62 62) u126 126),Z1413,Z1413⟩,⟨(R u43 Z2213 43),(R (R Z7320 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4935 u62 62) u126 126),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1608,(R Z6784 u30 30),Z1608,Z1608⟩,⟨(R u45 Z2336 45),(R (R Z7395 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5011,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1662,Z6905,Z1662,Z1662⟩,⟨Z2478,(R Z7444 u30 30),Z2478,Z2478⟩⟩,⟨⟨Z185,Z3880,Z185,Z185⟩,⟨Z1129,Z5267,Z1129,Z1129⟩,⟨(R u45 Z1892 45),(R Z7006 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),(R Z7632 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z356,Z4529,Z356,Z356⟩,⟨Z1309,(R (R Z5715 u62 62) u126 126),Z1309,Z1309⟩,⟨(R u56 Z2061 56),Z7234,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u107 Z3037 107),(R Z7782 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z519 43),Z4777,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1489 u30 30),(R (R Z6283 u16 16) u80 80),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2241 107),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3679,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z960 u20 20) u27 27),(R Z5063 u78 78),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1746,(R (R Z6927 u16 16) u80 80),Z1746,Z1746⟩,⟨(R u113 Z2513 113),(R Z7478 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4043 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1147,(R (R Z5305 u62 62) u126 126),Z1147,Z1147⟩,⟨Z1965,(R (R Z7056 u16 16) u80 80),Z1965,Z1965⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7655 u30 30),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z386,Z4588,Z386,Z386⟩,⟨Z1340,(R (R Z5766 u62 62) u126 126),Z1340,Z1340⟩,⟨Z2088,(R Z7282 u64 64),Z2088,Z2088⟩,⟨(R u45 Z3124 45),(R Z7829 u64 64),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R Z586 u16 16),Z4861,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1514,(R Z6582 u30 30),Z1514,Z1514⟩,⟨(R u107 Z2275 107),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 (R Z1040 u83 83) 84),(R Z5150 u78 78),(R u84 (R Z1040 u83 83) 84),(R u84 (R Z1040 u83 83) 84)⟩,⟨(R u43 Z1789 43),(R Z6955 u83 83),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2531 49),(R (R Z7537 u30 30) u83 83),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z286,(R Z4124 u78 78),Z286,Z286⟩,⟨Z1201,Z5494,Z1201,Z1201⟩,⟨Z1991,(R (R Z7173 u16 16) u80 80),Z1991,Z1991⟩,⟨(R u56 Z2852 56),Z7695,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4692,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,Z5806,Z1356,Z1356⟩,⟨Z2176,(R (R Z7304 u16 16) u80 80),Z2176,Z2176⟩,Z3241⟩,⟨⟨(R u45 Z627 45),(R Z4915 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1588,(R Z6755 u30 30),Z1588,Z1588⟩,⟨(R u109 Z2320 109),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3493⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3829,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1096,(R Z5182 u78 78),Z1096,Z1096⟩,⟨Z1863,(R Z6981 u64 64),Z1863,Z1863⟩,⟨(R u49 Z2591 49),(R Z7599 u30 30),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z330,Z4328,Z330,Z330⟩,⟨Z1254,Z5616,Z1254,Z1254⟩,⟨Z2044,Z7192,Z2044,Z2044⟩,⟨(R u60 Z2949 60),Z7750,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z483,Z4743,Z483,Z483⟩,⟨(R u60 Z1432 60),(R (R Z5868 u62 62) u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2221 43),(R (R Z7325 u16 16) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3317⟩,⟨⟨Z724,Z4961,Z724,Z724⟩,⟨(R u87 Z1612 87),Z6814,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2360 109),Z7411,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z906 u20 20),Z5023,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1672 u80 80),Z6913,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R Z2485 u80 80),(R Z7452 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z194,Z3884,Z194,Z194⟩,⟨Z1133,Z5276,Z1133,Z1133⟩,⟨(R u109 Z1918 109),Z7018,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),Z7641,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z365,Z4536,Z365,Z365⟩,⟨Z1316,(R (R Z5736 u62 62) u126 126),Z1316,Z1316⟩,⟨(R u56 Z2065 56),Z7244,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R Z7787 u30 30),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨(R u107 Z542 107),Z4805,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1494,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1494,Z1494⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7349 u16 16) u80 80),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1028 84),(R (R (R Z5100 u62 62) u78 78) u126 126),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1756,(R (R (R Z6931 u16 16) u64 64) u80 80),Z1756,Z1756⟩,⟨(R u113 Z2517 113),(R Z7489 u83 83),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z247,Z4056,Z247,Z247⟩,⟨(R u87 Z1182 87),Z5437,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1973,(R (R Z7065 u16 16) u80 80),Z1973,Z1973⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7659 u30 30) u64 64),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z395,Z4620,Z395,Z395⟩,⟨Z1344,(R (R Z5777 u62 62) u126 126),Z1344,Z1344⟩,⟨(R Z2098 u120 120),(R Z7292 u64 64),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u109 Z3147 109),(R Z7841 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4874 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1546,(R Z6672 u64 64),Z1546,Z1546⟩,⟨(R u45 Z2301 45),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3455⟩⟩,⟨⟨⟨Z87,Z3759,Z87,Z87⟩,⟨(R Z1063 u23 23),(R Z5158 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u107 Z1815 107),Z6961,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),(R Z7569 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z296,(R Z4172 u78 78),Z296,Z296⟩,⟨(R u56 Z1221 56),Z5502,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1996,(R (R Z7178 u16 16) u80 80),Z1996,Z1996⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7722 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z460,(R (R Z4704 u62 62) u126 126),Z460,Z460⟩,⟨(R u91 Z1389 91),(R (R Z5821 u62 62) u126 126),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2200,(R (R (R Z7308 u16 16) u80 80) u83 83),Z2200,Z2200⟩,Z3258⟩,⟨⟨(R u109 Z659 109),Z4924,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1600 87),(R (R Z6767 u16 16) u80 80),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2326 109),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3500⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3848,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1102,Z5216,Z1102,Z1102⟩,⟨Z1870,Z6990,Z1870,Z1870⟩,⟨(R u113 Z2613 113),(R Z7603 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z334 87),Z4368,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1279,Z5624,Z1279,Z1279⟩,⟨Z2049,(R Z7201 u64 64),Z2049,Z2049⟩,⟨(R u60 Z2962 60),(R Z7758 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z499,(R Z4751 u78 78),Z499,Z499⟩,⟨(R u91 Z1442 91),(R Z6068 u30 30),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u43 Z2225 43),(R (R Z7330 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3322⟩,⟨⟨(R Z748 u16 16),Z4981,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z6849 u30 30),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7422 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z921 84),(R (R Z5040 u62 62) u126 126),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1677 u80 80),(R (R (R Z6918 u16 16) u80 80) u83 83),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u49 Z2505 49),(R Z7456 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3976,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1138,(R (R Z5283 u62 62) u126 126),Z1138,Z1138⟩,⟨Z1939,Z7027,Z1939,Z1939⟩,⟨(R u113 Z2726 113),Z7645,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4548 u62 62) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1323,(R (R Z5745 u62 62) u126 126),Z1323,Z1323⟩,⟨(R u56 Z2069 56),Z7255,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7793 u30 30) u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4830,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1498,(R (R Z6366 u30 30) u83 83),Z1498,Z1498⟩,⟨(R u43 Z2249 43),(R (R Z7354 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1032 84),(R Z5119 u78 78),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1774,Z6936,Z1774,Z1774⟩,⟨Z2522,(R (R Z7513 u30 30) u83 83),Z2522,Z2522⟩⟩,⟨⟨Z256,Z4100,Z256,Z256⟩,⟨(R u87 Z1189 87),Z5458,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1982,(R Z7098 u30 30),Z1982,Z1982⟩,⟨(R u87 Z2831 87),(R Z7672 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z403 u80 80),Z4648,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1348,(R (R Z5788 u62 62) u126 126),Z1348,Z1348⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7296 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3211,(R Z7850 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z612 u80 80),Z4884,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1568 u78 78) u126 126),(R Z6722 u30 30),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u45 Z2309 45),(R (R Z7370 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1068 u23 23),(R Z5165 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1841,Z6967,Z1841,Z1841⟩,⟨(R u113 Z2555 113),(R Z7577 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,(R (R (R Z4184 u62 62) u78 78) u126 126),Z300,Z300⟩,⟨(R u87 Z1230 87),Z5601,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2020,(R (R Z7183 u16 16) u80 80),Z2020,Z2020⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7734 u30 30),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z470,(R (R Z4730 u62 62) u126 126),Z470,Z470⟩,⟨(R u91 Z1409 91),Z5838,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2204,(R (R (R Z7316 u16 16) u80 80) u83 83),Z2204,Z2204⟩,Z3263⟩,⟨⟨(R Z665 u78 78),Z4929,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u91 Z1604 91),(R (R Z6774 u16 16) u80 80),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 Z2330 45),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3517⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3860,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1111,Z5238,Z1111,Z1111⟩,⟨Z1880,Z6997,Z1880,Z1880⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7614,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z341,Z4448,Z341,Z341⟩,⟨(R u91 Z1284 91),Z5638,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2053,(R Z7218 u30 30),Z2053,Z2053⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7768 u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4759 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u84 Z1450 84),(R (R Z6242 u16 16) u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u107 Z2230 107),(R (R (R Z7334 u16 16) u30 30) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3327⟩,⟨⟨(R Z774 u80 80),(R (R Z4989 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1630,(R Z6853 u30 30),Z1630,Z1630⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7430,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5006,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1653,(R Z6892 u30 30),Z1653,Z1653⟩,⟨(R (R Z2459 u16 16) u64 64),Z7440,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z182,Z3866,Z182,Z182⟩,⟨Z1126,Z5246,Z1126,Z1126⟩,⟨Z1888,(R Z7003 u30 30),Z1888,Z1888⟩,⟨(R u49 Z2688 49),(R Z7626 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z348,Z4465,Z348,Z348⟩,⟨(R u91 Z1296 91),(R (R Z5652 u62 62) u126 126),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2058,Z7227,Z2058,Z2058⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7777 u30 30),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R Z511 u78 78),Z4769,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1477,(R (R Z6266 u16 16) u80 80),Z1477,Z1477⟩,⟨(R u107 Z2238 107),(R (R Z7339 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),Z5050,(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2510 113),Z7468,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4032,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1143,Z5298,Z1143,Z1143⟩,⟨Z1956,(R Z7052 u64 64),Z1956,Z1956⟩,⟨Z2770,(R Z7651 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z380,(R (R Z4583 u62 62) u126 126),Z380,Z380⟩,⟨Z1334,(R (R Z5759 u62 62) u126 126),Z1334,Z1334⟩,⟨Z2082,(R Z7263 u30 30),Z2082,Z2082⟩,⟨Z3105,Z7819,Z3105,Z3105⟩⟩,⟨⟨Z565,(R (R Z4857 u62 62) u126 126),Z565,Z565⟩,⟨Z1509,(R Z6568 u64 64),Z1509,Z1509⟩,⟨(R u107 Z2270 107),(R (R Z7359 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 (R Z1037 u83 83) 84),(R (R (R Z5146 u62 62) u78 78) u126 126),(R u84 (R Z1037 u83 83) 84),(R u84 (R Z1037 u83 83) 84)⟩,⟨Z1781,(R Z6945 u64 64),Z1781,Z1781⟩,⟨(R u49 Z2528 49),(R (R Z7534 u30 30) u83 83),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z267,(R (R Z4115 u62 62) u126 126),Z267,Z267⟩,⟨(R u87 (R Z1197 u83 83) 87),(R (R Z5486 u62 62) u126 126),(R u87 (R Z1197 u83 83) 87),(R u87 (R Z1197 u83 83) 87)⟩,⟨Z1988,(R Z7140 u30 30),Z1988,Z1988⟩,⟨(R u56 Z2844 56),(R Z7684 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z429,(R (R Z4687 u62 62) u126 126),Z429,Z429⟩,⟨Z1353,(R (R Z5800 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7301 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3237⟩,⟨⟨(R Z617 u80 80),(R Z4908 u78 78),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1575,(R Z6739 u30 30),Z1575,Z1575⟩,⟨(R u109 Z2315 109),(R (R Z7378 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3488⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨(R u87 Z1083 87),(R (R (R Z5176 u62 62) u78 78) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1858,(R Z6973 u30 30),Z1858,Z1858⟩,⟨(R u49 Z2576 49),Z7593,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4245 u62 62) u126 126),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u84 Z1239 84),Z5611,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2038,Z7189,Z2038,Z2038⟩,⟨(R u113 Z2937 113),(R (R Z7740 u30 30) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z476,Z4736,Z476,Z476⟩,⟨Z1425,(R (R Z5855 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u43 Z2214 43),(R (R Z7321 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4936,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z6786,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 Z2338 45),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5015,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1664,Z6906,Z1664,Z1664⟩,⟨Z2482,Z7445,Z2482,Z2482⟩⟩,⟨⟨(R u84 Z186 84),Z3881,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1130,Z5271,Z1130,Z1130⟩,⟨(R u45 Z1898 45),(R Z7007 u30 30),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2712 113),Z7633,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z359,Z4530,Z359,Z359⟩,⟨Z1310,(R (R Z5723 u62 62) u126 126),Z1310,Z1310⟩,⟨Z2062,Z7236,Z2062,Z2062⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z7783 u30 30),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R u43 Z521 43),Z4779,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1490 u30 30),(R (R Z6286 u16 16) u80 80),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2242,(R (R Z7343 u16 16) u80 80),Z2242,Z2242⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z962 u23 23) u27 27),(R Z5067 u78 78),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1752,(R (R Z6928 u16 16) u80 80),Z1752,Z1752⟩,⟨(R u113 Z2514 113),Z7484,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4044 u62 62) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1176 87),Z5306,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1966,(R (R Z7058 u16 16) u80 80),Z1966,Z1966⟩,⟨(R Z2783 u120 120),(R Z7656 u30 30),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z389,Z4592,Z389,Z389⟩,⟨Z1341,Z5768,Z1341,Z1341⟩,⟨Z2090,(R Z7286 u64 64),Z2090,Z2090⟩,⟨(R u45 Z3125 45),(R Z7832 u64 64),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z587 u16 16),Z4863,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1515,(R Z6584 u30 30),Z1515,Z1515⟩,⟨(R u107 Z2277 107),(R (R (R Z7363 u16 16) u30 30) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1041 84),(R Z5151 u78 78),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u43 Z1792 43),(R (R Z6958 u64 64) u83 83),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2532 49),(R (R Z7563 u64 64) u83 83),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z289,(R Z4140 u78 78),Z289,Z289⟩,⟨Z1215,(R (R Z5497 u62 62) u126 126),Z1215,Z1215⟩,⟨Z1992,(R (R Z7175 u16 16) u80 80),Z1992,Z1992⟩,⟨(R u56 Z2853 56),(R Z7696 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4701 u62 62) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1357,(R (R Z5809 u62 62) u126 126),Z1357,Z1357⟩,⟨Z2177,(R (R Z7305 u16 16) u80 80),Z2177,Z2177⟩,Z3242⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4919 u62 62) u78 78) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1593 u23 23) u27 27),(R (R Z6764 u16 16) u80 80),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2323 109),(R (R Z7383 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3495⟩⟩,⟨⟨⟨Z163,Z3830,Z163,Z163⟩,⟨Z1098,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1098,Z1098⟩,⟨Z1864,Z6982,Z1864,Z1864⟩,⟨(R u113 Z2602 113),(R Z7600 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z331,Z4352,Z331,Z331⟩,⟨(R Z1275 u27 27),Z5619,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2046,(R Z7193 u30 30),Z2046,Z2046⟩,⟨(R u60 Z2950 60),(R Z7753 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z485,Z4746,Z485,Z485⟩,⟨(R (R Z1434 u20 20) u27 27),(R (R Z6037 u16 16) u80 80),(R (R Z1434 u20 20) u27 27),(R (R Z1434 u20 20) u27 27)⟩,⟨(R u43 Z2222 43),(R (R Z7326 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3318⟩,⟨⟨Z741,(R (R Z4964 u62 62) u126 126),Z741,Z741⟩,⟨(R u87 Z1613 87),(R Z6820 u30 30),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7413,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z907 u20 20),(R (R Z5027 u62 62) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1673,Z6915,Z1673,Z1673⟩,⟨(R Z2486 u80 80),(R Z7453 u30 30),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1135,Z5278,Z1135,Z1135⟩,⟨(R u109 Z1924 109),(R Z7021 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),(R Z7642 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z366,(R (R Z4545 u62 62) u126 126),Z366,Z366⟩,⟨Z1317,Z5738,Z1317,Z1317⟩,⟨(R u56 Z2066 56),Z7246,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u60 Z3056 60),(R Z7788 u30 30),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4811 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1495,(R Z6314 u30 30),Z1495,Z1495⟩,⟨(R u43 Z2246 43),(R (R Z7351 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3686,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1029 84),(R Z5116 u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1768,Z6933,Z1768,Z1768⟩,⟨(R u113 Z2518 113),(R (R Z7492 u30 30) u83 83),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z249,Z4064,Z249,Z249⟩,⟨(R u87 Z1183 87),Z5438,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1975,(R (R (R Z7067 u16 16) u64 64) u80 80),Z1975,Z1975⟩,⟨Z2787,Z7663,Z2787,Z2787⟩⟩,⟨⟨(R Z400 u80 80),Z4628,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1345,Z5778,Z1345,Z1345⟩,⟨(R Z2099 u120 120),(R (R (R Z7293 u16 16) u80 80) u83 83),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u109 Z3150 109),(R Z7842 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z591 u16 16),Z4876,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1547,(R Z6705 u64 64),Z1547,Z1547⟩,⟨(R u45 Z2306 45),(R (R (R Z7367 u16 16) u30 30) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1064 u23 23),(R Z5159 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u107 Z1819 107),(R Z6962 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2552 113),Z7571,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4181 u62 62) u78 78) u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1222 u20 20) u23 23),(R (R Z5508 u62 62) u126 126),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z2006,(R (R (R Z7179 u16 16) u30 30) u80 80),Z2006,Z2006⟩,⟨(R (R u56 Z2862 56) u64 64),Z7728,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z462,Z4706,Z462,Z462⟩,⟨(R u91 Z1392 91),(R (R Z5826 u62 62) u126 126),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2201,(R (R (R Z7310 u16 16) u80 80) u83 83),Z2201,Z2201⟩,Z3260⟩,⟨⟨(R u109 Z660 109),Z4926,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1601,(R (R Z6769 u16 16) u80 80),Z1601,Z1601⟩,⟨(R u109 Z2327 109),(R (R Z7388 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3501⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3854,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1105,(R (R Z5220 u62 62) u126 126),Z1105,Z1105⟩,⟨Z1875,(R Z6991 u64 64),Z1875,Z1875⟩,⟨Z2628,(R (R Z7604 u30 30) u64 64),Z2628,Z2628⟩⟩,⟨⟨Z335,Z4425,Z335,Z335⟩,⟨(R Z1280 u27 27),(R (R Z5630 u62 62) u126 126),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨Z2050,(R (R Z7206 u30 30) u83 83),Z2050,Z2050⟩,⟨(R Z2971 u62 62),Z7759,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z500,(R Z4755 u78 78),Z500,Z500⟩,⟨(R u91 (R u84 Z1444 84) 91),(R (R Z6170 u16 16) u80 80),(R u91 (R u84 Z1444 84) 91),(R u91 (R u84 Z1444 84) 91)⟩,⟨(R u107 Z2226 107),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3324⟩,⟨⟨(R Z749 u16 16),Z4983,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1617 91),(R Z6850 u30 30),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7423,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3652,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z922 84),Z5042,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1678,(R (R Z6919 u16 16) u80 80),Z1678,Z1678⟩,⟨(R u113 Z2506 113),(R Z7457 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4008,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1139,(R (R Z5290 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1943,(R Z7030 u64 64),Z1943,Z1943⟩,⟨Z2734,Z7646,Z2734,Z2734⟩⟩,⟨⟨(R Z375 u16 16),Z4562,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1327,Z5746,Z1327,Z1327⟩,⟨Z2076,(R Z7256 u64 64),Z2076,Z2076⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7795 u30 30) u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4833,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1499,(R Z6416 u30 30),Z1499,Z1499⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7355 u16 16) u80 80),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1033 84),(R Z5120 u78 78),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1775,(R Z6937 u30 30),Z1775,Z1775⟩,⟨(R u49 Z2523 49),(R (R Z7522 u30 30) u83 83),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z258,Z4102,Z258,Z258⟩,⟨(R u87 Z1190 87),(R (R Z5462 u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1984,(R Z7109 u30 30),Z1984,Z1984⟩,⟨(R u87 Z2833 87),(R Z7677 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z404 u80 80),Z4656,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1349,Z5789,Z1349,Z1349⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7297 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z3232 u64 64),(R Z7851 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4887 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1569 u78 78) u126 126),Z6724,(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u45 Z2310 45),(R (R Z7374 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1070 87),(R Z5167 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1849,Z6969,Z1849,Z1849⟩,⟨(R u113 Z2556 113),(R Z7579 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z305,(R Z4188 u78 78),Z305,Z305⟩,⟨(R u87 (R u84 Z1232 84) 87),Z5602,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z2021,(R (R Z7184 u16 16) u80 80),Z2021,Z2021⟩,⟨(R u49 Z2902 49),(R Z7735 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z471,(R (R Z4731 u62 62) u126 126),Z471,Z471⟩,⟨(R u91 (R Z1410 u83 83) 91),(R (R Z5841 u62 62) u126 126),(R u91 (R Z1410 u83 83) 91),(R u91 (R Z1410 u83 83) 91)⟩,⟨Z2205,(R (R (R Z7317 u16 16) u80 80) u83 83),Z2205,Z2205⟩,Z3300⟩,⟨⟨Z676,Z4930,Z676,Z676⟩,⟨(R u91 Z1605 91),(R (R Z6775 u16 16) u80 80),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 Z2331 45),(R (R Z7392 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3519⟩⟩,⟨⟨⟨Z176,Z3861,Z176,Z176⟩,⟨Z1114,Z5240,Z1114,Z1114⟩,⟨Z1884,Z6999,Z1884,Z1884⟩,⟨(R u84 Z2664 84),(R Z7617 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u87 Z342 87),Z4452,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1286,(R (R Z5641 u62 62) u126 126),Z1286,Z1286⟩,⟨Z2054,Z7222,Z2054,Z2054⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7769 u30 30),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4760 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1451,(R (R Z6244 u16 16) u80 80),Z1451,Z1451⟩,⟨(R u107 Z2233 107),(R (R Z7335 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3335⟩,⟨⟨(R Z775 u80 80),Z4990,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z6855 u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2435,Z7432,Z2435,Z2435⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5007,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1655,(R (R Z6901 u16 16) u80 80),Z1655,Z1655⟩,⟨(R (R Z2460 u16 16) u64 64),Z7442,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u84 Z183 84),Z3868,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1127,Z5262,Z1127,Z1127⟩,⟨Z1889,(R Z7004 u30 30),Z1889,Z1889⟩,⟨(R u49 Z2694 49),Z7628,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z353,Z4467,Z353,Z353⟩,⟨Z1305,Z5711,Z1305,Z1305⟩,⟨(R u56 Z2059 56),Z7228,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7779 u30 30),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z512,Z4771,Z512,Z512⟩,⟨(R Z1487 u30 30),(R (R Z6280 u16 16) u80 80),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2239 107),(R (R Z7340 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R (R Z5056 u62 62) u126 126),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨Z1731,(R (R Z6925 u16 16) u80 80),Z1731,Z1731⟩,⟨(R u113 Z2511 113),Z7469,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4041 u62 62) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1144,(R (R Z5301 u62 62) u126 126),Z1144,Z1144⟩,⟨Z1962,(R (R Z7053 u16 16) u80 80),Z1962,Z1962⟩,⟨Z2779,(R Z7653 u30 30),Z2779,Z2779⟩⟩,⟨⟨Z382,(R (R Z4584 u62 62) u126 126),Z382,Z382⟩,⟨Z1338,Z5761,Z1338,Z1338⟩,⟨Z2084,(R (R Z7264 u30 30) u64 64),Z2084,Z2084⟩,⟨(R u45 Z3119 45),(R Z7822 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z573,Z4859,Z573,Z573⟩,⟨Z1510,(R Z6578 u30 30),Z1510,Z1510⟩,⟨(R u107 Z2272 107),(R (R Z7360 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 (R Z1038 u83 83) 84),(R Z5148 u78 78),(R u84 (R Z1038 u83 83) 84),(R u84 (R Z1038 u83 83) 84)⟩,⟨Z1782,(R Z6946 u83 83),Z1782,Z1782⟩,⟨(R u49 Z2529 49),(R (R Z7535 u30 30) u83 83),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z270,(R (R Z4116 u62 62) u126 126),Z270,Z270⟩,⟨(R u87 Z1198 87),Z5488,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1989,(R Z7141 u30 30),Z1989,Z1989⟩,⟨(R u56 Z2847 56),(R Z7687 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4688 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,Z5801,Z1354,Z1354⟩,⟨Z2155,(R (R Z7302 u16 16) u80 80),Z2155,Z2155⟩,Z3238⟩,⟨⟨Z618,(R Z4911 u78 78),Z618,Z618⟩,⟨Z1576,Z6745,Z1576,Z1576⟩,⟨(R u109 Z2316 109),(R (R Z7379 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3489⟩⟩,⟨⟨⟨Z152,Z3826,Z152,Z152⟩,⟨Z1093,(R Z5178 u78 78),Z1093,Z1093⟩,⟨Z1859,Z6978,Z1859,Z1859⟩,⟨(R u49 Z2579 49),(R Z7597 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z328,(R (R Z4247 u62 62) u126 126),Z328,Z328⟩,⟨Z1241,Z5612,Z1241,Z1241⟩,⟨Z2041,Z7190,Z2041,Z2041⟩,⟨Z2942,Z7742,Z2942,Z2942⟩⟩,⟨⟨Z477,Z4738,Z477,Z477⟩,⟨(R u60 Z1426 60),Z5856,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u43 Z2216 43),(R (R Z7322 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨(R Z696 u30 30),Z4955,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u91 Z1610 91),(R (R Z6797 u30 30) u83 83),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u109 Z2356 109),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,(R (R Z5019 u62 62) u126 126),Z883,Z883⟩,⟨Z1666,Z6907,Z1666,Z1666⟩,⟨(R Z2483 u80 80),Z7449,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u84 Z187 84),Z3882,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1131,Z5272,Z1131,Z1131⟩,⟨(R u45 Z1899 45),(R (R Z7008 u30 30) u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2713 113),(R Z7634 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z360,Z4531,Z360,Z360⟩,⟨Z1311,(R (R Z5730 u62 62) u126 126),Z1311,Z1311⟩,⟨(R u56 Z2063 56),(R Z7237 u64 64),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u107 Z3042 107),(R Z7784 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4782 u62 62) u126 126),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1491 u30 30),(R (R (R Z6289 u16 16) u64 64) u80 80),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u43 Z2243 43),(R (R (R Z7344 u16 16) u30 30) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3682,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1026 84),(R Z5068 u78 78),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1754,(R (R Z6929 u16 16) u80 80),Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R Z7485 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4048,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1177 87),(R (R Z5312 u62 62) u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1967,(R (R (R Z7059 u16 16) u30 30) u80 80),Z1967,Z1967⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7657 u30 30),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z391,Z4604,Z391,Z391⟩,⟨Z1342,Z5769,Z1342,Z1342⟩,⟨Z2093,Z7288,Z2093,Z2093⟩,⟨(R u109 Z3143 109),(R Z7836 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4866 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1516,(R Z6586 u30 30),Z1516,Z1516⟩,⟨(R u45 Z2299 45),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,(R Z5152 u78 78),Z1042,Z1042⟩,⟨(R u43 Z1793 43),Z6959,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2549 113),Z7567,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4166 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u56 Z1216 56),Z5498,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1994,(R (R Z7176 u16 16) u80 80),Z1994,Z1994⟩,⟨(R u56 Z2856 56),(R Z7698 u30 30),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z455,(R (R Z4702 u62 62) u126 126),Z455,Z455⟩,⟨Z1359,(R (R Z5816 u62 62) u126 126),Z1359,Z1359⟩,⟨Z2178,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2178,Z2178⟩,Z3248⟩,⟨⟨(R u45 Z634 45),(R Z4920 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1597 u23 23) u27 27),(R (R (R Z6765 u16 16) u80 80) u83 83),(R (R Z1597 u23 23) u27 27),(R (R Z1597 u23 23) u27 27)⟩,⟨(R u109 Z2324 109),(R (R Z7384 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3496⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3831,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1099,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1099,Z1099⟩,⟨Z1867,(R Z6983 u30 30),Z1867,Z1867⟩,⟨(R u113 Z2603 113),(R Z7601 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4362 u62 62) u126 126),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1276 u27 27),Z5620,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2047,Z7198,Z2047,Z2047⟩,⟨(R u60 Z2960 60),Z7754,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z488,(R (R Z4749 u62 62) u126 126),Z488,Z488⟩,⟨(R u91 Z1440 91),(R (R Z6038 u16 16) u80 80),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u43 Z2223 43),(R (R Z7327 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3319⟩,⟨⟨(R Z746 u16 16),Z4965,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1614,(R Z6839 u30 30),Z1614,Z1614⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7414 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,(R (R Z5034 u62 62) u126 126),Z908,Z908⟩,⟨(R Z1674 u80 80),(R Z6916 u64 64),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u49 Z2496 49),(R Z7454 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3886,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1136,Z5279,Z1136,Z1136⟩,⟨(R u109 Z1925 109),Z7023,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2720 113),(R Z7643 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z369,(R (R Z4546 u62 62) u126 126),Z369,Z369⟩,⟨Z1321,(R (R Z5741 u62 62) u126 126),Z1321,Z1321⟩,⟨Z2067,(R Z7247 u64 64),Z2067,Z2067⟩,⟨(R u60 Z3061 60),(R Z7789 u30 30),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u107 Z547 107),Z4827,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1496,(R Z6316 u30 30),Z1496,Z1496⟩,⟨(R u43 Z2247 43),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3688,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1030 84),(R Z5117 u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1771,Z6934,Z1771,Z1771⟩,⟨(R u113 Z2519 113),(R Z7497 u83 83),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z250,Z4072,Z250,Z250⟩,⟨(R u87 Z1184 87),(R (R Z5441 u62 62) u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1979,(R Z7073 u30 30),Z1979,Z1979⟩,⟨(R u56 Z2795 56),(R Z7666 u64 64),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z401 u80 80),Z4632,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1346,(R (R Z5781 u62 62) u126 126),Z1346,Z1346⟩,⟨(R Z2100 u120 120),(R (R Z7294 u16 16) u80 80),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u109 Z3151 109),(R Z7845 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z605,Z4878,Z605,Z605⟩,⟨Z1550,(R (R Z6715 u16 16) u80 80),Z1550,Z1550⟩,⟨(R u45 Z2307 45),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1065 u23 23),(R Z5160 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1833,Z6964,Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z7574,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4182 u62 62) u78 78) u126 126),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 (R u84 Z1228 84) 87),Z5598,(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨Z2017,(R (R Z7180 u16 16) u80 80),Z2017,Z2017⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7729 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z465,Z4708,Z465,Z465⟩,⟨(R u91 (R Z1407 u83 83) 91),(R (R Z5830 u62 62) u126 126),(R u91 (R Z1407 u83 83) 91),(R u91 (R Z1407 u83 83) 91)⟩,⟨Z2202,(R (R (R (R Z7311 u16 16) u30 30) u80 80) u83 83),Z2202,Z2202⟩,Z3261⟩,⟨⟨(R u109 Z663 109),Z4927,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1602,(R (R (R Z6770 u16 16) u30 30) u80 80),Z1602,Z1602⟩,⟨(R u109 Z2328 109),(R (R Z7389 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3503⟩⟩,⟨⟨⟨Z172,Z3858,Z172,Z172⟩,⟨Z1107,Z5236,Z1107,Z1107⟩,⟨Z1876,(R Z6992 u30 30),Z1876,Z1876⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7612,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u87 Z336 87),Z4427,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u91 Z1281 91),Z5632,(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2051,Z7215,Z2051,Z2051⟩,⟨Z2992,Z7764,Z2992,Z2992⟩⟩,⟨⟨Z501,(R Z4757 u78 78),Z501,Z501⟩,⟨(R u91 Z1445 91),(R (R Z6234 u16 16) u80 80),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u107 Z2228 107),(R (R Z7332 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3325⟩,⟨⟨(R Z772 u80 80),Z4985,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u87 Z1618 87),(R Z6851 u30 30),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7424,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3653,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z923 84),(R (R Z5045 u62 62) u126 126),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6920 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),(R Z7458 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4010,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1140,Z5292,Z1140,Z1140⟩,⟨Z1949,Z7032,Z1949,Z1949⟩,⟨(R u56 Z2737 56),Z7647,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z377 u16 16),Z4572,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1328 u30 30),(R (R Z5752 u62 62) u126 126),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2077,(R Z7258 u30 30),Z2077,Z2077⟩,⟨(R (R u60 Z3075 60) u64 64),Z7799,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4836 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1500,(R Z6458 u30 30),Z1500,Z1500⟩,⟨(R u43 Z2251 43),(R (R Z7356 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1034 84),(R Z5122 u78 78),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1778,Z6939,Z1778,Z1778⟩,⟨(R u49 Z2525 49),(R (R Z7531 u30 30) u83 83),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z261,Z4104,Z261,Z261⟩,⟨(R u87 Z1194 87),(R (R Z5471 u62 62) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1985,(R Z7128 u30 30),Z1985,Z1985⟩,⟨(R Z2834 u120 120),Z7680,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4668 u62 62) u126 126),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1350,Z5791,Z1350,Z1350⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z614 u80 80),(R (R Z4892 u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1570 u78 78) u126 126),Z6727,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u45 Z2311 45),(R (R Z7375 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1071 87),(R (R (R Z5170 u62 62) u78 78) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1850,(R Z6970 u64 64),Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z7584,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z309,Z4230,Z309,Z309⟩,⟨(R u87 (R u84 Z1233 84) 87),(R (R Z5606 u62 62) u126 126),(R u87 (R u84 Z1233 84) 87),(R u87 (R u84 Z1233 84) 87)⟩,⟨Z2022,(R (R Z7185 u16 16) u80 80),Z2022,Z2022⟩,⟨(R u113 Z2921 113),(R Z7736 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z472,(R (R Z4732 u62 62) u126 126),Z472,Z472⟩,⟨(R u91 (R Z1411 u83 83) 91),Z5842,(R u91 (R Z1411 u83 83) 91),(R u91 (R Z1411 u83 83) 91)⟩,⟨Z2206,(R (R (R Z7318 u16 16) u80 80) u83 83),Z2206,Z2206⟩,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4931,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u87 Z1606 87),(R (R Z6777 u16 16) u80 80),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2333 45),(R (R Z7393 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3521⟩⟩,⟨⟨⟨Z178,Z3862,Z178,Z178⟩,⟨(R Z1121 u30 30),Z5241,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1885,(R Z7000 u64 64),Z1885,Z1885⟩,⟨(R u84 Z2670 84),(R Z7622 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4461 u62 62) u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1287,Z5642,Z1287,Z1287⟩,⟨(R u56 Z2055 56),Z7223,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R Z2996 u124 124),(R Z7771 u30 30),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4763 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u84 Z1453 84),(R (R Z6248 u16 16) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u107 Z2234 107),(R (R Z7336 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3337⟩,⟨⟨Z776,Z5003,Z776,Z776⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6880 u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2456 u64 64),(R Z7433 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5010 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1660,Z6904,Z1660,Z1660⟩,⟨Z2475,(R Z7443 u64 64),Z2475,Z2475⟩⟩,⟨⟨(R u84 Z184 84),Z3875,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1128,(R (R Z5266 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1890,(R Z7005 u30 30),Z1890,Z1890⟩,⟨(R u49 Z2700 49),(R Z7629 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z354,Z4514,Z354,Z354⟩,⟨Z1307,Z5712,Z1307,Z1307⟩,⟨Z2060,(R Z7229 u30 30),Z2060,Z2060⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7780 u30 30),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u43 Z516 43),Z4774,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1488 u30 30),(R (R Z6281 u16 16) u80 80),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2240 107),(R (R Z7341 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3357⟩⟩,⟨⟨⟨Z35,Z3677,Z35,Z35⟩,⟨(R (R Z959 u20 20) u23 23),(R Z5060 u78 78),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1742,(R (R Z6926 u16 16) u80 80),Z1742,Z1742⟩,⟨(R u113 Z2512 113),Z7475,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4042 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1146,Z5302,Z1146,Z1146⟩,⟨Z1964,(R (R Z7055 u16 16) u80 80),Z1964,Z1964⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7654 u30 30),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z383,Z4586,Z383,Z383⟩,⟨Z1339,Z5763,Z1339,Z1339⟩,⟨Z2086,Z7278,Z2086,Z2086⟩,⟨(R u45 Z3121 45),(R Z7826 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z579,Z4860,Z579,Z579⟩,⟨Z1513,(R Z6580 u30 30),Z1513,Z1513⟩,⟨(R u107 Z2273 107),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3724,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 (R Z1039 u83 83) 84),(R Z5149 u78 78),(R u84 (R Z1039 u83 83) 84),(R u84 (R Z1039 u83 83) 84)⟩,⟨Z1784,(R (R Z6950 u30 30) u83 83),Z1784,Z1784⟩,⟨(R u49 Z2530 49),(R (R Z7536 u30 30) u83 83),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z277,Z4120,Z277,Z277⟩,⟨(R u87 (R Z1199 u83 83) 87),(R (R Z5492 u62 62) u126 126),(R u87 (R Z1199 u83 83) 87),(R u87 (R Z1199 u83 83) 87)⟩,⟨Z1990,(R Z7142 u30 30),Z1990,Z1990⟩,⟨(R u56 Z2850 56),Z7693,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4690,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,(R (R Z5805 u62 62) u126 126),Z1355,Z1355⟩,⟨Z2175,(R (R Z7303 u16 16) u80 80),Z2175,Z2175⟩,Z3239⟩,⟨⟨(R u45 Z622 45),(R Z4913 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1582,(R (R Z6748 u16 16) u80 80),Z1582,Z1582⟩,⟨(R u109 Z2317 109),(R (R Z7381 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3491⟩⟩,⟨⟨⟨Z159,Z3828,Z159,Z159⟩,⟨Z1095,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1095,Z1095⟩,⟨Z1862,Z6980,Z1862,Z1862⟩,⟨(R u49 Z2588 49),(R Z7598 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4248 u62 62) u126 126),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u84 Z1244 84),(R (R Z5615 u62 62) u126 126),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2043,Z7191,Z2043,Z2043⟩,⟨Z2946,Z7744,Z2946,Z2946⟩⟩,⟨⟨Z478,Z4740,Z478,Z478⟩,⟨(R u60 Z1429 60),(R (R Z5862 u62 62) u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u43 Z2218 43),(R (R (R Z7323 u16 16) u30 30) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4960,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u91 Z1611 91),(R Z6809 u30 30),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 Z2357 109),(R (R Z7402 u30 30) u83 83),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z904 u20 20),Z5020,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1669,(R Z6908 u30 30),Z1669,Z1669⟩,⟨(R Z2484 u80 80),Z7451,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z189,Z3883,Z189,Z189⟩,⟨Z1132,(R (R Z5275 u62 62) u126 126),Z1132,Z1132⟩,⟨(R u45 Z1904 45),Z7012,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2714 113),Z7639,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z363,Z4532,Z363,Z363⟩,⟨Z1315,Z5732,Z1315,Z1315⟩,⟨Z2064,Z7238,Z2064,Z2064⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7785 u30 30),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨(R u43 Z530 43),Z4783,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1493,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1493,Z1493⟩,⟨(R u43 Z2244 43),(R (R Z7348 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3683,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1027 84),(R (R (R Z5071 u62 62) u78 78) u126 126),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1755,(R (R Z6930 u16 16) u80 80),Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R Z7488 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z244,(R Z4052 u78 78),Z244,Z244⟩,⟨(R u87 Z1178 87),Z5432,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1969,(R (R Z7062 u16 16) u80 80),Z1969,Z1969⟩,⟨(R Z2785 u126 126),(R Z7658 u30 30),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z392,(R (R Z4616 u62 62) u126 126),Z392,Z392⟩,⟨Z1343,(R (R Z5772 u62 62) u126 126),Z1343,Z1343⟩,⟨(R Z2096 u120 120),(R Z7289 u64 64),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u109 Z3145 109),(R Z7839 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z589,Z4867,Z589,Z589⟩,⟨Z1518,(R Z6594 u30 30),Z1518,Z1518⟩,⟨(R u45 Z2300 45),(R (R (R Z7365 u16 16) u30 30) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1050,(R (R (R Z5155 u62 62) u78 78) u126 126),Z1050,Z1050⟩,⟨(R u43 Z1801 43),Z6960,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2550 113),Z7568,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4168 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u56 Z1217 56),(R (R Z5501 u62 62) u126 126),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1995,(R (R Z7177 u16 16) u80 80),Z1995,Z1995⟩,⟨(R u56 Z2859 56),(R Z7700 u30 30),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z459,(R (R Z4703 u62 62) u126 126),Z459,Z459⟩,⟨(R u91 Z1387 91),Z5818,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2197,(R (R (R Z7307 u16 16) u80 80) u83 83),Z2197,Z2197⟩,Z3252⟩,⟨⟨(R u109 Z657 109),Z4922,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u91 Z1599 91),(R (R Z6766 u16 16) u80 80),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u109 Z2325 109),(R (R Z7386 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3498⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3842,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1101,Z5209,Z1101,Z1101⟩,⟨Z1869,Z6988,Z1869,Z1869⟩,⟨(R u113 Z2604 113),(R Z7602 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z333,(R (R Z4364 u62 62) u126 126),Z333,Z333⟩,⟨(R Z1278 u27 27),(R (R Z5623 u62 62) u126 126),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2048,Z7200,Z2048,Z2048⟩,⟨(R u60 Z2961 60),Z7755,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z489,Z4750,Z489,Z489⟩,⟨(R u91 (R u84 Z1441 84) 91),(R Z6066 u30 30),(R u91 (R u84 Z1441 84) 91),(R u91 (R u84 Z1441 84) 91)⟩,⟨(R u43 Z2224 43),(R (R Z7328 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3321⟩,⟨⟨(R Z747 u16 16),Z4980,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z6847 u64 64),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7419,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z920 84),Z5036,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1676 u80 80),(R (R Z6917 u16 16) u80 80),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u49 Z2502 49),(R Z7455 u30 30),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3898,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1137,Z5280,Z1137,Z1137⟩,⟨(R u109 Z1931 109),(R Z7026 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),Z7644,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z372,(R (R Z4547 u62 62) u126 126),Z372,Z372⟩,⟨Z1322,Z5742,Z1322,Z1322⟩,⟨(R u56 Z2068 56),Z7253,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u60 Z3067 60),(R (R Z7790 u30 30) u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4828,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1497,(R Z6348 u64 64),Z1497,Z1497⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R (R Z7353 u16 16) u30 30) u80 80),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1031 84),(R Z5118 u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1772,Z6935,Z1772,Z1772⟩,⟨(R u113 Z2521 113),(R (R Z7503 u30 30) u83 83),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z255,Z4080,Z255,Z255⟩,⟨(R u87 Z1188 87),Z5442,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1981,(R (R Z7086 u30 30) u83 83),Z1981,Z1981⟩,⟨(R u87 Z2828 87),Z7669,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z402,(R (R Z4644 u62 62) u126 126),Z402,Z402⟩,⟨Z1347,Z5782,Z1347,Z1347⟩,⟨(R Z2101 u120 120),(R (R Z7295 u16 16) u80 80),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R Z3153 u126 126),(R Z7848 u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z606,(R (R Z4881 u62 62) u126 126),Z606,Z606⟩,⟨Z1556,Z6718,Z1556,Z1556⟩,⟨(R u45 Z2308 45),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1067,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1067,Z1067⟩,⟨Z1837,Z6966,Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z7576,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4183 u62 62) u78 78) u126 126),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1229 87),Z5599,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2018,(R (R Z7181 u16 16) u80 80),Z2018,Z2018⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7732 u64 64),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z466,(R (R Z4729 u62 62) u126 126),Z466,Z466⟩,⟨(R u91 (R Z1408 u83 83) 91),(R (R Z5837 u62 62) u126 126),(R u91 (R Z1408 u83 83) 91),(R u91 (R Z1408 u83 83) 91)⟩,⟨Z2203,(R (R (R Z7315 u16 16) u80 80) u83 83),Z2203,Z2203⟩,Z3262⟩,⟨⟨(R u109 Z664 109),Z4928,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u91 (R u87 Z1603 87) 91),(R (R Z6773 u16 16) u80 80),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨Z2329,(R (R Z7390 u16 16) u80 80),Z2329,Z2329⟩,Z3505⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3859,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1108,Z5237,Z1108,Z1108⟩,⟨Z1879,Z6993,Z1879,Z1879⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7613,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u87 Z340 87),Z4446,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u91 Z1283 91),(R (R Z5636 u62 62) u126 126),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u56 Z2052 56),Z7217,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7765 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z505,(R Z4758 u78 78),Z505,Z505⟩,⟨(R u91 (R u84 Z1447 84) 91),(R (R Z6236 u16 16) u80 80),(R u91 (R u84 Z1447 84) 91),(R u91 (R u84 Z1447 84) 91)⟩,⟨(R u107 Z2229 107),(R (R Z7333 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3326⟩,⟨⟨(R Z773 u80 80),Z4986,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1625,(R Z6852 u30 30),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7425 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3654,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z924 84),Z5046,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6921 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),(R Z7459 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4016,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1141,Z5293,Z1141,Z1141⟩,⟨Z1950,(R Z7033 u64 64),Z1950,Z1950⟩,⟨(R u56 Z2746 56),Z7648,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4581 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1330 u30 30),Z5754,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2079,(R Z7259 u30 30),Z2079,Z2079⟩,⟨(R (R u60 Z3077 60) u64 64),Z7804,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4837,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1501,(R Z6460 u30 30),Z1501,Z1501⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7357 u16 16) u80 80),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1035 84),(R (R (R Z5125 u62 62) u78 78) u126 126),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1779,Z6942,Z1779,Z1779⟩,⟨(R u49 Z2526 49),(R (R Z7532 u30 30) u83 83),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z262,(R (R Z4113 u62 62) u126 126),Z262,Z262⟩,⟨(R u87 (R Z1195 u83 83) 87),Z5475,(R u87 (R Z1195 u83 83) 87),(R u87 (R Z1195 u83 83) 87)⟩,⟨Z1986,(R Z7138 u30 30),Z1986,Z1986⟩,⟨(R u56 Z2841 56),(R Z7681 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z406,Z4676,Z406,Z406⟩,⟨Z1351,(R (R Z5794 u62 62) u126 126),Z1351,Z1351⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7299 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z615,(R (R Z4896 u62 62) u126 126),Z615,Z615⟩,⟨(R (R Z1571 u78 78) u126 126),(R Z6730 u64 64),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u45 Z2312 45),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3767,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1072 87),(R Z5172 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1853,Z6971,Z1853,Z1853⟩,⟨(R u113 Z2558 113),(R Z7588 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z315,Z4232,Z315,Z315⟩,⟨(R u87 Z1235 87),Z5607,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2028,(R (R Z7186 u16 16) u80 80),Z2028,Z2028⟩,⟨(R u113 Z2924 113),(R Z7738 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z473,(R Z4733 u78 78),Z473,Z473⟩,⟨(R u91 (R Z1412 u83 83) 91),(R (R Z5845 u62 62) u126 126),(R u91 (R Z1412 u83 83) 91),(R u91 (R Z1412 u83 83) 91)⟩,⟨(R u43 Z2212 43),(R (R (R (R Z7319 u16 16) u64 64) u80 80) u83 83),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨(R Z693 u16 16),Z4932,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u87 Z1607 87),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2334 45),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3522⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3863,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1123,Z5242,Z1123,Z1123⟩,⟨Z1886,(R Z7001 u30 30),Z1886,Z1886⟩,⟨(R (R Z2675 u120 120) u124 124),Z7623,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z344,(R (R Z4462 u62 62) u126 126),Z344,Z344⟩,⟨(R u91 Z1292 91),(R (R Z5645 u62 62) u126 126),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2056,Z7225,Z2056,Z2056⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7775 u30 30) u64 64),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z509,(R (R (R Z4766 u62 62) u78 78) u126 126),Z509,Z509⟩,⟨(R u84 Z1456 84),(R (R (R Z6257 u16 16) u30 30) u80 80),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u107 Z2236 107),(R (R Z7337 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3339⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5004,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6883 u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),Z7434,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3606⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32044 ok32044)
